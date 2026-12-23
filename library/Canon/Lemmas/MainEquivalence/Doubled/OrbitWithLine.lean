import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeOrbit

/-!
# An open orbit and a line

Let an affine group `G` act on an affine space, and let the orbit of a point `v` with the stabiliser
`P` be open.  Let `G × 𝔾ₘ` act on one more coordinate through a character of weight one.  Then the
orbit of `(v, 1)` is open too, and its stabiliser is the graph of a character of `P`.

## Main definitions

* `MainEquivalence.optionMatrix`: the matrix of the sum of a representation with a line.

## Main results

* `MainEquivalence.exists_linearCoaction`: a representation acts on an affine space.
* `MainEquivalence.flat_of_square`, `MainEquivalence.mem_range_of_square`: open parts of fibre
  products.
* `MainEquivalence.IsOpenOrbit.adjoin`: open orbits with one more coordinate.
* `MainEquivalence.IsOpenOrbit.exists_addLine`: the same for linear actions.
* `MainEquivalence.exists_isOpenOrbit_line`: the kernel of a character.
* `MainEquivalence.exists_weightSpace_addLine`: scalars.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra SatakeTheory.DerivedFoundations FDComod
open Algebra.TensorProduct (includeLeft map productMap)
open scoped TensorProduct

namespace MainEquivalence

section Linear

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {I : Type} [Fintype I]
  {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
  (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)

include hb

/-- **A representation acts on an affine space**, with its vectors as coordinates. -/
theorem exists_linearCoaction : ∃ c : AffineCoaction k H (MvPolynomial I k),
    ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q := by
  classical
  have hw (q p : I) : coeffMap J (b.coord q) (b p) = w q p := by
    rw [coeffMap_apply, hb, map_sum, map_sum, Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      simp [Finsupp.single_eq_of_ne hr.symm]
    · exact fun h => absurd (Finset.mem_univ q) h
  have hε (q p : I) : Coalgebra.counit (R := k) (w q p) = if p = q then 1 else 0 := by
    rw [← hw, counit_coeffMap, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have hΔ (q p : I) : Coalgebra.comul (R := k) (w q p) = ∑ r, w q r ⊗ₜ w r p := by
    rw [← hw, comul_coeffMap, hb, map_sum]
    simp only [LinearMap.rTensor_tmul, hw]
  refine ⟨{ coact := MvPolynomial.aeval fun p => ∑ q, antipode k (w q p) ⊗ₜ .X q
            counit_coact := MvPolynomial.algHom_ext fun p => ?_
            comul_coact := MvPolynomial.algHom_ext fun p => ?_ },
    fun p => MvPolynomial.aeval_X _ _⟩
  · simp [counit_antipode, hε]
  · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul,
      Bialgebra.comulAlgHom_apply, Hopf.comul_antipode_eq_sum _ _ _ (hΔ _ _),
      TensorProduct.tmul_sum, TensorProduct.sum_tmul]
    exact Finset.sum_comm

omit hb [Fintype I] in
/-- The matrix of the sum with a line. -/
def optionMatrix (y : H) (w : I → I → H) : Option I → Option I → H
  | none, none => y
  | some q, some p => w q p
  | _, _ => 0

/-- A basis of the sum with a line. -/
theorem exists_basis_prod {y : H} (hy : IsGroupLikeElem k y) :
    ∃ b₁ : Module.Basis (Option I) k (FDComod.prod (characterObj y hy) J),
      (∀ p, (FDComod.prod (characterObj y hy) J).coact (b₁ p) =
        ∑ q, b₁ q ⊗ₜ optionMatrix y w q p) ∧
      b₁ none = ((1 : k), (0 : J)) ∧ ∀ i, b₁ (some i) = ((0 : k), b i) := by
  obtain ⟨b₁, h₀, h₁⟩ : ∃ b₁ : Module.Basis (Option I) k (k × J),
      b₁ none = (1, 0) ∧ ∀ i, b₁ (some i) = (0, b i) :=
    ⟨((Module.Basis.singleton Unit k).prod b).reindex
      ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit I).symm), by simp, fun i => by simp⟩
  refine ⟨b₁, fun p => ?_, h₀, h₁⟩
  cases p with
  | none =>
    have h : prodCoact (characterObj y hy) J ((1 : k), (0 : J)) = ((1 : k), (0 : J)) ⊗ₜ[k] y := by
      simp [prodCoact]
    refine (congrArg (prodCoact _ J) h₀).trans (h.trans
      ((congrArg (· ⊗ₜ[k] y) h₀.symm).trans ?_))
    simp only [Fintype.sum_option, optionMatrix, TensorProduct.tmul_zero, Finset.sum_const_zero,
      add_zero]
    rfl
  | some p =>
    have h : prodCoact (characterObj y hy) J ((0 : k), b p) =
        ∑ q, ((0 : k), b q) ⊗ₜ[k] w q p := by
      simp [prodCoact, hb]
    refine (congrArg (prodCoact _ J) (h₁ p)).trans (h.trans ((Finset.sum_congr rfl fun q _ =>
      congrArg (· ⊗ₜ[k] w q p) (h₁ q).symm).trans ?_))
    simp only [Fintype.sum_option, optionMatrix, TensorProduct.tmul_zero, zero_add]
    rfl

end Linear

section Square

variable {R R₁ H H₁ : Type u} [CommRing R] [CommRing R₁] [CommRing H] [CommRing H₁] {φ : R →+* H}
  {j : R →+* R₁} {φ₁ : R₁ →+* H₁} {i : H →+* H₁} {u : R₁}
  (hex : ∀ {B : Type u} [CommRing B] {a : R₁ →+* B} {b : H →+* B}, a.comp j = b.comp φ →
    IsUnit (a u) → ∃ f : H₁ →+* B, f.comp φ₁ = a ∧ f.comp i = b)

include hex

/-- The open part of a fibre product where `u` is invertible is flat over the one factor, if the
other is flat over the base. -/
theorem flat_of_square (h₁ : φ₁.comp j = i.comp φ) (hu : IsUnit (φ₁ u))
    (hext : ∀ {f : H₁ →+* H₁}, f.comp φ₁ = φ₁ → f.comp i = i → f = .id H₁) (hφ : φ.Flat) :
    φ₁.Flat := by
  algebraize [φ, j, φ₁, φ₁.comp j]
  let T := R₁ ⊗[R] H
  let B := Localization.Away (u ⊗ₜ 1 : T)
  let i' : H →ₐ[R] H₁ := { i with commutes' := fun r => (DFunLike.congr_fun h₁ r).symm }
  let m : T →ₐ[R] H₁ := productMap (IsScalarTower.toAlgHom R R₁ H₁) i'
  have hm (x : R₁) : m (x ⊗ₜ 1) = φ₁ x :=
    DFunLike.congr_fun (Algebra.TensorProduct.productMap_left _ i') x
  have hmu : IsUnit (m (u ⊗ₜ 1)) := hm u ▸ hu
  let g : B →+* H₁ := IsLocalization.Away.lift (S := B) (u ⊗ₜ 1 : T) (g := m.toRingHom) hmu
  have hg (t : T) : g (algebraMap T B t) = m t := IsLocalization.Away.lift_eq _ hmu t
  obtain ⟨f, hf, hf'⟩ := hex (a := algebraMap R₁ B)
    (b := (algebraMap T B).comp Algebra.TensorProduct.includeRight.toRingHom)
    (congrArg (algebraMap T B).comp Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap)
    (IsLocalization.Away.algebraMap_isUnit (S := B) (u ⊗ₜ 1 : T))
  have hgf : g.comp f = .id H₁ := hext
    ((congrArg g.comp hf).trans (RingHom.ext fun x => (hg (x ⊗ₜ 1)).trans (hm x)))
    ((congrArg g.comp hf').trans (RingHom.ext fun x => (hg (1 ⊗ₜ x)).trans
      (DFunLike.congr_fun (Algebra.TensorProduct.productMap_right _ i') x)))
  have : Module.Flat T B := IsLocalization.flat B (.powers (u ⊗ₜ 1 : T))
  have : Module.Flat R₁ B := Module.Flat.trans R₁ T B
  exact Module.Flat.of_retract (R := R₁) (M := B) (N := H₁)
    { f with
      map_smul' := fun x a => (map_mul f (φ₁ x) a).trans
        ((congrArg (· * f a) (DFunLike.congr_fun hf x)).trans (Algebra.smul_def x (f a)).symm) }
    { g with
      map_smul' := fun x a => (congrArg g (Algebra.smul_def x a)).trans ((map_mul g _ _).trans
        (congrArg (· * g a) ((hg (x ⊗ₜ 1)).trans (hm x)))) }
    (LinearMap.ext fun a => DFunLike.congr_fun hgf a)

/-- A point of the one factor comes from the open part of a fibre product where `u` is invertible,
if `u` is not zero there and its image in the base comes from the other factor. -/
theorem mem_range_of_square {q : PrimeSpectrum R₁} (hu : u ∉ q.asIdeal)
    (hq : PrimeSpectrum.comap j q ∈ Set.range (PrimeSpectrum.comap φ)) :
    q ∈ Set.range (PrimeSpectrum.comap φ₁) := by
  obtain ⟨p, hp⟩ := hq
  -- a common extension of the residue fields
  let κ := (PrimeSpectrum.comap j q).asIdeal.ResidueField
  let K₁ := q.asIdeal.ResidueField
  let K₂ := p.asIdeal.ResidueField
  have hp' := (congrArg PrimeSpectrum.asIdeal hp).symm
  let a₀ : κ →+* K₁ := Ideal.ResidueField.map _ _ j rfl
  let b₀ : κ →+* K₂ := Ideal.ResidueField.map _ _ φ hp'
  algebraize [a₀, b₀]
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (K₁ ⊗[κ] K₂)
  let _ := Ideal.Quotient.field M
  let a₁ : K₁ →+* (K₁ ⊗[κ] K₂) ⧸ M :=
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
  let b₁ : K₂ →+* (K₁ ⊗[κ] K₂) ⧸ M :=
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeRight.toRingHom
  have ha : RingHom.ker (a₁.comp (algebraMap R₁ K₁)) = q.asIdeal :=
    (RingHom.ker_comp_of_injective _ a₁.injective).trans q.asIdeal.ker_algebraMap_residueField
  obtain ⟨f, hf, -⟩ := hex (a := a₁.comp (algebraMap R₁ K₁)) (b := b₁.comp (algebraMap H K₂))
    (RingHom.ext fun x => (congrArg a₁ (Ideal.ResidueField.map_algebraMap _ _ j rfl x).symm).trans
      ((congrArg (Ideal.Quotient.mk M)
        (DFunLike.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap _)).trans
          (congrArg b₁ (Ideal.ResidueField.map_algebraMap _ _ φ hp' x))))
    (isUnit_iff_ne_zero.2 fun h => hu (ha.le h))
  exact ⟨⟨RingHom.ker f, RingHom.ker_isPrime f⟩,
    PrimeSpectrum.ext ((congrArg RingHom.ker hf).trans ha)⟩

end Square

section Orbit

variable {k H P R R₁ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P]
  [HopfAlgebra k P] [CommRing R] [Algebra k R] [CommRing R₁] [Algebra k R₁] {π : H →ₐc[k] P}
  {c : AffineCoaction k H R} {v : R →ₐ[k] k} {r : R} (hv : IsOpenOrbit c v π (Ideal.span {r}))
  {z : H} {y : H ⊗[k] AddMonoidAlgebra k ℤ} (hz : y = z ⊗ₜ .single 1 1) (hy : IsGroupLikeElem k y)
  {g : GroupLike k P} (hg : π z = g) {c₁ : AffineCoaction k (H ⊗[k] AddMonoidAlgebra k ℤ) R₁}
  {v₁ : R₁ →ₐ[k] k} {j : R →ₐ[k] R₁} {u : R₁}
  (hj : ∀ {B : Type u} [CommRing B] [Algebra k B] {f f' : R₁ →ₐ[k] B},
    f.comp j = f'.comp j → f u = f' u → f = f')
  (hc : c₁.coact.comp j = (map includeLeft j).comp c.coact) (hu : c₁.coact u = antipode k y ⊗ₜ u)
  (hv₁ : v₁.comp j = v) (hvu : v₁ u = 1)

include hc hv₁ in
/-- The orbit map on the old coordinates. -/
theorem orbitMap_comp_of_comp : (orbitMap c₁ v₁).comp j =
    (includeLeft : H →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ).comp (orbitMap c v) := by
  change (productMap _ _).comp (c₁.coact.comp j) =
    (includeLeft : H →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ).comp ((productMap _ _).comp c.coact)
  rw [hc, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
  congr 1
  refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · simp
  · have h : v₁ (j a) = v a := DFunLike.congr_fun hv₁ a
    simp [h, Algebra.ofId_apply]

include hu hvu in
/-- The orbit map on the new coordinate. -/
theorem orbitMap_eq_antipode : orbitMap c₁ v₁ u = antipode k y := by
  change productMap _ _ (c₁.coact u) = _
  rw [hu, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, hvu, map_one, mul_one]
  rfl

include hz hg in
/-- The character is trivial on the graph. -/
theorem graphHom_eq_one : graphHom π g y = 1 := by
  rw [hz]
  change π z * groupLikeHom g⁻¹ (.single 1 1) = 1
  rw [hg, groupLikeHom_single, zpow_one, GroupLike.val_inv]
  exact g.2.mul_antipode_cancel

include hy hu hvu in
/-- The character is trivial at the points that fix the new coordinate. -/
theorem apply_eq_one_of_comp_orbitMap {A : Type u} [CommRing A] [Algebra k A]
    {γ : H ⊗[k] AddMonoidAlgebra k ℤ →ₐ[k] A}
    (hγ : γ.comp (orbitMap c₁ v₁) = (Algebra.ofId k A).comp v₁) : γ y = 1 := by
  have h : γ (antipode k y) = 1 := by
    rw [← orbitMap_eq_antipode hu hvu]
    exact (DFunLike.congr_fun hγ u).trans ((congrArg _ hvu).trans (map_one (Algebra.ofId k A)))
  have h' := congrArg γ hy.antipode_mul_cancel
  rwa [map_mul, h, one_mul, map_one] at h'

include hz hy in
/-- The factor of a character of weight one on the smaller group is a unit. -/
theorem isUnit_of_isGroupLikeElem : IsUnit z := by
  have h := hy.isUnit.map (productMap (AlgHom.id k H)
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k ℤ))))
  rw [hz] at h
  simpa using h

include hz hy hj hc hu hv₁ hvu in
/-- The points of the larger group are the pairs of a point of the smaller and a point of the larger
space, not zero in the new coordinate, over one point of the smaller space. -/
theorem exists_comp_orbitMap {B : Type u} [CommRing B] {a : R₁ →+* B} {b : H →+* B}
    (hab : a.comp j.toRingHom = b.comp (orbitMap c v).toRingHom) (ha : IsUnit (a u)) :
    ∃ f : H ⊗[k] AddMonoidAlgebra k ℤ →+* B, f.comp (orbitMap c₁ v₁).toRingHom = a ∧
      f.comp (includeLeft : H →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ).toRingHom = b := by
  let _ : Algebra k B := (a.comp (algebraMap k R₁)).toAlgebra
  let a' : R₁ →ₐ[k] B := { a with commutes' := fun _ => rfl }
  let b' : H →ₐ[k] B :=
    { b with
      commutes' := fun t => (congrArg b ((orbitMap c v).commutes t).symm).trans
        ((DFunLike.congr_fun hab _).symm.trans (congrArg a (j.commutes t))) }
  -- the value of the last coordinate
  obtain ⟨ω, hω⟩ := ha.mul ((isUnit_of_isGroupLikeElem hz hy).map b')
  let τ : AddMonoidAlgebra k ℤ →ₐ[k] B :=
    AddMonoidAlgebra.lift k B ℤ ((Units.coeHom B).comp (zpowersHom Bˣ ω⁻¹))
  have hτ : τ (.single 1 1) = ((ω⁻¹ : Bˣ) : B) := by
    rw [AddMonoidAlgebra.lift_single]
    simp
  have h : (productMap b' τ).comp (orbitMap c₁ v₁) = a' := by
    refine hj ?_ ?_
    · rw [AlgHom.comp_assoc, orbitMap_comp_of_comp hc hv₁, ← AlgHom.comp_assoc,
        Algebra.TensorProduct.productMap_left]
      exact AlgHom.ext fun x => (DFunLike.congr_fun hab x).symm
    · refine (congrArg (productMap b' τ) (orbitMap_eq_antipode hu hvu)).trans ?_
      refine left_inv_eq_right_inv (a := productMap b' τ y) ?_ ?_
      · rw [← map_mul, hy.antipode_mul_cancel, map_one]
      · have h : b' z * (ω⁻¹ : Bˣ) * a u = (ω⁻¹ : Bˣ) * ω := by
          rw [hω]
          ring
        rw [hz, Algebra.TensorProduct.productMap_apply_tmul, hτ]
        exact h.trans ω.inv_mul
  exact ⟨(productMap b' τ).toRingHom, congrArg AlgHom.toRingHom h,
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.productMap_left b' τ)⟩

include hz hy hu hvu in
/-- A point of the larger group is determined by its point of the smaller and by the image of the
base point. -/
theorem eq_id_of_comp_orbitMap {f : H ⊗[k] AddMonoidAlgebra k ℤ →+* H ⊗[k] AddMonoidAlgebra k ℤ}
    (hf : f.comp (orbitMap c₁ v₁).toRingHom = (orbitMap c₁ v₁).toRingHom)
    (hf' : f.comp (includeLeft : H →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ).toRingHom =
      (includeLeft : H →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ).toRingHom) : f = .id _ := by
  have hfl (x : H) : f (x ⊗ₜ 1) = x ⊗ₜ 1 := DFunLike.congr_fun hf' x
  let f' : H ⊗[k] AddMonoidAlgebra k ℤ →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ :=
    { f with commutes' := fun t => hfl (algebraMap k H t) }
  have hy' : f y = y := by
    have h : f (antipode k y) = antipode k y := by
      rw [← orbitMap_eq_antipode hu hvu]
      exact DFunLike.congr_fun hf u
    refine left_inv_eq_right_inv (a := antipode k y) ?_ hy.antipode_mul_cancel
    rw [← h, ← map_mul, hy.mul_antipode_cancel, map_one]
  refine congrArg AlgHom.toRingHom (?_ : f' = AlgHom.id k _)
  refine Algebra.TensorProduct.ext (AlgHom.ext hfl)
    ((AddMonoidAlgebra.lift k _ ℤ).symm.injective (MonoidHom.ext_mint ?_))
  change f (1 ⊗ₜ .single 1 1) = 1 ⊗ₜ .single 1 1
  have hzy : y = (z ⊗ₜ 1) * (1 ⊗ₜ .single 1 1) := by
    rw [hz, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  refine ((isUnit_of_isGroupLikeElem hz hy).map
    (includeLeft : H →ₐ[k] H ⊗[k] AddMonoidAlgebra k ℤ)).mul_left_cancel ?_
  change (z ⊗ₜ 1) * f _ = (z ⊗ₜ 1) * _
  rw [← hzy, ← hfl, ← map_mul, ← hzy, hy']

include hv hz hy hg hj hc hu hv₁ hvu in
/-- **Open orbits with one more coordinate** `u`, on which the group acts through the inverse of a
character of weight one: the stabiliser is the graph of this character. -/
theorem IsOpenOrbit.adjoin : IsOpenOrbit c₁ v₁ (graphHom π g) (Ideal.span {u * j r}) where
  surjective := surjective_graphHom hv.surjective
  comp_orbitMap := by
    refine hj ?_ ?_
    · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, orbitMap_comp_of_comp hc hv₁, hv₁,
        ← hv.comp_orbitMap]
      refine AlgHom.ext fun a => ?_
      change π (orbitMap c v a) * groupLikeHom g⁻¹ 1 = π (orbitMap c v a)
      rw [map_one, mul_one]
    · have h : graphHom π g (antipode k y) = 1 := by
        rw [Hopf.bialgHom_antipode, graphHom_eq_one hz hg, antipode_one]
      exact (congrArg (graphHom π g) (orbitMap_eq_antipode hu hvu)).trans (h.trans
        ((congrArg _ hvu).trans (map_one (Algebra.ofId k P))).symm)
  exists_comp_eq := fun {A _ _ γ} hγ => by
    obtain ⟨p, hp⟩ := hv.exists_comp_eq (g := γ.comp includeLeft) (by
      rw [AlgHom.comp_assoc, ← orbitMap_comp_of_comp hc hv₁, ← AlgHom.comp_assoc, hγ,
        AlgHom.comp_assoc, hv₁])
    refine ⟨p, Algebra.TensorProduct.ext (Eq.trans (AlgHom.ext fun a => ?_) hp)
      ((AddMonoidAlgebra.lift k A ℤ).symm.injective (MonoidHom.ext_mint ?_))⟩
    · change p (π a * groupLikeHom g⁻¹ 1) = p (π a)
      rw [map_one, mul_one]
    · change p (π 1 * groupLikeHom g⁻¹ (.single 1 1)) = γ (1 ⊗ₜ .single 1 1)
      have h₁ : p g * γ (1 ⊗ₜ .single 1 1) = 1 := by
        have h := apply_eq_one_of_comp_orbitMap hy hu hvu hγ
        have h' : γ (z ⊗ₜ 1) = p g := (DFunLike.congr_fun hp z).symm.trans (congrArg p hg)
        rwa [hz, ← one_mul (AddMonoidAlgebra.single _ _), ← mul_one z,
          ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, h'] at h
      rw [map_one, one_mul, groupLikeHom_single, zpow_one, GroupLike.val_inv]
      refine left_inv_eq_right_inv ?_ h₁
      rw [← map_mul, g.2.antipode_mul_cancel, map_one]
  coact_mem := fun {a} ha => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    let m : H ⊗[k] R →ₐ[k] (H ⊗[k] AddMonoidAlgebra k ℤ) ⊗[k] R₁ := map includeLeft j
    have h := hv.coact_mem (Ideal.mem_span_singleton_self r)
    rw [Ideal.map_span, Set.image_singleton] at h
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h
    have h₁ : c₁.coact (j r) = m t * (1 ⊗ₜ j r) :=
      (DFunLike.congr_fun hc r).trans ((congrArg m ht).symm.trans ((map_mul m _ _).trans
        (congrArg (m t * ·) (Algebra.TensorProduct.map_tmul _ _ _ _))))
    have h₂ : antipode k y ⊗ₜ[k] u = (antipode k y ⊗ₜ 1) * (1 ⊗ₜ u) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have h₃ : (1 : H ⊗[k] AddMonoidAlgebra k ℤ) ⊗ₜ[k] (u * j r) = (1 ⊗ₜ u) * (1 ⊗ₜ j r) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have h₄ : c₁.coact (u * j r) = (antipode k y ⊗ₜ 1 * m t) * (1 ⊗ₜ (u * j r)) := by
      rw [map_mul, hu, h₁, h₂, h₃]
      ring
    rw [map_mul, h₄]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))
  map_eq_top := by
    have h := hv.map_eq_top
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at h ⊢
    rw [map_mul, hvu, one_mul]
    exact (DFunLike.congr_fun hv₁ r).symm ▸ h
  flat_orbitMap := flat_of_square (exists_comp_orbitMap hz hy hj hc hu hv₁ hvu)
    (congrArg AlgHom.toRingHom (orbitMap_comp_of_comp hc hv₁))
    ((orbitMap_eq_antipode hu hvu).symm ▸ isUnit_iff_exists_inv.2 ⟨y, hy.antipode_mul_cancel⟩)
    (eq_id_of_comp_orbitMap hz hy hu hvu) hv.flat_orbitMap
  mem_range := fun {q} hq => by
    have hq' : u * j r ∉ q.asIdeal := fun h => hq ((Ideal.span_singleton_le_iff_mem _).2 h)
    exact mem_range_of_square (exists_comp_orbitMap hz hy hj hc hu hv₁ hvu)
      (fun h => hq' (Ideal.mul_mem_right _ _ h)) (hv.mem_range fun h =>
        hq' (Ideal.mul_mem_left _ _ (h (Ideal.mem_span_singleton_self r))))

end Orbit

section Line

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P}

/-- **An open orbit and a line.** -/
theorem IsOpenOrbit.exists_addLine {I : Type} [Fintype I]
    {c : AffineCoaction k H (MvPolynomial I k)} {v : MvPolynomial I k →ₐ[k] k}
    {r : MvPolynomial I k} (hv : IsOpenOrbit c v π (Ideal.span {r})) {x : H}
    (hr : c.coact r = antipode k x ⊗ₜ r)
    {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
    (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
    (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
    {z : H} {y : H ⊗[k] AddMonoidAlgebra k ℤ} (hz : y = z ⊗ₜ .single 1 1)
    (hy : IsGroupLikeElem k y) {g : GroupLike k P} (hg : π z = g) :
    let J₁ := FDComod.prod (characterObj y hy)
      (corestrictObj (includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)).toCoalgHom J)
    let r₁ : MvPolynomial (Option I) k := .X none * .rename some r
    ∃ (b₁ : Module.Basis (Option I) k J₁) (w₁ : Option I → Option I → H ⊗[k] AddMonoidAlgebra k ℤ)
      (c₁ : AffineCoaction k (H ⊗[k] AddMonoidAlgebra k ℤ) (MvPolynomial (Option I) k)),
      (∀ p, J₁.coact (b₁ p) = ∑ q, b₁ q ⊗ₜ w₁ q p) ∧
      (∀ p, c₁.coact (.X p) = ∑ q, antipode k (w₁ q p) ⊗ₜ .X q) ∧
      c₁.coact r₁ = antipode k (x ⊗ₜ 1 * y) ⊗ₜ r₁ ∧
      b₁ none = ((1 : k), (0 : J)) ∧ (∀ i, b₁ (some i) = ((0 : k), b i)) ∧
      IsOpenOrbit c₁ (MvPolynomial.aeval fun p => p.elim 1 fun i => v (.X i)) (graphHom π g)
        (Ideal.span {r₁}) := by
  intro J₁ r₁
  let i : H →ₐc[k] H ⊗[k] AddMonoidAlgebra k ℤ := includeLeftBialgHom k H _
  obtain ⟨b₁, hb₁, h₀, h₁⟩ := exists_basis_prod (J := corestrictObj i.toCoalgHom J) (b := b)
    (w := fun q p => i (w q p)) (fun p => (congrArg (i.toCoalgHom.toLinearMap.lTensor J)
      (hb p)).trans (map_sum _ _ _)) hy
  obtain ⟨c₁, hc₁⟩ := exists_linearCoaction hb₁
  have hu : c₁.coact (.X none) = antipode k y ⊗ₜ .X none := by
    simp only [hc₁, Fintype.sum_option, optionMatrix, map_zero, TensorProduct.zero_tmul,
      Finset.sum_const_zero, add_zero]
  have hj : c₁.coact.comp (MvPolynomial.rename some) =
      (map includeLeft (MvPolynomial.rename some)).comp c.coact := by
    refine MvPolynomial.algHom_ext fun p => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, hc₁, hc, map_sum, Fintype.sum_option,
      optionMatrix, map_zero, TensorProduct.zero_tmul, zero_add, Algebra.TensorProduct.map_tmul,
      ← Hopf.bialgHom_antipode]
    rfl
  have hext {A : Type u} [CommRing A] [Algebra k A] {f f' : MvPolynomial (Option I) k →ₐ[k] A}
      (h : f.comp (MvPolynomial.rename some) = f'.comp (MvPolynomial.rename some))
      (h' : f (.X none) = f' (.X none)) : f = f' := MvPolynomial.algHom_ext fun p => by
    cases p with
    | none => exact h'
    | some q => simpa using DFunLike.congr_fun h (.X q)
  refine ⟨b₁, _, c₁, hb₁, hc₁, ?_, h₀, h₁, hv.adjoin hz hy hg hext hj hu
    (MvPolynomial.algHom_ext fun p => by simp) (by simp)⟩
  have h : c₁.coact (.rename some r) = i (antipode k x) ⊗ₜ .rename some r :=
    (DFunLike.congr_fun hj r).trans ((congrArg _ hr).trans
      (Algebra.TensorProduct.map_tmul _ _ _ _))
  rw [map_mul, hu, h, Hopf.bialgHom_antipode, Algebra.TensorProduct.tmul_mul_tmul,
    antipode_mul_distrib, mul_comm (antipode k y)]
  rfl

/-- **The kernel of a character** is the stabiliser of a point on a line. -/
theorem exists_isOpenOrbit_line {z : H} {y : H ⊗[k] AddMonoidAlgebra k ℤ}
    (hz : y = z ⊗ₜ .single 1 1) (hy : IsGroupLikeElem k y) {g : GroupLike k H} (hg : z = g) :
    ∃ c : AffineCoaction k (H ⊗[k] AddMonoidAlgebra k ℤ) (MvPolynomial Unit k),
      c.coact (.X ()) = antipode k y ⊗ₜ .X () ∧
      IsOpenOrbit c (MvPolynomial.aeval 1) (graphHom (BialgHom.id k H) g) (Ideal.span {.X ()}) := by
  let c₀ : AffineCoaction k H k :=
    { coact := Algebra.ofId k _
      counit_coact := Subsingleton.elim _ _
      comul_coact := Subsingleton.elim _ _ }
  have hv : IsOpenOrbit c₀ (AlgHom.id k k) (BialgHom.id k H) (Ideal.span {1}) :=
    { surjective := fun a => ⟨a, rfl⟩
      comp_orbitMap := Subsingleton.elim _ _
      exists_comp_eq := fun {_ _ _ f} _ => ⟨f, AlgHom.comp_id f⟩
      coact_mem := fun _ => by
        rw [Ideal.span_singleton_one, Ideal.map_top]
        trivial
      map_eq_top := by rw [Ideal.span_singleton_one, Ideal.map_top]
      flat_orbitMap := (congrArg (fun f : k →ₐ[k] H => f.toRingHom.Flat)
        (Subsingleton.elim (Algebra.ofId k H) _)).mp (RingHom.flat_algebraMap_iff.2 inferInstance)
      mem_range := fun {q} _ => ⟨PrimeSpectrum.comap (Bialgebra.counitAlgHom k H).toRingHom q,
        Subsingleton.elim _ _⟩ }
  obtain ⟨c, hc⟩ := exists_linearCoaction (J := characterObj y hy)
    (b := Module.Basis.singleton Unit k) (w := fun _ _ => y) fun p => by simp
  have hu : c.coact (.X ()) = antipode k y ⊗ₜ .X () := (hc ()).trans (Fintype.sum_unique _)
  have h := hv.adjoin hz hy (hg := hg) (c₁ := c) (v₁ := MvPolynomial.aeval 1)
    (j := Algebra.ofId k _) (u := .X ()) (fun _ h => MvPolynomial.algHom_ext fun _ => h)
    (Subsingleton.elim _ _) hu (Subsingleton.elim _ _) (by simp)
  rw [map_one, mul_one] at h
  exact ⟨c, hu, h⟩

/-- **Scalars** act with one weight on the sum of a representation with a line, if they do so on the
representation. -/
theorem exists_weightSpace_addLine {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ} {J : FDComod.{u, u} k H}
    {t : ℤ} (hJ : weightSpace ζ J t = ⊤) {z : H} {y : H ⊗[k] AddMonoidAlgebra k ℤ}
    (hz : y = z ⊗ₜ .single 1 1) (hy : IsGroupLikeElem k y) :
    ∃ ζ₁ : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k ℤ,
      weightSpace ζ₁ (FDComod.prod (characterObj y hy)
        (corestrictObj (includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)).toCoalgHom J)) t = ⊤ ∧
      ∀ (V : FDComod.{u, u} k H) (a : ℤ), weightSpace ζ V a = ⊤ → weightSpace ζ₁
        (corestrictObj (includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)).toCoalgHom V) a = ⊤ := by
  have h (g : GroupLike k (AddMonoidAlgebra k ℤ)) :
      graphHom ζ g y = ζ z * (g⁻¹ : GroupLike k _) := by
    rw [hz]
    exact congrArg (ζ z * ·) ((groupLikeHom_single g⁻¹ 1).trans (by rw [zpow_one]))
  let γ : GroupLike k (AddMonoidAlgebra k ℤ) := ⟨ζ z, by
    have h₁ := hy.map (graphHom ζ 1)
    rwa [h, inv_one, GroupLike.val_one, mul_one] at h₁⟩
  let τ : GroupLike k (AddMonoidAlgebra k ℤ) :=
    ⟨.single t 1, AddMonoidAlgebra.isGroupLikeElem_single_one t⟩
  have hτ : graphHom ζ (γ * τ⁻¹) y = .single t 1 := by
    refine (h _).trans ?_
    change ((γ * (γ * τ⁻¹)⁻¹ : GroupLike k _) : AddMonoidAlgebra k ℤ) = τ
    rw [mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]
  have hi (V : FDComod.{u, u} k H) (a : ℤ) (hV : weightSpace ζ V a = ⊤) :
      weightSpace (graphHom ζ (γ * τ⁻¹))
        (corestrictObj (includeLeftBialgHom k H _).toCoalgHom V) a = ⊤ := by
    have h₁ : (graphHom ζ (γ * τ⁻¹)).toCoalgHom.toLinearMap ∘ₗ
        (includeLeftBialgHom k H (AddMonoidAlgebra k ℤ)).toCoalgHom.toLinearMap =
          ζ.toCoalgHom.toLinearMap := LinearMap.ext fun b => by
      change ζ b * groupLikeHom _ 1 = ζ b
      rw [map_one, mul_one]
    refine top_le_iff.1 fun v _ =>
      mem_weightSpace.2 ((LinearMap.lTensor_comp_apply ..).symm.trans ?_)
    rw [h₁]
    exact mem_weightSpace.1 (hV ▸ Submodule.mem_top : v ∈ weightSpace ζ V a)
  refine ⟨graphHom ζ (γ * τ⁻¹), top_le_iff.1 fun v _ => ?_, hi⟩
  have h₁ : Hom.toLinearMap (prodInl _ _) v.1 + Hom.toLinearMap (prodInr _ _) v.2 = v :=
    LinearMap.congr_fun (inl_comp_fst_add_inr_comp_snd _ _) v
  rw [← h₁]
  exact add_mem (map_mem_weightSpace _ _ (mem_weightSpace.2 (congrArg (v.1 ⊗ₜ[k] ·) hτ)))
    (map_mem_weightSpace _ _ (hi J t hJ ▸ Submodule.mem_top))

end Line

end MainEquivalence

end
