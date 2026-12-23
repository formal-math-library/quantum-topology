import Canon.Lemmas.MainEquivalence.Parabolic.BoundedPositions
import Canon.Lemmas.MainEquivalence.Parabolic.CharacterPoles
import Canon.Lemmas.MainEquivalence.Parabolic.DetectedPoles
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees

/-!
# Degrees of modifications with bounded poles

Let `d` be the matrix of a representation and `g` a character among its coefficients. A modification
at points over a domain with poles of order at most `a i` in `d` raises the degree of the character
by at most the sum of the `a i`. If the degree rises by this sum, then the lattice of the matrix `d`
divided by `g` lies in that of the modification.

## Main results

* `MainEquivalence.HasPolesLE.degree_le`: the bound, and the case of equality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  LanglandsSpectral ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard SatakeTheory.Tori
  PositiveGradedBialgebra
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- A factor of a product of functions that do not vanish at a prime ideal. -/
theorem notMem_of_mul_eq {B C : Type*} [CommRing B] [CommRing C] {j : B →+* C}
    (hj : Function.Injective j) {p : Ideal B} [p.IsPrime] {r s t z z' : B} {y y' : C}
    (h : y * y' = 1) (hz : j (r * z) = j s * y) (hz' : j z' = j t * y') (hs : s ∉ p) (ht : t ∉ p) :
    z ∉ p := fun hp ↦ by
  have h₁ : r * z * z' = s * t := hj (by
    rw [map_mul, hz, hz', map_mul]
    linear_combination (j s * j t) * h)
  exact (‹p.IsPrime›.mem_or_mem (h₁ ▸ p.mul_mem_right z' (p.mul_mem_left r hp))).elim hs ht

/-- Division of functions up to poles. -/
theorem map_mul_eq_of_mul_eq_one {B C : Type*} [CommRing B] [CommRing C] {j : B →+* C}
    {r s z w b : B} (hs : IsUnit (j s)) {y y' c : C} (h : y * y' = 1) (hz : j (r * z) = j s * y)
    (hb : j (r * b) = j s * c) (hw : z * w = 1) : j (b * w) = c * y' := by
  refine hs.mul_left_cancel ?_
  have hw' := congrArg j hw
  rw [map_mul, map_one] at hw'
  rw [map_mul] at hb hz ⊢
  linear_combination y' * hb + (y' * j r * j b) * hw' - (y' * j b * j w) * hz -
    (j s * j b * j w) * h

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- Characters of the element by which sections of two modifications differ have bounded poles. -/
theorem exists_pow_mul_pointHom {A : Type u} [CommRing A] [Algebra k A]
    {x : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)} {T T' : AffineTorsor k H (discRing x)}
    {W : AffineTorsor k H (puncturedRing x)} [Algebra (discRing x) W]
    [IsScalarTower (discRing x) (puncturedRing x) W]
    {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)) T W}
    {ψ' : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)) T' W}
    {B C : Type u} [CommRing B] [Algebra k B] [Algebra (discRing x) B] [CommRing C] [Algebra k C]
    {j : B →ₐ[k] C} {e : T.A →ₐ[discRing x] B} {e' : T'.A →ₐ[discRing x] B} {f f' : W.A →ₐ[k] C}
    [IsScalarTower k (discRing x) B]
    (he : f.comp ψ.toAlgHom = j.comp (e.restrictScalars k))
    (he' : f'.comp ψ'.toAlgHom = j.comp (e'.restrictScalars k)) {m : Points k H C}
    (hm : W.act f m = f') (g : GroupLike k H) :
    ∃ M, ∀ r ∈ discKer x 0 ^ M, ∃ s, j s = j (algebraMap _ B r) * pointHom m (g : H) := by
  have hc : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ (g : H) :=
    ⟨fun _ _ ↦ g.2.comul_eq_tmul_self.trans (Fin.sum_univ_one fun _ ↦ (g : H) ⊗ₜ[k] (g : H)).symm,
      fun i i' ↦ g.2.counit_eq_one.trans (if_pos (Subsingleton.elim i i')).symm⟩
  obtain ⟨M, hM⟩ := (isBandIdeal_discKer x).exists_pow_smul_rowsImage_le hc ψ' ψ
  refine ⟨M, fun r hr ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_mul_eq_mul_pointHom hc (s' := 1) (fun w hw ↦
    ⟨_, hM (Submodule.smul_mem_smul hr hw), one_smul _ _⟩) he he' hm 0 0
  refine ⟨s, ?_⟩
  rw [map_one, map_one, one_mul] at hs
  rw [← e.commutes]
  exact hs

section Fields

variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {R : Type u} [CommRing R]
  [Algebra k R] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] K}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N} {n : ℕ}
  {d : Fin n → Fin n → H} {g : GroupLike k H}

/-- A modification over an algebraically closed field with poles of order at most `a i` for a matrix
that contains a character raises the degree of the character by at most their sum. If it does so by
the sum, the modification contains the lattice for the matrix divided by the character. -/
theorem HasPolesLE.degree_le_of_isAlgClosed (hd : FDComod.IsComatrix (k := k) d)
    (hg : (g : H) ∈ Submodule.span k (Set.range fun p : Fin n × Fin n ↦ d p.1 p.2)) {a : I → ℤ}
    (h : HasPolesLE a d off) {q q' : ℤ}
    (hP : HasFibreDegree (characterTorsor (groupLikeHom g) P).characterLine q)
    (hN : HasFibreDegree (characterTorsor (groupLikeHom g) N).characterLine q') :
    q' ≤ q + ∑ i, a i ∧ (q' = q + ∑ i, a i →
      ContainsLattice (fun i j ↦ d i j * ((g⁻¹ : GroupLike k H) : H)) off) := by
  obtain ⟨e, φ, hφ, hle⟩ := h
  let S := discRing (paramTuple x f)
  let E := discTorsor x P f
  let F := puncturedTorsor x P f
  have := E.isTorsor.faithfullyFlat
  have := e.torsor.isTorsor.faithfullyFlat
  have : Module.FaithfullyFlat S (E.A ⊗[S] e.torsor.A) := .trans S E.A _
  have : IsScalarTower k S F := isScalarTower_torsor (K := puncturedRing (paramTuple x f))
  let J : E.A ⊗[S] e.torsor.A →ₐ[S] E.A ⊗[S] F.A :=
    Algebra.TensorProduct.map (AlgHom.id S E.A) φ.toBaseAlgHom
  let j := J.restrictScalars k
  let u := Algebra.TensorProduct.includeLeft (R := S) (S := S) (A := E.A) (B := e.torsor.A)
  let v := Algebra.TensorProduct.includeRight (R := S) (A := E.A) (B := e.torsor.A)
  have hinj := (isBandIdeal_discKer (paramTuple x f)).injective
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := E.A) φ.toBaseAlgHom.toLinearMap
      (φ.injective_toAlgHom hinj)
  obtain ⟨y, m, hy, hm⟩ := exists_act_eq_includeRight (discToPunctured x P f) (AlgHom.id S E.A)
  have hu : y.comp (discToPunctured x P f).toAlgHom = j.comp (u.restrictScalars k) :=
    AlgHom.ext fun v ↦ (hy v).trans (congrArg (v ⊗ₜ[S] ·) (map_one φ.toAlgHom).symm)
  have hv : ((Algebra.TensorProduct.includeRight (R := S) (A := E.A)).restrictScalars k).comp
      φ.toAlgHom = j.comp (v.restrictScalars k) :=
    AlgHom.ext fun v ↦ rfl
  choose t ht using exists_pointDiscIdeal_eq_span (paramTuple x f)
  have hjt (i : I) : IsUnit (j (algebraMap S (E.A ⊗[S] e.torsor.A) (t i))) := by
    have h : IsUnit (algebraMap S (puncturedRing (paramTuple x f)) (t i)) := by
      rw [← Ideal.span_singleton_eq_top, ← Set.image_singleton, ← Ideal.map_span, ← ht, eq_top_iff,
        ← (isBandIdeal_discKer (paramTuple x f)).map_eq_top]
      exact Ideal.map_mono (LanglandsTheory.discKer_zero_le_pointDiscIdeal _ i)
    have h := h.map ((Algebra.TensorProduct.includeRight (R := S) (A := E.A)).toRingHom.comp
      (algebraMap (puncturedRing (paramTuple x f)) F.A))
    refine (congrArg IsUnit ?_).mpr h
    exact (J.commutes (t i)).trans
      ((Algebra.TensorProduct.includeRight (R := S) (A := E.A) (B := F.A)).commutes (t i)).symm
  let m₀ (i : I) := (a i).toNat
  let l₀ (i : I) := (-a i).toNat
  have ha (i : I) : (m₀ i : ℤ) = a i + l₀ i := by
    dsimp only [m₀, l₀]
    omega
  let τ (m : I → ℕ) : S := ∏ i, t i ^ m i
  have hspan (m : I → ℕ) : ∏ i, pointDiscIdeal (paramTuple x f) i ^ m i = Ideal.span {τ m} :=
    (Finset.prod_congr rfl fun i _ ↦ by rw [ht, Ideal.span_singleton_pow]).trans
      (Ideal.prod_span_singleton _ _)
  have key (i i' : Fin n) : ∃ s, j (algebraMap S _ (τ l₀) * s) =
      j (algebraMap S _ (τ m₀)) * pointHom m (d i i') := by
    have h := hle m₀ l₀ ha
    rw [hspan, hspan, Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul] at h
    obtain ⟨s, hs⟩ := exists_mul_eq_mul_pointHom hd (fun w hw ↦
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
        (h (Submodule.smul_mem_pointwise_smul w (τ m₀) _ hw))) hu hv hm i i'
    refine ⟨s, ?_⟩
    rw [← u.commutes (τ m₀), ← v.commutes (τ l₀)]
    exact hs
  obtain ⟨z, hz⟩ : ∃ s, j (algebraMap S _ (τ l₀) * s) =
      j (algebraMap S _ (τ m₀)) * pointHom m (g : H) := by
    refine Submodule.span_induction (p := fun h _ ↦ ∃ s, j (algebraMap S _ (τ l₀) * s) =
      j (algebraMap S _ (τ m₀)) * pointHom m h) ?_ ⟨0, by simp⟩ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      exact key i.1 i.2
    · rintro x y - - ⟨s, hs⟩ ⟨s', hs'⟩
      exact ⟨s + s', by rw [mul_add, map_add, hs, hs', map_add, mul_add]⟩
    · rintro r x - ⟨s, hs⟩
      exact ⟨r • s, by rw [mul_smul_comm, map_smul, hs, map_smul, mul_smul_comm]⟩
  obtain ⟨hle', heq⟩ := le_and_notMem_of_hasFibreDegree (groupLikeHom g) hP hN hφ hj hu hv hm ht hjt
    ha (z := z) (by
      rw [groupLikeHom_single, zpow_one]
      exact hz)
  refine ⟨hle', fun hq ↦ ⟨e, φ, hφ, rowsImage_le_of_pointHom_mem_range hinj hy hm fun i i' ↦ ?_⟩⟩
  have h₁ : pointHom m (g : H) * pointHom m ((g⁻¹ : GroupLike k H) : H) = 1 := by
    rw [← map_mul, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one, map_one]
  obtain ⟨w, hw⟩ : ∃ w, z * w = 1 := by
    obtain ⟨M, hM⟩ := exists_pow_mul_pointHom hu hv hm g⁻¹
    obtain ⟨z', hz'⟩ := hM (τ fun _ ↦ M) (by
      rw [show τ (fun _ ↦ M) = (∏ i, t i) ^ M from Finset.prod_pow _ _ _]
      refine Ideal.pow_mem_pow (prod_pointDiscIdeal_le _ (Ideal.prod_mem_prod fun i _ ↦ ?_)) M
      exact ht i ▸ Ideal.mem_span_singleton_self _)
    refine isUnit_iff_exists_inv.1 (by_contra fun hz₀ ↦ ?_)
    obtain ⟨M₀, hM₀, hzM₀⟩ := exists_max_ideal_of_mem_nonunits hz₀
    have hτ (m : I → ℕ) : algebraMap S (E.A ⊗[S] e.torsor.A) (τ m) ∉ M₀ := fun h ↦ by
      rw [map_prod] at h
      obtain ⟨i, -, hi⟩ := hM₀.isPrime.prod_mem_iff.1 h
      rw [map_pow] at hi
      refine heq hq ⟨M₀, hM₀.isPrime⟩ i (overDisc_eq_tuplePoint ?_) hzM₀
      rw [ht, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact hM₀.isPrime.mem_of_pow_mem _ hi
    exact notMem_of_mul_eq (j := j.toRingHom) hj h₁ hz hz' (hτ m₀) (hτ fun _ ↦ M) hzM₀
  obtain ⟨s, hs⟩ := key i i'
  have hunit : IsUnit (j (algebraMap S _ (τ m₀))) := by
    rw [map_prod, map_prod]
    exact IsUnit.prod_univ_iff.2 fun i ↦ by
      rw [map_pow, map_pow]
      exact (hjt i).pow _
  exact ⟨s * w, (map_mul_eq_of_mul_eq_one (j := j.toRingHom) hunit h₁ hz hs hw).trans
    (map_mul (pointHom m) _ _).symm⟩

end Fields

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {R : Type u} [CommRing R]
  [Algebra k R] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) N} {n : ℕ}
  {d : Fin n → Fin n → H} {g : GroupLike k H}

/-- **A modification with poles of order at most `a i`** for a matrix that contains a character
raises the degree of the character by at most the sum of the `a i`. If it does so by this sum, the
modification contains the lattice for the matrix divided by the character. -/
theorem HasPolesLE.degree_le (hd : FDComod.IsComatrix (k := k) d)
    (hg : (g : H) ∈ Submodule.span k (Set.range fun p : Fin n × Fin n ↦ d p.1 p.2)) {a : I → ℤ}
    (h : HasPolesLE a d off) {q q' : ℤ}
    (hP : HasFibreDegree (characterTorsor (groupLikeHom g) P).characterLine q)
    (hN : HasFibreDegree (characterTorsor (groupLikeHom g) N).characterLine q') :
    q' ≤ q + ∑ i, a i ∧ (q' = q + ∑ i, a i →
      ContainsLattice (fun i j ↦ d i j * ((g⁻¹ : GroupLike k H) : H)) off) := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec (groupLikeHom g)
  let m : Modification A x P := ⟨f, N, off⟩
  let K := AlgebraicClosure (FractionRing A)
  have hp := m.isPush_push (IsScalarTower.toAlgHom k A K)
  obtain ⟨-, e, -⟩ := id hp
  obtain ⟨h₁, h₂⟩ := (h.of_isPush (m := m) hd hp).degree_le_of_isAlgClosed hd hg hP
    (hasFibreDegree_characterLine
      (inducedMapOver (algHomEquivSpec (groupLikeHom g : AddMonoidAlgebra k ℤ →ₐ[k] H)) e) hN)
  have hA : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
    exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A _)
  exact ⟨h₁, fun hq ↦ (h₂ hq).of_injective (m := m) hp hA⟩

end MainEquivalence
