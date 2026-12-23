import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearOrbit

/-!
# The orbit of the unit matrix under a quotient of pairs of matrices

Let pairs `(a, b)` of an invertible matrix and a point of a group over the general linear group act
on matrices by `x ↦ a x b⁻¹`, and let `Spec L` be a quotient of the group of pairs that still acts.
Then the orbit of the unit matrix under `Spec L` consists of the invertible matrices, and its
stabiliser is the image of the diagonal.  An example is the group of pairs of invertible matrices up
to scalars.

## Main results

* `MainEquivalence.exists_pairComodule`: the representation on matrices.
* `MainEquivalence.exists_coact_det`: the determinant is multiplied by a character.
* `MainEquivalence.isOpenOrbit_of_pairHom`: the orbit of the unit matrix.
-/

noncomputable section

open CategoryTheory HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct FDComod WithConv
open Algebra.TensorProduct (productMap includeLeft includeRight)

universe u

namespace MainEquivalence

/-- A function that is multiplied by a factor in a larger algebra is multiplied by a factor. -/
theorem exists_eq_tmul_of_injective {k L A R : Type u} [Field k] [CommRing L] [Algebra k L]
    [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] {i : L →ₐ[k] A}
    (hi : Function.Injective i) {r : R} {v : R →ₐ[k] k} (hv : v r = 1) {x : L ⊗[k] R} {D : A}
    (hx : Algebra.TensorProduct.map i (AlgHom.id k R) x = D ⊗ₜ r) : ∃ χ : L, x = χ ⊗ₜ r := by
  have h : i.comp (productMap (AlgHom.id k L) ((Algebra.ofId k L).comp v)) =
      (productMap (AlgHom.id k A) ((Algebra.ofId k _).comp v)).comp
        (Algebra.TensorProduct.map i (AlgHom.id k R)) := by
    ext <;> simp
  have hD := AlgHom.congr_fun h x
  simp only [AlgHom.comp_apply, hx] at hD
  simp [hv] at hD
  exact ⟨_, Module.Flat.rTensor_preserves_injective_linearMap (M := R) i.toLinearMap hi
    (hx.trans (congrArg (· ⊗ₜ[k] r) hD.symm))⟩

/-- The determinant of the unit matrix. -/
theorem aeval_det_mvPolynomialX (k : Type u) [Field k] (n : ℕ) :
    (MvPolynomial.aeval fun p : Fin n × Fin n => if p.1 = p.2 then (1 : k) else 0)
      (Matrix.mvPolynomialX (Fin n) (Fin n) k).det = 1 := by
  rw [AlgHom.map_det]
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) Matrix.det_one
  simp [Matrix.one_apply]

section Pairs

variable {k L P C S : Type u} [Field k] [CommRing L] [HopfAlgebra k L] [CommRing P]
  [HopfAlgebra k P] [CommRing C] [HopfAlgebra k C] [CommRing S] [HopfAlgebra k S] {n : ℕ}
  {u : Fin n → Fin n → C} (hu : IsGeneralLinear (k := k) u) {Ψ : L →ₐc[k] C ⊗[k] S}
  (hΨ : Function.Injective Ψ) {ρ : C →ₐc[k] S}
  {w : Fin n × Fin n → Fin n × Fin n → L}
  (hw : ∀ q p, Ψ (w q p) = u q.1 p.1 ⊗ₜ antipode k (ρ (u p.2 q.2)))

include hu hΨ hw

/-- The representation on matrices. -/
theorem exists_pairComodule : ∃ (J : FDComod.{u, u} k L) (b : Module.Basis (Fin n × Fin n) k J),
    ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p := by
  have hx := hu.isComatrix.map (i := ρ)
  have hε (q p) : Coalgebra.counit (R := k) (w q p) = if q = p then 1 else 0 := by
    rw [← CoalgHomClass.counit_comp_apply Ψ, hw]
    simp [counit_antipode, hu.isComatrix.2, Prod.ext_iff, ite_and, eq_comm]
  have hΔ (q p) : Coalgebra.comul (R := k) (w q p) = ∑ r, w q r ⊗ₜ w r p := by
    refine TensorProduct.map_injective_of_flat_flat (Ψ : L →ₗ[k] C ⊗[k] S) (Ψ : L →ₗ[k] C ⊗[k] S)
      hΨ hΨ ((CoalgHomClass.map_comp_comul_apply Ψ _).trans ?_)
    rw [hw, TensorProduct.comul_tmul, hu.isComatrix.1,
      Hopf.comul_antipode_eq_sum _ _ _ (hx.1 _ _)]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
      Fintype.sum_prod_type]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (congrArg₂ (· ⊗ₜ[k] ·) (hw q (i, j)) (hw (i, j) p)).symm)
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  let c (i j) := w (e.symm i) (e.symm j)
  have hc : IsComatrix (k := k) c :=
    ⟨fun i j => (hΔ _ _).trans (Fintype.sum_equiv e _ _ fun r => by simp [c]),
      fun i j => (hε _ _).trans (by simp)⟩
  refine ⟨ofMatrix c hc, (Pi.basisFun k _).reindex e.symm, fun p => ?_⟩
  simp only [Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply]
  exact (ofMatrix_coact_single c hc _).trans (Fintype.sum_equiv e.symm _ _ fun i => by simp [c])

omit hu hΨ in
/-- The inverse entries. -/
theorem map_antipode_pairEntry (q p : Fin n × Fin n) :
    Ψ (antipode k (w q p)) = antipode k (u q.1 p.1) ⊗ₜ ρ (u p.2 q.2) := by
  rw [Hopf.bialgHom_antipode, hw]
  change antipode k (u q.1 p.1) ⊗ₜ antipode k (antipode k (ρ (u p.2 q.2))) = _
  rw [Hopf.antipode_antipode_of_comm]

omit hu hΨ in
/-- The coefficients are linearly independent if they are so on pairs. -/
theorem linearIndependent_of_pairs {x : Fin n → Fin n → S} (hx : ∀ i j, ρ (u i j) = x i j)
    (h : LinearIndependent k fun p : (Fin n × Fin n) × Fin n × Fin n =>
      u p.1.1 p.2.1 ⊗ₜ[k] antipode k (x p.2.2 p.1.2)) :
    LinearIndependent k fun p : (Fin n × Fin n) × Fin n × Fin n => w p.1 p.2 := by
  simp only [← hx, ← hw] at h
  exact .of_comp (Ψ : L →ₐ[k] C ⊗[k] S).toLinearMap h

variable {c : AffineCoaction k L (MvPolynomial (Fin n × Fin n) k)}
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)

include hc

omit hu hΨ in
/-- The matrix of the orbit of the unit matrix. -/
theorem map_orbitMap_X (p : Fin n × Fin n) : Ψ (orbitMap c
    (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) (.X p)) =
      ∑ l, antipode k (u l p.1) ⊗ₜ ρ (u p.2 l) := by
  simp [orbitMap, translate, hc, map_antipode_pairEntry hw, Fintype.sum_prod_type]

/-- The determinant is multiplied by a character. -/
theorem exists_coact_det : ∃ χ : L, c.coact (Matrix.mvPolynomialX (Fin n) (Fin n) k).det =
    χ ⊗ₜ (Matrix.mvPolynomialX (Fin n) (Fin n) k).det := by
  let δ := (Matrix.mvPolynomialX (Fin n) (Fin n) k).det
  let c' := matrixCoaction (hu.isComatrix.transpose_antipode.map (i := includeLeftBialgHom k C S))
    ((hu.isComatrix.map (i := ρ)).transpose_antipode.map (i := includeRightBialgHom k C S))
  let Φ := Algebra.TensorProduct.map (Ψ : L →ₐ[k] C ⊗[k] S)
    (AlgHom.id k (MvPolynomial (Fin n × Fin n) k))
  have h : Φ.comp c.coact = c'.coact := MvPolynomial.algHom_ext fun p => by
    have e (q : Fin n × Fin n) : Ψ (antipode k (w q p)) = includeLeftBialgHom k C S
        (antipode k (u q.1 p.1)) * antipode k (includeRightBialgHom k C S
          (antipode k (ρ (u p.2 q.2)))) := by
      rw [map_antipode_pairEntry hw]
      change _ = (antipode k (u q.1 p.1) ⊗ₜ 1) * (antipode k (1 : C) ⊗ₜ antipode k (antipode k _))
      rw [antipode_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        Hopf.antipode_antipode_of_comm]
    have e' : c'.coact (.X p) = ∑ q : Fin n × Fin n, (includeLeftBialgHom k C S
        (antipode k (u q.1 p.1)) * antipode k (includeRightBialgHom k C S
          (antipode k (ρ (u p.2 q.2))))) ⊗ₜ[k] MvPolynomial.X q := MvPolynomial.aeval_X _ _
    rw [AlgHom.comp_apply, hc, map_sum, e']
    exact Finset.sum_congr rfl fun q _ => congrArg (· ⊗ₜ[k] MvPolynomial.X q) (e q)
  obtain ⟨D, hD⟩ : ∃ D, c'.coact δ = D ⊗ₜ δ := ⟨_, matrixCoaction_det _ _⟩
  exact exists_eq_tmul_of_injective (i := (Ψ : L →ₐ[k] C ⊗[k] S)) hΨ
    (aeval_det_mvPolynomialX k n) ((AlgHom.congr_fun h δ).trans hD)

/-- The first factor of a pair, up to the second one. -/
theorem exists_quotientHom : ∃ τ : C →ₐ[k] L,
    (∀ i j, Ψ (τ (u i j)) = ∑ l, u i l ⊗ₜ antipode k (ρ (u l j))) ∧
    ∀ {A : Type u} [CommRing A] [Algebra k A] {g : L →ₐ[k] A},
      g.comp (orbitMap c (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0)) =
        (Algebra.ofId k A).comp (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) →
      g.comp τ = (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k C) := by
  let T : Matrix (Fin n) (Fin n) L := .of fun i j => ∑ l, w (i, j) (l, l)
  let T' : Matrix (Fin n) (Fin n) L := .of fun i j => orbitMap c
    (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) (.X (j, i))
  have hT (i j) : Ψ (T i j) = ∑ l, u i l ⊗ₜ antipode k (ρ (u l j)) := by
    simp [T, hw]
  have hx := hu.isComatrix.map (i := ρ)
  have hTT : T * T' = 1 := Matrix.ext fun i j => hΨ <| by
    rw [Matrix.mul_apply, map_sum]
    have h (l) : Ψ (T i l * T' l j) = ∑ a, ∑ b, (u i a * antipode k (u b j)) ⊗ₜ[k]
        (antipode k (ρ (u a l)) * ρ (u l b)) := by
      rw [map_mul, hT, show Ψ (T' l j) = _ from map_orbitMap_X hw hc _, Finset.sum_mul_sum]
      simp only [Algebra.TensorProduct.tmul_mul_tmul]
    have h₁ (a b) : ∑ l, (u i a * antipode k (u b j)) ⊗ₜ[k] (antipode k (ρ (u a l)) * ρ (u l b)) =
        if a = b then (u i a * antipode k (u b j)) ⊗ₜ[k] (1 : S) else 0 := by
      rw [← TensorProduct.tmul_sum, hx.sum_antipode_mul]
      split_ifs <;> simp
    simp only [h]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a _ => Finset.sum_comm]
    simp only [h₁, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← TensorProduct.sum_tmul,
      hu.isComatrix.sum_mul_antipode, Matrix.one_apply]
    split_ifs <;> simp [Algebra.TensorProduct.one_def]
  obtain ⟨τ, hτ, -⟩ := hu.existsUnique_map (g := T) (.of_mul_eq_one T' hTT)
  have hτ' (i j) : τ (u i j) = T i j := congrFun (congrFun hτ i) j
  refine ⟨τ, fun i j => (congrArg Ψ (hτ' i j)).trans (hT i j), fun {A _ _ g} hg =>
    hu.algHom_ext fun i j => ?_⟩
  have h' : T'.map g = 1 := Matrix.ext fun i j => by
    refine (AlgHom.congr_fun hg (.X (j, i))).trans ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  have h := congrArg (Matrix.map · g) hTT
  simp only [Matrix.map_mul, h', mul_one] at h
  rw [AlgHom.comp_apply, hτ']
  refine (congrFun (congrFun h i) j).trans ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hu.isComatrix.2]
  · simp [hu.isComatrix.2, hij]

omit hc hw in
/-- Each point is the product of a point of the first factor and a point of the diagonal. -/
theorem comp_section_eq {π : L →ₐc[k] P} {s : P →ₐc[k] L} {ψ : P →ₐc[k] S}
    (hs : ∀ a, Ψ (s a) = 1 ⊗ₜ ψ a)
    (hπ : ∀ x, ψ (π x) = productMap (ρ : C →ₐ[k] S) (AlgHom.id k S) (Ψ x)) {τ : C →ₐ[k] L}
    (hτ : ∀ i j, Ψ (τ (u i j)) = ∑ l, u i l ⊗ₜ antipode k (ρ (u l j))) {A : Type u} [CommRing A]
    [Algebra k A] {g : L →ₐ[k] A}
    (hg : g.comp τ = (Algebra.ofId k A).comp (Bialgebra.counitAlgHom k C)) :
    (g.comp (s : P →ₐ[k] L)).comp (π : L →ₐ[k] P) = g := by
  let e : C ⊗[k] S →ₐ[k] C :=
    productMap (AlgHom.id k C) ((Algebra.ofId k C).comp (Bialgebra.counitAlgHom k S))
  let Ψ' : L →ₐ[k] C ⊗[k] S := Ψ
  let h : C ⊗[k] S →ₐ[k] C ⊗[k] S := (Ψ'.comp τ).comp e
  let h' : C ⊗[k] S →ₐ[k] C ⊗[k] S :=
    (includeRight : S →ₐ[k] C ⊗[k] S).comp (productMap (ρ : C →ₐ[k] S) (AlgHom.id k S))
  have h₀ : toConv (h.comp (includeRightBialgHom k C S : S →ₐ[k] C ⊗[k] S)) = 1 :=
    WithConv.ofConv_injective (AlgHom.ext fun x => by
      change Ψ' (τ (productMap (AlgHom.id k C) _ (1 ⊗ₜ x))) = _
      simp [AlgHom.convOne_def])
  have key : toConv h * toConv h' = toConv (AlgHom.id k (C ⊗[k] S)) := by
    refine WithConv.ofConv_injective (Algebra.TensorProduct.ext
      ((AlgHom.convMul_comp_bialgHom_distrib _ _ (includeLeftBialgHom k C S)).trans
        (hu.algHom_ext fun i j => ?_))
      ((AlgHom.convMul_comp_bialgHom_distrib _ _ (includeRightBialgHom k C S)).trans ?_))
    · refine (AlgHom.convMul_apply _ _ _).trans ?_
      rw [hu.isComatrix.1, map_sum]
      have e (l) : h (u i l ⊗ₜ 1) * h' (u l j ⊗ₜ 1) =
          ∑ m, u i m ⊗ₜ (antipode k (ρ (u m l)) * ρ (u l j)) := by
        have h₁ : h (u i l ⊗ₜ 1) = Ψ (τ (u i l)) := by simp [h, e, Ψ']
        have h₂ : h' (u l j ⊗ₜ 1) = 1 ⊗ₜ ρ (u l j) := by simp [h']
        rw [h₁, h₂, hτ, Finset.sum_mul]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      refine (Finset.sum_congr rfl fun l _ => (Algebra.TensorProduct.lift_tmul h h'
        (fun _ _ => .all _ _) _ _).trans (e l)).trans ?_
      rw [Finset.sum_comm]
      simp only [← TensorProduct.tmul_sum, (hu.isComatrix.map (i := ρ)).sum_antipode_mul]
      simp [TensorProduct.tmul_ite]
    · rw [ofConv_toConv, ofConv_toConv, h₀, one_mul]
      refine AlgHom.ext fun x => ?_
      change 1 ⊗ₜ[k] productMap (ρ : C →ₐ[k] S) (AlgHom.id k S) (1 ⊗ₜ x) = 1 ⊗ₜ x
      simp
  have h₁ : Ψ'.comp ((s : P →ₐ[k] L).comp (π : L →ₐ[k] P)) = h'.comp Ψ' := AlgHom.ext fun x =>
    (hs _).trans (congrArg (1 ⊗ₜ[k] ·) (hπ x))
  have h₂ : toConv ((τ.comp e).comp Ψ') * toConv ((s : P →ₐ[k] L).comp (π : L →ₐ[k] P)) =
      toConv (AlgHom.id k L) := by
    refine WithConv.ofConv_injective (AlgHom.ext fun x => hΨ ?_)
    refine (AlgHom.congr_fun (AlgHom.comp_convMul_distrib Ψ' _ _) x).trans ?_
    refine Eq.trans ?_ (AlgHom.congr_fun ((AlgHom.convMul_comp_bialgHom_distrib (toConv h)
      (toConv h') Ψ).symm.trans (congrArg (fun y => y.ofConv.comp Ψ') key)) x)
    exact congrArg (fun y => (toConv ((h.comp Ψ')) * toConv y).ofConv x) h₁
  have h₃ : toConv (g.comp ((τ.comp e).comp Ψ')) = 1 := by
    refine WithConv.ofConv_injective (AlgHom.ext fun x => (AlgHom.congr_fun hg _).trans ?_)
    refine congrArg (algebraMap k A) (Eq.trans ?_ (CoalgHomClass.counit_comp_apply Ψ x))
    have h₄ : (Bialgebra.counitAlgHom k C).comp e = Bialgebra.counitAlgHom k (C ⊗[k] S) := by
      ext <;> simp [e]
    exact AlgHom.congr_fun h₄ (Ψ x)
  have h₅ := congrArg (fun y => g.comp y.ofConv) h₂
  simp only [AlgHom.comp_convMul_distrib] at h₅
  rw [ofConv_toConv, h₃, one_mul] at h₅
  exact h₅

/-- **The orbit of the unit matrix** is open, and its stabiliser is the diagonal. -/
theorem isOpenOrbit_of_pairHom {π : L →ₐc[k] P} {s : P →ₐc[k] L} {ψ : P →ₐc[k] S}
    (hψ : Function.Injective ψ) (hs : ∀ a, Ψ (s a) = 1 ⊗ₜ ψ a)
    (hπ : ∀ x, ψ (π x) = productMap (ρ : C →ₐ[k] S) (AlgHom.id k S) (Ψ x)) :
    IsOpenOrbit c (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0) π
      (Ideal.span {(Matrix.mvPolynomialX (Fin n) (Fin n) k).det}) := by
  refine .of_exists_section
    { surjective := fun a => ⟨s a, hψ (by rw [hπ, hs]; simp)⟩
      comp_orbitMap := MvPolynomial.algHom_ext fun p => hψ ?_
      exists_comp_eq := fun {A _ _ g} hg => ?_ } (fun {r} hr => ?_) hu.isOpenOrbit.map_eq_top
    fun {q} hq => ?_
  · refine ((hπ _).trans (congrArg (productMap (ρ : C →ₐ[k] S) (AlgHom.id k S))
      (map_orbitMap_X hw hc p))).trans ?_
    have h := congrArg ρ (hu.isComatrix.sum_mul_antipode p.2 p.1)
    rw [map_sum] at h
    simp only [map_mul] at h
    simp only [map_sum, Algebra.TensorProduct.productMap_apply_tmul, BialgHom.coe_toAlgHom,
      AlgHom.id_apply, mul_comm (ρ (antipode k _)), h]
    rcases eq_or_ne p.1 p.2 with h | h
    · simp [h]
    · simp [h, h.symm]
  · obtain ⟨τ, hτ, hτ'⟩ := exists_quotientHom hu hΨ hw hc
    exact ⟨g.comp (s : P →ₐ[k] L), comp_section_eq hu hΨ hs hπ hτ (hτ' hg)⟩
  · obtain ⟨χ, hχ⟩ := exists_coact_det hu hΨ hw hc
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have h (d : MvPolynomial (Fin n × Fin n) k) : χ ⊗ₜ[k] d = (χ ⊗ₜ[k] 1) * (1 ⊗ₜ[k] d) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [map_mul, hχ, h]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem Algebra.TensorProduct.includeRight (Ideal.mem_span_singleton_self _)))
  · let d := (Matrix.mvPolynomialX (Fin n) (Fin n) k).det
    let ι := IsScalarTower.toAlgHom k (MvPolynomial (Fin n × Fin n) k) (Localization.Away d)
    have hX : IsUnit ((Matrix.mvPolynomialX (Fin n) (Fin n) k).map ι) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (ι.map_det (Matrix.mvPolynomialX (Fin n) (Fin n) k) ▸
        IsLocalization.Away.algebraMap_isUnit d)
    obtain ⟨g, hg, -⟩ := hu.existsUnique_map ((Matrix.isUnit_transpose _).2 hX)
    let σ := productMap (g.comp (antipodeAlgHom k C))
      ((Algebra.ofId k (Localization.Away d)).comp (Bialgebra.counitAlgHom k S))
    refine ⟨d, fun h => hq ((Ideal.span_singleton_le_iff_mem _).2 h),
      σ.comp (Ψ : L →ₐ[k] C ⊗[k] S), MvPolynomial.algHom_ext fun p => ?_⟩
    refine (congrArg σ (map_orbitMap_X hw hc p)).trans ?_
    refine Eq.trans ?_ congr($hg p.2 p.1)
    simp [σ, hu.isComatrix.2, Hopf.antipode_antipode_of_comm]

end Pairs

end MainEquivalence

end
