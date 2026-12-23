/-
Invariance and multiplicativity of the function of an operator with a covector.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceBundle
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# The function of an operator and a covector: invariance and products

The invariant subspaces killed by the covector fall into finitely many constructible pieces with
one term on each, so their sum may be computed in any coordinates: `omega` is invariant under
equivalences and unchanged when a scalar is added.  When two operators have coprime
characteristic polynomials an invariant subspace of their product is a product, so `omega` is
multiplicative.

## Main results

* `SkeinStructure.PlaneCurve.omega_eq_subspaceSum`: the function in any coordinates.
* `SkeinStructure.PlaneCurve.omega_conj`, `SkeinStructure.PlaneCurve.omega_add_scalar`.
* `SkeinStructure.PlaneCurve.omega_prodMap`.
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

section Stable

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An invariant subspace of two operators with coprime characteristic polynomials is a product. -/
theorem eq_prod_of_isCoprime [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {a : End ℂ V}
    {a' : End ℂ W} (h : IsCoprime a.charpoly a'.charpoly) {U : Submodule ℂ (V × W)}
    (hU : U ≤ U.comap (LinearMap.prodMap a a')) :
    U = (U.comap (LinearMap.inl ℂ V W)).prod (U.comap (LinearMap.inr ℂ V W)) := by
  obtain ⟨s, t, hst⟩ := h
  have hinl : ∀ v w, (v, w) ∈ U → (v, (0 : W)) ∈ U := by
    intro v w hvw
    have hmem : Polynomial.aeval (LinearMap.prodMap a a') (t * a'.charpoly) (v, w) ∈ U := by
      induction (t * a'.charpoly) using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]
        exact U.add_mem hp hq
      | monomial n c =>
        rw [Polynomial.aeval_monomial, End.mul_apply, Module.algebraMap_end_apply]
        refine U.smul_mem c ?_
        induction n with
        | zero => simpa using hvw
        | succ n ih =>
          rw [pow_succ', End.mul_apply]
          exact hU ih
    have hval : Polynomial.aeval (LinearMap.prodMap a a') (t * a'.charpoly) =
        LinearMap.prodMap (Polynomial.aeval a (t * a'.charpoly))
          (Polynomial.aeval a' (t * a'.charpoly)) := by
      have := Polynomial.aeval_algHom_apply (LinearMap.prodMapAlgHom ℂ V W) (a, a')
        (t * a'.charpoly)
      rw [Polynomial.aeval_prod] at this
      exact this
    have ha : Polynomial.aeval a (t * a'.charpoly) = 1 := by
      rw [eq_sub_of_add_eq' hst, map_sub, map_mul, LinearMap.aeval_self_charpoly]
      simp
    have ha' : Polynomial.aeval a' (t * a'.charpoly) = 0 := by
      rw [map_mul, LinearMap.aeval_self_charpoly, mul_zero]
    rw [hval, ha, ha'] at hmem
    simpa using hmem
  ext ⟨v, w⟩
  refine ⟨fun hvw => ⟨hinl v w hvw, ?_⟩, fun ⟨hv, hw⟩ => by simpa using U.add_mem hv hw⟩
  simpa using U.sub_mem hvw (hinl v w hvw)

/-- The term of a product of invariant subspaces is the product of the terms. -/
theorem omegaTerm_prod [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {a : End ℂ V}
    {a' : End ℂ W} {U : Submodule ℂ V} {U' : Submodule ℂ W} (hU : U ≤ U.comap a)
    (hU' : U' ≤ U'.comap a') :
    omegaTerm (LinearMap.prodMap a a') (U.prod U') = omegaTerm a U * omegaTerm a' U' := by
  have h : U.prod U' ≤ (U.prod U').comap (LinearMap.prodMap a a') := fun v hv =>
    ⟨hU hv.1, hU' hv.2⟩
  have hdim : finrank ℂ (U.prod U') = finrank ℂ U + finrank ℂ U' := by
    rw [← Module.finrank_prod (R := ℂ) (M := U) (M' := U')]
    exact LinearEquiv.finrank_eq
      { toFun := fun v : U.prod U' => ((⟨v.1.1, v.2.1⟩ : U), (⟨v.1.2, v.2.2⟩ : U'))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [omegaTerm, dif_pos h, omegaTerm, dif_pos hU, omegaTerm, dif_pos hU', hdim,
    blockProd_restrict_prod _ hU hU' h, blockProd_mapQ_prod _ hU hU' h, pow_add]
  ring

/-- An equivalence carries invariant subspaces to invariant subspaces. -/
theorem map_le_comap_conj_iff (e : V ≃ₗ[ℂ] W) (a : End ℂ V) (U : Submodule ℂ V) :
    U.map e.toLinearMap ≤ (U.map e.toLinearMap).comap (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) ↔
      U ≤ U.comap a := by
  rw [Submodule.map_le_iff_le_comap]
  refine forall₂_congr fun v _ => ?_
  simp [Submodule.mem_map_equiv]

/-- An equivalence carries the term of a subspace to the term of its image. -/
theorem omegaTerm_map (e : V ≃ₗ[ℂ] W) (a : End ℂ V) (U : Submodule ℂ V) :
    omegaTerm (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (U.map e.toLinearMap) =
      omegaTerm a U := by
  by_cases hU : U ≤ U.comap a
  · have hU' := (map_le_comap_conj_iff e a U).2 hU
    rw [omegaTerm, dif_pos hU', omegaTerm, dif_pos hU, e.finrank_map_eq,
      blockProd_of_linearEquiv elementary (a := a.restrict hU)
        (a' := (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap).restrict hU') (e.submoduleMap U)
        fun v => Subtype.ext (by simp),
      blockProd_of_linearEquiv _ (a := U.mapQ U a hU)
        (a' := (U.map e.toLinearMap).mapQ _ (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) hU')
        (Submodule.Quotient.equiv U _ e rfl) fun v => ?_]
    induction v using Submodule.Quotient.induction_on
    simp
  · rw [omegaTerm, dif_neg ((map_le_comap_conj_iff e a U).not.2 hU), omegaTerm, dif_neg hU]

end Stable

section Invariance

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The invariant subspaces killed by a covector fall into finitely many constructible pieces with
one term on each. -/
theorem exists_omegaTerm_partition (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    ∃ (m : ℕ) (P : Fin m → Set (Submodule ℂ (ι → ℂ))) (v : Fin m → MvPolynomial ℕ ℤ),
      (∀ k, IsConstructible (subspaceCoord '' P k)) ∧
      (Pairwise fun k k' => Disjoint (P k) (P k')) ∧
      {U | U ≤ U.comap a ∧ U ≤ LinearMap.ker η} = ⋃ k, P k ∧
      ∀ k, ∀ U ∈ P k, omegaTerm a U = v k := by
  set T := Finset.range (Fintype.card ι + 1) ×ˢ
    (typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι))
  refine ⟨T.card, fun k => {U | U ≤ LinearMap.ker η ∧ ∃ h : U ≤ U.comap a,
      (finrank ℂ U, blockProd (fun k => complete ℤ k) (a.restrict h),
        blockProd (fun k => complete ℤ k) (U.mapQ U a h)) = (T.equivFin.symm k).1},
    fun k => (-1) ^ (T.equivFin.symm k).1.1 * elementaryHom (T.equivFin.symm k).1.2.1 *
      (T.equivFin.symm k).1.2.2,
    fun k => isConstructible_setOf_types a η fun d x y => (d, x, y) = (T.equivFin.symm k).1,
    fun k k' hk => Set.disjoint_left.2 ?_, Set.ext fun U => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rintro U ⟨-, _, h⟩ ⟨-, _, h'⟩
    exact hk (T.equivFin.symm.injective (Subtype.ext (h.symm.trans h')))
  · have hmem : (finrank ℂ U, blockProd (fun k => complete ℤ k) (a.restrict h.1),
        blockProd (fun k => complete ℤ k) (U.mapQ U a h.1)) ∈ T := by
      simp only [T, Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (U.finrank_le.trans_eq (Module.finrank_fintype_fun_eq_card ℂ)),
        types_mem_typeSet h.1⟩
    exact mem_iUnion.2 ⟨T.equivFin ⟨_, hmem⟩, h.2, h.1, by simp⟩
  · obtain ⟨_, hk, hs, -⟩ := mem_iUnion.1 h
    exact ⟨hs, hk⟩
  · rintro k U ⟨-, hs, h⟩
    simp only [← h]
    rw [omegaTerm, dif_pos hs, blockProd_elementary]

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The function may be computed in any coordinates. -/
theorem omega_eq_subspaceSum (a : End ℂ V) (η : Dual ℂ V) (e : V ≃ₗ[ℂ] ι → ℂ) :
    omega a η = subspaceSum
      {U | U ≤ U.comap (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) ∧
        U ≤ LinearMap.ker (η ∘ₗ e.symm.toLinearMap)}
      fun U => omegaTerm (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) U := by
  set e₀ := (Module.finBasis ℂ V).equivFun with he₀
  set g := e₀.symm ≪≫ₗ e with hg
  have ha : g.toLinearMap ∘ₗ (e₀.toLinearMap ∘ₗ a ∘ₗ e₀.symm.toLinearMap) ∘ₗ g.symm.toLinearMap =
      e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap := LinearMap.ext fun x => by simp [g]
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := exists_omegaTerm_partition
    (e₀.toLinearMap ∘ₗ a ∘ₗ e₀.symm.toLinearMap) (η ∘ₗ e₀.symm.toLinearMap)
  have hinj := Submodule.map_injective_of_injective (f := g.toLinearMap) g.injective
  have hmem : ∀ U : Submodule ℂ (Fin (finrank ℂ V) → ℂ),
      ((U.map g.toLinearMap).map g.symm.toLinearMap = U) ∧
      (U.map g.toLinearMap ≤ LinearMap.ker (η ∘ₗ e.symm.toLinearMap) ↔
        U ≤ LinearMap.ker (η ∘ₗ e₀.symm.toLinearMap)) := fun U =>
    ⟨by rw [← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id],
      by rw [Submodule.map_le_iff_le_comap]; exact forall₂_congr fun x _ => by simp [g]⟩
  rw [omega, subspaceSum_eq_sum P v hP hd hS hv,
    subspaceSum_eq_sum (fun k => (fun U => U.map g.toLinearMap) '' P k) v
      (fun k => isConstructible_image_linearEquiv g (hP k))
      (fun k k' hk => (disjoint_image_iff hinj).2 (hd hk)) ?_ ?_]
  · exact Finset.sum_congr rfl fun k _ => by rw [subspaceChi_image_linearEquiv g (hP k)]
  · rw [← image_iUnion, ← hS]
    ext U
    constructor
    · intro hU
      have hU' : (U.map g.symm.toLinearMap).map g.toLinearMap = U := by
        rw [← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]
      refine ⟨U.map g.symm.toLinearMap, ⟨?_, (hmem _).2.1 (by rw [hU']; exact hU.2)⟩, hU'⟩
      rw [← map_le_comap_conj_iff g, hU', ha]
      exact hU.1
    · rintro ⟨U, hU, rfl⟩
      refine ⟨?_, (hmem U).2.2 hU.2⟩
      rw [← ha]
      exact (map_le_comap_conj_iff g _ U).2 hU.1
  · rintro k _ ⟨U, hU, rfl⟩
    rw [← hv k U hU, ← omegaTerm_map g, ha]

/-- On the standard space the function is the sum over the invariant subspaces themselves. -/
theorem omega_eq_subspaceSum_self (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    omega a η =
      subspaceSum {U | U ≤ U.comap a ∧ U ≤ LinearMap.ker η} fun U => omegaTerm a U :=
  omega_eq_subspaceSum a η (LinearEquiv.refl ℂ _)

/-- An equivalence keeps the function. -/
theorem omega_conj (e : V ≃ₗ[ℂ] W) (a : End ℂ V) (η : Dual ℂ V) :
    omega (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = omega a η := by
  rw [omega_eq_subspaceSum a η (e ≪≫ₗ (Module.finBasis ℂ W).equivFun)]
  rfl

/-- Adding a scalar keeps the function. -/
theorem omega_add_scalar (c : ℂ) (a : End ℂ V) (η : Dual ℂ V) :
    omega (a + c • 1) η = omega a η := by
  have hstab : ∀ {X : Type} [AddCommGroup X] [Module ℂ X] (b : End ℂ X) (U : Submodule ℂ X),
      U ≤ U.comap (b + c • 1) ↔ U ≤ U.comap b := fun b U => forall₂_congr fun x hx => by
    simp [U.add_mem_iff_left (U.smul_mem c hx)]
  have hterm : ∀ {X : Type} [AddCommGroup X] [Module ℂ X] (b : End ℂ X) (U : Submodule ℂ X),
      omegaTerm (b + c • 1) U = omegaTerm b U := fun b U => by
    by_cases h : U ≤ U.comap b
    · rw [omegaTerm, dif_pos ((hstab b U).2 h), omegaTerm, dif_pos h,
        show (b + c • 1).restrict ((hstab b U).2 h) = b.restrict h + c • 1 from rfl,
        show U.mapQ U (b + c • 1) ((hstab b U).2 h) = U.mapQ U b h + c • 1 from
          Submodule.linearMap_qext _ (LinearMap.ext fun x => rfl),
        blockProd_add_scalar, blockProd_add_scalar]
    · rw [omegaTerm, dif_neg ((hstab b U).not.2 h), omegaTerm, dif_neg h]
  set e := (Module.finBasis ℂ V).equivFun
  have he : e.toLinearMap ∘ₗ (a + c • 1) ∘ₗ e.symm.toLinearMap =
      e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap + c • 1 := LinearMap.ext fun x => by simp
  simp only [omega_eq_subspaceSum _ η e, he, hstab, hterm]

/-- The function is multiplicative on pairs without a common eigenvalue. -/
theorem omega_prodMap (a : End ℂ V) (a' : End ℂ W) (η : Dual ℂ V) (η' : Dual ℂ W)
    (h : IsCoprime a.charpoly a'.charpoly) :
    omega (LinearMap.prodMap a a') (η.coprod η') = omega a η * omega a' η' := by
  set e₁ := (Module.finBasis ℂ V).equivFun
  set e₂ := (Module.finBasis ℂ W).equivFun
  set s := (LinearEquiv.sumArrowLequivProdArrow (Fin (finrank ℂ V)) (Fin (finrank ℂ W)) ℂ ℂ).symm
  set e := e₁.prodCongr e₂ ≪≫ₗ s
  set b := e₁.toLinearMap ∘ₗ a ∘ₗ e₁.symm.toLinearMap with hb
  set b' := e₂.toLinearMap ∘ₗ a' ∘ₗ e₂.symm.toLinearMap with hb'
  obtain ⟨m, P, v, hP, hd, hS, hv⟩ := exists_omegaTerm_partition b (η ∘ₗ e₁.symm.toLinearMap)
  obtain ⟨n, Q, w, hQ, hd', hS', hw⟩ := exists_omegaTerm_partition b' (η' ∘ₗ e₂.symm.toLinearMap)
  have hpair : ∀ X Y, pairSubspace X Y = (X.prod Y).map s.toLinearMap := fun X Y => by
    ext x
    simp [pairSubspace, s, Submodule.mem_map_equiv, Submodule.mem_prod]
    rfl
  have hconj : e.toLinearMap ∘ₗ LinearMap.prodMap a a' ∘ₗ e.symm.toLinearMap =
      s.toLinearMap ∘ₗ LinearMap.prodMap b b' ∘ₗ s.symm.toLinearMap :=
    LinearMap.ext fun x => by simp [e, b, b']
  have hη : η.coprod η' ∘ₗ e.symm.toLinearMap =
      ((η ∘ₗ e₁.symm.toLinearMap).coprod (η' ∘ₗ e₂.symm.toLinearMap)) ∘ₗ s.symm.toLinearMap :=
    LinearMap.ext fun x => by simp [e]
  have hcop : IsCoprime b.charpoly b'.charpoly := by
    rw [show b = e₁.conj a from rfl, show b' = e₂.conj a' from rfl, LinearEquiv.charpoly_conj,
      LinearEquiv.charpoly_conj]
    exact h
  let R : Fin (m * n) → Set (Submodule ℂ (Fin (finrank ℂ V) ⊕ Fin (finrank ℂ W) → ℂ)) :=
    fun k => {U | ∃ X ∈ P (finProdFinEquiv.symm k).1, ∃ Y ∈ Q (finProdFinEquiv.symm k).2,
      U = pairSubspace X (Y.map (LinearEquiv.refl ℂ _).toLinearMap)}
  have hg : ∀ (S : Set (Submodule ℂ (Fin (finrank ℂ V) → ℂ))) (i k : Fin (finrank ℂ W)),
      ∃ φ, IsRationalOn φ (subspaceCoord '' S) ∧ ∀ X ∈ S, φ (subspaceCoord X) =
        LinearMap.toMatrix' (LinearEquiv.refl ℂ (Fin (finrank ℂ W) → ℂ)).toLinearMap i k :=
    fun S i k => ⟨_, IsRationalOn.const _ _, fun X _ => rfl⟩
  have hR : ∀ k, IsConstructible (subspaceCoord '' R k) := fun k =>
    (isConstructible_and_chi_bundle (hP _) (hQ _) (fun _ => LinearEquiv.refl ℂ _) (hg _)).1
  rw [omega_eq_subspaceSum _ _ e, omega_eq_subspaceSum a η e₁, omega_eq_subspaceSum a' η' e₂,
    subspaceSum_eq_sum P v hP hd hS hv, subspaceSum_eq_sum Q w hQ hd' hS' hw,
    subspaceSum_eq_sum R (fun k => v (finProdFinEquiv.symm k).1 * w (finProdFinEquiv.symm k).2)
      hR ?_ ?_ ?_]
  · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subspaceChi_bundle (hP _) (hQ _) (fun _ => LinearEquiv.refl ℂ _) (hg _),
      Equiv.symm_apply_apply, smul_mul_smul_comm]
  · intro k k' hk
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨X, hX, Y, hY, rfl⟩ ⟨X', hX', Y', hY', hXY⟩
    rw [LinearEquiv.refl_toLinearMap, Submodule.map_id, Submodule.map_id, hpair, hpair] at hXY
    have h1 := Submodule.map_injective_of_injective (f := s.toLinearMap) s.injective hXY
    have hx : X = X' := by
      have := congrArg (Submodule.map (LinearMap.fst ℂ _ _)) h1
      rwa [Submodule.prod_map_fst, Submodule.prod_map_fst] at this
    have hy : Y = Y' := by
      have := congrArg (Submodule.map (LinearMap.snd ℂ _ _)) h1
      rwa [Submodule.prod_map_snd, Submodule.prod_map_snd] at this
    refine hk (finProdFinEquiv.symm.injective (Prod.ext ?_ ?_))
    · exact by_contra fun hne => Set.disjoint_left.1 (hd hne) hX (hx ▸ hX')
    · exact by_contra fun hne => Set.disjoint_left.1 (hd' hne) hY (hy ▸ hY')
  · ext U
    simp only [hconj, hη, mem_ofPred_eq, mem_iUnion, R, LinearEquiv.refl_toLinearMap,
      Submodule.map_id, hpair]
    have hU : (U.map s.symm.toLinearMap).map s.toLinearMap = U := by
      rw [← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]
    constructor
    · intro hUmem
      rw [← hU] at hUmem
      obtain ⟨h1, h2⟩ := hUmem
      rw [map_le_comap_conj_iff] at h1
      have hprod := eq_prod_of_isCoprime hcop h1
      set X := (U.map s.symm.toLinearMap).comap (LinearMap.inl ℂ _ _)
      set Y := (U.map s.symm.toLinearMap).comap (LinearMap.inr ℂ _ _)
      have hX : X ∈ ⋃ k, P k := by
        rw [← hS]
        refine ⟨fun x hx => by simpa [X] using h1 hx, fun x hx => ?_⟩
        simpa using h2 (Submodule.mem_map_of_mem hx)
      have hY : Y ∈ ⋃ k, Q k := by
        rw [← hS']
        refine ⟨fun x hx => by simpa [Y] using h1 hx, fun x hx => ?_⟩
        simpa using h2 (Submodule.mem_map_of_mem hx)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hX
      obtain ⟨j, hj⟩ := mem_iUnion.1 hY
      exact ⟨finProdFinEquiv (i, j), X, by simpa using hi, Y, by simpa using hj,
        by rw [← hprod, hU]⟩
    · rintro ⟨k, X, hX, Y, hY, rfl⟩
      obtain ⟨hX1, hX2⟩ := hS ▸ mem_iUnion_of_mem _ hX
      obtain ⟨hY1, hY2⟩ := hS' ▸ mem_iUnion_of_mem _ hY
      refine ⟨(map_le_comap_conj_iff s _ _).2 fun z hz => ⟨hX1 hz.1, hY1 hz.2⟩, ?_⟩
      rw [Submodule.map_le_iff_le_comap]
      intro z hz
      have h1 := LinearMap.mem_ker.1 (hX2 hz.1)
      have h2 := LinearMap.mem_ker.1 (hY2 hz.2)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
      simp [h1, h2]
  · rintro k _ ⟨X, hX, Y, hY, rfl⟩
    obtain ⟨hX1, -⟩ := hS ▸ mem_iUnion_of_mem _ hX
    obtain ⟨hY1, -⟩ := hS' ▸ mem_iUnion_of_mem _ hY
    rw [LinearEquiv.refl_toLinearMap, Submodule.map_id, hpair, hconj, omegaTerm_map,
      omegaTerm_prod hX1 hY1, hv _ X hX, hw _ Y hY]

end Invariance

end SkeinStructure.PlaneCurve
