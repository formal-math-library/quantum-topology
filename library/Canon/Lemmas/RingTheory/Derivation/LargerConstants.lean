import Canon.Lemmas.RingTheory.Derivation.Extension

/-!
# Ideals over larger constants that are stable under derivations

## Main results

* `Derivation.exists_mem_forall_eq_zero`: a subspace that is stable under all derivations contains a
  vector of constants.
* `Derivation.ker_productMap_eq_sup`: ideals over larger constants.
-/

open Polynomial TensorProduct

namespace Derivation

/-- A subspace that is stable under all derivations contains a vector of constants. -/
theorem exists_mem_forall_eq_zero {k F ι : Type*} [CommRing k] [Field F] [Algebra k F]
    {V : Submodule F (ι →₀ F)}
    (hV : ∀ D : Derivation k F F, ∀ v ∈ V, v.mapRange D (map_zero D) ∈ V) {v : ι →₀ F} (hv : v ∈ V)
    (hv0 : v ≠ 0) : ∃ u ∈ V, u ≠ 0 ∧ ∀ (D : Derivation k F F) i, D (u i) = 0 := by
  induction h : v.support.card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hv0
    have hi' := Finsupp.mem_support_iff.1 hi
    have hu : (v i)⁻¹ • v ∈ V := V.smul_mem _ hv
    by_cases hD : ∀ D : Derivation k F F, ((v i)⁻¹ • v).mapRange D (map_zero D) = 0
    · exact ⟨_, hu, smul_ne_zero (inv_ne_zero hi') hv0, fun D l => DFunLike.congr_fun (hD D) l⟩
    obtain ⟨D, hD⟩ := not_forall.1 hD
    refine ih _ ?_ (hV D _ hu) hD rfl
    rw [← h]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, hi, ?_⟩)
    · exact Finsupp.support_mapRange.trans Finsupp.support_smul
    · rw [Finsupp.notMem_support_iff, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul,
        inv_mul_cancel₀ hi', D.map_one_eq_zero]

variable {k K P F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing K] [Algebra k K]
  [CommRing P] [Algebra k P] [Field F] [Algebra k F]

/-- Elements that all derivations kill are constants. -/
theorem mem_range_algebraMap {x : F} (hx : ∀ D : Derivation k F F, D x = 0) :
    x ∈ (algebraMap k F).range := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  by_contra h
  have h1 : Function.Injective (aeval (R := k) x) := transcendental_iff_injective.1 fun h1 =>
    h (h1.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _))
  let : Algebra k[X] F := (aeval (R := k) x).toAlgebra
  have : IsScalarTower k k[X] F := .of_algebraMap_eq' (aeval (R := k) x).comp_algebraMap.symm
  obtain ⟨D, hD⟩ := exists_extend_field (mkDerivation k (1 : F)) fun f hf => by
    rw [h1 (hf.trans (map_zero _).symm), map_zero]
  have h2 := hD X
  rw [mkDerivation_X] at h2
  exact one_ne_zero (h2.symm.trans ((congrArg D (aeval_X x)).trans (hx D)))

/-- The case in which no constants are zero at the point. -/
private theorem ker_productMap_eq_map {χ : K →ₐ[k] F} (hχ : Function.Injective χ) (φ : P →ₐ[k] F)
    {Δ : Set (Derivation k P P)}
    (hΔ : ∀ δ ∈ Δ, ∀ t : K ⊗[k] P, Algebra.TensorProduct.productMap χ φ t = 0 →
      Algebra.TensorProduct.productMap χ φ ((δ : P →ₗ[k] P).lTensor K t) = 0)
    (hF : ∀ D : Derivation k F F, (D : F → F) ∘ φ ∈
      Submodule.span F {v : P → F | ∃ δ ∈ Δ, v = φ ∘ δ}) :
    RingHom.ker (Algebra.TensorProduct.productMap χ φ) =
      (RingHom.ker φ).map (Algebra.TensorProduct.includeRight : P →ₐ[k] K ⊗[k] P) := by
  refine le_antisymm (fun t ht => ?_) (Ideal.map_le_iff_le_comap.2 fun p hp => ?_)
  · let b := Module.Basis.ofVectorSpace k K
    let T : (_ →₀ P) →ₗ[k] K ⊗[k] P := Finsupp.lsum k fun i => TensorProduct.mk k K P (b i)
    have hT : ∀ g, T g = g.sum fun i p => b i ⊗ₜ[k] p := fun g => rfl
    -- the relations over the field
    let V : Submodule F (_ →₀ F) := Submodule.span F {v | ∃ g,
      Algebra.TensorProduct.productMap χ φ (T g) = 0 ∧ v = g.mapRange φ (map_zero φ)}
    have hVe : V ≤ LinearMap.ker (Finsupp.linearCombination F (χ ∘ b)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [hT, map_finsuppSum] at hg
      rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by simp)]
      exact (Finsupp.sum_congr fun i _ => by simp [mul_comm]).trans hg
    have hVD : ∀ D : Derivation k F F, ∀ v ∈ V, v.mapRange D (map_zero D) ∈ V := by
      intro D v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨g, hg, rfl⟩ := hv
        have h1 : Submodule.span F {v : P → F | ∃ δ ∈ Δ, v = φ ∘ δ} ≤
            (V.map Finsupp.lcoeFun).comap (LinearMap.funLeft F F g) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨δ, hδ, rfl⟩
          refine ⟨(g.mapRange δ (map_zero δ)).mapRange φ (map_zero φ),
            Submodule.subset_span ⟨_, ?_, rfl⟩, rfl⟩
          have h2 := hΔ δ hδ _ hg
          rw [hT, map_finsuppSum] at h2
          rw [hT, Finsupp.sum_mapRange_index (by simp)]
          exact h2
        obtain ⟨u, hu, huD⟩ := h1 (hF D)
        have h2 : (g.mapRange φ (map_zero φ)).mapRange D (map_zero D) = u :=
          Finsupp.ext fun i => (congrFun huD i).symm
        rwa [h2]
      | zero => simp
      | add v w _ _ hv hw =>
        rw [Finsupp.mapRange_add fun _ _ => map_add D _ _]
        exact V.add_mem hv hw
      | smul f v h hv =>
        have h1 : (f • v).mapRange D (map_zero D) = f • v.mapRange D (map_zero D) + D f • v := by
          ext i
          simp [D.leibniz, mul_comm]
        rw [h1]
        exact V.add_mem (V.smul_mem _ hv) (V.smul_mem _ h)
    obtain ⟨g, rfl⟩ := TensorProduct.eq_repr_basis_left b t
    have hV : g.mapRange φ (map_zero φ) = 0 := by
      by_contra h
      obtain ⟨u, hu, hu0, huD⟩ :=
        exists_mem_forall_eq_zero hVD (Submodule.subset_span ⟨g, ht, rfl⟩) h
      choose c hc using fun i => mem_range_algebraMap fun D => huD D i
      have h1 : χ (∑ i ∈ u.support, c i • b i) = 0 := by
        rw [map_sum, ← LinearMap.mem_ker.1 (hVe hu)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.map_smul, Algebra.smul_def, hc]
        rfl
      have h2 := linearIndependent_iff'.1 b.linearIndependent u.support c
        (hχ (h1.trans (map_zero χ).symm))
      refine hu0 (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun i hi => ?_))
      exact Finsupp.mem_support_iff.1 hi ((hc i).symm.trans (by rw [h2 i hi, map_zero]))
    refine Ideal.sum_mem _ fun i _ => ?_
    have h1 := Ideal.mul_mem_left ((RingHom.ker φ).map
      (Algebra.TensorProduct.includeRight : P →ₐ[k] K ⊗[k] P)) (b i ⊗ₜ[k] (1 : P))
      (Ideal.mem_map_of_mem _ (DFunLike.congr_fun hV i : g i ∈ RingHom.ker φ))
    rwa [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul] at h1
  · rw [Ideal.mem_comap, RingHom.mem_ker, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    exact hp

/-- **Ideals over larger constants.** A prime ideal of `K ⊗ P` that is stable under some derivations
of `P` is generated by elements of `K` and of `P`, if the derivations of its field are combinations
of the given ones. -/
theorem ker_productMap_eq_sup (χ : K →ₐ[k] F) (φ : P →ₐ[k] F) {Δ : Set (Derivation k P P)}
    (hΔ : ∀ δ ∈ Δ, ∀ t : K ⊗[k] P, Algebra.TensorProduct.productMap χ φ t = 0 →
      Algebra.TensorProduct.productMap χ φ ((δ : P →ₗ[k] P).lTensor K t) = 0)
    (hF : ∀ D : Derivation k F F, (D : F → F) ∘ φ ∈
      Submodule.span F {v : P → F | ∃ δ ∈ Δ, v = φ ∘ δ}) :
    RingHom.ker (Algebra.TensorProduct.productMap χ φ) =
      (RingHom.ker χ).map (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] P) ⊔
        (RingHom.ker φ).map (Algebra.TensorProduct.includeRight : P →ₐ[k] K ⊗[k] P) := by
  let χ' := χ.rangeRestrict
  let φ' := φ.rangeRestrict
  let E := Algebra.TensorProduct.map χ' (AlgHom.id k P)
  have h1 : (Algebra.TensorProduct.productMap χ.range.val φ).comp E =
      Algebra.TensorProduct.productMap χ φ := Algebra.TensorProduct.ext' fun a p => by simp [E, χ']
  rw [← χ.ker_rangeRestrict, ← φ.ker_rangeRestrict, ← Algebra.TensorProduct.map_ker _ _
    χ.rangeRestrict_surjective φ.rangeRestrict_surjective]
  refine le_antisymm (fun t ht => ?_) fun t ht => ?_
  · have h2 := ker_productMap_eq_map (χ := χ.range.val) Subtype.val_injective φ (Δ := Δ)
      (fun δ hδ t ht => ?_) hF
    · have h3 : (RingHom.ker φ).map (Algebra.TensorProduct.includeRight : P →ₐ[k] χ.range ⊗[k] P) ≤
          RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k χ.range) φ') :=
        Ideal.map_le_iff_le_comap.2 fun p hp => by
          have h4 : φ' p = 0 := Subtype.ext hp
          simp [h4]
      have h4 : (Algebra.TensorProduct.map (AlgHom.id k χ.range) φ').comp E =
        Algebra.TensorProduct.map χ' φ' := Algebra.TensorProduct.ext' fun a p => by simp [E]
      exact (AlgHom.congr_fun h4 t).symm.trans
        (h3 (h2.le ((AlgHom.congr_fun h1 t).trans ht)))
    · have h3 (t : K ⊗[k] P) : (δ : P →ₗ[k] P).lTensor χ.range (E t) =
          E ((δ : P →ₗ[k] P).lTensor K t) := by
        induction t with
        | zero => simp
        | add t u ht hu => simp only [map_add, ht, hu]
        | tmul a p => simp [E]
      obtain ⟨t, rfl⟩ : ∃ u, E u = t :=
        TensorProduct.map_surjective χ.rangeRestrict_surjective Function.surjective_id t
      rw [h3]
      exact (AlgHom.congr_fun h1 _).trans (hΔ δ hδ t ((AlgHom.congr_fun h1 t).symm.trans ht))
  · have h2 : (Algebra.TensorProduct.productMap χ.range.val φ.range.val).comp
        (Algebra.TensorProduct.map χ' φ') = Algebra.TensorProduct.productMap χ φ :=
      Algebra.TensorProduct.ext' fun a p => by simp [χ', φ']
    rw [RingHom.mem_ker] at ht ⊢
    rw [← h2, AlgHom.comp_apply, ht, map_zero]

end Derivation
