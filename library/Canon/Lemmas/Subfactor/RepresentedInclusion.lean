import Canon.Lemmas.Subfactor.CompleteInequalityBasis
import Canon.Lemmas.Subfactor.ExpectationTransport
import Canon.Lemmas.VonNeumann.Functional
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.NormalHom.SeparableOrbit

/-!
# Finite index read off from a representation

Let `N ⊆ M` be factors on a separable space, `N` with a non-unitary isometry, and `σ` a nonzero
normal homomorphism of `M`, unital or not, into the operators of any space. An expectation there
that carries `σ M` into `σ N` and satisfies the complete inequality of Pimsner and Popa gives an
expectation of `M` onto `N` of finite index: on the closed orbit of a vector the homomorphism
becomes a faithful unital representation on a separable space.

## Main results

* `Subfactor.exists_finite_index_expectation_of_rep`: the expectation of finite index.
-/

universe u

open scoped InnerProductSpace ComplexOrder ENNReal NNReal
open VonNeumannAlgebra TopologicalSpace

noncomputable section

namespace Subfactor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- An expectation with finite index is normal. -/
theorem IsExpectation.isNormalOn_of_kosakiIndex_ne_top [Nontrivial H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → H →L[ℂ] H} (hE : IsExpectation N M E) (hN : N.IsFactorB)
    (hM : M.IsFactorB) (h : kosakiIndex N M E ≠ ⊤) : IsNormalOn M E := by
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE, quasiBasisIndex, ne_eq, iInf_eq_top] at h
  push Not at h
  obtain ⟨r, hr⟩ := h
  have : ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H),
      IsQuasiBasis M E b ∧ ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) := by
    by_contra hn
    exact hr (iInf_neg hn)
  obtain ⟨n, b, hb, -⟩ := this
  exact hb.isNormalOn hE

/-- **An inclusion of factors represented with the complete inequality has finite index.** -/
theorem exists_finite_index_expectation_of_rep [SeparableSpace H] [Nontrivial H]
    {N M : VonNeumannAlgebra H} (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M)
    {v : H →L[ℂ] H} (hvN : v ∈ N) (hv : star v * v = 1) (hv' : v * star v ≠ 1)
    (σ : M.toStarSubalgebra →ₗ[ℂ] (K →L[ℂ] K)) (hσ : IsNormalMap fun x => σ x)
    (hmul : ∀ x y, σ (x * y) = σ x * σ y) (hstar : ∀ x, σ (star x) = star (σ x))
    (hσ1 : σ 1 ≠ 0) {N' M' : VonNeumannAlgebra K} {E : (K →L[ℂ] K) → K →L[ℂ] K}
    (hE : IsExpectation N' M' E) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (n : ℕ) (x : Fin n → K →L[ℂ] K), (∀ i, x i ∈ M') → ∀ w : Fin n → K,
      ‖∑ i, x i (w i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪w i, E (star (x i) * x j) (w j)⟫_ℂ).re)
    (hσM : ∀ x, σ x ∈ M') (hσN : ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ N → σ x ∈ N')
    (hEσ : ∀ x, ∃ y : M.toStarSubalgebra, (y : H →L[ℂ] H) ∈ N ∧ E (σ x) = σ y) :
    ∃ F : (H →L[ℂ] H) → H →L[ℂ] H,
      IsExpectation N M F ∧ IsNormalOn M F ∧ kosakiIndex N M F ≠ ⊤ := by
  classical
  -- the orbit of a vector of the range of `σ 1`
  obtain ⟨η, hη⟩ : ∃ η, σ 1 η ≠ 0 := by
    by_contra h
    exact hσ1 (ContinuousLinearMap.ext fun η => by simpa using not_exists.1 h η)
  set ξ := σ 1 η with hξ
  let W : Submodule ℂ K :=
    (LinearMap.range ((ContinuousLinearMap.apply ℂ K ξ).toLinearMap ∘ₗ σ)).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hinv : ∀ x, ∀ w ∈ W, σ x w ∈ W := fun x w hw => by
    refine map_mem_closure (σ x).continuous hw ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨x * y, by
      show σ (x * y) ξ = σ x (σ y ξ)
      rw [hmul]; rfl⟩
  have hone : ∀ w ∈ W, σ 1 w = w := fun w hw => by
    refine closure_minimal (fun z hz => ?_) (isClosed_eq (σ 1).continuous continuous_id) hw
    obtain ⟨y, rfl⟩ := hz
    show σ 1 (σ y ξ) = σ y ξ
    rw [← mul_apply_eq_comp, ← hmul, one_mul]
  have hξW : ξ ∈ W := Submodule.le_topologicalClosure _ ⟨1, by
    show σ 1 ξ = ξ
    rw [hξ, ← mul_apply_eq_comp, ← hmul, one_mul]⟩
  have : Nontrivial W := ⟨⟨⟨ξ, hξW⟩, 0, fun h => hη (congrArg Subtype.val h)⟩⟩
  have : SeparableSpace W := by
    refine IsSeparable.separableSpace (s := (W : Set K)) ?_
    rw [Submodule.topologicalClosure_coe, isSeparable_closure, LinearMap.coe_range]
    exact IsNormalMap.isSeparable_range_apply σ hσ ξ
  -- the representation on the orbit
  have hcoe : ∀ x (w : W), ((W.subtypeL.adjoint ∘L σ x ∘L W.subtypeL) w : K) = σ x w := by
    intro x w
    show ((W.subtypeL.adjoint (σ x w)) : K) = _
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.2 (hinv x w w.2)]
  let ρ : M.toStarSubalgebra →⋆ₐ[ℂ] (W →L[ℂ] W) :=
    { toFun := fun x => W.subtypeL.adjoint ∘L σ x ∘L W.subtypeL
      map_one' := ContinuousLinearMap.ext fun w => Subtype.ext
        ((hcoe 1 w).trans (hone w w.2))
      map_mul' := fun x y => ContinuousLinearMap.ext fun w => Subtype.ext <| by
        rw [mul_apply_eq_comp, hcoe, hcoe, hcoe, hmul]; rfl
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add]
      commutes' := fun c => ContinuousLinearMap.ext fun w => Subtype.ext <| by
        rw [hcoe, Algebra.algebraMap_eq_smul_one, map_smul, smul_apply, hone w w.2,
          Algebra.algebraMap_eq_smul_one, smul_apply]
        rfl
      map_star' := fun x => by
        rw [hstar]
        simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] }
  have hρn : IsNormalMap fun x => ρ x := hσ.compress W.subtypeL (Submodule.norm_subtypeL_le W)
  have hinj : Function.Injective ρ := by
    obtain ⟨z, hz, hzc, hz1, hker, -⟩ := IsNormalMap.exists_central_projection_ker ρ hρn
    obtain ⟨c, hc⟩ := hM z z.2
      (mem_commutant_iff.2 fun y hy => congrArg Subtype.val (hzc ⟨y, hy⟩).eq)
    have hzc' : z = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hzc', zero_smul, _root_.map_zero] at hz1
      exact zero_ne_one hz1
    refine (injective_iff_map_eq_zero ρ).2 fun x hx => ?_
    have h := (hker x).1 hx
    rw [hzc', mul_smul_comm, mul_one, smul_eq_zero] at h
    exact h.resolve_left hc0
  have hσinj : ∀ x y, σ x = σ y → x = y := fun x y h => hinj <|
    show W.subtypeL.adjoint ∘L σ x ∘L W.subtypeL = W.subtypeL.adjoint ∘L σ y ∘L W.subtypeL by
      rw [h]
  -- the expectation on `H`
  choose f hfN hf using hEσ
  let F : (H →L[ℂ] H) → H →L[ℂ] H := fun x =>
    if hx : x ∈ M then (f ⟨x, hx⟩ : H →L[ℂ] H) else 0
  have hF : ∀ x : M.toStarSubalgebra, F x = f x := fun x => dif_pos x.2
  let Q : VonNeumannAlgebra W := IsNormalMap.range ρ hρn
  have hbij : Function.Bijective (IsNormalMap.toRange ρ hρn).toStarAlgHom :=
    ⟨fun x y h => hinj (congrArg Subtype.val h : _), IsNormalMap.toRange_surjective ρ hρn⟩
  let e : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra :=
    StarAlgEquiv.ofBijective (IsNormalMap.toRange ρ hρn).toStarAlgHom hbij
  have he : ∀ x, (e x : W →L[ℂ] W) = ρ x := fun x => rfl
  have hFE : IsExpectation N M F := by
    refine ⟨hNM, fun x hx => hF ⟨x, hx⟩ ▸ hfN _, fun x hx y hy => ?_, fun c x hx => ?_,
      fun x hx h0 => ?_, fun a ha x hx b hb => ?_, fun a ha => ?_⟩
    · rw [hF ⟨x, hx⟩, hF ⟨y, hy⟩, show x + y = ((⟨x, hx⟩ + ⟨y, hy⟩ : M.toStarSubalgebra) : _)
        from rfl, hF]
      refine congrArg Subtype.val (hσinj (f _) (f ⟨x, hx⟩ + f ⟨y, hy⟩) ?_)
      rw [← hf, map_add, map_add, hE.map_add (hσM _) (hσM _), hf, hf]
    · rw [hF ⟨x, hx⟩, show c • x = ((c • ⟨x, hx⟩ : M.toStarSubalgebra) : _) from rfl, hF]
      refine congrArg Subtype.val (hσinj (f _) (c • f ⟨x, hx⟩) ?_)
      rw [← hf, map_smul, map_smul, hE.map_smul c (hσM _), hf]
    · rw [hF ⟨x, hx⟩]
      have hpos : 0 ≤ σ (f ⟨x, hx⟩) := by
        rw [← hf]
        refine hE.map_nonneg (hσM _) ?_
        rcases h0.eq_or_lt with h | h
        · rw [show (⟨x, hx⟩ : M.toStarSubalgebra) = 0 from Subtype.ext h.symm, _root_.map_zero]
        · obtain ⟨b, hb, -, hab⟩ := exists_eq_star_mul_self_of_pos M hx h
          rw [show (⟨x, hx⟩ : M.toStarSubalgebra) = star ⟨b, hb⟩ * ⟨b, hb⟩ from Subtype.ext hab,
            hmul, hstar]
          exact star_mul_self_nonneg _
      have hρpos : 0 ≤ (e (f ⟨x, hx⟩) : W →L[ℂ] W) := by
        rw [he, ContinuousLinearMap.nonneg_iff_isPositive]
        exact ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hpos).adjoint_conj W.subtypeL
      have := starAlgEquiv_nonneg e.symm hρpos
      rwa [e.symm_apply_apply] at this
    · have hab : a * x * b ∈ M := mul_mem (mul_mem (hNM ha) hx) (hNM hb)
      rw [hF ⟨x, hx⟩, show a * x * b = ((⟨a, hNM ha⟩ * ⟨x, hx⟩ * ⟨b, hNM hb⟩ :
        M.toStarSubalgebra) : _) from rfl, hF]
      refine congrArg Subtype.val
        (hσinj (f _) (⟨a, hNM ha⟩ * f ⟨x, hx⟩ * ⟨b, hNM hb⟩) ?_)
      rw [← hf, hmul, hmul, hmul, hmul,
        hE.map_mul_mul (hσN ⟨a, hNM ha⟩ ha) (hσM _) (hσN ⟨b, hNM hb⟩ hb), hf]
    · rw [hF ⟨a, hNM ha⟩]
      refine congrArg Subtype.val (hσinj (f _) ⟨a, hNM ha⟩ ?_)
      rw [← hf, hE.map_of_mem (hσN ⟨a, hNM ha⟩ ha)]
  -- transported to the orbit
  let ι : NormalStarAlgHom N M :=
    ⟨StarSubalgebra.inclusion hNM, isNormalMap_subtype N⟩
  let P : VonNeumannAlgebra W :=
    IsNormalMap.range (ρ.comp ι.toStarAlgHom) (hρn.comp ι)
  have hP : P ≤ Q := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ι x, rfl⟩
  have hNP : ∀ x, (e x : W →L[ℂ] W) ∈ P ↔ (x : H →L[ℂ] H) ∈ N := fun x =>
    ⟨fun ⟨y, hy⟩ => hinj (hy.trans (he x).symm : ρ (ι y) = ρ x) ▸ y.2,
      fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨G, hG, hGe⟩ := hFE.exists_transport e hP hNP
  have hGC : ∀ (n : ℕ) (x : Fin n → W →L[ℂ] W), (∀ i, x i ∈ Q) → ∀ w : Fin n → W,
      ‖∑ i, x i (w i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪w i, G (star (x i) * x j) (w j)⟫_ℂ).re := by
    intro n x hx w
    have hx' : ∀ i, ∃ m, ρ m = x i := fun i => hx i
    choose m hm using hx'
    have hterm : ∀ i j, ⟪w i, G (star (x i) * x j) (w j)⟫_ℂ =
        ⟪(w i : K), E (star (σ (m i)) * σ (m j)) (w j)⟫_ℂ := fun i j => by
      rw [← hm i, ← hm j, ← map_star, ← _root_.map_mul, ← he, hGe, he, Submodule.coe_inner]
      show ⟪(w i : K), ((W.subtypeL.adjoint ∘L σ _ ∘L W.subtypeL) (w j) : K)⟫_ℂ = _
      rw [hcoe, show (⟨F ↑(star (m i) * m j), _⟩ : M.toStarSubalgebra) = f (star (m i) * m j)
        from Subtype.ext (hF _), ← hf, hmul, hstar]
    have hsum : ((∑ i, x i (w i) : W) : K) = ∑ i, σ (m i) (w i) := by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by rw [← hm i]; exact hcoe _ _
    simp only [hterm]
    rw [show ‖∑ i, x i (w i)‖ = ‖((∑ i, x i (w i) : W) : K)‖ from rfl, hsum]
    exact hC n _ (fun i => hσM (m i)) fun i => (w i : K)
  have hv1 : (e ⟨v, hNM hvN⟩ : W →L[ℂ] W) ∈ P := (hNP _).2 hvN
  have hv2 : star (e ⟨v, hNM hvN⟩ : W →L[ℂ] W) * e ⟨v, hNM hvN⟩ = 1 := by
    rw [he, ← map_star, ← _root_.map_mul,
      show star (⟨v, hNM hvN⟩ : M.toStarSubalgebra) * ⟨v, hNM hvN⟩ = 1 from Subtype.ext hv,
      _root_.map_one]
  have hv3 : (e ⟨v, hNM hvN⟩ : W →L[ℂ] W) * star (e ⟨v, hNM hvN⟩ : W →L[ℂ] W) ≠ 1 := by
    rw [he, ← map_star, ← _root_.map_mul, ← _root_.map_one ρ]
    exact fun h => hv' (congrArg Subtype.val (hinj h) :)
  have hfin := kosakiIndex_ne_top_of_infinite hG hGC hC0
    (isFactorB_of_starAlgEquiv hN hNM hP hNP)
    (isFactorB_of_starAlgEquiv (e := e) hM le_rfl le_rfl fun x => by simp) hv1 hv2 hv3
  rw [kosakiIndex_eq_of_starAlgEquiv hFE hG hNP hGe] at hfin
  exact ⟨F, hFE, hFE.isNormalOn_of_kosakiIndex_ne_top hN hM hfin, hfin⟩

end Subfactor
