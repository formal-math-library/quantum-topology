import Canon.Lemmas.VonNeumann.ActionInstances
import Canon.Lemmas.VonNeumann.ConnesFusion.BoundedVectors
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality

/-!
# Unitors and associator of Connes fusion

For arbitrary relative tensor products over standard forms, `L²(M) ⊠ X ≅ X`, `X ⊠ L²(N) ≅ X` and
`(X ⊠ Y) ⊠ Z ≅ X ⊠ (Y ⊠ Z)`, by the formulas on elementary tensors.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_leftUnitor`
* `VonNeumannAlgebra.RelativeTensorProduct.exists_rightUnitor`
* `VonNeumannAlgebra.RelativeTensorProduct.exists_associator`
-/

universe u

open Filter Topology CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] opSort elementsStar elementsModule elementsAddCommMonoid elementsRing
  elementsSemiring elementsStarRing elementsAlgebra leftFunLike rightFunLike leftCoe rightCoe
  leftAlgHomClass rightAlgHomClass leftLinearMapClass rightLinearMapClass leftStarHomClass
  rightStarHomClass leftAddHomClass rightAddHomClass leftMulHomClass rightMulHomClass
  leftSMulHomClass rightSMulHomClass

open StandardForm

variable {H K L G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra G}

/-- A linear isometry with dense range between Hilbert spaces is onto. -/
theorem surjective_of_dense_range {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Φ : E →ₗᵢ[ℂ] F) (h : Dense (Set.range Φ)) : Function.Surjective Φ := fun v => by
  have hv : v ∈ closure (Set.range Φ) := h v
  rwa [Φ.isometry.isClosedEmbedding.isClosed_range.closure_eq] at hv

namespace RelativeTensorProduct

/-- A uniformly bounded family of bounded vectors that tends to zero pointwise gives elementary
tensors that tend to zero. -/
theorem tendsto_tmul_zero {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
    (F : RelativeTensorProduct S X Y) {α : Type*} {l : Filter α}
    (d : α → S.boundedVectors X) {r : ℝ}
    (hr : ∀ a, ‖(d a : S.space →L[ℂ] X.space)‖ ≤ r)
    (hd : ∀ v, Tendsto (fun a => (d a : S.space →L[ℂ] X.space) v) l (𝓝 0)) (η : Y.space) :
    Tendsto (fun a => F.tmul (d a) η) l (𝓝 0) := by
  have hbd : ∀ᶠ a in l, ‖(innerN (d a) (d a) : K →L[ℂ] K)‖ ≤ r ^ 2 := Eventually.of_forall
    fun a => (norm_innerN_le _ _).trans (by nlinarith [norm_nonneg (d a).1, hr a])
  have hn : Tendsto (fun a => toWOT (innerN (d a) (d a))) l
      (𝓝 (toWOT (0 : N.toStarSubalgebra))) := by
    refine tendsto_toWOT_of_injective S.rep S.rep_injective S.rep_normal hbd fun v w => ?_
    rw [map_zero, zero_apply, inner_zero_right]
    simp only [inner_rep_innerN]
    simpa using Filter.Tendsto.inner (𝕜 := ℂ) (hd w) (hd v)
  have h := IsNormalMap.tendsto Y.left Y.left_normal hbd hn η η
  rw [map_zero, zero_apply, inner_zero_right] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 : Tendsto (fun a => ‖F.tmul (d a) η‖ ^ 2) l (𝓝 0) := by
    have h3 := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.zero_re] at h3
    refine h3.congr fun a => ?_
    show (⟪η, Y.left (innerN (d a) (d a)) η⟫_ℂ).re = _
    rw [← F.inner_tmul, ← RCLike.re_to_complex, inner_self_eq_norm_sq]
  have h4 := (Real.continuous_sqrt.tendsto _).comp h2
  simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at h4
  exact h4

/-- **Left unitor** `L²(M) ⊠ X ≅ X`, `x ⊠ η ↦ x η`. -/
theorem exists_leftUnitor {S : StandardForm M} {X : Bimodule M N}
    (F : RelativeTensorProduct S S.toBimodule X) :
    ∃ i : F.toBimodule ≅ X,
      (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧
      ∀ (ξ : S.boundedVectors S.toBimodule) (x : M.toStarSubalgebra) η,
        S.rep x = ξ.1 → i.hom.toCLM (F.tmul ξ η) = X.left x η := by
  have hmem : ∀ ξ : S.boundedVectors S.toBimodule, ∃ x, S.rep x = ξ.1 := fun ξ => by
    refine S.mem_range_rep ξ.1 (Set.mem_centralizer_iff.2 fun z hz => ?_)
    obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
    exact (mem_boundedVectors.1 ξ.2 y).symm
  choose x hx using hmem
  have heq : ∀ ξ a, S.rep a = ξ.1 → x ξ = a := fun ξ a h =>
    S.rep_injective ((hx ξ).trans h.symm)
  let f : S.boundedVectors S.toBimodule →ₗ[ℂ] X.space →ₗ[ℂ] X.space :=
    LinearMap.mk₂ ℂ (fun ξ η => X.left (x ξ) η)
      (fun a b η => by
        rw [heq (a + b) (x a + x b) (by rw [map_add, hx, hx]; rfl), map_add, add_apply])
      (fun c a η => by
        rw [heq (c • a) (c • x a) (by rw [map_smul, hx]; rfl), map_smul, smul_apply])
      (fun _ _ _ => map_add _ _ _) (fun _ _ _ => map_smul _ _ _)
  obtain ⟨Φ, hΦ⟩ := F.exists_lift f fun ξ ξ' η η' => by
    show ⟪X.left (x ξ) η, X.left (x ξ') η'⟫_ℂ = _
    have : innerN ξ ξ' = star (x ξ) * x ξ' := S.rep_injective (by
      rw [rep_innerN, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, hx, hx]
      rfl)
    rw [this, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hsurj : Function.Surjective Φ := fun v => by
    refine ⟨F.tmul ⟨(1 : S.space →L[ℂ] S.space), mem_boundedVectors.2 fun y => ?_⟩ v, ?_⟩
    · exact (one_mul (S.right y).unop).trans (mul_one _).symm
    · rw [hΦ]
      show X.left _ v = v
      rw [heq _ 1 (map_one _), map_one, one_apply_eq_self]
  let e := LinearIsometryEquiv.ofSurjective Φ hsurj
  refine ⟨Bimodule.isoOfUnitary e (fun a v => ?_) (fun y v => ?_), e.norm_map, fun ξ a η h => ?_⟩
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L F.toBimodule.left a =
        X.left a ∘L e.toContinuousLinearEquiv.toContinuousLinearMap := F.ext_tmul fun ξ η => by
      show Φ (F.toBimodule.left a (F.tmul ξ η)) = X.left a (Φ (F.tmul ξ η))
      rw [F.left_tmul_comp, hΦ, hΦ]
      show X.left _ η = X.left a (X.left (x ξ) η)
      rw [heq _ (a * x ξ) (by rw [map_mul, hx]; rfl), map_mul, mul_apply_eq_comp]
    exact DFunLike.congr_fun h v
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (F.toBimodule.right y).unop =
        (X.right y).unop ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      F.ext_tmul fun ξ η => by
      show Φ ((F.toBimodule.right y).unop (F.tmul ξ η)) = (X.right y).unop (Φ (F.tmul ξ η))
      rw [F.tmul_right, hΦ, hΦ]
      show X.left (x ξ) ((X.right y).unop η) = (X.right y).unop (X.left (x ξ) η)
      rw [← mul_apply_eq_comp, X.left_right_comm, mul_apply_eq_comp]
    exact DFunLike.congr_fun h v
  · show Φ (F.tmul ξ η) = _
    rw [hΦ]
    show X.left (x ξ) η = _
    rw [heq ξ a h]

/-- **Right unitor** `X ⊠ L²(N) ≅ X`, `ξ ⊠ v ↦ ξ v`. -/
theorem exists_rightUnitor {S : StandardForm N} {X : Bimodule M N}
    (F : RelativeTensorProduct S X S.toBimodule) :
    ∃ i : F.toBimodule ≅ X,
      (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧ ∀ ξ v, i.hom.toCLM (F.tmul ξ v) = ξ.1 v := by
  let f : S.boundedVectors X →ₗ[ℂ] S.space →ₗ[ℂ] X.space :=
    LinearMap.mk₂ ℂ (fun ξ v => ξ.1 v)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => map_add _ _ _)
      (fun _ _ _ => map_smul _ _ _)
  obtain ⟨Φ, hΦ⟩ := F.exists_lift f fun ξ ξ' v v' => (inner_rep_innerN ξ ξ' v v').symm
  have hsurj : Function.Surjective Φ := surjective_of_dense_range Φ <| by
    have h : Dense (Submodule.span ℂ
        {x | ∃ ξ : S.boundedVectors X, ∃ v, ξ.1 v = x} : Set X.space) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 (topologicalClosure_boundedRange_eq_top S X)
    refine h.mono ?_
    show _ ≤ LinearMap.range Φ.toLinearMap
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ξ, v, rfl⟩
    exact ⟨_, hΦ ξ v⟩
  let e := LinearIsometryEquiv.ofSurjective Φ hsurj
  refine ⟨Bimodule.isoOfUnitary e (fun a v => ?_) (fun y v => ?_), e.norm_map,
    fun ξ v => hΦ ξ v⟩
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L F.toBimodule.left a =
        X.left a ∘L e.toContinuousLinearEquiv.toContinuousLinearMap := F.ext_tmul fun ξ η => by
      show Φ (F.toBimodule.left a (F.tmul ξ η)) = X.left a (Φ (F.tmul ξ η))
      rw [F.left_tmul_comp, hΦ, hΦ]
      rfl
    exact DFunLike.congr_fun h v
  · have h : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (F.toBimodule.right y).unop =
        (X.right y).unop ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      F.ext_tmul fun ξ η => by
      show Φ ((F.toBimodule.right y).unop (F.tmul ξ η)) = (X.right y).unop (Φ (F.tmul ξ η))
      rw [F.tmul_right, hΦ, hΦ]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) η
    exact DFunLike.congr_fun h v

section associator

variable {S : StandardForm N} {T : StandardForm P} {X : Bimodule M N} {Y : Bimodule N P}
  {Z : Bimodule P Q} (XY : RelativeTensorProduct S X Y)

/-- The creation operator `η ↦ ξ ⊠ η`. -/
def creation (ξ : S.boundedVectors X) : Y.space →L[ℂ] XY.toBimodule.space :=
  (XY.tmulₗ ξ).mkContinuous ‖(ξ : S.space →L[ℂ] X.space)‖ (XY.norm_tmul_le ξ)

/-- The value of the creation operator. -/
@[simp] theorem creation_apply (ξ : S.boundedVectors X) (η : Y.space) :
    XY.creation ξ η = XY.tmul ξ η := rfl

/-- Creation operators commute with the right action. -/
theorem creation_comp_right (ξ : S.boundedVectors X) (z : P.toStarSubalgebra) :
    XY.creation ξ ∘L (Y.right z).unop = (XY.toBimodule.right z).unop ∘L XY.creation ξ :=
  ContinuousLinearMap.ext fun η => (XY.tmul_right z ξ η).symm

/-- `C_ξ⋆ C_ξ'` is the left action of `⟨ξ, ξ'⟩_N`. -/
theorem adjoint_creation_comp (ξ ξ' : S.boundedVectors X) :
    ContinuousLinearMap.adjoint (XY.creation ξ) ∘L XY.creation ξ' = Y.left (innerN ξ ξ') :=
  ContinuousLinearMap.ext fun η' => ext_inner_left ℂ fun η => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, creation_apply,
      creation_apply, XY.inner_tmul]

/-- The adjoint of a creation operator commutes with the right action. -/
theorem adjoint_creation_comp_right (ξ : S.boundedVectors X) (z : P.toStarSubalgebra) :
    ContinuousLinearMap.adjoint (XY.creation ξ) ∘L (XY.toBimodule.right z).unop =
      (Y.right z).unop ∘L ContinuousLinearMap.adjoint (XY.creation ξ) := by
  have h := congrArg (fun A => ContinuousLinearMap.adjoint A)
    (XY.creation_comp_right ξ (star z))
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_right, star_star] at h
  exact h.symm

/-- A finite sum `∑ ξ ∘ η⋆` of bounded vectors commutes with the right action. -/
theorem sum_comp_adjoint_comp_right {κ : Type*} [Fintype κ] (ξ η : κ → S.boundedVectors X)
    (y : N.toStarSubalgebra) :
    (∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1) ∘L (X.right y).unop =
      (X.right y).unop ∘L ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 := by
  rw [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrArg (fun A => ContinuousLinearMap.adjoint A)
    (mem_boundedVectors.1 (η k).2 (star y))
  have h' := adjoint_right S.toBimodule (star y)
  rw [star_star] at h'
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_right, star_star] at h
  rw [show ContinuousLinearMap.adjoint (S.right (star y)).unop = (S.right y).unop from h'] at h
  rw [ContinuousLinearMap.comp_assoc, ← h, ← ContinuousLinearMap.comp_assoc,
    mem_boundedVectors.1 (ξ k).2 y, ContinuousLinearMap.comp_assoc]

/-- The map induced by `∑ ξ ∘ η⋆` is the sum of the products `C_ξ C_η⋆` of creation operators. -/
theorem mapFirst_sum_comp_adjoint {κ : Type*} [Fintype κ] (ξ η : κ → S.boundedVectors X)
    (e : X.space →L[ℂ] X.space) (he : e = ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1)
    (hec : ∀ y, e ∘L (X.right y).unop = (X.right y).unop ∘L e) :
    XY.mapFirst XY e hec =
      ∑ k, XY.creation (ξ k) ∘L ContinuousLinearMap.adjoint (XY.creation (η k)) := by
  refine XY.ext_tmul fun ζ v => ?_
  let c : κ → S.boundedVectors X := fun k =>
    ⟨(ξ k).1 ∘L S.rep (innerN (η k) ζ), mem_boundedVectors.2 fun y => by
      rw [ContinuousLinearMap.comp_assoc,
        show S.rep (innerN (η k) ζ) ∘L (S.right y).unop =
          (S.right y).unop ∘L S.rep (innerN (η k) ζ) from S.toBimodule.left_right_comm _ y,
        ← ContinuousLinearMap.comp_assoc, mem_boundedVectors.1 (ξ k).2 y,
        ContinuousLinearMap.comp_assoc]⟩
  have hsum : S.boundedVectorsComp e hec ζ = ∑ k, c k := Subtype.ext <| by
    simp [c, he, rep_innerN, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_assoc]
  rw [mapFirst_tmul, hsum, show XY.tmul (∑ k, c k) v = XY.tmulₗ.flip v (∑ k, c k) from rfl,
    map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply, ← creation_apply XY ζ v,
    ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint _), adjoint_creation_comp,
    creation_apply]
  exact XY.tmul_balanced (ξ k) (c k) _ v rfl

/-- Contractions of `X` that tend to one pointwise induce maps of `X ⊠ Y` that do so. -/
theorem tendsto_mapFirst_sub {α : Type*} {l : Filter α} (e : α → (X.space →L[ℂ] X.space))
    (hec : ∀ i y, e i ∘L (X.right y).unop = (X.right y).unop ∘L e i) (he1 : ∀ i, ‖e i‖ ≤ 1)
    (he0 : ∀ u, Tendsto (fun i => e i u - u) l (𝓝 0)) (w : XY.toBimodule.space) :
    Tendsto (fun i => XY.mapFirst XY (e i) (hec i) w - w) l (𝓝 0) := by
  let E := fun i => XY.mapFirst XY (e i) (hec i)
  have hE1 : ∀ i, ‖E i‖ ≤ 1 := fun i => (XY.norm_mapFirst_le XY _ _).trans (he1 i)
  have hsub : ∀ w ∈ Submodule.span ℂ (Set.range fun p : S.boundedVectors X × Y.space =>
      XY.tmul p.1 p.2), Tendsto (fun i => E i w - w) l (𝓝 0) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨ζ, v⟩, rfl⟩ := hw
      refine (XY.tendsto_tmul_zero
        (fun i => S.boundedVectorsComp (e i) (hec i) ζ - ζ) (r := 2 * ‖ζ.1‖) (fun i => ?_)
        (fun u => he0 (ζ.1 u)) v).congr fun i => ?_
      · refine (norm_sub_le _ _).trans ?_
        rw [coe_boundedVectorsComp, two_mul]
        exact add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg ζ.1) (he1 i))) le_rfl
      · show XY.tmulₗ _ v = E i (XY.tmul ζ v) - XY.tmul ζ v
        rw [mapFirst_tmul]
        exact LinearMap.map_sub₂ XY.tmulₗ _ _ _
    | zero => simpa using tendsto_const_nhds
    | add a b _ _ ha hb => simpa [map_add, add_sub_add_comm] using ha.add hb
    | smul c a _ ha => simpa [map_smul, smul_sub] using ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨w', hw', hww⟩ := Metric.mem_closure_iff.1 (XY.dense_span w) (r / 4) (by positivity)
  rw [dist_eq_norm] at hww
  filter_upwards [Metric.tendsto_nhds.1 (hsub w' hw') (r / 4) (by positivity)] with i hi
  rw [dist_zero_right] at hi ⊢
  have h : E i w - w = E i (w - w') + (E i w' - w') - (w - w') := by rw [map_sub]; abel
  show ‖E i w - w‖ < r
  rw [h]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt ?_
  have := ((E i).le_opNorm (w - w')).trans (mul_le_of_le_one_left (norm_nonneg _) (hE1 i))
  linarith

/-- Contractions `∑ ξ ∘ η⋆` of bounded vectors tending to one pointwise exist. -/
theorem exists_contractions_tendsto_one (S : StandardForm N) (X : Bimodule M N) :
    ∃ (e : Finset X.space × ℕ → (X.space →L[ℂ] X.space)) (n : Finset X.space × ℕ → ℕ)
      (ξ η : ∀ i, Fin (n i) → S.boundedVectors X),
      (∀ i, e i = ∑ k, (ξ i k).1 ∘L ContinuousLinearMap.adjoint (η i k).1) ∧
      (∀ i, ‖e i‖ ≤ 1) ∧ ∀ u, Tendsto (fun i => e i u - u) atTop (𝓝 0) := by
  classical
  have hex : ∀ i : Finset X.space × ℕ, ∃ (e : X.space →L[ℂ] X.space)
      (n : ℕ) (ξ η : Fin n → S.boundedVectors X),
      e = ∑ k, (ξ k).1 ∘L ContinuousLinearMap.adjoint (η k).1 ∧ ‖e‖ ≤ 1 ∧
        ∀ u ∈ i.1, ‖e u - u‖ < 1 / (i.2 + 1) := by
    intro i
    obtain ⟨n, ξ, η, h1, h2⟩ := exists_sum_comp_adjoint S X (fun u : i.1 => (u : X.space))
      (show (0 : ℝ) < 1 / (i.2 + 1) by positivity)
    exact ⟨_, n, ξ, η, rfl, h1, fun u hu => h2 ⟨u, hu⟩⟩
  choose e n ξ η he he1 heu using hex
  refine ⟨e, n, ξ, η, he, he1, fun u => ?_⟩
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  filter_upwards [eventually_ge_atTop (({u} : Finset X.space), m)] with i hi
  rw [dist_zero_right]
  refine (heu i u (hi.1 (Finset.mem_singleton_self u))).trans (lt_of_le_of_lt ?_ hm)
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right hi.2 1

/-- A bounded vector of `X ⊠ Y` is a pointwise limit, bounded in norm, of finite sums of
vectors `ξ ⊠ η` with bounded vectors `ξ` and `η`. -/
theorem exists_approx (θ : T.boundedVectors XY.toBimodule) :
    ∃ (α : Type u) (l : Filter α) (_ : l.NeBot) (d : α → T.boundedVectors XY.toBimodule),
      (∀ a, d a ∈ Submodule.span ℂ {ζ | ∃ (ξ : S.boundedVectors X) (η : T.boundedVectors Y),
        ζ = T.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) η}) ∧
      (∀ a, ‖(d a - θ : T.boundedVectors XY.toBimodule).1‖ ≤ 2 * ‖θ.1‖) ∧
      ∀ v, Tendsto (fun a => (d a - θ : T.boundedVectors XY.toBimodule).1 v) l (𝓝 0) := by
  classical
  obtain ⟨e, n, ξ, η, he, he1, he0⟩ := exists_contractions_tendsto_one S X
  have hec : ∀ i y, e i ∘L (X.right y).unop = (X.right y).unop ∘L e i := fun i y => by
    rw [he]; exact sum_comp_adjoint_comp_right _ _ y
  have hEr : ∀ i z, XY.mapFirst XY (e i) (hec i) ∘L (XY.toBimodule.right z).unop =
      (XY.toBimodule.right z).unop ∘L XY.mapFirst XY (e i) (hec i) :=
    fun i z => XY.ext_tmul fun ζ v => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, XY.tmul_right,
        mapFirst_tmul, mapFirst_tmul, XY.tmul_right]
  let d : Finset X.space × ℕ → T.boundedVectors XY.toBimodule :=
    fun i => T.boundedVectorsComp (XY.mapFirst XY (e i) (hec i)) (hEr i) θ
  have hdeq : ∀ i, d i = ∑ k,
      T.boundedVectorsComp (XY.creation (ξ i k)) (XY.creation_comp_right _)
        (T.boundedVectorsComp (ContinuousLinearMap.adjoint (XY.creation (η i k)))
          (XY.adjoint_creation_comp_right _) θ) := by
    intro i
    refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
    show XY.mapFirst XY (e i) (hec i) (θ.1 v) = _
    rw [XY.mapFirst_sum_comp_adjoint (ξ i) (η i) (e i) (he i) (hec i), AddSubmonoidClass.coe_finsetSum,
      sum_apply, sum_apply]
    rfl
  refine ⟨Finset X.space × ℕ, atTop, inferInstance, d, fun i => ?_, fun i => ?_,
    fun v => XY.tendsto_mapFirst_sub e hec he1 he0 (θ.1 v)⟩
  · rw [hdeq]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨_, _, rfl⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    refine add_le_add ?_ le_rfl
    exact (ContinuousLinearMap.opNorm_comp_le _ θ.1).trans (mul_le_of_le_one_left (norm_nonneg θ.1)
      ((XY.norm_mapFirst_le XY _ _).trans (he1 i)))

/-- **Associator** `(X ⊠ Y) ⊠ Z ≅ X ⊠ (Y ⊠ Z)`, `(ξ ⊠ η) ⊠ ζ ↦ ξ ⊠ (η ⊠ ζ)`. -/
theorem exists_associator (XY_Z : RelativeTensorProduct T XY.toBimodule Z)
    (YZ : RelativeTensorProduct T Y Z) (X_YZ : RelativeTensorProduct S X YZ.toBimodule) :
    ∃ i : XY_Z.toBimodule ≅ X_YZ.toBimodule,
      (∀ v, ‖i.hom.toCLM v‖ = ‖v‖) ∧
      ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (ξη : T.boundedVectors XY.toBimodule) ζ,
        (∀ v, ξη.1 v = XY.tmul ξ (η.1 v)) →
          i.hom.toCLM (XY_Z.tmul ξη ζ) = X_YZ.tmul ξ (YZ.tmul η ζ) := by
  let C : S.boundedVectors X → (YZ.toBimodule.space →L[ℂ] XY_Z.toBimodule.space) := fun ξ =>
    YZ.mapFirst XY_Z (XY.creation ξ) (XY.creation_comp_right ξ)
  let CC : S.boundedVectors X → T.boundedVectors Y →ₗ[ℂ] T.boundedVectors XY.toBimodule :=
    fun ξ => T.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ)
  have hC : ∀ ξ η ζ, C ξ (YZ.tmul η ζ) = XY_Z.tmul (CC ξ η) ζ := fun ξ η ζ =>
    YZ.mapFirst_tmul XY_Z _ _ η ζ
  have hCadd : ∀ a b, C (a + b) = C a + C b := fun a b => YZ.ext_tmul fun η ζ => by
    rw [add_apply, hC, hC, hC, ← XY_Z.add_tmul]
    refine congrArg (fun t => XY_Z.tmul t ζ) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
    exact XY.add_tmul a b (η.1 v)
  have hCsmul : ∀ (c : ℂ) a, C (c • a) = c • C a := fun c a => YZ.ext_tmul fun η ζ => by
    rw [smul_apply, hC, hC, ← XY_Z.smul_tmul]
    refine congrArg (fun t => XY_Z.tmul t ζ) (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
    exact XY.smul_tmul c a (η.1 v)
  let f : S.boundedVectors X →ₗ[ℂ] YZ.toBimodule.space →ₗ[ℂ] XY_Z.toBimodule.space :=
    LinearMap.mk₂ ℂ (fun ξ w => C ξ w) (fun a b w => by rw [hCadd, add_apply])
      (fun c a w => by rw [hCsmul, smul_apply]) (fun _ _ _ => map_add _ _ _)
      (fun _ _ _ => map_smul _ _ _)
  obtain ⟨Φ, hΦ⟩ := X_YZ.exists_lift f fun ξ ξ' w w' => by
    have h : ContinuousLinearMap.adjoint (C ξ) ∘L C ξ' = YZ.toBimodule.left (innerN ξ ξ') :=
      YZ.ext_tmul fun η' ζ' => YZ.eq_of_inner_tmul fun η ζ => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hC, hC,
          XY_Z.inner_tmul, YZ.left_tmul_comp, YZ.inner_tmul]
        refine congrArg (fun t => ⟪ζ, Z.left t ζ'⟫_ℂ) (T.rep_injective ?_)
        simp only [CC, rep_innerN, coe_boundedVectorsComp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.comp_assoc]
        rw [← ContinuousLinearMap.comp_assoc (ContinuousLinearMap.adjoint (XY.creation ξ)),
          adjoint_creation_comp]
    show ⟪C ξ w, C ξ' w'⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h]
  have hΦ' : ∀ ξ η ζ, Φ (X_YZ.tmul ξ (YZ.tmul η ζ)) = XY_Z.tmul (CC ξ η) ζ := fun ξ η ζ =>
    (hΦ ξ _).trans (hC ξ η ζ)
  have hsurj : Function.Surjective Φ := surjective_of_dense_range Φ <| by
    have hrange : ∀ θ ζ, XY_Z.tmul θ ζ ∈ closure (Set.range Φ) := by
      intro θ ζ
      obtain ⟨α, l, hl, d, hd, hdn, hd0⟩ := XY.exists_approx θ
      have hlim : Tendsto (fun a => XY_Z.tmul (d a) ζ) l (𝓝 (XY_Z.tmul θ ζ)) := by
        rw [← tendsto_sub_nhds_zero_iff]
        refine (XY_Z.tendsto_tmul_zero (fun a => d a - θ) hdn hd0 ζ).congr fun a => ?_
        exact LinearMap.map_sub₂ XY_Z.tmulₗ (d a) θ ζ
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun a => ?_)
      have : (XY_Z.tmulₗ.flip ζ) (d a) ∈ LinearMap.range Φ.toLinearMap := by
        refine (Submodule.span_le.2 ?_ :
          _ ≤ (LinearMap.range Φ.toLinearMap).comap (XY_Z.tmulₗ.flip ζ)) (hd a)
        rintro _ ⟨ξ, η, rfl⟩
        exact ⟨_, hΦ' ξ η ζ⟩
      exact this
    have hsub : (Submodule.span ℂ (Set.range fun p : T.boundedVectors XY.toBimodule × Z.space =>
        XY_Z.tmul p.1 p.2)) ≤ (LinearMap.range Φ.toLinearMap).topologicalClosure := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact hrange p.1 p.2
    exact dense_closure.1 (XY_Z.dense_span.mono hsub)
  let e := LinearIsometryEquiv.ofSurjective Φ hsurj
  have hl : ∀ x v, e (X_YZ.toBimodule.left x v) = XY_Z.toBimodule.left x (e v) := by
    intro x v
    have h : Φ.toContinuousLinearMap ∘L X_YZ.toBimodule.left x =
        XY_Z.toBimodule.left x ∘L Φ.toContinuousLinearMap := X_YZ.ext_tmul fun ξ w => by
      show Φ (X_YZ.toBimodule.left x (X_YZ.tmul ξ w)) = XY_Z.toBimodule.left x (Φ _)
      rw [X_YZ.left_tmul_comp, hΦ, hΦ]
      show C _ w = (XY_Z.toBimodule.left x ∘L C ξ) w
      refine congrArg (fun A : YZ.toBimodule.space →L[ℂ] XY_Z.toBimodule.space => A w)
        (YZ.ext_tmul fun η ζ => ?_)
      rw [ContinuousLinearMap.comp_apply, hC, hC, XY_Z.left_tmul_comp]
      refine congrArg (fun t => XY_Z.tmul t ζ) (Subtype.ext (ContinuousLinearMap.ext fun u => ?_))
      exact (XY.left_tmul_comp x ξ (η.1 u)).symm
    exact DFunLike.congr_fun h v
  have hr : ∀ y v, e ((X_YZ.toBimodule.right y).unop v) =
      (XY_Z.toBimodule.right y).unop (e v) := by
    intro y v
    have h : Φ.toContinuousLinearMap ∘L (X_YZ.toBimodule.right y).unop =
        (XY_Z.toBimodule.right y).unop ∘L Φ.toContinuousLinearMap := X_YZ.ext_tmul fun ξ w => by
      show Φ ((X_YZ.toBimodule.right y).unop (X_YZ.tmul ξ w)) =
        (XY_Z.toBimodule.right y).unop (Φ _)
      rw [X_YZ.tmul_right, hΦ, hΦ]
      show (C ξ ∘L (YZ.toBimodule.right y).unop) w = ((XY_Z.toBimodule.right y).unop ∘L C ξ) w
      refine congrArg (fun A : YZ.toBimodule.space →L[ℂ] XY_Z.toBimodule.space => A w)
        (YZ.ext_tmul fun η ζ => ?_)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, YZ.tmul_right, hC, hC,
        XY_Z.tmul_right]
    exact DFunLike.congr_fun h v
  refine ⟨(Bimodule.isoOfUnitary e hl hr).symm, fun v => e.symm.norm_map v,
    fun ξ η ξη ζ h => e.injective ?_⟩
  show e (e.symm _) = Φ _
  rw [e.apply_symm_apply, hΦ']
  exact congrArg (fun t => XY_Z.tmul t ζ) (Subtype.ext (ContinuousLinearMap.ext fun v => h v))

end associator

end RelativeTensorProduct

end VonNeumannAlgebra
