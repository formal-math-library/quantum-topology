/-
The limit invariant of large perturbations is the count in the positive chamber.
-/
import Canon.Lemmas.SeibergWitten.Chambers.CircleMap
import Canon.Lemmas.SeibergWitten.MengTaubes.GluedCount

/-!
# The limit of large perturbations and the chamber

Let `b₁(M) = 1`, let `t` have infinite order and let the class `α` of a map `φ` to the circle be
positive on `t`.  When `r ⋆dφ` is closed it lies, for large `r`, in the positive chamber of `t`,
and suitable perturbations arbitrarily near it are joined to it off the wall.  So the limit
invariant of every such map is the count of any datum in this chamber.

## Main results

* `SeibergWitten.Chambers.mem_positiveChamber_of_sameComponent`: the chamber is a component.
* `SeibergWitten.MengTaubes.HasStretchedCount.eq_of_isLimitInvariant`: the limit is the count.
* `SeibergWitten.MengTaubes.HasStretchedCount.isLimitInvariant`: the count is the limit.
* `SeibergWitten.Chambers.exists_circleMap_mapPerturbation_mem`: such maps exist.
-/

universe u

open Set Filter MeasureTheory AlgebraicTopology CategoryTheory Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

namespace Chambers

section

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace I x} {k : ℕ}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The two ends of a path off the wall are off the wall. -/
theorem mem_restrictedPerturbations_of_sameComponent
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : chamber.SameComponent he u k η η') :
    η ∈ restrictedPerturbations he u k ∧ η' ∈ restrictedPerturbations he u k := by
  refine ⟨?_, ?_⟩
  · induction h using Relation.TransGen.head_induction_on with
    | single h => simpa using h 0 (by simp)
    | head h _ _ => simpa using h 0 (by simp)
  · induction h with
    | single h => simpa using h 1 (by simp)
    | tail _ h _ => simpa using h 1 (by simp)

/-- A path off the wall stays in the positive chamber. -/
theorem mem_positiveChamber_of_sameComponent (o : Manifold.Orientation I M)
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ IsChamberInvariant.positiveChamber o he u k t)
    (h : chamber.SameComponent he u k η η') :
    η' ∈ IsChamberInvariant.positiveChamber o he u k t := by
  obtain ⟨μ, η₀, r, hr, hμ, hd, h1, h2, h3, -, h4⟩ := hη
  exact ⟨μ, η₀, r, hr, hμ, hd, h1, h2, h3, (mem_restrictedPerturbations_of_sameComponent h).2,
    iff_of_true (Relation.TransGen.trans (h4.2 rfl) h) rfl⟩

end

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- For large `r` the perturbation `r ⋆dF` is in the positive chamber for every index at once. -/
theorem eventually_forall_mapPerturbation_mem_positiveChamber {o : Manifold.Orientation I M}
    {g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x)}
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {F : M → ℂ} {β : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hβ : IsWindingHom F β) (hβt : 0 < β t)
    (hcl : ∀ (r : ℝ) (k : ℕ), IsLimitInvariant.mapPerturbation g o r F ∈ closedTwoForms he k) :
    ∀ᶠ r : ℝ in atTop, ∀ k,
      IsLimitInvariant.mapPerturbation g o r F ∈ IsChamberInvariant.positiveChamber o he u k t := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  filter_upwards [eventually_mapPerturbation_mem_positiveChamber (k := 0) hu hu0 L o ho g hg hF hβ
    hβt fun r => hcl r 0] with r hr k
  exact (mem_positiveChamber_iff hu hu0 L o ho).2
    ⟨hcl r k, ((mem_positiveChamber_iff hu hu0 L o ho).1 hr).2⟩

omit [CompactSpace M] [ConnectedSpace M] [T2Space M] in
/-- One closed perturbation `r ⋆dF` with `r ≠ 0` makes all of them closed. -/
theorem mapPerturbation_mem_closedTwoForms {o : Manifold.Orientation I M}
    {g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x)}
    {F : M → ℂ} {r : ℝ} {k : ℕ} (hr : r ≠ 0)
    (h : IsLimitInvariant.mapPerturbation g o r F ∈ closedTwoForms he k) (s : ℝ) :
    IsLimitInvariant.mapPerturbation g o s F ∈ closedTwoForms he k := by
  have h' := smul_add_smul_mem_closedTwoForms (s / r) 0 h h
  rwa [zero_smul, add_zero, IsLimitInvariant.mapPerturbation, IsLimitInvariant.perturbation,
    smul_smul, div_mul_cancel₀ s hr] at h'

/-- Near a perturbation off the wall there are suitable ones in its component. -/
theorem exists_suitable_sameComponent_near
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k, η ∈ restrictedPerturbations he u k) {ε : ℝ} (hε : 0 < ε) :
    ∃ η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k, chamber.SameComponent he u k η η') ∧ (∀ k, IsSuitable he u k η') ∧
        ∀ x i j, |η' x ![e i x, e j x] - η x ![e i x, e j x]| < ε := by
  obtain ⟨s, hs⟩ := exists_suitable_near finrank_euclideanSpace_fin ⟨hu, hu0⟩ hη
  have hc : Continuous fun x => ∑ i : s, ‖((i : coclosedForms he) : M → Fin 3 → ℝ) x‖ :=
    continuous_finsetSum _ fun i _ => (i : coclosedForms he).2.1.continuous.norm
  obtain ⟨B, hB⟩ := ((isCompact_univ (X := M)).image hc).bddAbove
  obtain ⟨v, hv, hpath, hsuit⟩ := hs (ε / (6 * (|B| + 1))) (by positivity)
  set κ : coclosedForms he := ∑ i : s, v i • (i : coclosedForms he) with hκ
  refine ⟨η + frameTwoForm he (κ : M → Fin 3 → ℝ), fun k => .single fun r hr => ?_, hsuit,
    fun x i j => ?_⟩
  · have hsum : ∑ i : s, (r * v i) • (i : coclosedForms he) = r • κ := by
      simp only [hκ, Finset.smul_sum, smul_smul]
    have h := hpath r hr k
    rw [hsum, Submodule.coe_smul,
      show (r • (κ : M → Fin 3 → ℝ)) = (fun x => r • (κ : M → Fin 3 → ℝ) x) from rfl,
      frameTwoForm_smul] at h
    rwa [show (1 - r) • η + r • (η + frameTwoForm he (κ : M → Fin 3 → ℝ)) =
      η + r • frameTwoForm he (κ : M → Fin 3 → ℝ) by module]
  · rw [show (η + frameTwoForm he (κ : M → Fin 3 → ℝ)) x ![e i x, e j x] =
        η x ![e i x, e j x] + frameTwoForm he (κ : M → Fin 3 → ℝ) x ![e i x, e j x] from rfl,
      add_sub_cancel_left, frameTwoForm_apply]
    have hκx : ‖(κ : M → Fin 3 → ℝ) x‖ ≤ ‖v‖ * |B| := by
      rw [show (κ : M → Fin 3 → ℝ) x = ∑ i : s, v i • ((i : coclosedForms he) : M → Fin 3 → ℝ) x by
        simp [hκ, Finset.sum_apply]]
      calc ‖∑ i : s, v i • ((i : coclosedForms he) : M → Fin 3 → ℝ) x‖
          ≤ ∑ i : s, ‖v‖ * ‖((i : coclosedForms he) : M → Fin 3 → ℝ) x‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_smul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)))
        _ ≤ ‖v‖ * |B| := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((hB (mem_image_of_mem _ (mem_univ x))).trans (le_abs_self B)) (norm_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ l : Fin 3, |(κ : M → Fin 3 → ℝ) x l * ((if i = l + 1 then (1 : ℝ) else 0) *
          (if j = l + 2 then 1 else 0) - (if j = l + 1 then 1 else 0) *
          (if i = l + 2 then 1 else 0))|
        ≤ ∑ _l : Fin 3, ‖v‖ * |B| * 2 := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          refine mul_le_mul ((norm_le_pi_norm ((κ : M → Fin 3 → ℝ) x) l).trans hκx) ?_
            (abs_nonneg _) (by positivity)
          split_ifs <;> norm_num
      _ < ε := by
          rw [lt_div_iff₀ (by positivity)] at hv
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          nlinarith [norm_nonneg v, abs_nonneg B]

omit [ConnectedSpace M] in
/-- **Every class has a smooth map to the circle with closed perturbations.** -/
theorem exists_circleMap_mapPerturbation_mem
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ) :
    ∃ φ : C^∞⟮I, M; 𝓡 1, Circle⟯, IsWindingHom (fun x => (φ x : ℂ)) α ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (φ x : ℂ)) ∧
      ∀ (r : ℝ) (k : ℕ),
        IsLimitInvariant.mapPerturbation g o r (fun x => (φ x : ℂ)) ∈ closedTwoForms he k := by
  obtain ⟨F, hF, hw, hcl⟩ := exists_mapPerturbation_mem_closedTwoForms he g hg o ho α
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact ⟨⟨_, hF.codRestrict_sphere fun x => mem_sphere_zero_iff_norm.2 (hw.2.1 x)⟩, hw, hF, hcl⟩

end Chambers

namespace MengTaubes

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {S : SmoothEulerStructure (𝓡∂ 3) M}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {n : ℤ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡∂ 3) x)}
  {α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
  {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}

omit [SecondCountableTopology M] in
/-- **The count in the chamber is the limit invariant** of a map with closed perturbations. -/
theorem HasStretchedCount.isLimitInvariant (h : HasStretchedCount o S t n)
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (hα : IsWindingHom (fun x => (φ x : ℂ)) α) (hαt : 0 < α t)
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun x => (φ x : ℂ))
    (hcl : ∀ {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      ∀ (r : ℝ) (k : ℕ),
        IsLimitInvariant.mapPerturbation g o r (fun x => (φ x : ℂ)) ∈ closedTwoForms he k) :
    IsLimitInvariant g o φ S n := by
  obtain ⟨e₀, he₀, u₀, hu₀, η₀, ho₀, hS₀, hp₀, hη₀, hn⟩ := h
  refine ⟨inferInstance, hb, ⟨α, hα, fun h0 => by simp [h0] at hαt⟩, ?_, ?_⟩
  · intro e he u hu hg ho hus hS
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1
      (Chambers.eventually_forall_mapPerturbation_mem_positiveChamber hb ht hg ho hus
        (fun x => hu.2.1 x) hφ hα hαt (hcl he hg ho))
    refine ⟨r₀, fun r hr => ⟨1, one_pos, fun η' hsame _ hsuit n' hn' => ?_⟩⟩
    obtain ⟨N, hN, hN'⟩ := TorsionSide.exists_count_eq_of_chamber hb ht ho₀ ho
      (Quotient.exact (hS₀.trans hS.symm)) (hη₀ 2) (hp₀ 2) (hsuit 2)
      (Chambers.mem_positiveChamber_of_sameComponent o (hr₀ r hr 2) (hsame 2))
    rw [(hN' n').1 hn', (hN n).1 hn]
  · obtain ⟨e, he, hg, ho⟩ := exists_orthonormal_frame_orientation g o he₀ ho₀
    obtain ⟨hus, hu0⟩ := (hη₀ 0).2.2.2
    refine ⟨e, he, u₀, hu₀, hg, ho, hus, hS₀, fun r₀ => ?_⟩
    obtain ⟨r, hr, hpos⟩ := ((eventually_ge_atTop r₀).and
      (Chambers.eventually_forall_mapPerturbation_mem_positiveChamber hb ht hg ho hus hu0 hφ hα
        hαt (hcl he hg ho))).exists
    refine ⟨r, hr, fun ε hε => ?_⟩
    obtain ⟨η', hsame, hsuit, hnear⟩ := Chambers.exists_suitable_sameComponent_near hus hu0
      (fun k => by obtain ⟨μ, η₁, r', -, -, -, h⟩ := hpos k; exact h.2.2.2.1) hε
    refine ⟨η', hsame, ae_of_all _ hnear, hsuit, ?_⟩
    obtain ⟨N, hN, hN'⟩ := TorsionSide.exists_count_eq_of_chamber hb ht ho₀ ho
      (Quotient.exact (hS₀.trans hS₀.symm)) (hη₀ 2) (hp₀ 2) (hsuit 2)
      (Chambers.mem_positiveChamber_of_sameComponent o (hpos 2) (hsame 2))
    exact (hN' n).2 ((hN n).1 hn)

omit [SecondCountableTopology M] in
/-- **A limit invariant is the count in the chamber**, whatever the map. -/
theorem HasStretchedCount.eq_of_isLimitInvariant (h : HasStretchedCount o S t n)
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (hα : IsWindingHom (fun x => (φ x : ℂ)) α) (hαt : 0 < α t)
    (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun x => (φ x : ℂ)) {m : ℤ}
    (hm : IsLimitInvariant g o φ S m) : m = n := by
  obtain ⟨e₀, he₀, u₀, hu₀, η₀, ho₀, hS₀, hp₀, hη₀, hn⟩ := h
  obtain ⟨-, -, -, -, e, he, u, hu, hg, ho, hus, hS, hr⟩ := hm
  obtain ⟨r₁, hr₁, h₁⟩ := hr 1
  obtain ⟨η₁, hsame₁, -, -, -⟩ := h₁ 1 one_pos
  have hcl : ∀ (r : ℝ) (k : ℕ),
      IsLimitInvariant.mapPerturbation g o r (fun x => (φ x : ℂ)) ∈ closedTwoForms he k :=
    fun r k => Chambers.mapPerturbation_mem_closedTwoForms (by linarith)
      (Chambers.mem_restrictedPerturbations_of_sameComponent (hsame₁ k)).1.1 r
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (Chambers.eventually_forall_mapPerturbation_mem_positiveChamber hb ht hg ho hus
      (fun x => hu.2.1 x) hφ hα hαt hcl)
  obtain ⟨r, hrR, h'⟩ := hr R
  obtain ⟨η', hsame, -, hsuit, hn'⟩ := h' 1 one_pos
  obtain ⟨N, hN, hN'⟩ := TorsionSide.exists_count_eq_of_chamber hb ht ho₀ ho
    (Quotient.exact (hS₀.trans hS.symm)) (hη₀ 2) (hp₀ 2) (hsuit 2)
    (Chambers.mem_positiveChamber_of_sameComponent o (hR r hrR 2) (hsame 2))
  rw [(hN' m).1 hn', (hN n).1 hn]

end MengTaubes

end SeibergWitten
