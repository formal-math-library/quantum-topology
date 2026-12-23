/-
The end function on the decomposed surface and a field along which it increases.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunctionEdges
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Pieces

/-!
# The end function

On the decomposed surface the reciprocal of the end function is a multiple of the sum of the
reciprocal of the boundary function of the manifold and, on either copy of the interior of the
region, the weighted reciprocal of the function of the edges over which that copy has its ends.
It is small near the ends only, and there it increases along the lift of a field of the manifold
that points off the ends.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.exists_endFunctionData`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

/-- On a compact set a continuous function that is positive where a non-negative one vanishes
exceeds a positive constant less a multiple of that one. -/
theorem exists_sub_mul_le {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {h g : X → ℝ} (hh : Continuous h) (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hpos : ∀ x ∈ K, g x = 0 → 0 < h x) :
    ∃ m C : ℝ, 0 < m ∧ 0 ≤ C ∧ ∀ x ∈ K, m - C * g x ≤ h x := by
  have hK0 : IsCompact (K ∩ {x | g x = 0}) :=
    hK.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, g x = 0 → m < h x := by
    obtain ⟨m, hm, hmle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K ∩ {x | g x = 0}, m ≤ h x := by
      rcases (K ∩ {x | g x = 0}).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
      · obtain ⟨x₀, hx₀, hmin⟩ := hK0.exists_isMinOn hne hh.continuousOn
        exact ⟨h x₀, hpos x₀ hx₀.1 hx₀.2, fun x hx => hmin hx⟩
    exact ⟨m / 2, half_pos hm,
      fun x hx hx0 => lt_of_lt_of_le (half_lt_self hm) (hmle x ⟨hx, hx0⟩)⟩
  have hK1 : IsCompact (K ∩ {x | h x ≤ m}) := hK.inter_right (isClosed_le hh continuous_const)
  rcases (K ∩ {x | h x ≤ m}).eq_empty_or_nonempty with he | hne
  · refine ⟨m, 0, hm, le_rfl, fun x hx => ?_⟩
    rw [zero_mul, sub_zero]
    exact le_of_lt (not_le.1 fun hle => (he.subset ⟨hx, hle⟩).elim)
  obtain ⟨x₁, hx₁, hmin⟩ := hK1.exists_isMinOn hne hg.continuousOn
  obtain ⟨x₂, -, hmin'⟩ := hK1.exists_isMinOn hne hh.continuousOn
  have hδ : 0 < g x₁ := lt_of_le_of_ne (hg0 x₁) fun e =>
    (hm' x₁ hx₁.1 e.symm).not_ge hx₁.2
  refine ⟨m, max 0 ((m - h x₂) / g x₁), hm, le_max_left _ _, fun x hx => ?_⟩
  by_cases hle : h x ≤ m
  · have h1 : (m - h x₂) ≤ max 0 ((m - h x₂) / g x₁) * g x := by
      calc m - h x₂ = (m - h x₂) / g x₁ * g x₁ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ max 0 ((m - h x₂) / g x₁) * g x₁ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmin ⟨hx, hle⟩) (le_max_left _ _)
    linarith [show h x₂ ≤ h x from hmin' ⟨hx, hle⟩]
  · exact (sub_le_self m (mul_nonneg (le_max_left _ _) (hg0 x))).trans (not_le.1 hle).le

/-- A reciprocal that dominates a weighted reciprocal is small against the function. -/
theorem weight_mul_le {k u t p : ℝ} (hk : 0 < k) (hu : 0 < u) (hle : t * t / p ≤ u)
    (hp : t ≠ 0 → 0 < p) : k * u⁻¹ * t ^ 2 ≤ k * |p| := by
  by_cases ht : t = 0
  · rw [ht, zero_pow two_ne_zero, mul_zero]; positivity
  · rw [mul_assoc, abs_of_pos (hp ht)]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [div_le_iff₀ (hp ht)] at hle
    rw [inv_mul_eq_div, div_le_iff₀ hu, sq]
    linarith

section Along

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g : M → ℝ} {x : M} {v : TangentSpace I x}

/-- The derivative of a function of a function along a vector. -/
theorem mfderiv_comp_real {h : ℝ → ℝ} {h' : ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hh : HasDerivAt h h' (g x)) :
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (h ∘ g) x v) =
      h' * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) g x v) := by
  have h1 := (hasMFDerivAt_iff_hasFDerivAt.2 hh.hasFDerivAt).comp x hg.hasMFDerivAt
  rw [h1.mfderiv]
  show (show ℝ from mfderiv I 𝓘(ℝ, ℝ) g x v) • h' = _
  exact mul_comm _ _

/-- The derivative of a product along a vector. -/
theorem mfderiv_mul_real {g' : M → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hg' : MDifferentiableAt I 𝓘(ℝ, ℝ) g' x) :
    (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (g * g') x v) =
      g x * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) g' x v) +
        g' x * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) g x v) := by
  rw [(hg.hasMFDerivAt.mul hg'.hasMFDerivAt).mfderiv]
  rfl

end Along

namespace SurfaceCut

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] (C : SurfaceCut S)

/-- The projection is smooth over the reals. -/
theorem contMDiff_proj_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ C.proj := fun z =>
  ⟨(C.contMDiff_proj z).1, ((C.contMDiff_proj z).2.restrict_scalars ℝ).of_le le_top⟩

/-- An immersion of the surface gives one of the decomposed surface. -/
theorem injective_mfderiv_comp_proj {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : S → N} (hf : ContMDiff 𝓘(ℝ, ℂ) J ∞ f)
    (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) J f p)) (z : C.Decomposed) :
    Injective (mfderiv 𝓘(ℝ, ℂ) J (f ∘ C.proj) z) := by
  have key : ∀ {U : TopologicalSpace.Opens S} (l : U → C.Decomposed) (x : U),
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω l → (∀ y, C.proj (l y) = y) →
      Injective (mfderiv 𝓘(ℝ, ℂ) J (f ∘ C.proj) (l x)) := by
    classical
    intro U l x hl hpl
    have hl' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ l := fun y =>
      ⟨(hl y).1, ((hl y).2.restrict_scalars ℝ).of_le le_top⟩
    let r : S → U := fun p => if h : p ∈ U then ⟨p, h⟩ else x
    have hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ r (x : S) := by
      have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ r) (x : S) := by
        refine contMDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [U.isOpen.mem_nhds x.2] with p (hp : p ∈ U)
        simp [r, hp]
      exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 h
    have hval : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : U → S) := contMDiff_subtype_val
    let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → S) x
    let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) l x
    let P : ℂ →L[ℝ] F := mfderiv 𝓘(ℝ, ℂ) J (f ∘ C.proj) (l x)
    let G : ℂ →L[ℝ] F := mfderiv 𝓘(ℝ, ℂ) J f (x : S)
    have hA : Injective A := by
      refine HasLeftInverse.injective
        ⟨(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r (x : S)), fun v => ?_⟩
      have h1 := mfderiv_comp x (hr.mdifferentiableAt (by simp))
        ((hval x).mdifferentiableAt (by simp))
      have h2 : r ∘ Subtype.val = id := funext fun y => by simp [r, y.2]
      rw [h2, mfderiv_id] at h1
      exact (congrArg (fun T : ℂ →L[ℝ] ℂ => T v) h1).symm
    have hPL : ∀ v, P (L v) = G (A v) := fun v => by
      have h1 := mfderiv_comp x (((hf.comp C.contMDiff_proj_real) (l x)).mdifferentiableAt (by simp))
        ((hl' x).mdifferentiableAt (by simp))
      have h2 := mfderiv_comp x ((hf (x : S)).mdifferentiableAt (by simp))
        ((hval x).mdifferentiableAt (by simp))
      rw [show (f ∘ C.proj) ∘ l = f ∘ Subtype.val from funext fun y => congrArg f (hpl y), h2]
        at h1
      exact (congrArg (fun T : ℂ →L[ℝ] F => T v) h1).symm
    have hPLi : Injective (P ∘ L) := fun a b h => hA (hd x (show G (A a) = G (A b) by
      rw [← hPL, ← hPL]; exact h))
    have hL : Surjective L :=
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hPLi.of_comp
    intro a b h
    obtain ⟨a', rfl⟩ := hL a
    obtain ⟨b', rfl⟩ := hL b
    exact congrArg L (hPLi h)
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact key C.liftA x C.contMDiff_liftA C.proj_liftA
  · exact key C.liftB y C.contMDiff_liftB C.proj_liftB

end SurfaceCut

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

/-- A field tangent to the level lifts to the decomposed surface. -/
theorem exists_liftField {W : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hW : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ 3) M))
    (hWt : ∀ x, D.height x = 0 →
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (W x)) = 0) :
    ∃ V : ∀ z : C.Decomposed, TangentSpace 𝓘(ℝ, ℂ) z,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, ℂ) C.Decomposed)) ∧
      ∀ z, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ C.proj) z (V z) =
        W (D.inclusion (C.proj z)) := by
  set κ := D.inclusion ∘ C.proj
  have hκ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ κ := D.contMDiff.comp C.contMDiff_proj_real
  have hκd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) κ z) :=
    C.injective_mfderiv_comp_proj D.contMDiff D.injective_mfderiv
  have hmem : ∀ z, ∃ a, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) κ z a = W (κ z) := fun z => by
    obtain ⟨a, ha⟩ := D.exists_mfderiv_inclusion_eq (p := C.proj z)
      (hWt _ (D.range_inclusion.subset ⟨C.proj z, rfl⟩).2)
    let Q : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.proj z
    let I' : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (C.proj z)
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) κ z = I'.comp Q :=
      mfderiv_comp z ((D.contMDiff _).mdifferentiableAt (by simp))
        ((C.contMDiff_proj_real z).mdifferentiableAt (by simp))
    have hQ : Injective Q := by
      have := hκd z
      rw [h1] at this
      exact Injective.of_comp (f := I') this
    obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective (f := Q.toLinearMap)).1 hQ a
    refine ⟨b, ?_⟩
    rw [h1]
    exact (congrArg I' hb).trans ha
  choose V hV using hmem
  refine ⟨V, fun z => ?_, hV⟩
  rw [Bundle.contMDiffAt_section]
  obtain ⟨π, hπ, hπe⟩ := Manifold.exists_localRetraction hκ (hκd z)
  let re : M → ℝ := fun y => (π y).re
  let im : M → ℝ := fun y => (π y).im
  have hre : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ re (κ z) :=
    Complex.reCLM.contMDiff.contMDiffAt.comp _ hπ
  have him : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ im (κ z) :=
    Complex.imCLM.contMDiff.contMDiffAt.comp _ hπ
  have hpair : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => Complex.equivRealProdCLM.symm
      ((show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) re (κ y) (W (κ y))),
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) im (κ y) (W (κ y))))) z :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt).comp z
      (((Manifold.contMDiffAt_mfderiv_apply hre (hW (κ z))).comp z (hκ z)).prodMk_space
        ((Manifold.contMDiffAt_mfderiv_apply him (hW (κ z))).comp z (hκ z)))
  refine hpair.congr_of_eventuallyEq ?_
  have hπ' : ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) 1 π (κ y) :=
    hκ.continuous.continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1
        (hπ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)))
  filter_upwards [(chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z), hπe.eventually_nhds,
    hπ'] with y hy hey hπy
  have hyb : y ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hsnd : ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z) ⟨y, V y⟩).2 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) z) y (V y) := by
    have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, ℂ)) hy
    exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem (R := ℝ) _ hyb) (V y)).symm.trans
      (congrArg (fun T : ℂ →L[ℝ] ℂ => T (V y)) h1)
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ) π (κ y)
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) z) y =
      P.comp (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) κ y : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    refine Eq.trans ?_
      (mfderiv_comp y (hπy.mdifferentiableAt one_ne_zero) ((hκ y).mdifferentiableAt (by simp)))
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [hey] with y' hy'
    simp only [comp_apply, hy', extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
    rfl
  let w : EuclideanSpace ℝ (Fin 3) := W (κ y)
  have hdy : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) z) y (V y) = P w := by
    rw [hd]
    exact congrArg P (hV y)
  have hcomp : ∀ Λ : ℂ →L[ℝ] ℝ,
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (Λ ∘ π) (κ y) (W (κ y))) = Λ (P w) := fun Λ => by
    rw [(Λ.hasMFDerivAt.comp (κ y) (hπy.mdifferentiableAt one_ne_zero).hasMFDerivAt).mfderiv]
    rfl
  rw [hsnd, hdy, show re = Complex.reCLM ∘ π from rfl, show im = Complex.imCLM ∘ π from rfl,
    hcomp, hcomp]
  exact (Complex.equivRealProdCLM.symm_apply_apply (P w)).symm

/-- The term of one kind of edge grows along the field no slower than a multiple of its
square. -/
theorem IsEdgeWeight.exists_term_bound {E E' : Set D.Surface}
    {W : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hW : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ 3) M))
    {O : Set M} {φ θ : M → ℝ} (h : D.IsEdgeWeight C E E' W O φ θ) :
    ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ x, φ x ≠ 0 →
      m * (θ x * θ x / φ x) ^ 2 - B ≤
        -(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ((θ * θ) * (fun t => t⁻¹) ∘ φ) x (W x)) := by
  let a : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x (W x)
  let b : M → ℝ := fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) θ x (W x)
  have hac : Continuous a := continuous_iff_continuousAt.2 fun x =>
    (Manifold.contMDiffAt_mfderiv_apply (h.contMDiff x) (hW x)).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun x =>
    (Manifold.contMDiffAt_mfderiv_apply (h.contMDiff_weight x) (hW x)).continuousAt
  obtain ⟨a₀, ha₀, haB⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x ∈ tsupport θ, a₀ ≤ a x := by
    rcases (tsupport θ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (isClosed_tsupport θ).isCompact.exists_isMinOn hne hac.continuousOn
      exact ⟨a x₀, h.pos x₀ (h.tsupport_subset hx₀), fun x hx => hmin hx⟩
  obtain ⟨B, hB⟩ := (isCompact_range hbc).isBounded.exists_norm_le
  refine ⟨a₀ / 2, 2 * B ^ 2 / a₀, half_pos ha₀, by positivity, fun x hx => ?_⟩
  have hd1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) θ x :=
    (h.contMDiff_weight x).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) φ x := (h.contMDiff x).mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ((fun t => t⁻¹) ∘ φ) x :=
    (contDiffAt_inv ℝ hx (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero |>.comp x hd2
  rw [mfderiv_mul_real (hd1.hasMFDerivAt.mul hd1.hasMFDerivAt).mdifferentiableAt hd3,
    mfderiv_comp_real hd2 (hasDerivAt_inv hx), mfderiv_mul_real hd1 hd1]
  change a₀ / 2 * (θ x * θ x / φ x) ^ 2 - 2 * B ^ 2 / a₀ ≤
    -(θ x * θ x * (-(φ x ^ 2)⁻¹ * a x) + (φ x)⁻¹ * (θ x * b x + θ x * b x))
  set t := θ x / φ x with ht
  have hgoal : -(θ x * θ x * (-(φ x ^ 2)⁻¹ * a x) + (φ x)⁻¹ * (θ x * b x + θ x * b x)) =
      t ^ 2 * a x - 2 * t * b x := by
    rw [ht]
    field_simp
    ring
  rw [hgoal, show θ x * θ x / φ x = θ x * t by rw [ht]; ring]
  have hb : |b x| ≤ B := (Real.norm_eq_abs _).symm.trans_le (hB _ ⟨x, rfl⟩)
  have hta : a₀ * t ^ 2 ≤ t ^ 2 * a x := by
    by_cases h0 : x ∈ tsupport θ
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (haB x h0) (sq_nonneg t)
    · rw [show t = 0 by rw [ht, image_eq_zero_of_notMem_tsupport h0, zero_div]]
      simp
  have h1 : (θ x * t) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t)
      (pow_le_one₀ (h.mem_Icc x).1 (h.mem_Icc x).2)
  have h2 : 2 * t * b x ≤ a₀ / 2 * t ^ 2 + 2 * B ^ 2 / a₀ := by
    have h3 : b x ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
    have h4 : 0 ≤ (a₀ * t - 2 * b x) ^ 2 / (2 * a₀) := by positivity
    have h5 : 2 * b x ^ 2 / a₀ ≤ 2 * B ^ 2 / a₀ :=
      div_le_div_of_nonneg_right (by linarith) ha₀.le
    have h6 : (a₀ * t - 2 * b x) ^ 2 / (2 * a₀) =
        a₀ / 2 * t ^ 2 - 2 * t * b x + 2 * b x ^ 2 / a₀ := by field_simp; ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (half_pos ha₀).le]

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)
include ha

/-- The edges miss the interior of the region. -/
theorem notMem_interior_of_edge {p : D.Surface} (hp : p ∈ C.edgeA ∪ C.edgeB) :
    p ∉ interior C.region := fun hi => (ha.frontier_eq.superset hp).2 hi

omit ha in
/-- The two copies of the interior of the region are open and disjoint. -/
theorem isOpen_sheets : IsOpen (D.firstSheet C) ∧ IsOpen (D.secondSheet C) ∧
    Disjoint (D.firstSheet C) (D.secondSheet C) := by
  refine ⟨C.gluing.isOpenEmbedding_inl.isOpenMap _
      (isOpen_interior.preimage continuous_subtype_val),
    C.gluing.isOpenEmbedding_inr.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val),
    disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, he⟩
  exact (C.liftA_eq_liftB_iff.1 he.symm).2 (interior_subset hx)

omit ha in
/-- The points of the copies are over the interior of the region. -/
theorem proj_mem_interior {z : C.Decomposed} (hz : z ∈ D.firstSheet C ∨ z ∈ D.secondSheet C) :
    C.proj z ∈ interior C.region := by
  rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [SurfaceCut.proj_liftA]; exact hx
  · rw [SurfaceCut.proj_liftB]; exact hy

omit ha in
/-- A point over the interior of the region is in one of the copies. -/
theorem mem_sheet_of_proj {z : C.Decomposed} (hz : C.proj z ∈ interior C.region) :
    z ∈ D.firstSheet C ∨ z ∈ D.secondSheet C := by
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨x, by rwa [SurfaceCut.proj_liftA] at hz, rfl⟩
  · exact Or.inr ⟨y, by rwa [SurfaceCut.proj_liftB] at hz, rfl⟩

/-- An edge function is positive over the interior of the region, where it tells the sides. -/
theorem weight_pos {E E' : Set D.Surface} (hE : E ⊆ C.edgeA ∪ C.edgeB)
    {W : ∀ x : M, TangentSpace (𝓡∂ 3) x} {O : Set M} {φ θ : M → ℝ}
    (h : D.IsEdgeWeight C E E' W O φ θ) {p : D.Surface} (hp : p ∈ interior C.region)
    (hpO : D.inclusion p ∈ O) : 0 < φ (D.inclusion p) :=
  lt_of_le_of_ne ((h.sign p hpO).2.1 (interior_subset hp)) fun e =>
    ha.notMem_interior_of_edge (hE ((h.sign p hpO).1.2 e.symm)) hp

/-- The lifted weight of one kind of edge is smooth. -/
theorem exists_weightTerm {E E' : Set D.Surface} (hE : E ⊆ C.edgeA ∪ C.edgeB)
    {W : ∀ x : M, TangentSpace (𝓡∂ 3) x} {O : Set M} {φ θ : M → ℝ}
    (h : D.IsEdgeWeight C E E' W O φ θ) {T : Set C.Decomposed} (hT : IsOpen T)
    (hTi : ∀ z ∈ T, C.proj z ∈ interior C.region)
    (hTc : ∀ z, z ∈ closure T → z ∉ T → C.proj z ∈ E') :
    ∃ g : C.Decomposed → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ z, 0 ≤ g z) ∧
      (∀ z ∈ T, g z = θ (D.inclusion (C.proj z)) * θ (D.inclusion (C.proj z)) /
        φ (D.inclusion (C.proj z))) ∧
      ∀ z, (g =ᶠ[𝓝 z] fun _ => 0) ∨ (φ (D.inclusion (C.proj z)) ≠ 0 ∧
        g =ᶠ[𝓝 z] ((θ * θ) * (fun t => t⁻¹) ∘ φ) ∘ D.inclusion ∘ C.proj) := by
  classical
  set κ := D.inclusion ∘ C.proj with hκ_def
  have hκ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ κ := D.contMDiff.comp C.contMDiff_proj_real
  let G : M → ℝ := (θ * θ) * (fun t => t⁻¹) ∘ φ
  let g : C.Decomposed → ℝ := fun z => if z ∈ T then G (κ z) else 0
  have hloc : ∀ z, (g =ᶠ[𝓝 z] fun _ => 0) ∨ (φ (κ z) ≠ 0 ∧ g =ᶠ[𝓝 z] G ∘ κ) := by
    intro z
    by_cases hz : z ∈ T
    · by_cases hs : κ z ∈ tsupport θ
      · refine Or.inr ⟨(ha.weight_pos hE h (hTi z hz) (h.tsupport_subset hs)).ne', ?_⟩
        filter_upwards [hT.mem_nhds hz] with y hy
        simp [g, hy]
      · refine Or.inl ?_
        filter_upwards [hκ.continuous.continuousAt.eventually
          ((isClosed_tsupport θ).isOpen_compl.mem_nhds hs)] with y hy
        simp [g, G, image_eq_zero_of_notMem_tsupport hy]
    refine Or.inl ?_
    by_cases hc : z ∈ closure T
    · have hmem : κ z ∈ closure (D.inclusion '' E') :=
        subset_closure (mem_image_of_mem _ (hTc z hc hz))
      have hs : κ z ∉ tsupport θ := fun hs =>
        disjoint_left.1 h.disjoint (h.tsupport_subset hs) hmem
      filter_upwards [hκ.continuous.continuousAt.eventually
        ((isClosed_tsupport θ).isOpen_compl.mem_nhds hs)] with y hy
      simp [g, G, image_eq_zero_of_notMem_tsupport hy]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
      simp [g, show y ∉ T from fun h' => hy (subset_closure h')]
  refine ⟨g, fun z => ?_, fun z => ?_, fun z hz => ?_, hloc⟩
  · rcases hloc z with h0 | ⟨hne, h0⟩
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ h0
      refine ContMDiffAt.comp z ?_ (hκ z)
      exact ((h.contMDiff_weight _).smul (h.contMDiff_weight _)).smul
        ((contDiffAt_inv ℝ hne).contMDiffAt.comp (κ z) (h.contMDiff _))
  · by_cases hz : z ∈ T
    · simp only [g, hz, if_true, G, Pi.mul_apply, comp_apply]
      by_cases hs : κ z ∈ tsupport θ
      · exact mul_nonneg (mul_self_nonneg _)
          (inv_nonneg.2 (ha.weight_pos hE h (hTi z hz) (h.tsupport_subset hs)).le)
      · simp [image_eq_zero_of_notMem_tsupport hs]
    · simp [g, hz]
  · simp [g, G, hz, hκ_def, div_eq_mul_inv]

/-- The closure of the first copy adds points over the first edges only. -/
theorem proj_mem_edgeA_of_mem_closure {z : C.Decomposed} (hz : z ∈ closure (D.firstSheet C))
    (hn : z ∉ D.firstSheet C) : C.proj z ∈ C.edgeA := by
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hr : (x : D.Surface) ∈ C.region := by
      have := (C.isClosed_region.preimage C.continuous_proj).closure_subset_iff.2
        (fun w hw => show C.proj w ∈ C.region from
          interior_subset (proj_mem_interior (Or.inl hw))) hz
      simpa using this
    have hni : (x : D.Surface) ∉ interior C.region := fun hi => hn ⟨x, hi, rfl⟩
    rw [SurfaceCut.proj_liftA]
    exact (ha.frontier_eq.subset ⟨subset_closure hr, hni⟩).resolve_right x.2
  · obtain ⟨_, ⟨y', rfl⟩, w, hw, hwe⟩ := mem_closure_iff.1 hz (range C.liftB)
      C.gluing.isOpenEmbedding_inr.isOpen_range ⟨y, rfl⟩
    exact absurd (interior_subset hw) (C.liftA_eq_liftB_iff.1 hwe).2

/-- The closure of the second copy adds points over the second edges only. -/
theorem proj_mem_edgeB_of_mem_closure {z : C.Decomposed} (hz : z ∈ closure (D.secondSheet C))
    (hn : z ∉ D.secondSheet C) : C.proj z ∈ C.edgeB := by
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨_, ⟨x', rfl⟩, ⟨w, hw, hwe⟩⟩ := mem_closure_iff.1 hz (range C.liftA)
      C.gluing.isOpenEmbedding_inl.isOpen_range ⟨x, rfl⟩
    obtain ⟨h1, h2⟩ := C.liftA_eq_liftB_iff.1 hwe.symm
    exact absurd (h1 ▸ interior_subset hw) h2
  · have hr : (y : D.Surface) ∈ C.region := by
      have := (C.isClosed_region.preimage C.continuous_proj).closure_subset_iff.2
        (fun w hw => show C.proj w ∈ C.region from
          interior_subset (proj_mem_interior (Or.inr hw))) hz
      simpa using this
    have hni : (y : D.Surface) ∉ interior C.region := fun hi => hn ⟨y, hi, rfl⟩
    rw [SurfaceCut.proj_liftB]
    exact (ha.frontier_eq.subset ⟨subset_closure hr, hni⟩).resolve_left y.2

/-- **The end function.**  A positive smooth function on the decomposed surface that is small
only near the ends, small against the boundary function and, on each copy, against the function
of the edges there, and that increases along the lift of the field at the ends where it is
small. -/
theorem exists_endFunctionData {s : M → ℝ} {W : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s) (hs0 : ∀ x, 0 ≤ s x)
    (hsb : ∀ x, s x = 0 ↔ x ∈ (𝓡∂ 3).boundary M)
    (hW : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡∂ 3) M))
    (hWt : ∀ x, D.height x = 0 →
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x (W x)) = 0)
    (hWs : ∀ x ∈ (𝓡∂ 3).boundary M, D.height x = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s x (W x)))
    {OA OB : Set M} {φA θA φB θB : M → ℝ}
    (hA : D.IsEdgeWeight C C.edgeA C.edgeB W OA φA θA)
    (hB : D.IsEdgeWeight C C.edgeB C.edgeA W OB φB θB) :
    ∃ (ρ : C.Decomposed → ℝ) (V : ∀ z : C.Decomposed, TangentSpace 𝓘(ℝ, ℂ) z) (c k : ℝ),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ z, 0 < ρ z) ∧
      (∀ c, 0 < c → IsCompact {z | c ≤ ρ z}) ∧
      (∀ i, ∀ z ∈ C.lowerLift (range ∘ D.lower) i, 2 < ρ z) ∧
      (∀ i, ∀ z ∈ C.upperLift (range ∘ D.upper) i, 2 < ρ z) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun z => (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, ℂ) C.Decomposed)) ∧
      (∀ z, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ C.proj) z (V z) =
        W (D.inclusion (C.proj z))) ∧
      0 < c ∧ (∀ z, ρ z < 3 → c ≤ (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ρ z (V z))) ∧
      (∀ z, ρ z ≤ k * s (D.inclusion (C.proj z))) ∧
      (∀ z ∈ D.firstSheet C, ρ z * θB (D.inclusion (C.proj z)) ^ 2 ≤
        k * |φB (D.inclusion (C.proj z))|) ∧
      ∀ z ∈ D.secondSheet C, ρ z * θA (D.inclusion (C.proj z)) ^ 2 ≤
        k * |φA (D.inclusion (C.proj z))| := by
  obtain ⟨h1o, h2o, h12⟩ := isOpen_sheets (D := D) (C := C)
  obtain ⟨gB, hgB, hgB0, hgBv, hgBl⟩ := ha.exists_weightTerm subset_union_right hB h1o
    (fun z hz => proj_mem_interior (Or.inl hz))
    (fun z hz hn => ha.proj_mem_edgeA_of_mem_closure hz hn)
  obtain ⟨gA, hgA, hgA0, hgAv, hgAl⟩ := ha.exists_weightTerm subset_union_left hA h2o
    (fun z hz => proj_mem_interior (Or.inr hz))
    (fun z hz hn => ha.proj_mem_edgeB_of_mem_closure hz hn)
  obtain ⟨V, hV, hVW⟩ := exists_liftField (C := C) hW hWt
  set κ := D.inclusion ∘ C.proj with hκ_def
  have hκ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ κ := D.contMDiff.comp C.contMDiff_proj_real
  have hκY : ∀ z, κ z ∈ (𝓡∂ 3).interior M ∧ D.height (κ z) = 0 := fun z =>
    D.range_inclusion.subset ⟨C.proj z, rfl⟩
  have hspos : ∀ z, 0 < s (κ z) := fun z => lt_of_le_of_ne (hs0 _) fun e =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hκY z).1 ((hsb _).1 e.symm)
  let u : C.Decomposed → ℝ := fun z => (s (κ z))⁻¹ + gB z + gA z
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ u :=
    fun z => (((contDiffAt_inv ℝ (hspos z).ne').contMDiffAt.comp z ((hs.comp hκ) z)).add
      (hgB z)).add (hgA z)
  have hu0 : ∀ z, 0 < u z := fun z => by
    have := inv_pos.2 (hspos z)
    simp only [u]
    linarith [hgA0 z, hgB0 z]
  -- the derivative along the lifted field
  let dd : (C.Decomposed → ℝ) → C.Decomposed → ℝ := fun g z =>
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g z (V z)
  have hchain : ∀ (F : M → ℝ) z, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) F (κ z) →
      dd (F ∘ κ) z = (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (κ z) (W (κ z))) := fun F z hF => by
    show (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (F ∘ κ) z) (V z) = _
    rw [mfderiv_comp z hF ((hκ z).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) F (κ z)) (hVW z)
  -- the term of the boundary
  have hY : IsCompact {x | D.height x = 0} :=
    (isClosed_eq D.isGradientLike.2.1.continuous continuous_const).isCompact
  obtain ⟨m₀, C₀, hm₀, hC₀, hm₀'⟩ := exists_sub_mul_le hY
    (h := fun x => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) s x (W x))) (g := fun x => s x ^ 2)
    (continuous_iff_continuousAt.2 fun x =>
      (Manifold.contMDiffAt_mfderiv_apply (hs x) (hW x)).continuousAt)
    (hs.continuous.pow 2) (fun x => sq_nonneg _)
    fun x hx h0 => hWs x ((hsb x).1 (pow_eq_zero_iff two_ne_zero |>.1 h0)) hx
  have hsterm : ∀ z, m₀ * (s (κ z))⁻¹ ^ 2 - C₀ ≤ -dd (fun z => (s (κ z))⁻¹) z := fun z => by
    have h1 : dd (((fun t => t⁻¹) ∘ s) ∘ κ) z = _ := hchain _ z
      (((contDiffAt_inv ℝ (hspos z).ne' (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero).comp
        (κ z) ((hs _).mdifferentiableAt (by simp)))
    rw [mfderiv_comp_real ((hs (κ z)).mdifferentiableAt (by simp))
      (hasDerivAt_inv (hspos z).ne')] at h1
    rw [show (fun z => (s (κ z))⁻¹) = ((fun t => t⁻¹) ∘ s) ∘ κ from rfl, h1, inv_pow,
      ← neg_mul, neg_neg]
    have h2 := mul_le_mul_of_nonneg_left (hm₀' _ (hκY z).2)
      (inv_nonneg.2 (sq_nonneg (s (κ z))))
    rw [mul_sub, ← mul_assoc, mul_comm _ C₀, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 (hspos z).ne'), mul_one] at h2
    linarith [mul_comm m₀ (s (κ z) ^ 2)⁻¹]
  -- the terms of the edges
  have hterm : ∀ {φ θ : M → ℝ} {g : C.Decomposed → ℝ},
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ → ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ θ →
      (∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ x, φ x ≠ 0 → m * (θ x * θ x / φ x) ^ 2 - B ≤
        -(show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ((θ * θ) * (fun t => t⁻¹) ∘ φ) x (W x))) →
      (∀ z, (g =ᶠ[𝓝 z] fun _ => 0) ∨ (φ (κ z) ≠ 0 ∧
        g =ᶠ[𝓝 z] ((θ * θ) * (fun t => t⁻¹) ∘ φ) ∘ κ)) →
      ∃ m B : ℝ, 0 < m ∧ 0 ≤ B ∧ ∀ z, m * g z ^ 2 - B ≤ -dd g z := by
    rintro φ θ g hφ hθ ⟨m, B, hm, hB, hmB⟩ hl
    refine ⟨m, B, hm, hB, fun z => ?_⟩
    rcases hl z with h0 | ⟨hne, h0⟩
    · have h1 : dd g z = 0 := by
        show (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g z) (V z) = 0
        rw [h0.mfderiv_eq, mfderiv_const]
        rfl
      rw [h1, h0.eq_of_nhds]
      simpa using hB
    · have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ((θ * θ) * (fun t => t⁻¹) ∘ φ) (κ z) :=
        (((hθ _).smul (hθ _)).smul
          ((contDiffAt_inv ℝ hne).contMDiffAt.comp (κ z) (hφ _))).mdifferentiableAt (by simp)
      have h1 : dd g z =
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ((θ * θ) * (fun t => t⁻¹) ∘ φ) (κ z) (W (κ z))) := by
        rw [← hchain _ z hd]
        show (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g z) (V z) = _
        rw [h0.mfderiv_eq]
        rfl
      rw [h1, h0.eq_of_nhds]
      simpa [div_eq_mul_inv] using hmB _ hne
  obtain ⟨m₁, B₁, hm₁, hB₁, hm₁'⟩ :=
    hterm hB.contMDiff hB.contMDiff_weight (hB.exists_term_bound hW) hgBl
  obtain ⟨m₂, B₂, hm₂, hB₂, hm₂'⟩ :=
    hterm hA.contMDiff hA.contMDiff_weight (hA.exists_term_bound hW) hgAl
  set m := min m₀ (min m₁ m₂) / 3 with hm_def
  have hm : 0 < m := div_pos (lt_min hm₀ (lt_min hm₁ hm₂)) three_pos
  set B := C₀ + B₁ + B₂
  have hdu : ∀ z, m * u z ^ 2 - B ≤ -dd u z := fun z => by
    have hd0 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (s (κ z))⁻¹) z :=
      ((contDiffAt_inv ℝ (hspos z).ne').contMDiffAt.comp z
        ((hs.comp hκ) z)).mdifferentiableAt (by simp)
    have h2 := ((hd0.hasMFDerivAt.add ((hgB z).mdifferentiableAt (by simp)).hasMFDerivAt).add
      ((hgA z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h3 : dd u z = dd (fun z => (s (κ z))⁻¹) z + dd gB z + dd gA z := by
      show (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) u z) (V z) = _
      rw [show u = ((fun z => (s (κ z))⁻¹) + gB) + gA from rfl, h2]
      rfl
    set a := (s (κ z))⁻¹
    have h4 : u z ^ 2 ≤ 3 * (a ^ 2 + gB z ^ 2 + gA z ^ 2) := by
      show (a + gB z + gA z) ^ 2 ≤ _
      nlinarith [sq_nonneg (a - gB z), sq_nonneg (a - gA z), sq_nonneg (gB z - gA z)]
    have hl0 : 3 * m * a ^ 2 ≤ m₀ * a ^ 2 := mul_le_mul_of_nonneg_right
      (by linarith [min_le_left m₀ (min m₁ m₂)]) (sq_nonneg a)
    have hl1 : 3 * m * gB z ^ 2 ≤ m₁ * gB z ^ 2 := mul_le_mul_of_nonneg_right
      (by linarith [min_le_right m₀ (min m₁ m₂), min_le_left m₁ m₂]) (sq_nonneg _)
    have hl2 : 3 * m * gA z ^ 2 ≤ m₂ * gA z ^ 2 := mul_le_mul_of_nonneg_right
      (by linarith [min_le_right m₀ (min m₁ m₂), min_le_right m₁ m₂]) (sq_nonneg _)
    rw [h3]
    nlinarith [hsterm z, hm₁' z, hm₂' z, mul_le_mul_of_nonneg_left h4 hm.le]
  -- the circles
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ i : Fin D.size, ∀ z ∈
      C.lowerLift (range ∘ D.lower) i ∪ C.upperLift (range ∘ D.upper) i, u z ≤ U := by
    have hcpt : IsCompact (⋃ i, C.lowerLift (range ∘ D.lower) i ∪
        C.upperLift (range ∘ D.upper) i) := by
      refine isCompact_iUnion fun i => IsCompact.union ?_ ?_
      · refine IsCompact.image (Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
          C.gluing.continuous_inl
        rw [image_preimage_eq_of_subset]
        · exact isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous
        · exact fun x hx => ⟨⟨x, disjoint_left.1 (ha.disjoint_lower i) hx⟩, rfl⟩
      · refine IsCompact.image (Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
          C.gluing.continuous_inr
        rw [image_preimage_eq_of_subset]
        · exact isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous
        · exact fun x hx => ⟨⟨x, disjoint_left.1 (ha.disjoint_upper i) hx⟩, rfl⟩
    obtain ⟨U, hU⟩ := hcpt.bddAbove_image hu.continuous.continuousOn
    exact ⟨U, fun i z hz => hU (mem_image_of_mem u (mem_iUnion.2 ⟨i, hz⟩))⟩
  -- the scale
  set k := 3 * (2 * B / m + 1) + 2 * |U| + 1
  have hB0 : 0 ≤ B := by positivity
  have hk : 0 < k := by positivity
  let ρ : C.Decomposed → ℝ := fun z => k * (u z)⁻¹
  have hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ := fun z =>
    (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := k)).smul ((contDiffAt_inv ℝ (hu0 z).ne').contMDiffAt.comp z (hu z))
  have hρd : ∀ z, dd ρ z = k * ((-(u z ^ 2)⁻¹) * dd u z) := fun z => by
    have h1 := mfderiv_comp_real (v := V z) ((hu z).mdifferentiableAt (by simp))
      (((hasDerivAt_inv (hu0 z).ne')).const_mul k)
    exact h1.trans (mul_assoc _ _ _)
  refine ⟨ρ, V, k * (m / 2), k, hρ, fun z => mul_pos hk (inv_pos.2 (hu0 z)), ?_, ?_, ?_, hV,
    hVW, mul_pos hk (half_pos hm), fun z hz => ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · -- superlevel sets are compact
    intro c hc
    set N := k / c
    have hN : ∀ z, c ≤ ρ z → u z ≤ N := fun z hz => by
      rw [le_div_iff₀ hc, mul_comm]
      exact (le_mul_inv_iff₀ (hu0 z)).1 hz
    set ZK : Set D.Surface := D.inclusion ⁻¹' {x | 1 ≤ N * s x}
    have hZK : IsCompact ZK := by
      refine D.isEmbedding.isCompact_iff.2 ?_
      have hz : D.inclusion '' ZK = {x | D.height x = 0} ∩ {x | 1 ≤ N * s x} := by
        ext x
        refine ⟨?_, fun ⟨hx, hx'⟩ => ?_⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(D.range_inclusion.subset ⟨p, rfl⟩).2, hp⟩
        · have hint : x ∈ (𝓡∂ 3).interior M := by
            refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
            change (1 : ℝ) ≤ N * s x at hx'
            rw [(hsb x).2 hb, mul_zero] at hx'
            norm_num at hx'
          obtain ⟨p, rfl⟩ := D.range_inclusion.superset ⟨hint, hx⟩
          exact ⟨p, hx', rfl⟩
      rw [hz]
      exact hY.inter_right (isClosed_le continuous_const (continuous_const.mul hs.continuous))
    have hιc := D.contMDiff.continuous
    set K1 : Set D.Surface := ZK ∩ (C.region ∩
      {p | θB (D.inclusion p) * θB (D.inclusion p) ≤ N * |φB (D.inclusion p)|})
    set K2 : Set D.Surface := ZK ∩ (C.region ∩
      {p | θA (D.inclusion p) * θA (D.inclusion p) ≤ N * |φA (D.inclusion p)|})
    set K3 : Set D.Surface := ZK ∩ ((interior C.region)ᶜ ∩ {p | θA (D.inclusion p) ≤ 1 / 2})
    set K4 : Set D.Surface := ZK ∩ ((interior C.region)ᶜ ∩ {p | 1 / 2 ≤ θA (D.inclusion p)})
    have hθB := hB.contMDiff_weight.continuous.comp hιc
    have hθA := hA.contMDiff_weight.continuous.comp hιc
    have hK1 : IsCompact K1 := hZK.inter_right (C.isClosed_region.inter
      (isClosed_le (hθB.mul hθB) (continuous_const.mul (hB.contMDiff.continuous.comp hιc).abs)))
    have hK2 : IsCompact K2 := hZK.inter_right (C.isClosed_region.inter
      (isClosed_le (hθA.mul hθA) (continuous_const.mul (hA.contMDiff.continuous.comp hιc).abs)))
    have hK3 : IsCompact K3 :=
      hZK.inter_right (isOpen_interior.isClosed_compl.inter (isClosed_le hθA continuous_const))
    have hK4 : IsCompact K4 :=
      hZK.inter_right (isOpen_interior.isClosed_compl.inter (isClosed_le continuous_const hθA))
    have h1 : ∀ p ∈ K1, p ∉ C.edgeB := fun p hp hpB => by
      have hcl := subset_closure (mem_image_of_mem D.inclusion hpB)
      have := hp.2.2
      rw [mem_ofPred_eq, hB.eq_one _ hcl, hB.eq_zero _ hcl, abs_zero] at this
      norm_num at this
    have h2 : ∀ p ∈ K2, p ∉ C.edgeA := fun p hp hpA => by
      have hcl := subset_closure (mem_image_of_mem D.inclusion hpA)
      have := hp.2.2
      rw [mem_ofPred_eq, hA.eq_one _ hcl, hA.eq_zero _ hcl, abs_zero] at this
      norm_num at this
    have h3 : ∀ p ∈ K3, p ∉ C.edgeA := fun p hp hpA => by
      have := hp.2.2
      rw [mem_ofPred_eq, hA.eq_one _ (subset_closure (mem_image_of_mem D.inclusion hpA))] at this
      norm_num at this
    have h4 : ∀ p ∈ K4, p ∉ C.edgeB := fun p hp hpB => by
      have := hp.2.2
      rw [mem_ofPred_eq, image_eq_zero_of_notMem_tsupport (fun hs => disjoint_left.1 hA.disjoint
        (hA.tsupport_subset hs) (subset_closure (mem_image_of_mem D.inclusion hpB)))] at this
      norm_num at this
    have hA' : ∀ {K : Set D.Surface}, IsCompact K → (∀ p ∈ K, p ∉ C.edgeB) →
        IsCompact (C.liftA '' (Subtype.val ⁻¹' K)) := fun hK hKB => by
      refine (Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_).image C.gluing.continuous_inl
      rw [image_preimage_eq_of_subset]
      exacts [hK, fun x hx => ⟨⟨x, hKB x hx⟩, rfl⟩]
    have hB' : ∀ {K : Set D.Surface}, IsCompact K → (∀ p ∈ K, p ∉ C.edgeA) →
        IsCompact (C.liftB '' (Subtype.val ⁻¹' K)) := fun hK hKA => by
      refine (Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_).image C.gluing.continuous_inr
      rw [image_preimage_eq_of_subset]
      exacts [hK, fun x hx => ⟨⟨x, hKA x hx⟩, rfl⟩]
    refine ((hA' hK1 h1).union ((hB' hK2 h2).union ((hB' hK3 h3).union
      (hA' hK4 h4)))).of_isClosed_subset (isClosed_le continuous_const hρ.continuous)
      fun z hz => ?_
    have hzN := hN z hz
    have hinv : (s (κ z))⁻¹ ≤ N := by
      have : (s (κ z))⁻¹ + gB z + gA z ≤ N := hzN
      linarith [hgA0 z, hgB0 z]
    have hsum : gB z ≤ N ∧ gA z ≤ N := by
      have : (s (κ z))⁻¹ + gB z + gA z ≤ N := hzN
      constructor <;> linarith [hgA0 z, hgB0 z, inv_pos.2 (hspos z)]
    have hZ : C.proj z ∈ ZK := (inv_le_iff_one_le_mul₀ (hspos z)).1 hinv
    have hterm' : ∀ {x : M} {φ θ : M → ℝ} {N : ℝ}, 0 ≤ N → θ x * θ x / φ x ≤ N →
        (φ x = 0 → θ x = 0) → (θ x ≠ 0 → 0 ≤ φ x) → θ x * θ x ≤ N * |φ x| :=
      fun {x φ θ N} hN0 hle hz0 hnn => by
        by_cases ht : θ x = 0
        · rw [ht, zero_mul]; positivity
        · rw [abs_of_nonneg (hnn ht)]
          exact (div_le_iff₀ (lt_of_le_of_ne (hnn ht) fun e => ht (hz0 e.symm))).1 hle
    have hN0 : (0 : ℝ) ≤ N := div_nonneg hk.le hc.le
    by_cases hi : C.proj z ∈ interior C.region
    · rcases mem_sheet_of_proj hi with h | h
      · refine Or.inl ?_
        have hg := hsum.1
        rw [hgBv z h] at hg
        have hin := hterm' (x := κ z) hN0 hg
          (fun e => by_contra fun ht => (ha.weight_pos subset_union_right hB hi
            (hB.tsupport_subset (subset_tsupport _ ht))).ne' e)
          fun ht => (ha.weight_pos subset_union_right hB hi
            (hB.tsupport_subset (subset_tsupport _ ht))).le
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨x, ⟨by simpa using hZ, interior_subset hx,
          by simpa [hκ_def] using hin⟩, rfl⟩
      · refine Or.inr (Or.inl ?_)
        have hg := hsum.2
        rw [hgAv z h] at hg
        have hin := hterm' (x := κ z) hN0 hg
          (fun e => by_contra fun ht => (ha.weight_pos subset_union_left hA hi
            (hA.tsupport_subset (subset_tsupport _ ht))).ne' e)
          fun ht => (ha.weight_pos subset_union_left hA hi
            (hA.tsupport_subset (subset_tsupport _ ht))).le
        obtain ⟨x, hx, rfl⟩ := h
        exact ⟨x, ⟨by simpa using hZ, interior_subset hx,
          by simpa [hκ_def] using hin⟩, rfl⟩
    · rcases le_total (θA (κ z)) (1 / 2) with ht | ht
      · refine Or.inr (Or.inr (Or.inl ?_))
        have hp : C.proj z ∈ K3 := ⟨hZ, hi, ht⟩
        obtain ⟨w, hw, huniq⟩ := C.existsUnique_proj_eq hi
        refine ⟨⟨C.proj z, h3 _ hp⟩, hp, ?_⟩
        exact (huniq _ (C.proj_liftB _)).trans (huniq z rfl).symm
      · refine Or.inr (Or.inr (Or.inr ?_))
        have hp : C.proj z ∈ K4 := ⟨hZ, hi, ht⟩
        obtain ⟨w, hw, huniq⟩ := C.existsUnique_proj_eq hi
        refine ⟨⟨C.proj z, h4 _ hp⟩, hp, ?_⟩
        exact (huniq _ (C.proj_liftA _)).trans (huniq z rfl).symm
  · intro i z hz
    show 2 < k * (u z)⁻¹
    rw [← div_eq_mul_inv, lt_div_iff₀ (hu0 z)]
    linarith [hU i z (Or.inl hz), le_abs_self U, div_nonneg (mul_nonneg two_pos.le hB0) hm.le]
  · intro i z hz
    show 2 < k * (u z)⁻¹
    rw [← div_eq_mul_inv, lt_div_iff₀ (hu0 z)]
    linarith [hU i z (Or.inr hz), le_abs_self U, div_nonneg (mul_nonneg two_pos.le hB0) hm.le]
  · -- the derivative where the function is small
    change k * (u z)⁻¹ < 3 at hz
    rw [← div_eq_mul_inv, div_lt_iff₀ (hu0 z)] at hz
    have hu1 : 2 * B / m + 1 < u z := by linarith [abs_nonneg U]
    have hq : 0 ≤ 2 * B / m := by positivity
    have hu2 : 2 * B / m ≤ u z ^ 2 := by nlinarith
    have hu3 : B ≤ m / 2 * u z ^ 2 := by
      rw [div_le_iff₀ hm] at hu2
      linarith
    show k * (m / 2) ≤ dd ρ z
    rw [hρd]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [neg_mul, ← mul_neg, inv_mul_eq_div, le_div_iff₀ (pow_pos (hu0 z) 2)]
    linarith [hdu z]
  · show k * (u z)⁻¹ ≤ k * s (κ z)
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have : (s (κ z))⁻¹ ≤ u z := by simp only [u]; linarith [hgA0 z, hgB0 z]
    exact (inv_anti₀ (inv_pos.2 (hspos z)) this).trans (inv_inv (s (κ z))).le
  · have hg : gB z ≤ u z := by simp only [u]; linarith [hgA0 z, inv_pos.2 (hspos z)]
    rw [hgBv z hz] at hg
    exact weight_mul_le hk (hu0 z) hg
      (fun ht => (ha.weight_pos subset_union_right hB (proj_mem_interior (Or.inl hz))
        (hB.tsupport_subset (subset_tsupport _ ht))))
  · have hg : gA z ≤ u z := by simp only [u]; linarith [hgB0 z, inv_pos.2 (hspos z)]
    rw [hgAv z hz] at hg
    exact weight_mul_le hk (hu0 z) hg
      (fun ht => (ha.weight_pos subset_union_left hA (proj_mem_interior (Or.inr hz))
        (hA.tsupport_subset (subset_tsupport _ ht))))

end IsAdaptedTo

end BalancedDiagram

end Sutured
