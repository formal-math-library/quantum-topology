/-
Spaces with homogeneous coordinates are smooth manifolds.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Cone
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Manifolds from homogeneous coordinates

A quotient `M` of a compact space has homogeneous coordinates if a vector-valued function without
zeros on that space takes, up to factors, every value, and proportional values exactly at points
with the same image.  The ratios of the coordinates are then charts of `M`, with rational
transition maps.

## Main definitions and results

* `StatementNotions.ratios`: the ratios of the coordinates of a vector to one of them.
* `StatementNotions.exists_chartedSpace_of_coordinates`: the smooth structure.
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace StatementNotions

variable {m : ℕ}

/-- The ratios of the coordinates of a vector to the coordinate `i`. -/
def ratios (i : Fin (m + 1)) (z : Fin (m + 1) → ℂ) : Fin m → ℂ :=
  fun j => z (i.succAbove j) / z i

theorem ratios_smul (i : Fin (m + 1)) {a : ℂ} (ha : a ≠ 0) (z : Fin (m + 1) → ℂ) :
    ratios i (a • z) = ratios i z :=
  funext fun _ => mul_div_mul_left _ _ ha

theorem ratios_insertNth (i : Fin (m + 1)) (w : Fin m → ℂ) :
    ratios i (i.insertNth (α := fun _ => ℂ) 1 w) = w :=
  funext fun j => by simp [ratios]

theorem insertNth_ratios {i : Fin (m + 1)} {z : Fin (m + 1) → ℂ} (hz : z i ≠ 0) :
    i.insertNth (α := fun _ => ℂ) 1 (ratios i z) = (z i)⁻¹ • z := by
  refine (Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩ |> funext
  · simp [hz]
  · simp [ratios, div_eq_inv_mul]

theorem contDiffAt_ratios {i : Fin (m + 1)} {z : Fin (m + 1) → ℂ} (hz : z i ≠ 0) :
    ContDiffAt ℝ ∞ (ratios i) z :=
  contDiffAt_pi.2 fun j => by
    simp only [ratios, div_eq_mul_inv]
    exact (contDiff_apply ℝ ℂ (i.succAbove j)).contDiffAt.mul
      ((contDiff_apply ℝ ℂ i).contDiffAt.inv hz)

theorem contDiff_insertNth (i : Fin (m + 1)) :
    ContDiff ℝ ∞ fun w : Fin m → ℂ => i.insertNth (α := fun _ => ℂ) 1 w := by
  refine contDiff_pi.2 ((Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩)
  · simpa using contDiff_const
  · simpa using contDiff_apply ℝ ℂ j

/-- Only multiples of the vector itself are in the kernel of the differential of the ratios. -/
theorem eq_smul_of_fderiv_ratios_eq_zero {i : Fin (m + 1)} {z u : Fin (m + 1) → ℂ} (hz : z i ≠ 0)
    (hu : fderiv ℝ (ratios i) z u = 0) : u = (u i / z i) • z := by
  have h2 : ∀ j, HasFDerivAt (𝕜 := ℝ) (fun w : Fin (m + 1) → ℂ => ratios i w j)
      ((ContinuousLinearMap.proj j).comp (fderiv ℝ (ratios i) z)) z := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j).hasFDerivAt.comp z
      ((contDiffAt_ratios hz).differentiableAt (by simp)).hasFDerivAt
  refine funext ((Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩)
  · simp [hz]
  · have h3 := (h2 j).mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ)
      i).hasFDerivAt
    have h4 : (fun w : Fin (m + 1) → ℂ => ratios i w j * w i) =ᶠ[𝓝 z]
        fun w => w (i.succAbove j) := by
      filter_upwards [(continuous_apply i).continuousAt.eventually_ne hz] with w hw
      exact div_mul_cancel₀ _ hw
    have h5 := congrArg (fun A : (Fin (m + 1) → ℂ) →L[ℝ] ℂ => A u) ((h3.congr_of_eventuallyEq
      h4.symm).unique (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℂ)
        (i.succAbove j)).hasFDerivAt)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hu, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero,
      ratios] at h5
    rw [Pi.smul_apply, smul_eq_mul, ← h5]
    ring

variable {T M : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace M] {π : T → M}
  {Z : T → Fin (m + 1) → ℂ}

/-- The point with given homogeneous coordinates depends continuously on them. -/
theorem exists_continuousOn_point (hπ : IsOpenQuotientMap π) (hZ : Continuous Z)
    (h0 : ∀ p, Z p ≠ 0) (hsurj : ∀ z, ∃ (a : ℂ) (p : T), z = a • Z p)
    (hinj : ∀ (p q : T) (a : ℂ), Z q = a • Z p → π q = π p) :
    ∃ S : (Fin (m + 1) → ℂ) → M, ContinuousOn S {0}ᶜ ∧ ∀ (a : ℂ) p, a ≠ 0 → S (a • Z p) = π p := by
  choose a p hap using hsurj
  have h1 : ∀ (b : ℂ) q, b ≠ 0 → π (p (b • Z q)) = π q := fun b q hb => by
    refine (hinj _ _ (b⁻¹ * a (b • Z q)) ?_).symm
    rw [mul_smul, ← hap, inv_smul_smul₀ hb]
  refine ⟨π ∘ p, continuousOn_iff_isClosed.2 fun C hC => ⟨(fun q : ℂ × T => q.1 • Z q.2) ''
    (univ ×ˢ (π ⁻¹' C)), FurtherTheory.Faithful.isClosedMap_smul hZ h0 _
      (isClosed_univ.prod (hC.preimage hπ.continuous)), ?_⟩, h1⟩
  ext z
  refine ⟨fun ⟨hz, hz0⟩ => ⟨⟨(a z, p z), ⟨trivial, hz⟩, (hap z).symm⟩, hz0⟩, ?_⟩
  rintro ⟨⟨⟨b, q⟩, ⟨-, hq⟩, rfl⟩, hz0⟩
  refine ⟨?_, hz0⟩
  have hb : b ≠ 0 := fun hb => hz0 (by simp [hb])
  change π (p (b • Z q)) ∈ C
  rwa [h1 b q hb]

/-- **The chart of ratios** to one of the homogeneous coordinates. -/
theorem exists_ratioChart (hπ : IsOpenQuotientMap π) (hZ : Continuous Z)
    (h0 : ∀ p, Z p ≠ 0) (hsurj : ∀ z, ∃ (a : ℂ) (p : T), z = a • Z p)
    (hinj : ∀ (p q : T) (a : ℂ), Z q = a • Z p → π q = π p)
    (hfib : ∀ p q : T, π q = π p → ∃ a : ℂ, Z q = a • Z p) (i : Fin (m + 1)) :
    ∃ e : OpenPartialHomeomorph M (Fin m → ℂ), (∀ p, π p ∈ e.source ↔ Z p i ≠ 0) ∧
      ∀ p, e (π p) = ratios i (Z p) := by
  obtain ⟨S, hS, hSp⟩ := exists_continuousOn_point hπ hZ h0 hsurj hinj
  have hfib' : ∀ p q : T, π q = π p → ∃ a : ℂ, a ≠ 0 ∧ Z q = a • Z p := fun p q h => by
    obtain ⟨a, ha⟩ := hfib p q h
    exact ⟨a, fun h => h0 q (by rw [ha, h, zero_smul]), ha⟩
  let s : M → T := Function.surjInv hπ.surjective
  have hs : ∀ x, π (s x) = x := Function.surjInv_eq hπ.surjective
  have h1 : ∀ p, ratios i (Z (s (π p))) = ratios i (Z p) := fun p => by
    obtain ⟨a, ha, h⟩ := hfib' p _ (hs (π p))
    rw [h, ratios_smul i ha]
  have h2 : ∀ p, Z (s (π p)) i ≠ 0 ↔ Z p i ≠ 0 := fun p => by
    obtain ⟨a, ha, h⟩ := hfib' p _ (hs (π p))
    simp [h, ha]
  have hins : ∀ w : Fin m → ℂ, i.insertNth (α := fun _ => ℂ) 1 w ≠ 0 := fun w h => by
    simpa using congrFun h i
  have h3 : ∀ w : Fin m → ℂ, ∃ p, Z p i ≠ 0 ∧ S (i.insertNth (α := fun _ => ℂ) 1 w) = π p ∧
      ratios i (Z p) = w := fun w => by
    obtain ⟨a, p, h⟩ := hsurj (i.insertNth (α := fun _ => ℂ) 1 w)
    have ha : a ≠ 0 := fun ha => hins w (by rw [h, ha, zero_smul])
    refine ⟨p, fun hp => ?_, by rw [h, hSp a p ha], ?_⟩
    · simpa [hp] using congrFun h i
    · rw [← ratios_smul i ha, ← h, ratios_insertNth]
  let e : OpenPartialHomeomorph M (Fin m → ℂ) :=
    { toFun := fun x => ratios i (Z (s x))
      invFun := fun w => S (i.insertNth (α := fun _ => ℂ) 1 w)
      source := {x | Z (s x) i ≠ 0}
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun w _ => by
        obtain ⟨p, hp, h, -⟩ := h3 w
        rw [h]
        exact (h2 p).2 hp
      left_inv' := fun x hx => by
        rw [insertNth_ratios hx, hSp _ _ (inv_ne_zero hx), hs]
      right_inv' := fun w _ => by
        obtain ⟨p, -, h, h'⟩ := h3 w
        rw [h, h1, h']
      open_source := by
        rw [← hπ.isQuotientMap.isOpen_preimage, show π ⁻¹' {x | Z (s x) i ≠ 0} = {p | Z p i ≠ 0}
          from Set.ext h2]
        exact isOpen_ne_fun ((continuous_apply i).comp hZ) continuous_const
      open_target := isOpen_univ
      continuousOn_toFun := fun x hx => by
        obtain ⟨p, rfl⟩ := hπ.surjective x
        refine (hπ.continuousAt_comp_iff.1 ?_).continuousWithinAt
        rw [show (fun x => ratios i (Z (s x))) ∘ π = ratios i ∘ Z from funext h1]
        exact (contDiffAt_ratios ((h2 p).1 hx)).continuousAt.comp hZ.continuousAt
      continuousOn_invFun := hS.comp (contDiff_insertNth i).continuous.continuousOn
        fun w _ => hins w }
  exact ⟨e, h2, h1⟩

/-- **Homogeneous coordinates give a smooth structure**, whose charts are the ratios. -/
theorem exists_chartedSpace_of_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (Fin m → ℂ) ≃L[ℝ] E) (hπ : IsOpenQuotientMap π) (hZ : Continuous Z)
    (h0 : ∀ p, Z p ≠ 0) (hsurj : ∀ z, ∃ (a : ℂ) (p : T), z = a • Z p)
    (hinj : ∀ (p q : T) (a : ℂ), Z q = a • Z p → π q = π p)
    (hfib : ∀ p q : T, π q = π p → ∃ a : ℂ, Z q = a • Z p) :
    ∃ _ : ChartedSpace E M, IsManifold 𝓘(ℝ, E) ∞ M ∧ ∀ i, ∃ r : M → E,
      (∀ p, r (π p) = L (ratios i (Z p))) ∧
        ∀ p, Z p i ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ r (π p) := by
  choose e hes hee using exists_ratioChart hπ hZ h0 hsurj hinj hfib
  let f : Fin (m + 1) → OpenPartialHomeomorph M E := fun i =>
    (e i).transHomeomorph L.toHomeomorph
  have hcover : ∀ x, ∃ i, x ∈ (f i).source := fun x => by
    obtain ⟨p, rfl⟩ := hπ.surjective x
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 p)
    exact ⟨i, (hes i p).2 hi⟩
  choose c hc using hcover
  let : ChartedSpace E M :=
    { atlas := range f
      chartAt := fun x => f (c x)
      mem_chart_source := hc
      chart_mem_atlas := fun x => mem_range_self _ }
  have hM : IsManifold 𝓘(ℝ, E) ∞ M := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    have key : ∀ w : E, w ∈ ((f i).symm.trans (f j)).source →
        i.insertNth (α := fun _ => ℂ) 1 (L.symm w) j ≠ 0 ∧
          f j ((f i).symm w) = L (ratios j (i.insertNth (α := fun _ => ℂ) 1 (L.symm w))) := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := hw
      obtain ⟨p, hp⟩ := hπ.surjective ((f i).symm w)
      have h1 : Z p i ≠ 0 := (hes i p).1 (by rw [hp]; exact (f i).map_target hw1)
      have h2 : Z p j ≠ 0 := (hes j p).1 (by rw [hp]; exact hw2)
      have h3 : L (ratios i (Z p)) = w := by
        rw [← hee, hp]
        exact (f i).right_inv hw1
      rw [← h3, L.symm_apply_apply, insertNth_ratios h1, h3, ratios_smul _ (inv_ne_zero h1), ← hp]
      exact ⟨by simp [h1, h2], congrArg L (hee j p)⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, range_id, inter_univ, preimage_id]
    intro w hw
    refine ContDiffWithinAt.congr (f := fun w => L (ratios j (i.insertNth (α := fun _ => ℂ) 1
      (L.symm w)))) ?_ (fun w hw => (key w hw).2) (key w hw).2
    exact (L.contDiff.contDiffAt.comp w ((contDiffAt_ratios (key w hw).1).comp w
      ((contDiff_insertNth i).comp L.symm.contDiff).contDiffAt)).contDiffWithinAt
  refine ⟨inferInstance, hM, fun i => ⟨f i, fun p => congrArg L (hee i p), fun p hp => ?_⟩⟩
  have hf : f i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    IsManifold.subset_maximalAtlas (mem_range_self i)
  exact Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (f i)
    (contMDiffOn_of_mem_maximalAtlas hf) (contMDiffOn_symm_of_mem_maximalAtlas hf)
    ((hes i p).2 hp)

end StatementNotions

end
