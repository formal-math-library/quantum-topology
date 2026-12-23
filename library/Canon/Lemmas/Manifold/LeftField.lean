/-
Smooth fields to the left of compact curves on oriented surfaces.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields

/-!
# Fields to the left of a curve

Let a compact space be mapped injectively to an oriented surface, with a continuous choice of
non-zero tangent vectors at the points of the image. The surface has a smooth vector field that is
to the left of all of them.

## Main results

* `Manifold.exists_field_isPositiveFrame`: the field.
-/

open Set Function Filter Module Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {b : Basis (Fin 2) ℝ E} {hE : finrank ℝ E = 2} {o : Orientation I F}
  {A : Type*} [TopologicalSpace A]

/-- **Positive frames persist along a map**: vectors at the points of a continuous map that vary
continuously and form a positive frame at one parameter do so near it. -/
theorem IsPositiveFrame.eventually_comp {f : A → F} {u v : (p : A) → TangentSpace I (f p)}
    {p₀ : A}
    (hu : ContinuousAt (fun p => (⟨f p, u p⟩ : TangentBundle I F)) p₀)
    (hv : ContinuousAt (fun p => (⟨f p, v p⟩ : TangentBundle I F)) p₀)
    (h : IsPositiveFrame b hE o (f p₀) (u p₀) (v p₀)) :
    ∀ᶠ p in 𝓝 p₀, IsPositiveFrame b hE o (f p) (u p) (v p) := by
  set ω₀ := (b.reindex (finCongr hE.symm)).orientation
  set x₀ := f p₀ with hx₀
  have hf : ContinuousAt f p₀ := (FiberBundle.continuousAt_totalSpace (F := E) _).1 hu |>.1
  have hcu : ContinuousAt (fun p => (tangentCoordChange I (f p) x₀ (f p) (u p) : E)) p₀ :=
    ((FiberBundle.continuousAt_totalSpace (F := E) _).1 hu).2
  have hcv : ContinuousAt (fun p => (tangentCoordChange I (f p) x₀ (f p) (v p) : E)) p₀ :=
    ((FiberBundle.continuousAt_totalSpace (F := E) _).1 hv).2
  let D : A → ℝ := fun p => b.det ![(tangentCoordChange I (f p) x₀ (f p) (u p) : E),
    (tangentCoordChange I (f p) x₀ (f p) (v p) : E)]
  have hD : ContinuousAt D p₀ := by
    refine (continuous_basis_det b).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [hcu, hcv]
  have hpos : 0 < o.sign ω₀ x₀ * D p₀ := by
    have e : ∀ w : E, (tangentCoordChange I x₀ x₀ x₀ w : E) = w := fun w =>
      tangentCoordChange_self (mem_extChartAt_source x₀)
    rw [show D p₀ = b.det ![(u p₀ : E), v p₀] from
      congrArg₂ (fun w w' : E => b.det ![w, w']) (e (u p₀)) (e (v p₀))]
    exact h
  filter_upwards [(continuousAt_const.mul hD).eventually (lt_mem_nhds hpos),
    hf.eventually (o.eventually_sign_mul_det_pos ω₀ x₀)] with p h1 h2
  have hmap : D p = (tangentCoordChange I (f p) x₀ (f p)).det * b.det ![(u p : E), v p] :=
    det_pair_map b ((tangentCoordChange I (f p) x₀ (f p) : E →L[ℝ] E) : E →ₗ[ℝ] E) (u p) (v p)
  replace h1 : 0 < o.sign ω₀ x₀ * D p := h1
  rw [hmap] at h1
  show 0 < o.sign ω₀ (f p) * b.det ![(u p : E), v p]
  by_contra hn
  have h3 := mul_pos h2 h1
  have h4 := mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg (o.sign ω₀ x₀ * (tangentCoordChange I (f p) x₀ (f p)).det)) (not_lt.1 hn)
  refine lt_irrefl _ ((h3.trans_eq ?_).trans_le h4)
  ring

/-- **A field to the left of a curve.** Non-zero tangent vectors of an oriented surface that vary
continuously with a point of a compact space, at different points of the surface, have a smooth
vector field of the surface to their left. -/
theorem exists_field_isPositiveFrame [T2Space F] [SigmaCompactSpace F] [CompactSpace A] {f : A → F}
    {u : (p : A) → TangentSpace I (f p)}
    (hu : Continuous fun p => (⟨f p, u p⟩ : TangentBundle I F)) (hf : Injective f)
    (hne : ∀ p, u p ≠ 0) :
    ∃ V : (x : F) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I F)) ∧
      ∀ p, IsPositiveFrame b hE o (f p) (u p) (V (f p)) := by
  have hfc : Continuous f := (FiberBundle.continuous_proj E (TangentSpace I : F → Type _)).comp hu
  let t : (x : F) → Set (TangentSpace I x) := fun x =>
    {v | ∀ p, f p = x → IsPositiveFrame b hE o x (u p) v}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv v' hv' c c' hc hc' hcc p hp =>
    convex_setOf_isPositiveFrame (hE := hE) x (u p) (hv p hp) (hv' p hp) hc hc' hcc
  suffices hloc : ∀ x₀ : F, ∃ U ∈ 𝓝 x₀, ∃ s : (x : F) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I F)) U ∧
        ∀ y ∈ U, s y ∈ t y by
    obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
      (n := ⊤) t ht hloc
    exact ⟨fun x => V x, V.contMDiff, fun p => hV (f p) p rfl⟩
  intro x₀
  set e := trivializationAt E (TangentSpace I : F → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hs : ∀ c : E, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, e.symm x c⟩ : TangentBundle I F)) e.baseSet := fun c => by
    rw [e.contMDiffOn_section_baseSet_iff]
    exact (contMDiffOn_const (c := c)).congr fun x hx => by simp [hx]
  -- a vector on the left of the one at the point
  obtain ⟨c, hc⟩ : ∃ c : E, ∀ p, f p = x₀ → IsPositiveFrame b hE o x₀ (u p) (e.symm x₀ c) := by
    by_cases h : ∃ p, f p = x₀
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨v, hv⟩ := exists_det_pair_ne_zero b (hne p)
      obtain ⟨w, hw⟩ : ∃ w : TangentSpace I (f p), IsPositiveFrame b hE o (f p) (u p) w :=
        (exists_isPositiveFrame_smul hv).imp' _ fun _ h => h
      refine ⟨(e ⟨f p, w⟩).2, fun q hq => ?_⟩
      obtain rfl := hf hq
      rwa [e.symm_apply_apply_mk hx₀]
    · exact ⟨0, fun p hp => (h ⟨p, hp⟩).elim⟩
  refine ⟨_, inter_mem (e.open_baseSet.mem_nhds hx₀) (hfc.isClosedMap.eventually_nhds_fiber
    (p := fun p => IsPositiveFrame b hE o (f p) (u p) (e.symm (f p) c)) x₀ fun p hp => ?_),
    fun x => e.symm x c, (hs c).mono inter_subset_left, fun y hy p hp => ?_⟩
  · obtain rfl : f p = x₀ := hp
    exact IsPositiveFrame.eventually_comp hu.continuousAt
      ((((hs c).continuousOn _ hx₀).continuousAt (e.open_baseSet.mem_nhds hx₀)).comp
        hfc.continuousAt) (hc p rfl)
  · subst hp
    exact hy.2 p rfl

end Manifold
