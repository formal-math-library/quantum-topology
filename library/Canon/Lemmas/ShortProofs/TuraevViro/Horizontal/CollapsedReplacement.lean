/-
A part of a surface pushed into the cylinder over the surface.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedWhisker
import Canon.Lemmas.Virtual.ThickenedBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Replacing a part at the end of a cylinder

A surface `S` embedded in a surface `A`, orientedly at its interior points, cuts the collapsed
cylinder over `A` into two: the points of height at most `ρ` form a collapsed cylinder over `A`
and those above the part a collapsed cylinder over `S`, for any smooth height `ρ` that is `1`
exactly off the interior of the part.  So a triangulated cylinder over the part changes its
triangulation at the end of a triangulated cylinder over `A`, whatever the boundary of `A` is.

## Main results

* `preservesAt_fibrewiseAffine`: increasing affine maps along the fibres keep orientations.
* `exists_collapsed_replacement_maps`: the decomposition.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

/-- A jointly `C¹` family of maps whose differentials at a point are all bijective preserves
orientation there for every value of the parameter as soon as it does so for one value. -/
private theorem preservesAt_of_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {o o' : Manifold.Orientation I M} {f : ℝ → M → M} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (uncurry f) (t, x₀))
    (hbij : ∀ t, Bijective (mfderiv I I (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have key : ∀ s, ∀ᶠ t in 𝓝 s,
      (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f s) x₀) := fun s => by
    have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) s) s :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) (hf s) contMDiffAt_const
        le_rfl).continuousAt
    have hc : ContinuousAt (fun t : ℝ => f t x₀) s := by
      have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) s := by fun_prop
      exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
        (hf s).continuousAt h1
    have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
    have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
    have hfx₀ : f s x₀ ∈ (chartAt H (f s x₀)).source := mem_chart_source H (f s x₀)
    have hD₀ : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) s s = mfderiv I I (f s) x₀ := by
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) (x₀ := s) (x := s) hx₀ hfx₀
      refine key.trans ?_
      ext v
      have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h2 : ∀ u, tangentCoordChange I (f s x₀) (f s x₀) (f s x₀) u = u := fun u =>
        tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
      exact (h2 _).trans (congrArg (mfderiv I I (f s) x₀) h1)
    let G : ℝ → E →L[ℝ] E := inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I (f t) x₀) s
    let L : ℝ → E →L[ℝ] E := fun t => mfderiv I I (f t) x₀
    have hG : ContinuousAt G s := hD
    have hGs : G s = L s := hD₀
    let e : ℝ → E ≃ₗ[ℝ] E := fun t => LinearEquiv.ofBijective (L t).toLinearMap (hbij t)
    let C : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e s).symm.toLinearMap
    have hC₀ : Continuous fun T : E →L[ℝ] E => C.comp T := by
      first
        | exact continuous_const.clm_comp continuous_id
        | fun_prop
    have hC : Continuous fun T : E →L[ℝ] E => (C.comp T).det :=
      ContinuousLinearMap.continuous_det.comp hC₀
    have hid : C.comp (G s) = ContinuousLinearMap.id ℝ E := by
      rw [hGs]
      exact ContinuousLinearMap.ext fun v => (e s).symm_apply_apply v
    have hone : 0 < (C.comp (G s)).det := by
      rw [hid]
      have h1 : 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) := by
        rw [LinearMap.det_id]
        exact one_pos
      exact h1
    have hnhds : ∀ᶠ T in 𝓝 (G s), 0 < (C.comp T).det :=
      (isOpen_lt continuous_const hC).mem_nhds hone
    have h3 : ∀ᶠ t in 𝓝 s, 0 < (C.comp (G t)).det := hG.eventually hnhds
    have h5 : ∀ᶠ t in 𝓝 s, f t x₀ ∈ (chartAt H (f s x₀)).source :=
      hc.eventually ((chartAt H (f s x₀)).open_source.mem_nhds hfx₀)
    have h7 := hc.eventually (o'.locally_const (f s x₀))
    filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
    obtain ⟨B, hB, hBo⟩ := ht7
    have hBt : ∀ v, G t v = B (L t v) := by
      intro v
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I (f t) x₀) (x₀ := s) (x := t) hx₀ ht5
      have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
      have h9 : inTangentCoordinates I I (fun _ : ℝ => x₀) (fun t => f t x₀)
          (fun t => mfderiv I I (f t) x₀) s t v =
          tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
            (mfderiv I I (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
        congrArg (fun L : E →L[ℝ] E => L v) key
      have h10 := congrArg (fun u => tangentCoordChange I (f t x₀) (f s x₀) (f t x₀)
        (mfderiv I I (f t) x₀ u)) h8
      exact h9.trans (h10.trans (hB (mfderiv I I (f t) x₀ v)).symm)
    let A : E ≃ₗ[ℝ] E := (e t).trans (B.trans (e s).symm)
    have hA : ∀ v, A v = (e s).symm (G t v) := fun v => by
      have h := congrArg (fun w => (e s).symm w) (hBt v)
      exact h.symm
    have hAdet : 0 < LinearMap.det (A : E →ₗ[ℝ] E) := by
      have h : (A : E →ₗ[ℝ] E) = (C.comp (G t)).toLinearMap := LinearMap.ext fun v => hA v
      rw [h]
      exact ht3
    have hpos : ∀ w : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)),
        _root_.Orientation.map (Fin (Module.finrank ℝ E)) A w = w := fun w =>
      (_root_.Orientation.map_eq_iff_det_pos w A (Fintype.card_fin _)).2 hAdet
    have hsymm : ∀ (T : E ≃ₗ[ℝ] E) (w w' : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))),
        _root_.Orientation.map (Fin (Module.finrank ℝ E)) T w = w' →
          _root_.Orientation.map (Fin (Module.finrank ℝ E)) T.symm w' = w := fun T w w' h => by
      rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
      exact h.symm
    have hAB : ∀ v, L s (A v) = B (L t v) := fun v => (e s).apply_symm_apply (B (L t v))
    have hAB' : ∀ v, L t (A.symm v) = B.symm (L s v) := fun v => by
      have h := hAB (A.symm v)
      rw [LinearEquiv.apply_symm_apply] at h
      exact ((congrArg (fun w => B.symm w) h).trans
        (B.symm_apply_apply (L t (A.symm v)))).symm
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o'.toFun (f t x₀)) (L t) := h
      exact CarriesOrientation.of_conj (E := E) (E' := E) A.symm B.symm
        (hsymm A _ _ (hpos _)) (hsymm B _ _ hBo) h' hAB'
    · have h' : CarriesOrientation (E := E) (E' := E) (o.toFun x₀) (o'.toFun (f s x₀)) (L s) := h
      exact CarriesOrientation.of_conj (E := E) (E' := E) A B (hpos _) hBo h' hAB
  have hopen : IsOpen {t | o.PreservesAt o' (f t) x₀} := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [key s] with t ht
    exact ht.2 hs
  have hclosed : IsClosed {t | o.PreservesAt o' (f t) x₀} :=
    ⟨isOpen_iff_mem_nhds.2 fun s hs => by
      filter_upwards [key s] with t ht
      exact fun h => hs (ht.1 h)⟩
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩
  have ht : t ∈ {t | o.PreservesAt o' (f t) x₀} := huniv ▸ mem_univ t
  exact ht

/-- A map that is increasing and affine along the fibres of `ℝ × X → X` keeps the orientation at
the points over which it is smooth. -/
theorem preservesAt_fibrewiseAffine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (o : Manifold.Orientation I X) {c d : X → ℝ} {u : ℝ} {x : X}
    (hc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ c x) (hd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ d x) (hx : 0 < c x) :
    (Manifold.lineOrientation.prod o).PreservesAt (Manifold.lineOrientation.prod o)
      (fun q : ℝ × X => (d q.2 + q.1 * c q.2, q.2)) (u, x) := by
  have : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  set f : ℝ → ℝ × X → ℝ × X := fun s q =>
    (s * d q.2 + q.1 * Real.exp (s * Real.log (c q.2)), q.2) with hfdef
  set g : ℝ → ℝ × X → ℝ × X := fun s q =>
    ((q.1 - s * d q.2) * Real.exp (-(s * Real.log (c q.2))), q.2) with hgdef
  have hlog : ∀ q : ℝ × X, q.2 = x → ∀ s,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × ℝ × X => p.1 * Real.log (c p.2.2)) (s, q) := fun q hq s => by
    refine contMDiffAt_fst.mul (ContDiffAt.comp_contMDiffAt (x := (s, q))
      (g := Real.log) (Real.contDiffAt_log.2 (by simpa [hq] using hx.ne')) ?_)
    exact (hc.of_le (by simp)).comp_of_eq (contMDiff_snd.comp contMDiff_snd).contMDiffAt hq
  have hd' : ∀ q : ℝ × X, q.2 = x → ∀ s,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) 1
        (fun p : ℝ × ℝ × X => p.1 * d p.2.2) (s, q) := fun q hq s => contMDiffAt_fst.mul
    ((hd.of_le (by simp)).comp_of_eq (contMDiff_snd.comp contMDiff_snd).contMDiffAt hq)
  have hfst : ∀ p : ℝ × ℝ × X, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) 1
      (fun p : ℝ × ℝ × X => p.2.1) p := fun p => (contMDiff_fst.comp contMDiff_snd).contMDiffAt
  have hsnd : ∀ p : ℝ × ℝ × X, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I 1
      (fun p : ℝ × ℝ × X => p.2.2) p := fun p => (contMDiff_snd.comp contMDiff_snd).contMDiffAt
  have hf : ∀ q : ℝ × X, q.2 = x → ∀ s,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I) 1 (uncurry f) (s, q) :=
    fun q hq s => ((hd' q hq s).add ((hfst _).mul
      (Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hlog q hq s)))).prodMk (hsnd _)
  have hg : ∀ q : ℝ × X, q.2 = x → ∀ s,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I) 1 (uncurry g) (s, q) :=
    fun q hq s => (((hfst _).sub (hd' q hq s)).mul
      (Real.contDiff_exp.contDiffAt.comp_contMDiffAt (hlog q hq s).neg)).prodMk (hsnd _)
  have hgf : ∀ s, g s ∘ f s = id := fun s => funext fun q => by
    refine Prod.ext ?_ rfl
    show (s * d q.2 + q.1 * Real.exp (s * Real.log (c q.2)) - s * d q.2) *
      Real.exp (-(s * Real.log (c q.2))) = q.1
    rw [add_sub_cancel_left, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hslice : ∀ {F : ℝ → ℝ × X → ℝ × X} {q : ℝ × X} (s : ℝ),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I) 1 (uncurry F) (s, q) →
        MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (F s) q := fun s h =>
    (h.comp _ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  have hbij : ∀ s, Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (f s) (u, x)) :=
    fun s => by
    have hcomp := mfderiv_comp (I'' := 𝓘(ℝ, ℝ).prod I) (u, x) (g := g s) (f := f s)
      (hslice s (hg (f s (u, x)) rfl s)) (hslice s (hf (u, x) rfl s))
    rw [hgf, mfderiv_id] at hcomp
    have hi : Injective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (f s) (u, x)) :=
      fun a b hab => by
        simpa using (congrArg (fun L : _ →L[ℝ] _ => L a) hcomp).trans
          ((congrArg _ hab).trans (congrArg (fun L : _ →L[ℝ] _ => L b) hcomp).symm)
    let L : (ℝ × E) →L[ℝ] (ℝ × E) := mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (f s) (u, x)
    exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩
  have h0 : (Manifold.lineOrientation.prod o).PreservesAt (Manifold.lineOrientation.prod o)
      (f 0) (u, x) := by
    rw [show f 0 = id from funext fun q => by simp [hfdef]]
    exact Manifold.Orientation.preservesAt_id _ _
  refine (preservesAt_of_family (hf (u, x) rfl) hbij h0 1).congr_of_eventuallyEq ?_
  filter_upwards [(hc.continuousAt.comp (x := (u, x)) continuousAt_snd).preimage_mem_nhds
    (Ioi_mem_nhds hx)] with q hq
  simp [hfdef, Real.exp_log (show 0 < c q.2 from hq)]

/-- The fibrewise affine map over an embedding of the part, read on segments. -/
theorem mdifferentiableAt_and_preservesAt_affine {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X Y : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    {o : Manifold.Orientation I X} {o' : Manifold.Orientation I Y} {a : X → Y} {x : X}
    (had : MDifferentiableAt I I a x) (hao : o.PreservesAt o' a x) {c d : X → ℝ}
    (hc : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ c x) (hd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ d x) (hx : 0 < c x)
    {F : Icc (0 : ℝ) 1 × X → Icc (0 : ℝ) 1 × Y}
    (hF₁ : ∀ q, ((F q).1 : ℝ) = d q.2 + (q.1 : ℝ) * c q.2) (hF₂ : ∀ q, (F q).2 = a q.2)
    {v : Icc (0 : ℝ) 1} (hv : (v : ℝ) < 1)
    (hFv : ((F (v, x)).1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) F (v, x) ∧
      ((Manifold.Orientation.icc 0 1).prod o).PreservesAt
        ((Manifold.Orientation.icc 0 1).prod o') F (v, x) := by
  have : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 Y := IsManifold.of_le (n := ∞) (by simp)
  set m : ℝ × X → ℝ × X := fun q => (d q.2 + q.1 * c q.2, q.2) with hmdef
  have hF : F = Prod.map (projIcc (0 : ℝ) 1 zero_le_one) a ∘ m ∘
      Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) id := funext fun q => by
    refine Prod.ext ?_ (hF₂ q)
    show (F q).1 = projIcc 0 1 zero_le_one (d q.2 + (q.1 : ℝ) * c q.2)
    rw [← hF₁, projIcc_val]
  rw [hF₁] at hFv
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) v :=
    (contMDiff_subtypeVal_Icc (n := 1) v).mdifferentiableAt one_ne_zero
  have hvald := MDifferentiableAt.prodMap' (p := (v, x)) hval
    (mdifferentiableAt_id : MDifferentiableAt I I (id : X → X) x)
  have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ m ((v : ℝ), x) :=
    ((hd.comp ((v : ℝ), x) contMDiffAt_snd).add
      (contMDiffAt_fst.mul (hc.comp ((v : ℝ), x) contMDiffAt_snd))).prodMk contMDiffAt_snd
  have hmd := hm.mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
      (d x + (v : ℝ) * c x) :=
    ((contMDiffOn_projIcc (n := 1) _ ⟨hFv.1.le, hFv.2.le⟩).contMDiffAt
      (Icc_mem_nhds hFv.1 hFv.2)).mdifferentiableAt one_ne_zero
  have hprojd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I)
      (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) a) (d x + (v : ℝ) * c x, x) :=
    MDifferentiableAt.prodMap' hproj had
  have h₁ := (Manifold.Orientation.preservesAt_subtypeVal_icc hv).prodMap
    (p := (v, x)) (g := id) (Manifold.Orientation.preservesAt_id o x) hval mdifferentiableAt_id
  have h₂ := Manifold.Orientation.PreservesAt.comp (g := m) (f := Prod.map Subtype.val id)
    (preservesAt_fibrewiseAffine o (u := (v : ℝ)) hc hd hx) h₁ hmd hvald
  have h₃ := (Manifold.Orientation.preservesAt_projIcc hFv.1 hFv.2).prodMap
    (p := (d x + (v : ℝ) * c x, x)) hao hproj had
  have hmid := hmd.comp (v, x) hvald
  refine ⟨hF ▸ MDifferentiableAt.comp (v, x) hprojd hmid, hF ▸ ?_⟩
  exact Manifold.Orientation.PreservesAt.comp h₃ h₂ hprojd hmid

variable {N N₀ : ClosedOrientedManifold 1}

/-- A point of a surface out of the empty manifold is interior or is on its circles. -/
theorem eq_outCollar_of_not_isInteriorPoint
    {S : BordismB (ClosedOrientedManifold.empty 1) N₀} {p : S.carrier}
    (hp : ¬(𝓡∂ (1 + 1)).IsInteriorPoint p) : ∃ y, p = S.outCollar (halfLineMk 0, y) := by
  have hb : p ∈ (𝓡∂ (1 + 1)).boundary S.carrier :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hp
  rw [S.boundary_eq] at hb
  rcases hb with ⟨⟨s, z⟩, -, -⟩ | ⟨⟨s, z⟩, hs, rfl⟩
  · exact isEmptyElim z
  · obtain rfl := (halfLine_coord_eq_zero_iff s).1 hs
    exact ⟨z, rfl⟩

/-- Over a point that is not interior the collapsed cylinder has one point. -/
theorem mk_eq_mk_of_not_isInteriorPoint
    {S : BordismB (ClosedOrientedManifold.empty 1) N₀} {p : S.carrier}
    (hp : ¬(𝓡∂ (1 + 1)).IsInteriorPoint p) (u u' : Icc (0 : ℝ) 1) :
    Quot.mk (TwoBordism.cylinder S).SameSegment (u, p) = Quot.mk _ (u', p) := by
  obtain ⟨y, rfl⟩ := eq_outCollar_of_not_isInteriorPoint hp
  have h := mk_sidePoint (TwoBordism.cylinder S) u u' y
  rwa [sidePoint, sidePoint, cylinder_outCollar_apply, cylinder_outCollar_apply] at h

/-- Two points of one place of the collapsed cylinder are over one point of the surface, and at
one height if that is interior. -/
theorem eq_of_mk_cylinder_eq {S : BordismB (ClosedOrientedManifold.empty 1) N₀}
    {u u' : Icc (0 : ℝ) 1} {p p' : S.carrier}
    (h : Quot.mk (TwoBordism.cylinder S).SameSegment (u, p) = Quot.mk _ (u', p')) :
    p = p' ∧ (u = u' ∨ ¬(𝓡∂ (1 + 1)).IsInteriorPoint p) := by
  rcases (collapsed_mk_eq_iff (TwoBordism.cylinder S)).1 h with h | ⟨y, t, t', h₁, h₂⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, Or.inl rfl⟩
  · rw [sidePoint, cylinder_outCollar_apply] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    refine ⟨rfl, Or.inr fun hi => ?_⟩
    exact notMem_image_zero_of_isInteriorPoint S.isLocalDiffeomorph_outCollar hi
      ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- **The collapsed cylinder over `A` is the union of a collapsed cylinder over `A` and of the
collapsed cylinder over the part**, along the part: the target keeps the points off the interior
of the part and has the target of the cylinder over the part there. -/
theorem exists_collapsed_replacement_maps {A : BordismB (ClosedOrientedManifold.empty 1) N}
    {S : BordismB (ClosedOrientedManifold.empty 1) N₀} (a : S.carrier → A.carrier)
    (hac : Continuous a) (hai : Injective a)
    (hloc : ∀ p, (𝓡∂ (1 + 1)).IsInteriorPoint p →
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ a p ∧
        S.orientation.PreservesAt A.orientation a p) :
    ∃ (Φ : (TwoBordism.cylinder A).Collapsed → (TwoBordism.cylinder A).Collapsed)
      (Φ' : (TwoBordism.cylinder S).Collapsed → (TwoBordism.cylinder A).Collapsed)
      (φ : (TwoBordism.cylinder A).carrier → (TwoBordism.cylinder A).carrier)
      (φ' : (TwoBordism.cylinder S).carrier → (TwoBordism.cylinder A).carrier),
      Continuous Φ ∧ Continuous Φ' ∧ Injective Φ ∧ Injective Φ' ∧
      (∀ p, Φ (Quot.mk _ p) = Quot.mk _ (φ p)) ∧ (∀ p, Φ' (Quot.mk _ p) = Quot.mk _ (φ' p)) ∧
      range Φ ∪ range Φ' = univ ∧
      (∀ x y, Φ x = Φ' y ↔ ∃ q : S.carrier,
        x = Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, a q)) ∧
          y = Quot.mk _ ((TwoBordism.cylinder S).sourceCollar (halfLineMk 0, q))) ∧
      (∀ q : A.carrier,
        Φ (Quot.mk _ ((TwoBordism.cylinder A).sourceCollar (halfLineMk 0, q))) =
          Quot.mk _ ((TwoBordism.cylinder A).sourceCollar (halfLineMk 0, q))) ∧
      (∀ q : A.carrier, (∀ p, (𝓡∂ (1 + 1)).IsInteriorPoint p → a p ≠ q) →
        Φ (Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, q))) =
          Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, q))) ∧
      (∀ q : S.carrier,
        Φ' (Quot.mk _ ((TwoBordism.cylinder S).targetCollar (halfLineMk 0, q))) =
          Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, a q))) ∧
      (∀ p, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p →
        MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) φ p ∧
          (TwoBordism.cylinder A).orientation.PreservesAt
            (TwoBordism.cylinder A).orientation φ p) ∧
      ∀ p, ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p →
        MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) φ' p ∧
          (TwoBordism.cylinder S).orientation.PreservesAt
            (TwoBordism.cylinder A).orientation φ' p := by
  -- the interior of the part
  let U : Set A.carrier := a '' (𝓡∂ (1 + 1)).interior S.carrier
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hpq⟩ => by
    obtain ⟨Θ, hΘ, heq⟩ := (hloc p hp).1
    have hO : IsOpen (Θ.source ∩ (𝓡∂ (1 + 1)).interior S.carrier) :=
      Θ.open_source.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp))
    refine mem_of_superset ((Θ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO
      inter_subset_left).mem_nhds ⟨p, ⟨hΘ, hp⟩, (heq hΘ).symm.trans hpq⟩) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, heq hz.1⟩
  have hUmem : ∀ {p}, a p ∈ U ↔ (𝓡∂ (1 + 1)).IsInteriorPoint p := fun {p} =>
    ⟨fun ⟨z, hz, he⟩ => hai he ▸ hz, fun hp => ⟨p, hp, rfl⟩⟩
  have hUint : ∀ {x}, x ∈ U → (𝓡∂ (1 + 1)).IsInteriorPoint x := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((hloc p hp).1.isInteriorPoint_iff (by simp)).1 hp
  -- the height
  obtain ⟨h, hh, hrange, hsupp, -⟩ := exists_contMDiff_support_eq_eq_one_iff (𝓡∂ (1 + 1))
    (n := (⊤ : ℕ∞)) hU isClosed_empty (empty_subset U)
  let ρ : A.carrier → ℝ := fun x => 1 - h x / 2
  have hρs : ContMDiff (𝓡∂ (1 + 1)) 𝓘(ℝ, ℝ) ∞ ρ :=
    contMDiff_const.sub (hh.div_const 2)
  have hρ0 : ∀ x, 0 < ρ x := fun x => by
    have := (hrange (mem_range_self x)).2
    show 0 < 1 - h x / 2
    linarith
  have hρ1 : ∀ x, ρ x ≤ 1 := fun x => by
    have := (hrange (mem_range_self x)).1
    show 1 - h x / 2 ≤ 1
    linarith
  have hρU : ∀ {x}, x ∉ U → ρ x = 1 := fun {x} hx => by
    have : h x = 0 := by
      by_contra hne
      exact hx (hsupp ▸ mem_support.2 hne)
    simp [ρ, this]
  have hρlt : ∀ {x}, x ∈ U → ρ x < 1 := fun {x} hx => by
    have h1 : h x ≠ 0 := mem_support.1 (hsupp ▸ hx)
    have h2 := (hrange (mem_range_self x)).1
    show 1 - h x / 2 < 1
    linarith [lt_of_le_of_ne h2 (Ne.symm h1)]
  let φ : Icc (0 : ℝ) 1 × A.carrier → Icc (0 : ℝ) 1 × A.carrier := fun q =>
    (⟨(q.1 : ℝ) * ρ q.2, mul_nonneg q.1.2.1 (hρ0 _).le,
      (mul_le_mul q.1.2.2 (hρ1 _) (hρ0 _).le zero_le_one).trans_eq (one_mul 1)⟩, q.2)
  let φ' : Icc (0 : ℝ) 1 × S.carrier → Icc (0 : ℝ) 1 × A.carrier := fun q =>
    (⟨ρ (a q.2) + (q.1 : ℝ) * (1 - ρ (a q.2)), by
        have := q.1.2.1
        have := hρ0 (a q.2)
        have := hρ1 (a q.2)
        constructor <;> nlinarith [q.1.2.2]⟩, a q.2)
  have hφc : Continuous φ := ((continuous_subtype_val.comp continuous_fst).mul
    (hρs.continuous.comp continuous_snd)).subtype_mk _ |>.prodMk continuous_snd
  have hρa : Continuous fun q : Icc (0 : ℝ) 1 × S.carrier => ρ (a q.2) :=
    hρs.continuous.comp (hac.comp continuous_snd)
  have hφ'c : Continuous φ' := (hρa.add ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub hρa))).subtype_mk _ |>.prodMk (hac.comp continuous_snd)
  have hIoo : ∀ (v : Icc (0 : ℝ) 1), (𝓡∂ 1).IsInteriorPoint v → 0 < (v : ℝ) ∧ (v : ℝ) < 1 :=
    fun v hv => by
    have hb := mt (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (not_not.2 hv)
    change v ∉ (𝓡∂ 1).boundary _ at hb
    rw [boundary_Icc, mem_insert_iff, mem_singleton_iff, not_or] at hb
    exact ⟨lt_of_le_of_ne v.2.1 fun h => hb.1 (Subtype.ext h.symm),
      lt_of_le_of_ne v.2.2 fun h => hb.2 (Subtype.ext h)⟩
  -- over a point off the interior of the part
  have hφ1 : ∀ (u : Icc (0 : ℝ) 1) {x}, x ∉ U → φ (u, x) = (u, x) := fun u x hx =>
    Prod.ext (Subtype.ext (by simp [φ, hρU hx])) rfl
  have hφ'1 : ∀ (u : Icc (0 : ℝ) 1) {p}, ¬(𝓡∂ (1 + 1)).IsInteriorPoint p →
      φ' (u, p) = (1, a p) := fun u p hp =>
    Prod.ext (Subtype.ext (by simp [φ', hρU (mt hUmem.1 hp)])) rfl
  let Φ : (TwoBordism.cylinder A).Collapsed → (TwoBordism.cylinder A).Collapsed :=
    Quot.lift (fun q => Quot.mk _ (φ q)) fun q₁ q₂ hq => by
      obtain ⟨y, u, u', rfl, rfl⟩ := (sameSegment_iff (TwoBordism.cylinder A) q₁ q₂).1 hq
      rw [sidePoint, sidePoint, cylinder_outCollar_apply, cylinder_outCollar_apply]
      have hy : A.outCollar (halfLineMk 0, y) ∉ U := fun hy =>
        notMem_image_zero_of_isInteriorPoint A.isLocalDiffeomorph_outCollar (hUint hy)
          ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      rw [hφ1 _ hy, hφ1 _ hy]
      have := mk_sidePoint (TwoBordism.cylinder A) u u' y
      rwa [sidePoint, sidePoint, cylinder_outCollar_apply, cylinder_outCollar_apply] at this
  let Φ' : (TwoBordism.cylinder S).Collapsed → (TwoBordism.cylinder A).Collapsed :=
    Quot.lift (fun q => Quot.mk _ (φ' q)) fun q₁ q₂ hq => by
      obtain ⟨y, u, u', rfl, rfl⟩ := (sameSegment_iff (TwoBordism.cylinder S) q₁ q₂).1 hq
      rw [sidePoint, sidePoint, cylinder_outCollar_apply, cylinder_outCollar_apply]
      have hy : ¬(𝓡∂ (1 + 1)).IsInteriorPoint (S.outCollar (halfLineMk 0, y)) := fun hy =>
        notMem_image_zero_of_isInteriorPoint S.isLocalDiffeomorph_outCollar hy
          ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      rw [hφ'1 _ hy, hφ'1 _ hy]
  refine ⟨Φ, Φ', φ, φ', continuous_quot_lift _ (continuous_quot_mk.comp hφc),
    continuous_quot_lift _ (continuous_quot_mk.comp hφ'c), ?_, ?_, fun _ => rfl, fun _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨u, x⟩⟩ ⟨⟨u', x'⟩⟩ he
    obtain ⟨(rfl : x = x'), hu | hx⟩ := eq_of_mk_cylinder_eq he
    · exact congrArg (fun u => Quot.mk _ (u, x))
        (Subtype.ext (mul_right_cancel₀ (hρ0 x).ne' (congrArg Subtype.val hu)))
    · exact mk_eq_mk_of_not_isInteriorPoint hx u u'
  · rintro ⟨⟨u, p⟩⟩ ⟨⟨u', p'⟩⟩ he
    obtain ⟨hpp, hu⟩ := eq_of_mk_cylinder_eq he
    obtain rfl : p = p' := hai hpp
    by_cases hp : (𝓡∂ (1 + 1)).IsInteriorPoint p
    · rcases hu with hu | hu
      · refine congrArg (fun u => Quot.mk _ (u, p)) (Subtype.ext ?_)
        exact mul_right_cancel₀ (sub_pos.2 (hρlt (hUmem.2 hp))).ne'
          (add_left_cancel (congrArg Subtype.val hu))
      · exact absurd (hUint (hUmem.2 hp)) hu
    · exact mk_eq_mk_of_not_isInteriorPoint hp u u'
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨u, x⟩, rfl⟩ := Quot.exists_rep z
    by_cases hu : (u : ℝ) ≤ ρ x
    · refine Or.inl ⟨Quot.mk _ (⟨u / ρ x, div_nonneg u.2.1 (hρ0 x).le,
        (div_le_one (hρ0 x)).2 hu⟩, x), congrArg (Quot.mk _) (Prod.ext (Subtype.ext ?_) rfl)⟩
      exact div_mul_cancel₀ _ (hρ0 x).ne'
    · have hx : x ∈ U := by
        by_contra hx
        exact hu (u.2.2.trans_eq (hρU hx).symm)
      obtain ⟨p, -, rfl⟩ := id hx
      have hlt := hρlt hx
      refine Or.inr ⟨Quot.mk _ (⟨((u : ℝ) - ρ (a p)) / (1 - ρ (a p)),
        div_nonneg (by linarith [not_le.1 hu]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [u.2.2])⟩, p),
        congrArg (Quot.mk _) (Prod.ext (Subtype.ext ?_) rfl)⟩
      show ρ (a p) + ((u : ℝ) - ρ (a p)) / (1 - ρ (a p)) * (1 - ρ (a p)) = u
      rw [div_mul_cancel₀ _ (by linarith : (1 : ℝ) - ρ (a p) ≠ 0)]
      ring
  · rintro ⟨⟨v, x⟩⟩ ⟨⟨w, p⟩⟩
    simp only [cylinder_targetCollar_zero, cylinder_sourceCollar_zero]
    constructor
    · intro he
      obtain ⟨(rfl : x = a p), hu⟩ := eq_of_mk_cylinder_eq he
      refine ⟨p, ?_, ?_⟩
      · by_cases hx : (𝓡∂ (1 + 1)).IsInteriorPoint (a p)
        · have hu : (v : ℝ) * ρ (a p) = ρ (a p) + (w : ℝ) * (1 - ρ (a p)) :=
            congrArg Subtype.val (hu.resolve_right (not_not_intro hx))
          have : (v : ℝ) = 1 := by
            have h₁ := mul_nonneg w.2.1 (sub_nonneg.2 (hρ1 (a p)))
            nlinarith [v.2.2, hρ0 (a p)]
          rw [show v = 1 from Subtype.ext this]
        · exact mk_eq_mk_of_not_isInteriorPoint hx v 1
      · by_cases hp : (𝓡∂ (1 + 1)).IsInteriorPoint p
        · have hu : (v : ℝ) * ρ (a p) = ρ (a p) + (w : ℝ) * (1 - ρ (a p)) :=
            congrArg Subtype.val (hu.resolve_right (not_not_intro (hUint (hUmem.2 hp))))
          have : (w : ℝ) = 0 := by
            have h₁ := hρlt (hUmem.2 hp)
            nlinarith [v.2.2, w.2.1, hρ0 (a p)]
          rw [show w = 0 from Subtype.ext this]
        · exact mk_eq_mk_of_not_isInteriorPoint hp w 0
    · rintro ⟨q, hx, hy⟩
      rw [hx, hy]
      refine congrArg (Quot.mk _) (Prod.ext (Subtype.ext ?_) rfl)
      simp [φ, φ']
  · intro q
    rw [cylinder_sourceCollar_zero]
    exact congrArg (Quot.mk _) (Prod.ext (Subtype.ext (by simp [φ])) rfl)
  · intro q hq
    rw [cylinder_targetCollar_zero]
    exact congrArg (Quot.mk _) (hφ1 _ fun ⟨p, hp, he⟩ => hq p hp he)
  · intro q
    rw [cylinder_targetCollar_zero, cylinder_targetCollar_zero]
    exact congrArg (Quot.mk _) (Prod.ext (Subtype.ext (by simp [φ'])) rfl)
  · rintro ⟨v, x⟩ hvx
    obtain ⟨hv, -⟩ := ModelWithCorners.interior_prod.le hvx
    obtain ⟨hv0, hv1⟩ := hIoo v hv
    refine mdifferentiableAt_and_preservesAt_affine (a := id) (F := φ) mdifferentiableAt_id
      (Manifold.Orientation.preservesAt_id _ _) (d := fun _ => (0 : ℝ)) (hρs x) contMDiffAt_const
      (hρ0 x) (fun q => (zero_add ((q.1 : ℝ) * ρ q.2)).symm) (fun _ => rfl) hv1 ?_
    exact ⟨show 0 < (v : ℝ) * ρ x from mul_pos hv0 (hρ0 x),
      show (v : ℝ) * ρ x < 1 from (mul_le_of_le_one_right hv0.le (hρ1 x)).trans_lt hv1⟩
  · rintro ⟨v, p⟩ hvp
    obtain ⟨hv, hp⟩ := ModelWithCorners.interior_prod.le hvp
    obtain ⟨hv0, hv1⟩ := hIoo v hv
    obtain ⟨had, hao⟩ := hloc p hp
    have hlt := hρlt (hUmem.2 hp)
    refine mdifferentiableAt_and_preservesAt_affine (F := φ') (had.mdifferentiableAt (by simp)) hao
      (c := fun z => 1 - ρ (a z)) (d := fun z => ρ (a z))
      (contMDiffAt_const.sub ((hρs (a p)).comp p had.contMDiffAt))
      ((hρs (a p)).comp p had.contMDiffAt) (sub_pos.2 hlt) (fun _ => rfl) (fun _ => rfl) hv1 ?_
    have h0 : 0 < (v : ℝ) * (1 - ρ (a p)) := mul_pos hv0 (sub_pos.2 hlt)
    have h1 : (v : ℝ) * (1 - ρ (a p)) < 1 - ρ (a p) := mul_lt_of_lt_one_left (sub_pos.2 hlt) hv1
    exact ⟨show 0 < ρ (a p) + _ by linarith [hρ0 (a p)],
      show ρ (a p) + (v : ℝ) * (1 - ρ (a p)) < 1 by linarith⟩

end ShortProofs.TuraevViroExtended
