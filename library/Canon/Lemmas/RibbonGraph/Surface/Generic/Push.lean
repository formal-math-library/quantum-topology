/-
A horizontal push of a family of upward squares off themselves.
-/
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Pushing a family of squares horizontally

Let `κ` be a smooth family, with parameter the first coordinate, of squares in `M × ℝ` for an
oriented surface `M`, immersed and upward at the points of a compact set `K`. The point
`(κ q).1` of the surface can then be pushed by a parameter `z` to a point `P (q, z)`, so that at
the points of `K` the horizontal vector by which `P` moves at `z = 0` is on the front side of the
square. The push is a composite of translations in finitely many charts, each switched on by a
bump function: at `z = 0` their vectors add up, and being on the front side is a convex
condition.

## Main statements

* `RibbonGraphB.spaceDeriv_comp_model`: the chain rule with a map of normed spaces.
* `RibbonGraphB.exists_horizontal_push`: the push.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The chain rule for the differential of a map into `M × ℝ` after a map of normed spaces. -/
theorem spaceDeriv_comp_model {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : F' → M × ℝ} {ι : F → F'} {x : F}
    (hg : MDifferentiableAt 𝓘(ℝ, F') (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g (ι x))
    (hι : DifferentiableAt ℝ ι x) (w : F) :
    spaceDeriv (fun y => g (ι y)) x w = spaceDeriv g (ι x) (fderiv ℝ ι x w) := by
  rw [spaceDeriv_eq_mfderiv (g := fun y => g (ι y)) (hg.comp x hι.mdifferentiableAt),
    spaceDeriv_eq_mfderiv hg, ← mfderiv_eq_fderiv]
  exact congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)
    (mfderiv_comp_apply x hg hι.mdifferentiableAt w)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- A change of preferred charts of a surface and the reverse change undo each other. -/
theorem tangentCoordChange_cancel {p x z : M} (hp : z ∈ (chartAt (ℝ × ℝ) p).source)
    (hx : z ∈ (chartAt (ℝ × ℝ) x).source) (u : ℝ × ℝ) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x p z (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) p x z u) = u := by
  rw [tangentCoordChange_comp (by simp [hp, hx]), tangentCoordChange_self (by simpa using hp)]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The differential in the surface of a map read in a chart around its value. -/
theorem mfderiv_chart_comp [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : F → M} {y : F} {x : M}
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) g y)
    (hy : g y ∈ (chartAt (ℝ × ℝ) x).source) (w : F) :
    fderiv ℝ (fun u => chartAt (ℝ × ℝ) x (g u)) y w =
      tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (g y) x (g y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) g y w) := by
  rw [← mfderiv_eq_fderiv]
  refine (mfderiv_comp_apply (g := chartAt (ℝ × ℝ) x) y
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) hy) hg w).trans ?_
  rw [mfderiv_chartAt_eq_tangentCoordChange hy]
  rfl

variable [IsOrientedAtlas M] [T2Space M]

/-- A family of squares, immersed and upward at the points of a compact set, can be pushed
horizontally to its front side. -/
theorem exists_horizontal_push {κ : ℝ × ℝ × ℝ → M × ℝ}
    (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ κ)
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (himm : ∀ q ∈ K, Injective (spaceDeriv (fun y => κ (q.1, y)) q.2))
    (hup : ∀ q ∈ K, 0 < (spaceDeriv (fun y => κ (q.1, y)) q.2 (0, 1)).2.2) :
    ∃ (O : Set ((ℝ × ℝ × ℝ) × ℝ)) (P : (ℝ × ℝ × ℝ) × ℝ → M), IsOpen O ∧ (∀ q, (q, 0) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ P O ∧ (∀ q, P (q, 0) = (κ q).1) ∧
      ∀ q ∈ K, 0 < det3 (spaceDeriv (fun y => κ (q.1, y)) q.2 (1, 0))
        (spaceDeriv (fun y => κ (q.1, y)) q.2 (0, 1))
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P (q, z)) 0 (1 : ℝ) : ℝ × ℝ).1,
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P (q, z)) 0 (1 : ℝ) : ℝ × ℝ).2, 0) := by
  classical
  set π : ℝ × ℝ × ℝ → M := fun q => (κ q).1 with hπ
  set H : ℝ × ℝ × ℝ → ℝ := fun q => (κ q).2 with hH
  have hπs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ π := contMDiff_fst.comp hκ
  have hHs : ContDiff ℝ ∞ H := contMDiff_iff_contDiff.1 (contMDiff_snd.comp hκ)
  set χ : M → M → ℝ := fun x => ⇑(Classical.arbitrary (SmoothBumpFunction 𝓘(ℝ, ℝ × ℝ) x)) with hχ
  have hχs : ∀ x, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (χ x) := fun x => SmoothBumpFunction.contMDiff _
  have hχsupp : ∀ x, tsupport (χ x) ⊆ (chartAt (ℝ × ℝ) x).source := fun x =>
    SmoothBumpFunction.tsupport_subset_chartAt_source _
  obtain ⟨s, -, hs⟩ := (hK.image hπs.continuous).elim_nhds_subcover
    (fun x => {m | χ x m = 1}) fun x _ => SmoothBumpFunction.eventuallyEq_one _
  -- the vector of the push in the chart at `x`
  set w : M → ℝ × ℝ × ℝ → ℝ × ℝ := fun x q =>
    fderiv ℝ H q (0, (0, 1)) • fderiv ℝ (fun u => chartAt (ℝ × ℝ) x (π u)) q (0, (1, 0)) -
      fderiv ℝ H q (0, (1, 0)) • fderiv ℝ (fun u => chartAt (ℝ × ℝ) x (π u)) q (0, (0, 1)) with hw
  set v : M → ℝ × ℝ × ℝ → ℝ × ℝ := fun x q => χ x (π q) • ((w x q).2, -(w x q).1) with hv
  have hvs : ∀ x, ContDiff ℝ ∞ (v x) := by
    intro x
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq : π q ∈ tsupport (χ x)
    · have hO : IsOpen (π ⁻¹' (chartAt (ℝ × ℝ) x).source) :=
        (chartAt (ℝ × ℝ) x).open_source.preimage hπs.continuous
      have hE : ContDiffOn ℝ ∞ (fun u => chartAt (ℝ × ℝ) x (π u))
          (π ⁻¹' (chartAt (ℝ × ℝ) x).source) :=
        contMDiffOn_iff_contDiffOn.1
          ((contMDiffOn_chart (x := x)).comp hπs.contMDiffOn fun u hu => hu)
      have hE' : ContDiffAt ℝ ∞ (fderiv ℝ fun u => chartAt (ℝ × ℝ) x (π u)) q :=
        (hE.fderiv_of_isOpen hO le_rfl).contDiffAt (hO.mem_nhds (hχsupp x hq))
      have hH' : ContDiffAt ℝ ∞ (fderiv ℝ H) q := (hHs.fderiv_right le_rfl).contDiffAt
      have hw' : ContDiffAt ℝ ∞ (w x) q :=
        ((hH'.clm_apply contDiffAt_const).smul (hE'.clm_apply contDiffAt_const)).sub
          ((hH'.clm_apply contDiffAt_const).smul (hE'.clm_apply contDiffAt_const))
      exact (contMDiff_iff_contDiff.1 ((hχs x).comp hπs)).contDiffAt.smul
        (hw'.snd.prodMk hw'.fst.neg)
    · refine contDiffAt_const (c := (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hπs.continuous.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hq)] with u hu
      simp [hv, image_eq_zero_of_notMem_tsupport (show π u ∉ tsupport (χ x) from hu)]
  -- the translations are composed one chart at a time
  have key : ∀ t : Finset M, ∃ (O : Set ((ℝ × ℝ × ℝ) × ℝ)) (P : (ℝ × ℝ × ℝ) × ℝ → M),
      IsOpen O ∧ (∀ q, (q, 0) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ P O ∧ (∀ q, P (q, 0) = π q) ∧
      ∀ q, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P (q, z)) 0 (1 : ℝ) : ℝ × ℝ) = ∑ x ∈ t,
        χ x (π q) • tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) (v x q) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      refine ⟨univ, fun z => π z.1, isOpen_univ, fun q => trivial,
        (hπs.comp contDiff_fst.contMDiff).contMDiffOn, fun q => rfl, fun q => ?_⟩
      rw [Finset.sum_empty]
      exact congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L 1)
        (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (c := π q) (x := (0 : ℝ)))
    | insert x t hx ih =>
      obtain ⟨O, P, hO, hO0, hP, hP0, hPd⟩ := ih
      set e := chartAt (ℝ × ℝ) x with he
      set g : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ := fun z => e (P z) + (z.2 * χ x (P z)) • v x z.1 with hg
      set A : Set ((ℝ × ℝ × ℝ) × ℝ) := O ∩ P ⁻¹' (tsupport (χ x))ᶜ with hA
      set B : Set ((ℝ × ℝ × ℝ) × ℝ) := (O ∩ P ⁻¹' e.source) ∩ g ⁻¹' e.target with hB
      have hAo : IsOpen A :=
        hP.continuousOn.isOpen_inter_preimage hO (isClosed_tsupport _).isOpen_compl
      have hOs : IsOpen (O ∩ P ⁻¹' e.source) :=
        hP.continuousOn.isOpen_inter_preimage hO e.open_source
      have hgs : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g (O ∩ P ⁻¹' e.source) := by
        refine ((contMDiffOn_chart (x := x)).comp (hP.mono inter_subset_left)
          fun z hz => hz.2).add ?_
        have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞ (fun z => z.2 * χ x (P z))
            (O ∩ P ⁻¹' e.source) :=
          contDiff_snd.contMDiff.contMDiffOn.mul
            ((hχs x).comp_contMDiffOn (hP.mono inter_subset_left))
        exact h1.smul ((hvs x).comp contDiff_fst).contMDiff.contMDiffOn
      have hBo : IsOpen B := hgs.continuousOn.isOpen_inter_preimage hOs e.open_target
      set P' : (ℝ × ℝ × ℝ) × ℝ → M := fun z => if P z ∈ e.source then e.symm (g z) else P z
        with hP'
      have hsame : ∀ z ∈ A, P' z = P z := by
        intro z hz
        simp only [hP', hg]
        rw [image_eq_zero_of_notMem_tsupport (show P z ∉ tsupport (χ x) from hz.2), mul_zero,
          zero_smul, add_zero]
        split_ifs with h
        · exact e.left_inv h
        · rfl
      have hg0 : ∀ q, g (q, 0) = e (π q) := fun q => by simp [hg, hP0]
      have hcover : ∀ q, (q, (0 : ℝ)) ∈ A ∪ B := by
        intro q
        by_cases h : π q ∈ tsupport (χ x)
        · have hs' : P (q, 0) ∈ e.source := by rw [hP0]; exact hχsupp x h
          refine Or.inr ⟨⟨hO0 q, hs'⟩, ?_⟩
          show g (q, 0) ∈ e.target
          rw [hg0, ← hP0]
          exact e.map_source hs'
        · exact Or.inl ⟨hO0 q, by show P (q, 0) ∉ _; rwa [hP0]⟩
      have hP's : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ P' (A ∪ B) := by
        rintro z (hz | hz)
        · exact (((hP.mono inter_subset_left).contMDiffAt (hAo.mem_nhds hz)).congr_of_eventuallyEq
            (eventually_of_mem (hAo.mem_nhds hz) hsame)).contMDiffWithinAt
        · have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun u => e.symm (g u)) B :=
            (contMDiffOn_chart_symm (x := x)).comp (hgs.mono inter_subset_left) fun u hu => hu.2
          exact ((h1.contMDiffAt (hBo.mem_nhds hz)).congr_of_eventuallyEq
            (eventually_of_mem (hBo.mem_nhds hz) fun u hu => if_pos hu.1.2)).contMDiffWithinAt
      have hP'0 : ∀ q, P' (q, 0) = π q := by
        intro q
        simp only [hP', hg0, hP0]
        split_ifs with h
        · exact e.left_inv h
        · rfl
      refine ⟨A ∪ B, P', hAo.union hBo, hcover, hP's, hP'0, fun q => ?_⟩
      rw [Finset.sum_insert hx, ← hPd q]
      have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ fun z : ℝ => (q, z) :=
        (contDiff_const.prodMk contDiff_id).contMDiff
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P (q, z)) 0 :=
        ((hP.contMDiffAt (hO.mem_nhds (hO0 q))).comp 0 hι.contMDiffAt).mdifferentiableAt (by simp)
      have hd' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P' (q, z)) 0 :=
        ((hP's.contMDiffAt ((hAo.union hBo).mem_nhds (hcover q))).comp 0
          hι.contMDiffAt).mdifferentiableAt (by simp)
      by_cases hq : π q ∈ tsupport (χ x)
      · have hsrc : π q ∈ e.source := hχsupp x hq
        have hev : ∀ᶠ z in 𝓝 (0 : ℝ), (q, z) ∈ B := by
          refine hι.continuous.continuousAt.preimage_mem_nhds (hBo.mem_nhds ?_)
          rcases hcover q with h | h
          · exact absurd hq (by simpa [hP0] using h.2)
          · exact h
        have h1 : (fun z => e (P' (q, z))) =ᶠ[𝓝 0]
            fun z => e (P (q, z)) + (z * χ x (P (q, z))) • v x q := by
          filter_upwards [hev] with z hz
          have hz' : P' (q, z) = e.symm (g (q, z)) := if_pos hz.1.2
          rw [hz']
          exact e.right_inv hz.2
        have hd1 : DifferentiableAt ℝ (fun z => e (P (q, z))) 0 :=
          mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas
            (chart_mem_atlas _ _) (show P (q, 0) ∈ e.source by rw [hP0]; exact hsrc)).comp
              (f := fun z => P (q, z)) 0 hd)
        have hd2 : DifferentiableAt ℝ (fun z => χ x (P (q, z))) 0 :=
          mdifferentiableAt_iff_differentiableAt.1
            (((hχs x).mdifferentiableAt (by simp)).comp (f := fun z => P (q, z)) 0 hd)
        have hd3 : HasDerivAt (fun z => (z * χ x (P (q, z))) • v x q)
            (χ x (π q) • v x q) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).mul hd2.hasDerivAt).smul_const (v x q)
          simpa [hP0] using this
        have h2 : fderiv ℝ (fun z => e (P' (q, z))) 0 1 =
            fderiv ℝ (fun z => e (P (q, z))) 0 1 + χ x (π q) • v x q := by
          rw [h1.fderiv_eq, fderiv_fun_add hd1 hd3.differentiableAt, add_apply,
            hd3.hasFDerivAt.fderiv]
          simp
        rw [mfderiv_chart_comp hd' (show P' (q, 0) ∈ _ by rw [hP'0]; exact hsrc),
          mfderiv_chart_comp hd (show P (q, 0) ∈ _ by rw [hP0]; exact hsrc), hP0, hP'0] at h2
        have h3 := congrArg (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q)) h2
        erw [tangentCoordChange_cancel (mem_chart_source _ _) hsrc, map_add, map_smul,
          tangentCoordChange_cancel (mem_chart_source _ _) hsrc] at h3
        exact h3.trans (add_comm _ _)
      · rw [image_eq_zero_of_notMem_tsupport hq, zero_smul]
        refine Eq.trans ?_ (zero_add _).symm
        have h1 : (fun z => P' (q, z)) =ᶠ[𝓝 0] fun z => P (q, z) := by
          filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds (hAo.mem_nhds
            (show (q, (0 : ℝ)) ∈ A from ⟨hO0 q, by show P (q, 0) ∉ _; rwa [hP0]⟩))] with z hz
          exact hsame _ hz
        exact congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L 1)
          (h1.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)))
  obtain ⟨O, P, hO, hO0, hP, hP0, hPd⟩ := key s
  refine ⟨O, P, hO, hO0, hP, hP0, fun q hq => ?_⟩
  rw [hPd q]
  set a := spaceDeriv (fun y => κ (q.1, y)) q.2 (1, 0) with ha
  set b := spaceDeriv (fun y => κ (q.1, y)) q.2 (0, 1) with hb
  have hι : HasFDerivAt (fun y : ℝ × ℝ => ((q.1, y) : ℝ × ℝ × ℝ))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q.2 := hasFDerivAt_prodMk_right q.1 q.2
  -- each term is a non-negative multiple of a square
  have hterm : ∀ x, π q ∈ (chartAt (ℝ × ℝ) x).source → w x q ≠ 0 ∧
      0 < (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (π q) x (π q)).det ∧
      (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (π q) x (π q)).det *
        det3 a b
          ((tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) ((w x q).2, -(w x q).1)).1,
            (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) ((w x q).2, -(w x q).1)).2, 0) =
        (w x q).1 ^ 2 + (w x q).2 ^ 2 := by
    intro x hx
    set L := tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (π q) x (π q) with hL
    have hdet : 0 < L.det := det_tangentCoordChange_self_pos rfl hx
    have hπd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => π (q.1, y)) q.2 :=
      (hπs.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have hE : ∀ u : ℝ × ℝ, fderiv ℝ (fun r => chartAt (ℝ × ℝ) x (π r)) q (0, u) =
        L ((spaceDeriv (fun y => κ (q.1, y)) q.2 u).1,
          (spaceDeriv (fun y => κ (q.1, y)) q.2 u).2.1) := by
      intro u
      have hdE : DifferentiableAt ℝ (fun r => chartAt (ℝ × ℝ) x (π r)) q :=
        mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas
          (chart_mem_atlas _ _) hx).comp (f := π) q (hπs.mdifferentiableAt (by simp)))
      rw [show fderiv ℝ (fun r => chartAt (ℝ × ℝ) x (π r)) q (0, u) =
          fderiv ℝ (fun y => chartAt (ℝ × ℝ) x (π (q.1, y))) q.2 u from
        (congrArg (fun L => L u) (HasFDerivAt.comp (f := fun y : ℝ × ℝ => ((q.1, y) : ℝ × ℝ × ℝ))
          q.2 hdE.hasFDerivAt hι).fderiv).symm]
      exact mfderiv_chart_comp hπd hx u
    have hHd : ∀ u : ℝ × ℝ, fderiv ℝ H q (0, u) =
        (spaceDeriv (fun y => κ (q.1, y)) q.2 u).2.2 := fun u =>
      (congrArg (fun L => L u) (HasFDerivAt.comp (f := fun y : ℝ × ℝ => ((q.1, y) : ℝ × ℝ × ℝ))
        q.2 ((hHs.differentiable (by simp)) q).hasFDerivAt hι).fderiv).symm
    have hwq : w x q = b.2.2 • L (a.1, a.2.1) - a.2.2 • L (b.1, b.2.1) := by
      simp only [hw, hE, hHd, ← ha, ← hb]
    refine ⟨?_, hdet, ?_⟩
    · intro h0
      rw [hwq, ← map_smul, ← map_smul, ← map_sub] at h0
      have h1 := injective_of_det_pos hdet (h0.trans (map_zero L).symm)
      have h2 : spaceDeriv (fun y => κ (q.1, y)) q.2 (b.2.2, -a.2.2) =
          b.2.2 • a + (-a.2.2) • b := by
        rw [ha, hb, ← spaceDeriv_add_smul]
        exact congrArg _ (by ext <;> simp)
      have h3 : b.2.2 • a + (-a.2.2) • b = 0 := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simpa [sub_eq_add_neg] using congrArg Prod.fst h1
        · simpa [sub_eq_add_neg] using congrArg Prod.snd h1
        · simp [mul_comm]
      have h4 := himm q hq ((h2.trans h3).trans
        (show spaceDeriv (fun y => κ (q.1, y)) q.2 0 = 0 by
          have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
              (fun y => κ (q.1, y)) q.2 :=
            (hκ.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt
              (n := ∞) (by simp)
          rw [spaceDeriv_eq_mfderiv hd]
          exact (congrArg _ (map_zero _)).trans (map_zero _)).symm)
      exact (hup q hq).ne' (congrArg Prod.fst h4)
    · have hc := tangentCoordChange_cancel hx (mem_chart_source (ℝ × ℝ) (π q))
        ((w x q).2, -(w x q).1)
      rw [← hL] at hc
      rw [← det3_liftPlane, liftPlane_apply, liftPlane_apply, liftPlane_apply, hc, hwq]
      simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  have hsum : det3 a b
      ((∑ x ∈ s, χ x (π q) • tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) (v x q) : ℝ × ℝ).1,
        (∑ x ∈ s, χ x (π q) • tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) (v x q) : ℝ × ℝ).2,
        0) =
      ∑ x ∈ s, χ x (π q) ^ 2 * det3 a b
        ((tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) ((w x q).2, -(w x q).1)).1,
          (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x (π q) (π q) ((w x q).2, -(w x q).1)).2, 0) := by
    simp only [hv, map_smul, smul_smul, det3, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, mul_zero, zero_sub]
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [hsum]
  obtain ⟨x₀, hx₀, h₀⟩ := mem_iUnion₂.1 (hs (mem_image_of_mem π hq))
  have hsrc₀ : π q ∈ (chartAt (ℝ × ℝ) x₀).source :=
    hχsupp x₀ (subset_tsupport _ (by simp [show χ x₀ (π q) = 1 from h₀]))
  refine Finset.sum_pos' (fun x hx => ?_) ⟨x₀, hx₀, ?_⟩
  · by_cases h : π q ∈ tsupport (χ x)
    · obtain ⟨-, hd, he⟩ := hterm x (hχsupp x h)
      exact mul_nonneg (sq_nonneg _)
        (nonneg_of_mul_nonneg_right (he.symm ▸ by positivity) hd)
    · simp [image_eq_zero_of_notMem_tsupport h]
  · obtain ⟨hne, hd, he⟩ := hterm x₀ hsrc₀
    have : 0 < (w x₀ q).1 ^ 2 + (w x₀ q).2 ^ 2 := by
      rcases (not_and_or.1 fun h : (w x₀ q).1 = 0 ∧ (w x₀ q).2 = 0 => hne (Prod.ext h.1 h.2))
        with h | h <;> positivity
    rw [show χ x₀ (π q) = 1 from h₀, one_pow, one_mul]
    exact pos_of_mul_pos_right (he.symm ▸ this) hd.le

end RibbonGraphB

end
