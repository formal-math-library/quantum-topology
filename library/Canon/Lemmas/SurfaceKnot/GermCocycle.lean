/-
The local cocycle of a colouring of a projection, on the complement of the surface.
-/
import Canon.Lemmas.SurfaceKnot.GermColouring
import Canon.Lemmas.SurfaceKnot.BelowBranch
import Canon.Lemmas.Covering.LocalCocycleExtension
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.Quandle.Automorphism

/-!
# The cocycle of a colouring of a projection

Off the lines below the branch points the complement of the surface is seen through transverse
sheets, and the flips through the sheets above nearby points form a local cocycle with values in
the automorphisms of the quandle.  It extends to all of the complement.  Near each point of the
surface the colour of that point, moved by the flips above it, is carried by the cocycle.

## Main definitions

* `SurfaceKnot.Family.IsGermCocycle`: a cocycle of the complement that extends the flips;
* `SurfaceKnot.Family.IsSeed`: colours near points of the surface carried by a cocycle.

## Main results

* `SurfaceKnot.Family.IsGermColouring.exists_isGermCocycle`: the extension;
* `SurfaceKnot.Family.IsGermCocycle.exists_isSeed`: seeds exist round every point of the surface.
-/

noncomputable section

open Set Filter Topology Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}
  {X : Type*} [Quandle X]

variable (e t) in
/-- A local cocycle of the complement that is given by the flips off the lines below the branch
points. -/
structure IsGermCocycle (c : M → X)
    (φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X) : Prop where
  /-- It is a local cocycle. -/
  isLocalCocycle : IsLocalCocycle φ
  /-- It undoes the flips of the sheets above the first point. -/
  apply_eq : ∀ y ∉ e.belowBranch t, ∀ z ∉ e.belowBranch t, ∀ x,
    φ y z • x = (e.sheetFlip t c y.1 (proj z.1)).symm x

variable (e t) in
/-- Colours on the part of the complement in an open set, carried by the cocycle, that near a
point of the surface in the set are its colour moved by the flips above it. -/
structure IsSeed (c : M → X)
    (φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X) (U : Set E4)
    (v : ↥(e.surface t)ᶜ → X) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The colours are carried by the cocycle. -/
  follows : ∀ y : ↥(e.surface t)ᶜ, y.1 ∈ U → ∀ᶠ z in 𝓝 y, v y = φ y z • v z
  /-- Near a point of the surface they are its colour moved by the flips. -/
  eventually_eq : ∀ a, e.toFun t a ∈ U → ∀ᶠ z in comap Subtype.val (𝓝 (e.toFun t a)),
    z ∉ e.belowBranch t → v z = e.sheetFlip t c (e.toFun t a) (proj z.1) (c a)

/-- The sheets above a point off the lines below the branch points are transverse. -/
theorem IsRegularAt.isImmersedAt_of_notMem_belowBranch (h : e.IsRegularAt t)
    {z : ↥(e.surface t)ᶜ} (hz : z ∉ e.belowBranch t) {d : M}
    (hd : d ∈ e.sheetsAbove t z.1) : e.IsImmersedAt t d := by
  by_contra hb
  obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
  exact hz ⟨d, hb, h1.symm, h2⟩

variable [CompactSpace M]

/-- Every point of the complement has points off the lines arbitrarily close to it. -/
theorem exists_notMem_belowBranch (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)
    {y : ↥(e.surface t)ᶜ} {N : Set ↥(e.surface t)ᶜ} (hN : N ∈ 𝓝 y) :
    ∃ z ∈ N, z ∉ e.belowBranch t := by
  by_cases hy : y ∈ e.belowBranch t
  · obtain ⟨W, hW, -, -, hsc, -⟩ := exists_nhds_belowBranch hfin hy hN
    obtain ⟨⟨z, hz⟩⟩ : Nonempty ↥(W \ e.belowBranch t) := PathConnectedSpace.nonempty
    exact ⟨z, hW hz.1, hz.2⟩
  · exact ⟨y, mem_of_mem_nhds hN, hy⟩

variable [T2Space M]

/-- **The flips of a colouring of a projection extend to a local cocycle of the complement.** -/
theorem IsGermColouring.exists_isGermCocycle {c : M → X} (hc : e.IsGermColouring t c)
    (h : e.IsRegularAt t) (hfin : {b | ¬ e.IsImmersedAt t b}.Finite) :
    ∃ φ, e.IsGermCocycle t c φ := by
  let ψ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X := fun y z =>
    ⟨(e.sheetFlip t c y.1 (proj z.1))⁻¹, inv_mem (Quandle.flipProduct_mem_automorphisms _ _ _)⟩
  obtain ⟨φ, hφ, hφψ⟩ := exists_isLocalCocycle_extension (ψ := ψ) (isClosed_belowBranch hfin)
    (fun y _ => Subtype.ext (by simp [ψ, h.sheetFlip_self]))
    (fun y hy => by
      have h1 := hc.eventually_sheetFlip_eq_mul h (z := y.1)
        (fun d hd => h.isImmersedAt_of_notMem_belowBranch hy hd)
        (fun d hd => absurd ⟨d, hd⟩ y.2)
      filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with w hw
      have h2 := hw fun d hd => absurd ⟨d, hd⟩ y.2
      filter_upwards [(proj.continuous.comp continuous_subtype_val).continuousAt.eventually h2]
        with z hz
      refine Subtype.ext ?_
      simp only [Function.comp_apply] at hz
      simp [ψ, hz])
    fun y hy N hN => exists_nhds_belowBranch hfin hy hN
  refine ⟨φ, hφ, fun y hy z hz x => ?_⟩
  rw [hφψ y hy z hz]
  rfl

namespace IsGermCocycle

variable {c : M → X} {φ : ↥(e.surface t)ᶜ → ↥(e.surface t)ᶜ → Quandle.automorphisms X}
  (hφ : e.IsGermCocycle t c φ) (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
  (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)

omit [T2Space M] in
include hfin in
/-- Colours carried on the complement near a point are those of the points off the lines. -/
theorem eventually_eq_of_eq_off_lines {U U' : Set E4} {v v' : ↥(e.surface t)ᶜ → X}
    (hv : e.IsSeed t c φ U v) (hv' : e.IsSeed t c φ U' v') {a : M} (ha : e.toFun t a ∈ U)
    (ha' : e.toFun t a ∈ U') :
    ∀ᶠ z in comap Subtype.val (𝓝 (e.toFun t a)), v z = v' z := by
  obtain ⟨N, hN, hNv⟩ : ∃ N ∈ 𝓝 (e.toFun t a), ∀ z : ↥(e.surface t)ᶜ, z.1 ∈ N →
      z ∉ e.belowBranch t → v z = v' z := by
    obtain ⟨N, hN, hNsub⟩ := mem_comap.1 ((hv.eventually_eq a ha).and (hv'.eventually_eq a ha'))
    exact ⟨N, hN, fun z hz hzL => ((hNsub hz).1 hzL).trans ((hNsub hz).2 hzL).symm⟩
  refine mem_comap.2 ⟨interior N ∩ U ∩ U', inter_mem (inter_mem (interior_mem_nhds.2 hN)
    (hv.isOpen.mem_nhds ha)) (hv'.isOpen.mem_nhds ha'), fun y hy => ?_⟩
  obtain ⟨z, ⟨⟨h1, h2⟩, hzN⟩, hzL⟩ := exists_notMem_belowBranch hfin
    (y := y) (Filter.inter_mem (Filter.inter_mem (hv.follows y hy.1.2) (hv'.follows y hy.2))
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hy.1.1)))
  show v y = v' y
  rw [h1, h2, hNv z (interior_subset hzN) hzL]

include hφ hc h hfin in
/-- A seed round an immersed point. -/
theorem exists_isSeed_of_isImmersedAt {a : M} (ha : e.IsImmersedAt t a) :
    ∃ U v, e.IsSeed t c φ U v ∧ e.toFun t a ∈ U := by
  classical
  have hK : IsClosed {y : E4 | ∃ b, ¬ e.IsImmersedAt t b ∧ proj y = e.shadow t b ∧
      lastCoord y ≤ e.level t b} := by
    have : {y : E4 | ∃ b, ¬ e.IsImmersedAt t b ∧ proj y = e.shadow t b ∧
        lastCoord y ≤ e.level t b} = ⋃ b ∈ {b | ¬ e.IsImmersedAt t b},
          {y | proj y = e.shadow t b ∧ lastCoord y ≤ e.level t b} := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rw [this]
    exact hfin.isClosed_biUnion fun b _ => (isClosed_eq proj.continuous continuous_const).inter
      (isClosed_le lastCoord.continuous continuous_const)
  have hnot : ∀ᶠ w in 𝓝 (e.toFun t a), ∀ b, ¬ e.IsImmersedAt t b → proj w = e.shadow t b →
      ¬ lastCoord w ≤ e.level t b := by
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨b, hb, hp, _⟩ =>
      hb (h.branch_alone b a hb hp ▸ ha)] with w hw b hb hp hle
    exact hw ⟨b, hb, hp, hle⟩
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 (((hc.eventually_sheetFlip_seed h ha).and
    hnot).and (e.eventually_mem_of_toFun_eq (t := t) (hc a) |> fun h' =>
      ((tendsto_const_nhds.prodMk_nhds tendsto_id :
        Tendsto (fun w : E4 => (t, w)) (𝓝 (e.toFun t a)) (𝓝 (t, e.toFun t a))).eventually h')))
  refine ⟨U, fun z => e.sheetFlip t c (e.toFun t a) (proj z.1) (c a),
    ⟨hUo, fun y hy => ?_, fun a' ha' => ?_⟩, haU⟩
  · obtain ⟨⟨hflip, hoff⟩, -⟩ := hU _ hy
    filter_upwards [(continuous_subtype_val.continuousAt).eventually (hUo.mem_nhds hy),
      (proj.continuous.comp continuous_subtype_val).continuousAt.eventually hflip] with z hz hz'
    rw [hφ.apply_eq y (fun ⟨b, hb, hp, hlt⟩ => hoff b hb hp hlt.le) z
      (fun ⟨b, hb, hp, hlt⟩ => (hU _ hz).1.2 b hb hp hlt.le)]
    simp only [Function.comp_apply] at hz'
    rw [← hz', Equiv.symm_apply_apply]
  · obtain ⟨⟨hflip, -⟩, hmem⟩ := hU _ ha'
    filter_upwards [((proj.continuous.tendsto _).comp tendsto_comap).eventually hflip] with z hz _
    simp only [Function.comp_apply] at hz
    rw [← hz, hmem a' rfl]
    rfl

include hφ hc h hfin in
/-- A seed round a branch point. -/
theorem exists_isSeed_of_not_isImmersedAt {b : M} (hb : ¬ e.IsImmersedAt t b) :
    ∃ U v, e.IsSeed t c φ U v ∧ e.toFun t b ∈ U := by
  classical
  have hnil : e.sheetsAbove t (e.toFun t b) = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun d hd => hb (by
      rw [← h.branch_alone b d hb (h.mem_sheetsAbove.1 hd).1]
      exact h.isImmersedAt_of_mem hd)
  have hin : Tendsto (fun w : E4 => (t, w)) (𝓝 (e.toFun t b)) (𝓝 (t, e.toFun t b)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨U, hU, hUo, hbU⟩ := eventually_nhds_iff.1 ((hc.eventually_sheetFlip_branch h hb).and
    (hin.eventually (e.eventually_mem_of_toFun_eq (t := t)
      (hc.eventually_eq_of_sheetsAbove_eq_nil hnil))))
  have hoff : ∀ y : ↥(e.surface t)ᶜ, y.1 ∈ U → y ∉ e.belowBranch t → ∀ z ∉ e.belowBranch t,
      φ y z • c b = c b := fun y hy hyL z hzL => by
    rw [hφ.apply_eq y hyL z hzL, Equiv.symm_apply_eq, (hU _ hy).1]
  have hlim : ∀ y ∈ e.belowBranch t, y.1 ∈ U →
      ∃ x, ∀ᶠ w in 𝓝 y, w ∉ e.belowBranch t → φ y w • c b = x := by
    intro y hy hyU
    obtain ⟨W, hW, hWo, hyW, hsc, -⟩ := exists_nhds_belowBranch hfin hy
      (inter_mem (hφ.isLocalCocycle.trans y)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (hUo.mem_nhds hyU)))
    have hlc : IsLocallyConstant fun w : ↥(W \ e.belowBranch t) => φ y w.1 • c b :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun w => by
        filter_upwards [continuous_subtype_val.continuousAt.eventually (hW w.2.1).1] with w' hw'
        rw [hw', mul_smul, hoff w.1 (hW w.2.1).2 w.2.2 w'.1 w'.2.2]
    obtain ⟨w₀⟩ : Nonempty ↥(W \ e.belowBranch t) := PathConnectedSpace.nonempty
    refine ⟨φ y w₀.1 • c b, ?_⟩
    filter_upwards [hWo.mem_nhds hyW] with w hw hwL
    exact hlc.apply_eq_of_preconnectedSpace ⟨w, hw, hwL⟩ w₀
  let v : ↥(e.surface t)ᶜ → X := fun y =>
    if hy : y ∈ e.belowBranch t ∧ y.1 ∈ U then (hlim y hy.1 hy.2).choose else c b
  have hv : ∀ y ∉ e.belowBranch t, v y = c b := fun y hy => dif_neg fun hy' => hy hy'.1
  refine ⟨U, v, ⟨hUo, fun y hyU => ?_, fun a' ha' => ?_⟩, hbU⟩
  · by_cases hy : y ∈ e.belowBranch t
    · have hspec := (hlim y hy hyU).choose_spec
      filter_upwards [hspec.eventually_nhds, hφ.isLocalCocycle.trans y,
        continuous_subtype_val.continuousAt.eventually (hUo.mem_nhds hyU)] with z hz hz' hzU
      have hvy : v y = (hlim y hy hyU).choose := dif_pos ⟨hy, hyU⟩
      by_cases hzL : z ∈ e.belowBranch t
      · obtain ⟨w, ⟨⟨h1, h2⟩, h3⟩, hwL⟩ := exists_notMem_belowBranch hfin
          (Filter.inter_mem (Filter.inter_mem hz hz') (hlim z hzL hzU).choose_spec)
        rw [hvy, ← h1 hwL, show v z = _ from dif_pos ⟨hzL, hzU⟩, ← h3 hwL, h2, mul_smul]
      · rw [hvy, hv z hzL, hz.self_of_nhds hzL]
    · filter_upwards [(isClosed_belowBranch hfin).isOpen_compl.mem_nhds hy] with z hz
      rw [hv y hy, hv z hz, hoff y hyU hy z hz]
  · obtain ⟨hflip, hmem⟩ := hU _ ha'
    refine Eventually.of_forall fun z hz => ?_
    rw [hv z hz, hmem a' rfl, hflip]

include hφ hc h hfin in
/-- Seeds exist round every point of the surface. -/
theorem exists_isSeed (a : M) : ∃ U v, e.IsSeed t c φ U v ∧ e.toFun t a ∈ U := by
  by_cases ha : e.IsImmersedAt t a
  · exact hφ.exists_isSeed_of_isImmersedAt hc h hfin ha
  · exact hφ.exists_isSeed_of_not_isImmersedAt hc h hfin ha

end IsGermCocycle

end Family

end SurfaceKnot
