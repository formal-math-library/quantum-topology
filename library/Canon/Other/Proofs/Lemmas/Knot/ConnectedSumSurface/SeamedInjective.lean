import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Seamed

/-!
# The glued line surfaces are injective

If the two sides are injective on fundamental groups in the union and the two line surfaces are
injective and line injective, then a piece of the glued surface that returns to the seam can be
pushed along a line into it, so the glued surface is injective on fundamental groups.

## Main results

* `Canon.ConnectedSumSurface.SeamedLines.exists_path_in_seam_glued`
* `Canon.ConnectedSumSurface.SeamedLines.exists_word_glued`
* `Canon.ConnectedSumSurface.SeamedLines.isPi1Injective_glued`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval
open Canon.TorusExamples (expPair continuous_expPair)

namespace Canon.ConnectedSumSurface.SeamedLines

variable {M : Bool → Type} [∀ s, TopologicalSpace (M s)] {X : Type} [TopologicalSpace X]
  (S : SeamedLines M X)

/-- The halves of the space. -/
def half (s : Bool) : Set X := range (S.incl s)

theorem isClosed_half (s : Bool) : IsClosed (S.half s) :=
  (S.isClosedEmbedding_incl s).isClosed_range

theorem half_union : S.half true ∪ S.half false = univ := S.range_union

theorem half_inter : S.half true ∩ S.half false ⊆ S.seam := Subset.rfl

theorem seam_subset_half (s : Bool) : S.seam ⊆ S.half s := by
  cases s
  exacts [inter_subset_right, inter_subset_left]

/-- The seam is an image of a rectangle. -/
theorem exists_seam_chart : ∃ f : C(Icc (-(π / 2)) (π / 2) × Icc (-π) π, S.seam),
    Function.Surjective f := by
  let g : Icc (-(π / 2)) (π / 2) × Icc (-π) π → X := fun w =>
    S.incl true ((S.surface true).torus (expPair (w.1, w.2)))
  have hg : ∀ w, g w ∈ S.seam := fun w => (S.incl_mem_seam_iff true _).2 ⟨_, by
    rw [seamSign_expPair]
    simpa [SeamPaths.sideSign] using Real.cos_nonneg_of_mem_Icc w.1.2, rfl⟩
  refine ⟨⟨fun w => ⟨g w, hg w⟩, (Continuous.subtype_mk (by
    simp only [g]
    exact (S.incl true).continuous.comp ((S.surface true).torus.continuous.comp
      (continuous_expPair.comp (by fun_prop)))) _)⟩, fun z => ?_⟩
  obtain ⟨x, hx⟩ := z.2.1
  obtain ⟨w, hw, rfl⟩ := (S.incl_mem_seam_iff true x).1 (hx ▸ z.2)
  have hre : 0 ≤ (w.1 : ℂ).re := by simpa [seamSign, SeamPaths.sideSign] using hw
  refine ⟨(⟨(w.1 : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)⟩,
    ⟨(w.2 : ℂ).arg, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩), Subtype.ext ?_⟩
  show S.incl true ((S.surface true).torus (Circle.exp _, Circle.exp _)) = _
  rw [Circle.exp_arg, Circle.exp_arg]
  exact hx

theorem isCompact_seam : IsCompact S.seam := by
  obtain ⟨f, hf⟩ := S.exists_seam_chart
  have := isCompact_univ.image f.continuous
  rw [image_univ, hf.range_eq] at this
  exact isCompact_iff_isCompact_univ.2 this

theorem locallyPathConnectedSpace_seam [T2Space X] : LocallyPathConnectedSpace S.seam := by
  obtain ⟨f, hf⟩ := S.exists_seam_chart
  have : LocallyPathConnectedSpace (Icc (-(π / 2)) (π / 2)) :=
    (convex_Icc (-(π / 2)) (π / 2)).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Icc (-π) π) := (convex_Icc (-π) π).locallyPathConnectedSpace
  exact (f.continuous.isClosedMap.isQuotientMap f.continuous hf).locallyPathConnectedSpace

/-- A path of the glued surface in a half is a path of that side. -/
theorem exists_sidePath (s : Bool) {a b : S.glued} (α : Path a b)
    (hα : ∀ t, (α t : X) ∈ S.half s) :
    ∃ (x y : (S.surface s).carrier) (ea : S.toGlued s x = a) (eb : S.toGlued s y = b)
      (γ : Path x y), α = (γ.map (S.toGlued s).continuous).cast ea.symm eb.symm := by
  choose z hz using hα
  have hzm : ∀ t, z t ∈ (S.surface s).carrier := fun t =>
    S.mem_carrier_of_mem_glued s (by rw [hz]; exact (α t).2)
  have hzc : Continuous z := (S.isClosedEmbedding_incl s).isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hz] using α.continuous.subtype_val)
  refine ⟨⟨z 0, hzm 0⟩, ⟨z 1, hzm 1⟩, Subtype.ext ((hz 0).trans (congrArg Subtype.val α.source)),
    Subtype.ext ((hz 1).trans (congrArg Subtype.val α.target)),
    ⟨⟨fun t => ⟨z t, hzm t⟩, hzc.subtype_mk _⟩, rfl, rfl⟩, ?_⟩
  ext t
  exact (hz t).symm

/-- A line between seam parameters gives a path in the seam. -/
theorem seg_mem_seam (s : Bool) (k : ℤ) {u u' : ℝ}
    (h : ∀ v ∈ uIcc u u', 0 ≤ SeamPaths.sideSign s * Real.cos v) (t : I) :
    (S.toGlued s ((S.surface s).line k (Path.segment u u' t)) : X) ∈ S.seam := by
  refine (S.incl_mem_seam_iff s _).2 ⟨_, ?_, rfl⟩
  show 0 ≤ seamSign s (expPair _)
  rw [seamSign_expPair]
  exact h _ (segment_eq_uIcc u u' ▸ Path.range_segment u u' ▸ mem_range_self t)

variable (hincl : ∀ (s : Bool) {a b : M s} (γ δ : Path a b),
    (γ.map (S.incl s).continuous).Homotopic (δ.map (S.incl s).continuous) → γ.Homotopic δ)
  (hline : ∀ s, (S.surface s).IsLineInjective)

include hincl in
/-- A path of one side that is homotopic in the union to a path in it is homotopic in the side. -/
theorem homotopic_side (s : Bool) {x y : (S.surface s).carrier} (γ : Path x y) {a b : X}
    (ea : S.incl s x = a) (eb : S.incl s y = b) (δ : Path (x : M s) y) (β : Path a b)
    (hδ : ∀ t, S.incl s (δ t) = β t)
    (h : (((γ.map (S.toGlued s).continuous).map continuous_subtype_val).cast ea.symm
      eb.symm).Homotopic β) : (γ.map continuous_subtype_val).Homotopic δ := by
  refine hincl s _ _ ?_
  subst ea eb
  obtain rfl : β = δ.map (S.incl s).continuous := Path.ext (funext fun t => (hδ t).symm)
  exact h

include hincl hline in
/-- A piece of the glued surface that returns to the seam can be pushed into it. -/
theorem exists_path_in_seam_glued (s : Bool) (a b : S.glued) (_ : (a : X) ∈ S.seam)
    (_ : (b : X) ∈ S.seam) (α : Path a b) (hα : ∀ t, (α t : X) ∈ S.half s)
    (β : Path (a : X) b) (hβ : ∀ t, β t ∈ S.seam)
    (hαβ : (α.map continuous_subtype_val).Homotopic β) :
    ∃ η : Path a b, (∀ t, (η t : X) ∈ S.seam) ∧ α.Homotopic η := by
  obtain ⟨x, y, rfl, rfl, γ, rfl⟩ := S.exists_sidePath s α hα
  choose B hB using fun t => S.seam_subset_half s (hβ t)
  have hBc : Continuous B := (S.isClosedEmbedding_incl s).isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hB] using β.continuous)
  have hinj := (S.isClosedEmbedding_incl s).injective
  let δ : Path (x : M s) y :=
    ⟨⟨B, hBc⟩, hinj ((hB 0).trans β.source), hinj ((hB 1).trans β.target)⟩
  have hδ := S.homotopic_side hincl s γ rfl rfl δ β hB hαβ
  choose z hz0 hz using fun t => (S.incl_mem_seam_iff s (δ t)).1
    ((hB t).symm ▸ hβ t : S.incl s (B t) ∈ S.seam)
  obtain ⟨w, hw⟩ : ∃ w, (S.surface s).plane w = x := by
    refine ⟨(((z 0).1 : ℂ).arg, ((z 0).2 : ℂ).arg), ?_⟩
    show (S.surface s).torus (Circle.exp _, Circle.exp _) = _
    rw [Circle.exp_arg, Circle.exp_arg]
    exact (hz 0).symm.trans δ.source
  obtain ⟨L, -, hL⟩ := (S.surface s).exists_plane_lift δ.toContinuousMap
    (fun t => ⟨z t, (hz t).symm⟩) (w := w) (hw.trans δ.source.symm)
  obtain ⟨k, -, e₀, e₁, hγ⟩ := hline s γ L ((hL 0).trans δ.source) ((hL 1).trans δ.target) (by
    convert hδ using 1
    ext t
    exact hL t)
  have hseg : ∀ v ∈ uIcc (L 0).1 (L 1).1, 0 ≤ SeamPaths.sideSign s * Real.cos v := by
    refine forall_uIcc_of_forall (P := fun v => 0 ≤ SeamPaths.sideSign s * Real.cos v)
      ⟨fun t => (L t).1, by fun_prop⟩ fun t => ?_
    show 0 ≤ SeamPaths.sideSign s * Real.cos (L t).1
    rw [← seamSign_expPair s (L t),
      show expPair (L t) = z t from (S.surface s).isEmbedding_torus.injective ((hL t).trans (hz t))]
    exact hz0 t
  refine ⟨((((Path.segment (L 0).1 (L 1).1).map ((S.surface s).line k).continuous).map
    (S.toGlued s).continuous)).cast (congrArg _ e₀.symm) (congrArg _ e₁.symm),
    fun t => S.seg_mem_seam s k hseg t, ?_⟩
  have h := (hγ.map (S.toGlued s)).trans ((((SimplyConnectedSpace.paths_homotopic _
    (Path.segment (L 0).1 (L 1).1)).map ((S.surface s).line k)).pathCast e₀.symm e₁.symm).map
      (S.toGlued s))
  convert h using 1 <;> ext t <;> rfl

variable [T2Space X] [∀ s, LocallyPathConnectedSpace (S.surface s).carrier]
  (hnull : ∀ z : S.glued, ∃ N ∈ 𝓝 z, ∀ (a : S.glued) (l : Path a a),
    range l ⊆ N → l.Homotopic (Path.refl a))

include hnull in
/-- Every path of the glued surface is a word. -/
theorem exists_word_glued {a b : S.glued} (γ : Path a b) :
    SeamPaths.HasWords S.glued S.seam S.half (Path.Homotopic.Quotient.mk γ) := by
  refine SeamPaths.exists_word_of_local S.isClosed_half S.half_union S.half_inter
    S.isCompact_seam.isClosed (fun z hz => ?_) γ
  have : ∀ s, LocallyPathConnectedSpace ((Subtype.val ⁻¹' S.half s : Set S.glued)) := fun s => by
    have he : IsEmbedding (S.toGlued s) := IsEmbedding.of_comp (map_continuous _)
      continuous_subtype_val ((S.isClosedEmbedding_incl s).isEmbedding.comp IsEmbedding.subtypeVal)
    have hr : range (S.toGlued s) = Subtype.val ⁻¹' S.half s := by
      refine subset_antisymm (range_subset_iff.2 fun x => mem_range_self _) fun w hw => ?_
      obtain ⟨x, hx⟩ := hw
      exact ⟨⟨x, S.mem_carrier_of_mem_glued s (by rw [hx]; exact w.2)⟩, Subtype.ext hx⟩
    rw [← hr]
    exact locallyPathConnectedSpace_of_isLocalHomeomorph he.toHomeomorph.symm.isLocalHomeomorph
  obtain ⟨N, hN, hl⟩ := hnull z
  exact SeamPaths.exists_nhds_hasWords S.half_union S.half_inter
    (fun s => S.seam_subset_half s hz) hN hl

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → X} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
  {c : S.seam × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding c)
  (hc0 : ∀ x : S.seam, c (x, ⟨0, by simp⟩) = x)
  (hside : ∀ s, ∀ z ∈ range c,
    z ∈ S.half s ↔ 0 ≤ SeamPaths.sideSign s * TwoSidedLift.height c z)

omit [∀ s, LocallyPathConnectedSpace (S.surface s).carrier] in
include hincl hline hp hsurj hc hc0 hside in
/-- A word in the glued surface that is homotopic in the union to a path in a half is a path of
that half. -/
theorem exists_mem_half_glued {n : ℕ} {s : Bool} {a b : S.glued}
    {q : Path.Homotopic.Quotient a b} (hn : SeamPaths.Word S.glued S.seam S.half n s s q)
    (β : Path (a : X) b) (hβ : ∀ t, β t ∈ S.half s)
    (hqβ : q.map (SeamPaths.incl S.glued) = .mk β) :
    ∃ γ : Path a b, (∀ t, (γ t : X) ∈ S.half s) ∧ q = .mk γ := by
  have := S.locallyPathConnectedSpace_seam
  exact SeamPaths.exists_rel_mem_half S.isCompact_seam hc hc0 hside hp
    (R := fun {_ _} => Eq) (fun _ => rfl) (fun h h' => h ▸ h' ▸ rfl)
    (fun s a b ha hb α hα β hβ h =>
      (S.exists_path_in_seam_glued hincl hline s a b ha hb α hα β hβ h).imp fun _ h =>
        ⟨h.1, Path.Homotopic.Quotient.eq.2 h.2⟩)
    (fun h h' => h.trans h') (fun h => h ▸ rfl) hsurj hn β hβ hqβ

include hincl hline hnull hp hsurj hc hc0 hside in
/-- The glued surface is injective on fundamental groups. -/
theorem isPi1Injective_glued (hinj : ∀ s, IsPi1Injective (S.surface s).carrier) :
    IsPi1Injective S.glued := by
  intro a
  refine (fundamentalGroup_map_injective_iff _ a).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨s, hs⟩ := SeamPaths.mem_or_mem S.half_union (a : X)
  obtain ⟨n, hn⟩ := S.exists_word_glued hnull l s s hs hs
  obtain ⟨γ, hγ, hlγ⟩ := S.exists_mem_half_glued hincl hline hp hsurj hc hc0 hside hn
    (Path.refl (a : X)) (fun _ => hs) hq
  obtain ⟨x, y, rfl, ey, δ, rfl⟩ := S.exists_sidePath s γ hγ
  obtain rfl : y = x := Subtype.ext ((S.isClosedEmbedding_incl s).injective
    (congrArg Subtype.val ey))
  rw [hlγ] at hq ⊢
  have hδ := S.homotopic_side hincl s δ rfl rfl (Path.refl _) (Path.refl _) (fun _ => rfl)
    (Path.Homotopic.Quotient.eq.1 hq)
  have hnull' := (fundamentalGroup_map_injective_iff _ y).1 (hinj s y) (.mk δ)
    (Path.Homotopic.Quotient.eq.2 hδ)
  rw [← Path.Homotopic.Quotient.mk_refl] at hnull' ⊢
  exact Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.Quotient.eq.1 hnull').map (S.toGlued s))

end Canon.ConnectedSumSurface.SeamedLines

end
