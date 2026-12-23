/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Degree
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Collar
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Parts

/-!
# The cylinder over a surface as a part of a coloured cobordism

The arcs of a coloured `G`-graph that end on a coloured surface continue the segments over the
marked points in the cylinder over this surface.  A track of such a segment gives one of the arc,
with an isomorphic colour.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.cylinderMap`: the map of the tracks.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.cylinderOver`: the isomorphisms of the colours.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.cylinderOver_iso`: they are those of the surface.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open MarkedSurface (Track Arrival tile tile_half pushed half_mem tail shift posts postProj postPath
  postPoint postGraph postProj_mem postProj_copy pathElem elem_postGraph point_eq_of_path IsSmall)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)
  {r : M.marks → ℝ} (hr : M.AreSizes r) (hf : f.EndsIn fun a => M.tile a (r a)) {n : ℕ}
  (e : M.marks ≃ Fin n)

/-- A path in the surface has the same element of `G` as its image. -/
theorem elem_map_offMarks {p p' : M.Point} (β : Path.Homotopic.Quotient p.1 p'.1) :
    GGraph.elem φ (p := f.point p) (q := f.point p') (β.map f.offMarks) = pathElem φ β := by
  obtain rfl := point_eq_of_path β
  exact f.elem_loop β

include hf in
/-- The line to a marked point is above the arc that ends there. -/
theorem toFun_tail_mem (a : M.marks) {s : I} (hs : s < 1) :
    f.toFun (tail (hr.1 a) (half_mem hr a) s) ∈ P.graph.above (.inl (f.tip a).1) := by
  have h : (s : ℝ) < 1 := hs
  have hz : (1 - (s : ℝ)) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith [s.2.1]⟩
  refine ⟨(1 / 2, level (f.tip a).2, 1 - s),
    ⟨⟨by norm_num, RibbonGraph.level_mem _, hz⟩, sub_pos.2 h⟩, ?_⟩
  refine (hf a (1 / 2, 1 - s) ⟨by norm_num, hz⟩).symm.trans (congrArg f.toFun ?_)
  exact (tile_half _).trans (congrArg (shift a) (mul_comm _ _))

include hf in
/-- The track of an arc that a path to the pushed marked point gives. -/
theorem track_ofPath {p : M.Point} {a : M.marks} (δ : Path p.1 (pushed (hr.1 a) (half_mem hr a)))
    (ρ : Path (f.offMarks (pushed (hr.1 a) (half_mem hr a))) (P.graph.copy (.inl (f.tip a).1)))
    (hρ : ∀ s, (ρ s : P.space.W) ∈ P.graph.above (.inl (f.tip a).1)) :
    f.track (Track.ofPath (hr.1 a) (half_mem hr a) (.mk δ)) =
      .mk ((δ.map f.offMarks.continuous).trans ρ) := by
  let γ := Arrival.ofPath (hr.1 a) (half_mem hr a) δ
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hγ : ∀ s : I, γ.1 (t * s) = δ s := fun s => by
    refine (Path.trans_apply _ _ _).trans ((dif_pos ?_).trans (congrArg (fun s => (δ s : M.M))
      (Subtype.ext ?_)))
    · change 1 / 2 * (s : ℝ) ≤ 1 / 2
      linarith [s.2.2]
    · change 2 * (1 / 2 * (s : ℝ)) = s
      ring
  have ht : f.IsAbove γ t := by
    refine ⟨Subtype.mk_lt_mk.2 (by norm_num), fun s hs hs' => ?_⟩
    have h₁ : (1 / 2 : ℝ) ≤ s := hs
    have h₂ : (s : ℝ) < 1 := hs'
    exact (congrArg (fun m => f.toFun m ∈ P.graph.above _) (trans_apply_of_le _ _ h₁)).mpr
      (f.toFun_tail_mem hr hf a (Subtype.coe_lt_coe.1 (by change 2 * (s : ℝ) - 1 < 1; linarith)))
  have h₁ : (⟨γ.1 t, γ.2.1 t ht.1⟩ : ↥M.marksᶜ) = pushed (hr.1 a) (half_mem hr a) :=
    Subtype.ext (by simpa using hγ 1)
  refine (f.track_eq γ ht (ρ := ρ.cast (congrArg f.offMarks h₁) rfl) hρ).trans ?_
  have key : ∀ {w v : ↥M.marksᶜ} (h : w = v) (α : Path p.1 w) (α' : Path p.1 v)
      (_ : ∀ s, α s = α' s) (ρ : Path (f.offMarks v) (P.graph.copy (.inl (f.tip a).1))),
      (α.map f.offMarks.continuous).trans (ρ.cast (congrArg f.offMarks h) rfl) =
        (α'.map f.offMarks.continuous).trans ρ := by
    rintro w _ rfl α α' h ρ
    obtain rfl : α = α' := Path.ext (funext h)
    rfl
  exact congrArg _ (key h₁ _ _ (fun s => Subtype.ext (hγ s)) ρ)

/-- The tracks of the segments over the marked points give tracks of the arcs that end there. -/
def cylinderMap : GGraph.TrackMap φ (M.cylinderGraph hr e).toXGraph P.toXGraph where
  map := f.offMarks.comp (postProj hr e)
  map_mem q := .inl (f.toFun_mem_boundaryPoints (postProj_mem hr e q.1 q.2))
  arc i := (f.tip (e.symm i)).1
  map_copyPoint i q := by
    have h₁ : ((q.1.1, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨q.2.1, by norm_num⟩
    exact ⟨⟨(q.1.1, level (f.tip (e.symm i)).2), q.2.1, RibbonGraph.level_mem _⟩,
      Subtype.ext (hf (e.symm i) _ h₁)⟩
  detour β := β.map (f.offMarks.comp (postProj hr e))
  detour_eq _ := rfl
  track {q i} τ := f.track (Track.ofPath (hr.1 _) (half_mem hr _) (postPath hr e τ))
  track_eq {q i} τ ρ hρ := by
    induction τ using Path.Homotopic.Quotient.ind with | mk τ =>
    have h := f.track_ofPath hr hf (a := e.symm i) (p := postPoint hr e q)
      ((τ.map (postProj hr e).continuous).cast rfl (postProj_copy hr e i).symm)
      (ρ.cast (congrArg f.offMarks (postProj_copy hr e i).symm) rfl) fun s => by
        obtain ⟨q, hq⟩ := hρ s
        exact (congrArg (fun w : ↥P.graph.supportᶜ => (w : P.space.W) ∈ _) hq).mpr
          (P.graph.copyPoint_mem_above _ _)
    have key : ∀ {w v : ↥M.marksᶜ} (h : v = w) (α : Path (postPoint hr e q).1 w)
        {u : ↥P.graph.supportᶜ} (ρ : Path (f.offMarks w) u),
        ((α.cast rfl h).map f.offMarks.continuous).trans (ρ.cast (congrArg f.offMarks h) rfl) =
          (α.map f.offMarks.continuous).trans ρ := by
      rintro w _ rfl α u ρ
      rfl
    exact h.trans (congrArg Path.Homotopic.Quotient.mk (key (postProj_copy hr e i).symm
      (τ.map (postProj hr e).continuous) ρ))
  elem_detour {q q'} β := by
    refine Eq.trans ?_ ((f.elem_map_offMarks (p := postPoint hr e q) (p' := postPoint hr e q')
      (β.map (postProj hr e))).trans (elem_postGraph hr e φ β).symm)
    induction β using Path.Homotopic.Quotient.ind with | mk β => rfl

/-- The isomorphisms of the colours are natural for paths between base points. -/
theorem colourIso_natural {p p' : M.Point} {a : M.marks} {s ε : ℝ} (hs : IsSmall a s)
    (hε : ε ∈ Ioo 0 s) (β : Path.Homotopic.Quotient p.1 p'.1)
    (δ : Path.Homotopic.Quotient p'.1 (pushed hs hε))
    (δ' : Path.Homotopic.Quotient p.1 (pushed hs hε)) (h : β.trans δ = δ') (b : G)
    (hb : pathElem φ β = b) (h' hb') :
    f.colourIso (Track.ofPath hs hε δ') _ (f.mapsTrack_iff.2 rfl) ≪≫
        P.colouring.iso (p := f.point p) (q := f.point p') (β.map f.offMarks)
          (f.track (Track.ofPath hs hε δ)) (f.track (Track.ofPath hs hε δ')) h' b hb' =
      isoAlong hs hε β δ δ' h b hb ≪≫ (S.action.F b).mapIso
        (f.colourIso (Track.ofPath hs hε δ) _ (f.mapsTrack_iff.2 rfl)) := by
  obtain rfl := point_eq_of_path β
  exact f.colourIso_comp β _ (f.mapsLoop_iff.2 rfl) _ _ _ _ (by rw [← h, Track.ofPath_trans]) h' _ _
    b hb hb'

/-- The colours of the segments over the marked points are those of the arcs that end there. -/
def cylinderOver : (M.cylinderGraph hr e).colouring.toPrecolouring.Over P.colouring.toPrecolouring
    (f.cylinderMap hr hf e) where
  iso {q i} τ := f.colourIso (Track.ofPath (hr.1 _) (half_mem hr _) (postPath hr e τ)) _
    (f.mapsTrack_iff.2 rfl)
  iso_natural {q q' i} β τ τ' hτ hτ' a ha ha' := by
    induction β using Path.Homotopic.Quotient.ind with | mk β =>
    exact f.colourIso_natural (hr.1 _) (half_mem hr _) (p := postPoint hr e q)
      (p' := postPoint hr e q') (.mk (β.map (postProj hr e).continuous)) _ _ _ a _ hτ' ha'

/-- A segment over a marked point and the arc that ends there have the same colours, by the
isomorphisms of the surface onto both. -/
theorem cylinderOver_iso {i : Fin n} {a : M.marks} (hi : e.symm i = a)
    {q : (M.cylinderGraph hr e).Point} {τ : (M.cylinderGraph hr e).Track q (.inl i)} {p : M.Point}
    {γ : M.Track p a} (h : M.Projects hr e τ γ) {p' : P.Point} {τ' : P.Track p' (.inl (f.tip a).1)}
    (h' : MarkedSurface.MapsTrack f.toFun γ τ') :
    (f.cylinderMap hr hf e).point q = p' ∧ (f.cylinderMap hr hf e).track τ ≍ τ' ∧ ∃ e₁ e₂,
      (f.cylinderOver hr hf e).iso τ ≪≫ eqToIso e₁ = eqToIso e₂ ≪≫ f.colourIso γ τ' h' := by
  subst hi
  obtain ⟨rfl, rfl⟩ := h.eq
  obtain rfl := f.eq_point h'
  obtain rfl := f.mapsTrack_iff.1 h'
  exact ⟨rfl, .rfl, rfl, rfl, (Iso.trans_refl _).trans (Iso.refl_trans _).symm⟩

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
