/-
Isotopies off a graph that move its base points.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Shift
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Isotopies off a graph that move its base points

## Main definitions

* `Supplements.GraphHQFT.slideIso`: the isomorphism of `G`-graphs.
* `Supplements.GraphHQFT.way`: the way of a base point.

## Main results

* `Supplements.GraphHQFT.mapsTrack_slideIso`: the image of a track.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB Clasper
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x}
  {ψ : SupportedIsotopy (𝓡∂ (2 + 1)) P.space.W} (hψ : Disjoint ψ.support P.graph.support)

include hψ in
theorem toFun_eq_of_mem (t : ℝ) {w : P.space.W} (hw : w ∈ P.graph.support) : ψ.toFun t w = w :=
  ψ.fixed t w (hψ.notMem_of_mem_right hw)

include hψ in
theorem toFun_notMem (t : ℝ) {w : P.space.W} (hw : w ∉ P.graph.support) :
    ψ.toFun t w ∉ P.graph.support := fun h => by
  have h₁ := ψ.inv_fixed t (hψ.notMem_of_mem_right h)
  rw [ψ.left_inv] at h₁
  exact hw (h₁ ▸ h)

/-- The isotopy on the complement of the graph. -/
def slideAt (t : ℝ) : C(↥P.graph.supportᶜ, ↥P.graph.supportᶜ) :=
  ⟨fun w => ⟨ψ.toFun t w, toFun_notMem hψ t w.2⟩,
    ((ψ.contMDiff t).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The isotopy on the complement of the graph, as a homotopy. -/
def slide : (ContinuousMap.id ↥P.graph.supportᶜ).Homotopy (slideAt hψ 1) where
  toFun q := slideAt hψ q.1 q.2
  continuous_toFun := (ψ.contMDiff_toFun.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left w := Subtype.ext (ψ.map_zero w)
  map_one_left _ := rfl

include hψ in
theorem eventually_rise_notMem (e : P.graph.Stratum) {p : ℝ × ℝ} (hp : p ∈ P.graph.face e) :
    ∀ᶠ z in 𝓝 0, P.graph.rise e p z ∉ ψ.support :=
  (P.graph.mdifferentiableAt_rise e hp).continuousAt.eventually
    (ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds (hψ.notMem_of_mem_right
      (P.graph.mem_support_iff.2 ⟨e, p, hp, rfl⟩)))

variable {h : P.mapClass.Rep} {B : Basing P h} (hp : ψ.toFun 1 '' P.points = B.points)
  {m : HQFT.BasedMap.HomotopyClass X x ↥P.graph.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))}
  (hm : ∃ g : m.Rep, ∀ w, g.1.1 w = h.1.1 (slideAt hψ 1 w))

theorem boundaryPoints_subset (W : HQFT.Cobordism.{0} 2) :
    boundaryPoints W ⊆ (𝓡∂ (2 + 1)).boundary W.W := fun w hw => by
  rw [← W.range_union]
  exact hw.imp (fun ⟨m, _, h⟩ => ⟨m, h⟩) fun ⟨m, _, h⟩ => ⟨m, h⟩

theorem toFun_boundaryPoint (t : ℝ) {w : P.space.W} (hw : w ∈ boundaryPoints P.space) :
    ψ.toFun t w = w :=
  ψ.fixed_of_mem_boundary t (boundaryPoints_subset _ hw)

/-- The isomorphism of `G`-graphs at the end of the isotopy. -/
def slideIso : GGraph.Iso { P with mapClass := m } B.graph.toGGraph where
  toDiffeomorph := ψ.diffeo 1
  isPreserving := (HQFT.ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
    (Manifold.Orientation.preserves_of_diffeomorph_family _ ψ.diffeo ψ.contMDiff_toFun
      ψ.diffeo_zero 1)
  image_boundaryPoints := (image_congr fun w hw => toFun_boundaryPoint 1 hw).trans (image_id _)
  image_points := hp
  arc := .refl _
  coupon := .refl _
  legs_eq := (GGraph.Iso.refl P).legs_eq
  image_face e := (image_congr fun w hw => by
    obtain ⟨p, hp, rfl⟩ := hw
    exact toFun_eq_of_mem hψ 1 (P.graph.mem_support_iff.2 ⟨e, p, hp, rfl⟩)).trans
      ((GGraph.Iso.refl P).image_face e)
  framing_eq e p hp q hq h := by
    have key : ∀ e' : P.graph.Stratum, e' = e → q ∈ P.graph.face e' →
        P.graph.rise e p 0 = P.graph.rise e' q 0 → (∀ b, p.2 = level b ↔ q.2 = level b) ∧
          SameRay ℝ (velocity fun z => ψ.toFun 1 (P.graph.rise e p z))
            (velocity (P.graph.rise e' q)) := by
      rintro e' rfl hq h₁
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have h₂ := P.graph.injOn_thick e' (P.graph.face_subset e' hp h0)
        (P.graph.face_subset e' hq h0) h₁
      obtain rfl : p = q := Prod.ext (congrArg (·.1) h₂) (congrArg (·.2.1) h₂)
      have hv : velocity (fun z => ψ.toFun 1 (P.graph.rise e' p z)) =
          velocity (P.graph.rise e' p) :=
        congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1)
          (EventuallyEq.mfderiv_eq
            ((eventually_rise_notMem hψ e' hp).mono fun z hz => ψ.fixed 1 _ hz))
      exact ⟨fun _ => Iff.rfl, hv ▸ .refl _⟩
    exact key _ (by simp) hq ((toFun_eq_of_mem hψ 1
      (P.graph.mem_support_iff.2 ⟨e, p, hp, rfl⟩)).symm.trans h)
  mapClass_eq := by
    obtain ⟨g, hg⟩ := hm
    exact ⟨g, B.graph.rep, fun w w' hw => (congrArg h.1.1 (Subtype.ext hw)).trans (hg w).symm⟩

/-- The base point at the end of the isotopy. -/
def slidePoint (hp : ψ.toFun 1 '' P.points = B.points) (p : P.Point) : B.graph.Point :=
  ⟨slideAt hψ 1 p.1, by
    change ψ.toFun 1 p.1 ∈ boundaryPoints P.space ∪ B.points
    rcases p.2 with h | h
    · rw [toFun_boundaryPoint 1 h]
      exact .inl h
    · exact .inr (hp ▸ mem_image_of_mem _ h)⟩

/-- The way of a base point. -/
def way (p : P.Point) : Path.Homotopic.Quotient p.1 (slidePoint hψ hp p).1 :=
  .mk ((slide hψ).evalAt p.1)

/-- The image of a track runs back along the way of the base point. -/
theorem mapsTrack_slideIso {p : P.Point} {e : P.graph.Stratum} (γ : P.Track p e) :
    (slideIso hψ hp hm).MapsTrack (p := p) (q := slidePoint hψ hp p) γ
      ((way hψ hp p).symm.trans γ) := by
  have hc := P.graph.centre_mem_face e
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 (eventually_rise_notMem hψ e hc)
  obtain ⟨z₀, hz₀, hz₁⟩ : ∃ z₀ ∈ Ioc (0 : ℝ) 1, z₀ < η :=
    ⟨min (η / 2) 1, ⟨lt_min (half_pos hη) one_pos, min_le_right _ _⟩,
      (min_le_left _ _).trans_lt (half_lt_self hη)⟩
  have hf : ∀ t, ∀ z ∈ Ioc 0 z₀, ψ.toFun t (P.graph.rise e (1 / 2, 1 / 2) z) =
      P.graph.rise e (1 / 2, 1 / 2) z := fun t z hz => ψ.fixed t _ <| H <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz.1]
    exact hz.2.trans_lt hz₁
  let w : ↥P.graph.supportᶜ := ⟨P.graph.rise e (1 / 2, 1 / 2) z₀, P.graph.rise_notMem e hc hz₀⟩
  obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above e (x := w) (P.graph.rise_mem_above e hc hz₀)
    (P.graph.copy_mem_above e)
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have hw : ∀ t, slideAt hψ t w = w := fun t => Subtype.ext (hf t z₀ ⟨hz₀.1, le_rfl⟩)
  let δ₁ := δ.trans ρ.symm
  let δ₁' : Path (slidePoint hψ hp p).1 w :=
    (δ₁.map (slideAt hψ 1).continuous).cast rfl (hw 1).symm
  have hδ : Path.Homotopic.Quotient.mk (δ₁.trans ρ) = .mk δ := by
    simp [δ₁, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  refine ⟨w, w, δ₁, δ₁', ρ, ρ, hδ, ?_, fun s => rfl, fun s => ⟨hρ s, hρ s⟩, (1 / 2, 1 / 2), hc, z₀,
    hz₀, toFun_eq_of_mem hψ 1 (P.graph.mem_support_iff.2 ⟨e, _, hc, rfl⟩), rfl, fun z hz => ?_⟩
  · have h₁ : (Path.Homotopic.Quotient.mk δ₁) = (way hψ hp p).trans (.mk δ₁') := by
      refine Eq.trans (Eq.trans ?_ (congrArg (Path.Homotopic.Quotient.cast · rfl (hw 1).symm)
        (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt (slide hψ) δ₁)))) ?_
      · refine (Path.Homotopic.Quotient.trans_refl (.mk δ₁)).symm.trans
          (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_)))
        change δ₁.trans (.refl w) t = (δ₁.map _).trans ((slide hψ).evalAt w) t
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        exacts [rfl, (hw _).symm]
      · refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
        exact (Path.trans_apply ((slide hψ).evalAt p.1) (δ₁.map _) t).trans
          (Path.trans_apply ((slide hψ).evalAt p.1) δ₁' t).symm
    rw [← hδ, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, h₁]
    simp [← Path.Homotopic.Quotient.trans_assoc]
  · change ψ.toFun 1 _ ∈ _
    rw [hf 1 z hz]
    exact P.graph.rise_mem_above e hc ⟨hz.1, hz.2.trans hz₀.2⟩

/-- A track and its image differ by an element that depends only on the base point. -/
theorem differsBy_of_mapsTrack {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
    {p : P.Point} {q : B.graph.Point} {e e' : P.graph.Stratum} (he : e' = e) {γ : P.Track p e}
    {γ' : B.graph.Track q e'} (H : (slideIso hψ hp hm).MapsTrack (p := p) γ γ') {a : G}
    (ha : GGraph.DiffersBy φ B.graph.rep h (.refl (slidePoint hψ hp p).1) (way hψ hp p) a) :
    GGraph.DiffersBy φ B.graph.rep h γ' γ a := by
  subst he
  obtain rfl : q = slidePoint hψ hp p := Subtype.ext ((slideIso hψ hp hm).eq_of_mapsTrack H)
  obtain rfl := (slideIso hψ hp hm).mapsTrack_unique (mapsTrack_slideIso hψ hp hm γ) H
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective ((way hψ hp p).symm.trans γ)
  have h₁ := ha.trans_mk δ δ fun _ => rfl
  rw [hδ, Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans] at h₁
  exact h₁

end Supplements.GraphHQFT

end
