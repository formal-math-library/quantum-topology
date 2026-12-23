/-
Composites with other base points.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Shift

/-!
# Composites with other base points

If the colours of a composite are kept for other base points, then this is a composite, too.

## Main definitions

* `Supplements.GraphHQFT.Shift.KeepsEnd`: identifications of an end with the same colours.
* `Supplements.GraphHQFT.Shift.composite`: the composite with the other base points.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

theorem compIso_between {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (T : GroupAction G C) {a b c : G} {A B D A' B' D' : C} (h : a * b = c) (f : A ≅ (T.F a).obj B)
    (g : B ≅ (T.F b).obj D) (f' : A' ≅ (T.F a).obj B') (g' : B' ≅ (T.F b).obj D') (i : D ≅ D') :
    (T.compIso h f g ≪≫ (T.F c).mapIso i ≪≫ (T.compIso h f' g').symm) ≪≫ f' =
      f ≪≫ (T.F a).mapIso (g ≪≫ (T.F b).mapIso i ≪≫ g'.symm) := by
  have hn := (T.mulIso h).hom.naturality i.hom
  simp only [Functor.comp_map] at hn
  ext
  simp [GroupAction.compIso, transIso]

theorem DiffersBy.mul_eq_one {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}
    {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G} {g : P.mapClass.Rep}
    {h : Q.mapClass.Rep} {p : P.Point} {q : Q.Point} {w : ↥P.graph.supportᶜ}
    {w' : ↥Q.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w}
    {γ' : Path.Homotopic.Quotient q.1 w'} {a b : G} (H : GGraph.DiffersBy φ h g γ' γ a)
    (H' : GGraph.DiffersBy φ g h γ γ' b) : a * b = 1 := by
  obtain ⟨_, h⟩ := DiffersBy.comp H H'
  rw [← h, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact quot_self φ _

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}

namespace Shift

variable {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {B : Basing Q.toXGraph h}
  {v : Colouring S φ B.graph.toGGraph} (s : Shift Q B v)
  {g : HQFT.XCobordism.Gluing P.bare R.bare Q.bare
    ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, P.isPreserving_seam R,
      P.image_basepoints_seam R, fun _ => rfl⟩}
  {F₀ : P.toColouredXGraph.Part Q h g.j₀} {F₁ : R.toColouredXGraph.Part Q h g.j₁}

/-- The coupon at a marked point, with the other base points. -/
def junction {a : M.marks} (J : P.Junction R g F₀ F₁ a) (h₀ : MapsTo g.j₀ P.points B.points)
    (h₁ : MapsTo g.j₁ R.points B.points) :
    P.Junction (Q := ⟨B.graph.toGGraph, v⟩) R g (s.part F₀ h₀) (s.part F₁ h₁) a where
  coupon := J.coupon
  coupon_mid := J.coupon_mid
  legs_bottom := J.legs_bottom
  legs_top := J.legs_top
  bottom_eq := J.bottom_eq
  top_eq := J.top_eq
  hom_eq := by
    intro m γ p γ₀ h₀ r γ₁ h₁ q ρ b hb₀ hb₁ Φ E
    obtain ⟨q₀, ⟨ρ₀⟩⟩ := Q.toXGraph.exists_track (.inr J.coupon)
    obtain ⟨c, hc⟩ := exists_elem_differsBy (φ := φ) h B.graph.rep ρ ρ₀ rfl
    obtain ⟨c', hc'⟩ := exists_elem_differsBy (φ := φ) B.graph.rep h ρ₀ ρ rfl
    have hcc : c * (c' * b) = b := by rw [← mul_assoc, DiffersBy.mul_eq_one hc hc', one_mul]
    have hl : ∀ top i, GGraph.DiffersBy φ B.graph.rep h (GGraph.leg ρ top i)
        (GGraph.leg ρ₀ top i) c := fun top i => hc.trans_mk _ _ fun _ => rfl
    have hl' : ∀ top i, GGraph.DiffersBy φ h B.graph.rep (GGraph.leg ρ₀ top i)
        (GGraph.leg ρ top i) c' := fun top i => hc'.trans_mk _ _ fun _ => rfl
    have e₁ := J.hom_eq γ γ₀ h₀ γ₁ h₁ ρ₀ (c' * b) (fun l => DiffersBy.comp (hl' _ _) (hb₀ l))
      (fun l => DiffersBy.comp (hl' _ _) (hb₁ l))
    have e₂ := s.hom_eq ρ ρ₀ c hc hl
    extract_lets E₀ at e₁
    extract_lets E₁ at e₂
    have key : E ≪≫ E₁ true = E₁ false ≪≫ (S.action.F c).mapIso E₀ := by
      refine (tensorIso_trans _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _)
        (funext fun l => ?_)) (tensorIso_map _ _ _ _ _).symm)
      refine (signedIso_trans _ _ _ _ _).trans (Eq.trans (congrArg (signedIso _ · _) ?_)
        (signedIso_map _ _ _ _ _).symm)
      refine Eq.trans (congrArg₂ (fun i i' => (i ≪≫ (S.action.F b).mapIso Φ ≪≫ Iso.symm i') ≪≫ _)
        (s.part_colourIso F₀ _ _ (GGraph.leg ρ₀ false l) γ₀ _ rfl (by simp [J.legs_bottom]) hcc
          (hl _ _) (DiffersBy.comp (hl' _ _) (hb₀ _)) _)
        (s.part_colourIso F₁ _ _ (GGraph.leg ρ₀ true _) γ₁ _ rfl (by simp [J.legs_top]) hcc
          (hl _ _) (DiffersBy.comp (hl' _ _) (hb₁ _)) _)) ?_
      exact compIso_between S.action hcc _ _ _ _ _
    rw [← cancel_mono (E₁ true).hom, e₂, e₁]
    exact (congrArg Iso.hom key).symm

/-- `f` is the isomorphism of the colours of the track `τ` and of a track `τ'` for the other base
points that the element `1` gives. -/
def Keeps (p : Q.Point) (q : B.graph.Point) (r r' : Fin Q.graph.arcs) (τ : Q.Track p (.inl r))
    (τ' : B.graph.Track q (.inl r')) (f : Q.colouring.colour τ ≅ v.colour τ') : Prop :=
  ∃ hr ha, s.iso τ' τ hr 1 ha ≪≫ S.action.unitIso.app _ = f.symm

/-- The isomorphism `r'` of a surface onto an end is `r`, with the other base points. -/
def KeepsEnd {o : Bool} (r : M.EndIso Q o) (r' : M.EndIso ⟨B.graph.toGGraph, v⟩ o) : Prop :=
  (∀ m, r'.toFun m = r.toFun m) ∧ ∀ {p : M.Point} {a : M.marks} (γ : M.Track p a),
    ∃ f, s.Keeps _ _ _ _ (r.track γ) (r'.track γ) f ∧
      r'.colourIso γ (r'.track γ) (r'.mapsTrack_iff.2 rfl) =
        r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫ f

theorem KeepsEnd.carries {o : Bool} {r : M.EndIso Q o} {r' : M.EndIso ⟨B.graph.toGGraph, v⟩ o}
    (H : s.KeepsEnd r r') {P : ColouredXGraph S φ} {j : P.space.W → Q.space.W} {F : P.Part Q h j}
    (hj : MapsTo j P.points B.points) {r₀ : M.EndIso P o}
    (h₀ : r₀.Carries r (.refl M rfl) j F.Keeps) :
    r₀.Carries r' (.refl M rfl) j (s.part F hj).Keeps := by
  rw [ColouredSurface.EndIso.carries_refl_iff] at h₀ ⊢
  refine ⟨fun m => (H.1 m).trans (h₀.1 m), fun γ f ⟨hr, ha, hf⟩ => ?_⟩
  obtain ⟨f₁, ⟨hr₁, ha₁, h₁⟩, h₂⟩ := H.2 γ
  obtain ⟨b, hb⟩ := exists_elem_differsBy (φ := φ) B.graph.rep h (r.track γ) (r'.track γ) ha₁.1.symm
  obtain rfl : b = 1 := (one_mul b).symm.trans (DiffersBy.mul_eq_one ha₁ hb)
  have ha₂ : GGraph.DiffersBy φ h F.map (r.track γ) (r₀.track γ) 1 :=
    (one_mul (1 : G)) ▸ DiffersBy.comp hb ha
  have hr₂ := hr₁.symm.trans hr
  rw [h₂, h₀.2 γ (F.colourIso (r.track γ) (r₀.track γ) hr₂ 1 ha₂ ≪≫ S.action.unitIso.app _).symm
    ⟨hr₂, ha₂, rfl⟩, Iso.trans_assoc]
  refine congrArg (_ ≪≫ ·) (Iso.symm_eq_iff.1 ?_)
  rw [← hf, s.part_colourIso F hj _ (r.track γ) _ hr hr₁ hr₂ (one_mul 1) ha₁ ha₂ ha,
    S.action.one_compIso, h₁]
  exact (Iso.trans_assoc f₁.symm _ _).symm

/-- **A composite with other base points.** -/
def composite {Q : ColouredCobordism L N} (K : P.Composite R Q) {B : Basing Q.toXGraph K.gluedMap}
    {v : Colouring S φ B.graph.toGGraph} (s : Shift Q.toColouredXGraph B v)
    {e₀ : L.EndIso ⟨B.graph.toGGraph, v⟩ false} {e₁ : N.EndIso ⟨B.graph.toGGraph, v⟩ true}
    (he₀ : s.KeepsEnd Q.source e₀) (he₁ : s.KeepsEnd Q.target e₁)
    (hB : ∃ p ⊆ (K.j₀ ∘ P.target.toFun) '' M.basepoints,
      B.points = K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ p) :
    P.Composite R ⟨⟨B.graph.toGGraph, v⟩, e₀, e₁⟩ :=
  have h₀ : MapsTo K.j₀ P.points B.points := by
    obtain ⟨p, -, h⟩ := hB
    exact fun w hw => h ▸ .inl (.inl ⟨w, hw, rfl⟩)
  have h₁ : MapsTo K.j₁ R.points B.points := by
    obtain ⟨p, -, h⟩ := hB
    exact fun w hw => h ▸ .inl (.inr ⟨w, hw, rfl⟩)
  { toManifoldGluing := K.toManifoldGluing
    gluedMap := B.graph.rep
    part₀ := s.part K.part₀ h₀
    part₁ := s.part K.part₁ h₁
    map_eq := K.map_eq
    junction a := s.junction (K.junction a) h₀ h₁
    bijective_arc := K.bijective_arc
    bijective_coupon := K.bijective_coupon
    points_eq := hB
    source_eq := he₀.carries s h₀ K.source_eq
    target_eq := he₁.carries s h₁ K.target_eq }

end Shift

end Supplements.GraphHQFT

end
