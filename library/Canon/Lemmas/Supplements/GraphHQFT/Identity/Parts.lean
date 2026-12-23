/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnionWithEmpty
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Refined

/-!
# Parts of a coloured cobordism with inserted coupons

A coloured `G`-cobordism `P` with inserted coupons is composed of parts whose arcs are pieces of
those of `P`.  The colours of each part are those of the images of its tracks in `P`.  A part is
glued in after a slide of the complement of the graph, along which the tracks are compared.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Slide`: slides of the complement of a graph.
* `FurtherTheory.GraphHQFT.Precolouring.Over`: a precolouring lies over another one.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.ofSlide`: a coloured graph whose arcs are followed by
  a slide is a part.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Refined.oldPart`: a coloured cobordism is a part of
  itself with inserted coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace GGraph

variable {P Q R : GGraph X x}

/-- Paths differ by the same element as others with the same images in the target. -/
theorem differsBy_of_eq {h : Q.mapClass.Rep} {g' : R.mapClass.Rep} {g : P.mapClass.Rep}
    {q : Q.Point} {w' : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w'} {p : R.Point}
    {w : ↥R.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w} {a : G}
    (ha : DiffersBy φ h g' γ' γ a) {q₀ p₀ : P.Point} {v v' : ↥P.graph.supportᶜ}
    {δ' : Path.Homotopic.Quotient q₀.1 v'} {δ : Path.Homotopic.Quotient p₀.1 v}
    (hv' : h.1.1 w' = g.1.1 v') (hv : g'.1.1 w = g.1.1 v)
    (h₁ : image h γ' = (image g δ').cast rfl hv') (h₂ : image g' γ = (image g δ).cast rfl hv) :
    DiffersBy φ g g δ' δ a := by
  obtain ⟨e, rfl⟩ := ha
  refine ⟨hv.symm.trans (e.trans hv'), ?_⟩
  rw [h₁, h₂]
  generalize image g δ' = α'
  generalize image g δ = α
  have key : ∀ {y y' z z' : X} (hv' : z' = y') (hv : z = y) (e : z = z')
      (α' : Path.Homotopic.Quotient x y') (α : Path.Homotopic.Quotient x y),
      α'.trans (α.symm.cast (hv.symm.trans (e.trans hv')).symm rfl) =
        (α'.cast rfl hv').trans ((α.cast rfl hv).symm.cast e.symm rfl) := by
    rintro _ _ _ _ rfl rfl rfl α' α
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact congrArg (fun t => φ (MulOpposite.op (FundamentalGroup.fromPath t))) (key hv' hv e α' α)

/-- A **slide** of the complement of the graph of `Q` in that of `P`: it begins with the map `D` and
does not move the base points.  Its end takes the map `g` off `P` to the map `h` off `Q`. -/
structure Slide (D : TrackMap φ Q P) (g : P.mapClass.Rep) (h : Q.mapClass.Rep) where
  toFun : C(I × ↥Q.graph.supportᶜ, ↥P.graph.supportᶜ)
  apply_zero : ∀ w, toFun (0, w) = D.map w
  apply_point : ∀ (q : Q.Point) s, toFun (s, q.1) = D.map q.1
  map_eq : ∀ w, h.1.1 w = g.1.1 (toFun (1, w))

namespace Slide

variable {D : TrackMap φ Q P} {g : P.mapClass.Rep} {h : Q.mapClass.Rep} (H : Slide D g h)

/-- The way of a point. -/
def way (w : ↥Q.graph.supportᶜ) : Path (D.map w) (H.toFun (1, w)) :=
  ⟨⟨fun s => H.toFun (s, w), by fun_prop⟩, H.apply_zero w, rfl⟩

/-- The image of a path in the target is that of its image in `P`, continued along the way of its
end. -/
theorem image_eq {q : Q.Point} {w : ↥Q.graph.supportᶜ} (γ : Path.Homotopic.Quotient q.1 w) :
    image h γ = (image g (p := D.point q) ((γ.map D.map).trans (.mk (H.way w)))).cast rfl
      (H.map_eq w) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  have h₁ := mk_trans_eq_of_square ⟨fun a : I × I => H.toFun (a.1, γ a.2), by fun_prop⟩
    (.refl (D.point q).1) ((γ.map (f := fun w => H.toFun (1, w)) (by fun_prop)).cast
      (H.apply_point q 1).symm rfl) (H.way w) (γ.map D.map.continuous)
    (fun s => ((congrArg (fun w => H.toFun (s, w)) γ.source).trans (H.apply_point q s)).symm)
    (fun _ => rfl) (fun s => congrArg (fun w => H.toFun (s, w)) γ.target.symm)
    fun t => (H.apply_zero _).symm
  replace h₁ := (Path.Homotopic.Quotient.refl_trans _).symm.trans h₁
  refine Eq.trans ?_ (congrArg (fun δ => (image g (p := D.point q) δ).cast rfl (H.map_eq w)) h₁)
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => H.map_eq _))

/-- The image in the target of a path whose end is not moved. -/
theorem image_eq_of_fixed {q : Q.Point} {w : ↥Q.graph.supportᶜ} (γ : Path.Homotopic.Quotient q.1 w)
    {v : ↥P.graph.supportᶜ} (hv : ∀ s, H.toFun (s, w) = v) (e : v = D.map w) :
    image h γ = (image g (p := D.point q) ((γ.map D.map).cast rfl e)).cast rfl
      ((H.map_eq w).trans (congrArg g.1.1 (hv 1))) := by
  have key : ∀ {a b b' v : ↥P.graph.supportᶜ} (γ : Path.Homotopic.Quotient a b) (ρ : Path b b')
      (_ : ∀ s, ρ s = v) (e : v = b) (e' : b' = v),
      γ.trans (.mk ρ) = (γ.cast rfl e).cast rfl e' := by
    rintro a b b' v γ ρ h rfl rfl
    obtain rfl : ρ = .refl _ := Path.ext (funext h)
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact Path.Homotopic.Quotient.trans_refl γ
  have key' : ∀ {b b' : ↥P.graph.supportᶜ} {y : X} (γ : Path.Homotopic.Quotient (D.point q).1 b)
      (e : b' = b) (h : y = g.1.1 b') (h' : y = g.1.1 b),
      (image g (γ.cast rfl e)).cast rfl h = (image g γ).cast rfl h' := by
    rintro b _ _ γ rfl rfl _
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rw [H.image_eq, key (γ.map D.map) (H.way w) hv e (hv 1)]
  exact key' _ _ _ _

/-- Tracks of an arc of `Q` and of an arc of `R` differ by the same element as their images in `P`,
if the slide takes the middle of the first arc to that of the second one, along an arc of `P`. -/
theorem differsBy_track {E : TrackMap φ R P} {g' : R.mapClass.Rep}
    (hg' : ∀ w, g'.1.1 w = g.1.1 (E.map w)) {b' : Fin Q.graph.arcs} {b : Fin R.graph.arcs}
    (hb : D.arc b' = E.arc b) (hs : ∀ s, ∃ q, H.toFun (s, Q.graph.copy (.inl b')) =
      P.graph.copyPoint (.inl (D.arc b')) q)
    (h₁ : H.toFun (1, Q.graph.copy (.inl b')) = E.map (R.graph.copy (.inl b))) {q : Q.Point}
    {p : R.Point} {γ' : Q.Track q (.inl b')} {γ : R.Track p (.inl b)} {a : G}
    (ha : DiffersBy φ h g' γ' γ a) : DiffersBy φ g g (D.track γ') (E.track γ) a := by
  obtain ⟨ρ, hρ⟩ := E.exists_way b
  have h₀ : DiffersBy φ g g (q := D.point q) (p := E.point p)
      ((γ'.map D.map).trans (.mk (H.way _))) (γ.map E.map) a := by
    refine differsBy_of_eq ha (H.map_eq _) (hg' _) (H.image_eq γ') ?_
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => hg' _))
  have e := congrArg (fun b => P.graph.copy (.inl b)) hb
  have h₂ := D.track_eq γ' ((H.way _).trans (ρ.cast h₁ e)) fun s => by
    rw [Path.trans_apply]
    split_ifs
    · exact hs _
    · exact (hρ _).imp fun q h => h.trans (congrArg (fun b => P.graph.copyPoint (.inl b) q) hb.symm)
  exact (congrArg₂ (fun δ' δ => DiffersBy φ g g (q := D.point q) (p := E.point p) δ' δ a)
    (h₂.trans (Path.Homotopic.Quotient.trans_assoc _ (.mk (H.way _)) (.mk (ρ.cast h₁ e))).symm)
    (E.track_eq γ ρ hρ)).mpr (h₀.trans_mk (ρ.cast h₁ e) ρ fun _ => rfl)

end Slide

end GGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {P Q R : GGraph X x}

/-- The precolouring `w` lies **over** the precolouring `u`: the colour of a track is isomorphic to
that of its image, compatibly with detours. -/
structure Precolouring.Over (w : Precolouring S φ R) (u : Precolouring S φ P)
    (E : GGraph.TrackMap φ R P) where
  /-- The isomorphism of the colours. -/
  iso {p : R.Point} {b : Fin R.graph.arcs} (γ : R.Track p (.inl b)) :
    w.colour γ ≅ u.colour (E.track γ)
  iso_natural {p q : R.Point} {b : Fin R.graph.arcs} (β : R.Detour p q) (γ : R.Track q (.inl b))
    (γ' : R.Track p (.inl b)) (hγ : β.trans γ = γ') (hγ' a ha ha') :
    iso γ' ≪≫ u.iso (E.detour β) (E.track γ) (E.track γ') hγ' a ha' =
      w.iso β γ γ' hγ a ha ≪≫ (S.action.F a).mapIso (iso γ)

namespace Precolouring.Over

/-- A precolouring lies over itself. -/
def refl (u : Precolouring S φ P) : u.Over u (.refl P) where
  iso _ := .refl _
  iso_natural β γ γ' hγ hγ' a ha ha' := by
    ext
    exact (Category.id_comp _).trans ((congrArg _ ((S.action.F a).map_id _)).trans
      (Category.comp_id _)).symm

variable {w : Precolouring S φ R} {u : Precolouring S φ P} {E : GGraph.TrackMap φ R P}
  (Θ : w.Over u E) {D : GGraph.TrackMap φ Q P} (g : P.mapClass.Rep)

/-- The isomorphism of the colour of the image of a track `γ'` of `Q` and that of a track `γ` of
`R`, whose images differ by the element `a`. -/
def partIso {q : Q.Point} {p : R.Point} {b' : Fin Q.graph.arcs} {b : Fin R.graph.arcs}
    (γ' : Q.Track q (.inl b')) (γ : R.Track p (.inl b)) (hb : D.arc b' = E.arc b) (a : G)
    (ha : GGraph.DiffersBy φ g g (D.track γ') (E.track γ) a) :
    u.colour (D.track γ') ≅ (S.action.F a).obj (w.colour γ) :=
  u.betweenTracks g (D.track γ') (E.track γ) hb a ha ≪≫ (S.action.F a).mapIso (Θ.iso γ).symm

theorem partIso_detour {q q' : Q.Point} {p : R.Point} {b' : Fin Q.graph.arcs}
    {b : Fin R.graph.arcs} (β : Q.Detour q' q) (γ' : Q.Track q (.inl b'))
    (γ'' : Q.Track q' (.inl b')) (hγ : (D.detour β).trans (D.track γ') = D.track γ'')
    (γ : R.Track p (.inl b)) (hb : D.arc b' = E.arc b) (a c : G)
    (hc : GGraph.elem φ (D.detour β) = c) (ha hca) :
    Θ.partIso g γ'' γ hb (c * a) hca = u.iso (D.detour β) (D.track γ') (D.track γ'') hγ c hc ≪≫
      (S.action.F c).mapIso (Θ.partIso g γ' γ hb a ha) ≪≫ (S.action.γ c a).app (w.colour γ) := by
  rw [partIso, u.betweenTracks_detour g (D.detour β) (D.track γ') (D.track γ'') hγ (E.track γ) hb a
    c hc ha hca]
  ext
  simp only [partIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.app_hom]
  exact congrArg _ (congrArg _ ((S.action.γ c a).hom.naturality (Θ.iso γ).inv).symm)

theorem partIso_detour' {q : Q.Point} {p p' : R.Point} {b' : Fin Q.graph.arcs}
    {b : Fin R.graph.arcs} (γ' : Q.Track q (.inl b')) (β : R.Detour p' p) (γ : R.Track p (.inl b))
    (γ'' : R.Track p' (.inl b)) (hγ : β.trans γ = γ'') (hb : D.arc b' = E.arc b) (a c : G)
    (hc : GGraph.elem φ β = c) (ha hac) :
    Θ.partIso g γ' γ hb (a * c) hac = Θ.partIso g γ' γ'' hb a ha ≪≫
      (S.action.F a).mapIso (w.iso β γ γ'' hγ c hc) ≪≫ (S.action.γ a c).app (w.colour γ) := by
  have h₁ : (E.detour β).trans (E.track γ) = E.track γ'' := hγ ▸ E.detour_track β γ
  have h₂ := (E.elem_detour β).trans hc
  rw [partIso, u.betweenTracks_detour' g (D.track γ') (E.detour β) (E.track γ) (E.track γ'') h₁ hb
    a c h₂ ha hac]
  have h₃ := Θ.iso_natural β γ γ'' hγ h₁ c hc h₂
  have h₄ : u.iso (E.detour β) (E.track γ) (E.track γ'') h₁ c h₂ =
      (Θ.iso γ'').symm ≪≫ w.iso β γ γ'' hγ c hc ≪≫ (S.action.F c).mapIso (Θ.iso γ) := by
    rw [← h₃, Iso.symm_self_id_assoc]
  have h₅ := (S.action.γ a c).hom.naturality (Θ.iso γ).hom
  rw [h₄]
  ext
  simp only [partIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.app_hom]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  rw [← Category.assoc]
  exact (congrArg (· ≫ (S.action.F (a * c)).map (Θ.iso γ).inv) h₅).trans
    ((Category.assoc _ _ _).trans ((congrArg _
      ((S.action.F (a * c)).mapIso (Θ.iso γ)).hom_inv_id).trans (Category.comp_id _)))

end Precolouring.Over

variable [RightRigidCategory C]

section Part

variable {P R : ColouredXGraph S φ} {D : GGraph.TrackMap φ Q P.toXGraph} {hD}
  (v : (P.colouring.toPrecolouring.pull D hD).Homs) {E : GGraph.TrackMap φ R.toXGraph P.toXGraph}
  (Θ : R.colouring.toPrecolouring.Over P.colouring.toPrecolouring E) {g : P.mapClass.Rep}
  {h : Q.mapClass.Rep} {g' : R.mapClass.Rep}

/-- The slide **follows** the arcs of `R`, which are mapped to arcs of `Q` by `arc`: it takes the
middle of an arc of `Q` to that of the arc of `R`, along an arc of `P`. -/
structure GGraph.Slide.Follows (H : GGraph.Slide D g h)
    (E : GGraph.TrackMap φ R.toXGraph P.toXGraph) (g' : R.mapClass.Rep)
    (arc : Fin R.graph.arcs → Fin Q.graph.arcs) : Prop where
  map_eq : ∀ w, g'.1.1 w = g.1.1 (E.map w)
  arc_eq : ∀ b, D.arc (arc b) = E.arc b
  exists_eq : ∀ b s, ∃ q, H.toFun (s, Q.graph.copy (.inl (arc b))) =
    P.graph.copyPoint (.inl (D.arc (arc b))) q
  apply_one : ∀ b, H.toFun (1, Q.graph.copy (.inl (arc b))) = E.map (R.graph.copy (.inl b))

variable {H : GGraph.Slide D g h} {arc : Fin R.graph.arcs → Fin Q.graph.arcs}
  (F : H.Follows E g' arc)

include F in
theorem GGraph.Slide.Follows.differsBy {b' : Fin Q.graph.arcs} {b : Fin R.graph.arcs}
    (hb : b' = arc b) {q : Q.Point} {p : R.Point} {γ' : Q.Track q (.inl b')}
    {γ : R.Track p (.inl b)} {a : G} (ha : GGraph.DiffersBy φ h g' γ' γ a) :
    GGraph.DiffersBy φ g g (D.track γ') (E.track γ) a := by
  subst hb
  exact H.differsBy_track F.map_eq (F.arc_eq b) (F.exists_eq b) (F.apply_one b) ha

/-- The isomorphism of the colours of a track of the image of an arc and of one of this arc. -/
def Precolouring.Homs.partIso {q : Q.Point} {p : R.Point} {b' : Fin Q.graph.arcs}
    {b : Fin R.graph.arcs} (γ' : Q.Track q (.inl b')) (γ : R.Track p (.inl b)) (hb : b' = arc b)
    (a : G) (ha : GGraph.DiffersBy φ h g' γ' γ a) :
    v.colour.colouring.colour γ' ≅ (S.action.F a).obj (R.colouring.colour γ) :=
  Θ.partIso g γ' γ ((congrArg D.arc hb).trans (F.arc_eq b)) a (F.differsBy hb ha)

/-- **The coloured graph `R` is a part** of the graph `Q` with the colours of `P`, if its colours
lie over those of `P` and the slide follows its arcs. -/
def ColouredXGraph.Part.ofSlide {j : R.space.W → Q.space.W} (hj : Topology.IsClosedEmbedding j)
    (hj' : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hj'' : R.space.orientation.IsPreserving Q.space.orientation j)
    (hb : KeepsBoundary j) (hp : MapsTo j R.points Q.points)
    {coupon : Fin R.graph.coupons → Fin Q.graph.coupons} (K : GGraph.IsPart g' h j arc coupon)
    (hom_eq : ∀ {q : Q.Point} {p : R.Point} {c : Fin R.graph.coupons}
      (γ' : Q.Track q (.inr (coupon c))) (γ : R.Track p (.inr c)) (a : G)
      (ha : GGraph.DiffersBy φ h g' γ' γ a),
      let E (top : Bool) : v.colour.colouring.base γ' top ≅
          (S.action.F a).obj (R.colouring.base γ top) :=
        tensorIso _ (RibbonGraph.length_of_eq_map (K.legs_eq c top)) fun l => signedIso _
          (v.partIso Θ F _ _ (congrArg Prod.fst (RibbonGraph.get_of_eq_map (K.legs_eq c top) l)) a
            (K.differsBy_leg ha top l))
          (congrArg (fun a : Fin Q.graph.arcs × Bool => a.2 != top)
            (RibbonGraph.get_of_eq_map (K.legs_eq c top) l))
      v.hom γ' ≫ (E true).hom = (E false).hom ≫ (S.action.F a).map (R.colouring.hom γ)) :
    R.Part v.colour h j where
  isClosedEmbedding := hj
  contMDiff := hj'
  isPreserving := hj''
  keepsBoundary := hb
  mapsTo_points := hp
  map := g'
  arc := arc
  coupon := coupon
  isPart := K
  colourIso γ' _ _ γ hr a ha := v.partIso Θ F γ' γ hr a ha
  colourIso_detour β γ' γ'' hγ _ _ γ _ a b hb _ _ :=
    Θ.partIso_detour g β γ' γ'' (hγ ▸ D.detour_track β γ') γ _ a b ((D.elem_detour β).trans hb) _ _
  colourIso_detour' γ' _ _ _ β γ γ'' hγ _ a b hb _ _ :=
    Θ.partIso_detour' g γ' β γ γ'' hγ _ a b hb _ _
  hom_eq := hom_eq

end Part

section Old

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] in
theorem eqToHom_comp_comp_eq {A₀ A₁ B₀ B₁ D₀ D₁ : C} (h₀ : B₀ = A₀) (h₁ : A₁ = B₁) (e₀ : B₀ = A₀)
    (e₁ : B₁ = A₁) {f : A₀ ⟶ A₁} {b₀ : A₀ ⟶ D₀} {b₁ : A₁ ⟶ D₁} {f' : D₀ ⟶ D₁}
    (h : f ≫ b₁ = b₀ ≫ f') :
    (eqToHom h₀ ≫ f ≫ eqToHom h₁) ≫ eqToHom e₁ ≫ b₁ = (eqToHom e₀ ≫ b₀) ≫ f' := by
  subst h₀ h₁
  simpa using h

omit [RightRigidCategory C] in
theorem Precolouring.betweenTracks_heq (u : Precolouring S φ P) (g : P.mapClass.Rep) {q p : P.Point}
    {r₁ r₂ r : Fin P.graph.arcs} {γ₁ : P.Track q (.inl r₁)} {γ₂ : P.Track q (.inl r₂)}
    {γ : P.Track p (.inl r)} (hr : r₁ = r₂) (h : γ₁ ≍ γ₂) (h₁ : r₁ = r) (h₂ : r₂ = r) {a : G}
    (ha₁ ha₂) : u.betweenTracks g γ₁ γ h₁ a ha₁ ≍ u.betweenTracks g γ₂ γ h₂ a ha₂ := by
  subst hr
  obtain rfl := eq_of_heq h
  rfl

omit [Preadditive C] [Linear k C] in
theorem signedIso_heq (F : C ⥤ C) [F.Monoidal] {A A' B : C} (hA : A = A') {f : A ≅ F.obj B}
    {f' : A' ≅ F.obj B} (hf : f ≍ f') {ε ε₁ ε' : Bool} (hε : ε = ε₁) (h : ε = ε') (h' : ε₁ = ε') :
    signedIso F f h ≍ signedIso F f' h' := by
  subst hA hε
  obtain rfl := eq_of_heq hf
  rfl

omit [Preadditive C] [Linear k C] [RightRigidCategory C] in
theorem tensorIso_eq (F : C ⥤ C) [F.Monoidal] {m m' n : ℕ} (hm : m = m') {X : Fin m → C}
    {X' : Fin m' → C} {Y : Fin n → C} (h : m = n) (h' : m' = n)
    {f : ∀ i, X i ≅ F.obj (Y (i.cast h))} {f' : ∀ i, X' i ≅ F.obj (Y (i.cast h'))}
    (hX : ∀ i, X i = X' (i.cast hm)) (hf : ∀ i, f i ≍ f' (i.cast hm)) :
    (tensorIso F h f).hom = eqToHom (tensorObj_congr hm hX) ≫ (tensorIso F h' f').hom := by
  subst hm
  obtain rfl : X = X' := funext hX
  obtain rfl : f = f' := funext fun i => eq_of_heq (hf i)
  exact (Category.id_comp _).symm

end Old

namespace ColouredCobordism.Refined

variable {M N : ColouredSurface S φ} {P : ColouredCobordism M N} {Γ : RibbonGraph P.space}
  (F : P.Refined Γ)

theorem copy_old (d : Fin P.graph.coupons) :
    P.graph.copy (.inr d) = F.map.map (Γ.copy (.inr (F.old d))) :=
  Subtype.ext ((F.coe_map _).trans (F.coupon_old d
    ⟨by norm_num [RibbonGraph.centre], by norm_num [RibbonGraph.centre], by norm_num⟩)).symm

variable {g : P.mapClass.Rep} {h : F.mapClass.Rep} {H : GGraph.Slide F.map g h}
  {core : Fin P.graph.arcs → Fin Γ.arcs} (K : H.Follows (R := P.toColouredXGraph) (.refl _) g core)

/-- **The coloured cobordism `P` is a part** of the one with the inserted coupons. -/
def oldPart {j : P.space.W → P.space.W} (hj : Topology.IsClosedEmbedding j)
    (hj' : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hj'' : P.space.orientation.IsPreserving P.space.orientation j)
    (hb : KeepsBoundary j) (hp : MapsTo j P.points P.points)
    (K' : GGraph.IsPart (P := P.toXGraph) (Q := F.toFiner.graph) g h j core F.old)
    (hH : ∀ d s, H.toFun (s, Γ.copy (.inr (F.old d))) = P.graph.copy (.inr d)) :
    P.toColouredXGraph.Part F.toCobordism.toColouredXGraph h j :=
  .ofSlide F.homs (.refl _) K hj hj' hj'' hb hp K' fun {q p c} γ' γ a ha => by
    intro E
    obtain ⟨h₀, h₁, hv⟩ := F.hom_old γ' (F.copy_old c)
    let γ'' : P.Track (F.map.point q) (.inr c) := (γ'.map F.map.map).cast rfl (F.copy_old c)
    have ha' : GGraph.DiffersBy φ g g γ'' γ a := GGraph.differsBy_of_eq ha _ rfl
      (H.image_eq_of_fixed γ' (hH c) (F.copy_old c)) (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
    have hE := (ColouredXGraph.Part.refl P.toColouredXGraph g).hom_eq γ'' γ a ha'
    extract_lets E' at hE
    have key : ∀ top, ∃ e, (E top).hom = eqToHom e ≫ (E' top).hom := fun top => by
      have hl := RibbonGraph.length_of_eq_map (K'.legs_eq c top)
      have hg := RibbonGraph.get_of_eq_map (K'.legs_eq c top)
      have hr : ∀ i, F.map.arc ((Γ.legs (F.old c) top).get i).1 =
          ((P.graph.legs c top).get (i.cast hl)).1 := fun i =>
        (congrArg (fun a : Fin Γ.arcs × Bool => F.map.arc a.1) (hg i)).trans (K.arc_eq _)
      have ht := fun i => F.track_old γ' (F.copy_old c) top i (i.cast hl) rfl
      have hs : ∀ i, (((Γ.legs (F.old c) top).get i).2 != top) =
          (((P.graph.legs c top).get (i.cast hl)).2 != top) := fun i =>
        congrArg (fun a : Fin Γ.arcs × Bool => a.2 != top) (hg i)
      refine ⟨_, tensorIso_eq _ hl _ _ (fun i =>
        P.colouring.signed_colour_congr (hr i) (ht i) (hs i)) fun i => ?_⟩
      refine signedIso_heq _ (P.colouring.signed_colour_congr (hr i) (ht i) (rfl : true = true)) ?_
        (hs i) _ _
      refine (heq_of_eq (a' := P.colouring.betweenTracks g (F.map.track (GGraph.leg γ' top i))
        (GGraph.leg γ top (i.cast hl)) (hr i) a
          (K.differsBy (congrArg Prod.fst (hg i)) (K'.differsBy_leg ha top i))) ?_).trans
            (P.colouring.betweenTracks_heq g (hr i) (ht i) _ rfl _
              ((GGraph.isPart_id g).differsBy_leg ha' top (i.cast hl)))
      ext
      exact (congrArg _ ((S.action.F a).map_id _)).trans (Category.comp_id _)
    obtain ⟨e₀, hE₀⟩ := key false
    obtain ⟨e₁, hE₁⟩ := key true
    rw [hE₀, hE₁, hv]
    exact eqToHom_comp_comp_eq h₀ h₁ e₀ e₁ hE

end ColouredCobordism.Refined

end FurtherTheory.GraphHQFT

end
