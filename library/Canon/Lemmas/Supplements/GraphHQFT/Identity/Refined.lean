/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.CopyPath

/-!
# Coloured cobordisms with many inserted coupons

Small coupons are inserted in the arcs of a coloured `G`-cobordism, one after the other.  All
cobordisms on the way represent the same morphism, and the colours of the last one are those of the
first one, along the tracks of the arcs of which its arcs are pieces.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.TrackMap`: a map of the tracks of arcs.
* `FurtherTheory.GraphHQFT.Precolouring.pull`: the precolouring that is pulled back along one.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Refined`: a coloured cobordism with inserted coupons.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Refined.stabilise`: one more coupon is inserted.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

section EqToHom

variable {C : Type u} [Category.{v} C]

theorem eqToHom_comp_eqToHom_comp {A B B' A' : C} (a : A = B) (a' : B' = A') {e : B = B'}
    {g : B ⟶ B'} (h : g = eqToHom e) :
    eqToHom a ≫ g ≫ eqToHom a' = eqToHom (a.trans (e.trans a')) := by
  subst a a' e
  simpa using h

theorem eqToHom_comp_comp {A B B' A' D D' : C} (a : A = B) (a' : B' = A') {e : B = D}
    {e' : D' = B'} {g : B ⟶ B'} {g' : D ⟶ D'} (h : g = eqToHom e ≫ g' ≫ eqToHom e') :
    eqToHom a ≫ g ≫ eqToHom a' = eqToHom (a.trans e) ≫ g' ≫ eqToHom (e'.trans a') := by
  subst a a' e e'
  simpa using h

end EqToHom

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

section Comap

variable {Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]

theorem comap_id {A : Set Y} (q : BasedMap.HomotopyClass X x Y A) :
    q = q.comap (.id Y) fun _ h => h :=
  Quotient.inductionOn q fun _ => rfl

theorem comap_comap {A : Set Y} {B : Set Z} {B' : Set T} (q : BasedMap.HomotopyClass X x Y A)
    (f : C(Z, Y)) (hf : ∀ z ∈ B, f z ∈ A) (g : C(T, Z)) (hg : ∀ t ∈ B', g t ∈ B) :
    (q.comap f hf).comap g hg = q.comap (f.comp g) fun t ht => hf _ (hg t ht) :=
  Quotient.inductionOn q fun _ => rfl

end Comap

/-- Paths in the parallel copy of a stratum with the same ends are homotopic. -/
theorem RibbonGraph.mk_eq_of_copyPoint {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    {e : Γ.Stratum} {w v : ↥Γ.supportᶜ} {ρ ρ' : Path w v} (h : ∀ s, ∃ q, ρ s = Γ.copyPoint e q)
    (h' : ∀ s, ∃ q, ρ' s = Γ.copyPoint e q) :
    Path.Homotopic.Quotient.mk ρ = .mk ρ' := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  rw [ρ.source] at ha
  rw [ρ.target] at hb
  subst ha hb
  have key : ∀ {ρ : Path (Γ.copyPoint e a) (Γ.copyPoint e b)}, (∀ s, ∃ q, ρ s = Γ.copyPoint e q) →
      Path.Homotopic.Quotient.mk ρ = .mk (Γ.copyPath e a b) := fun {ρ} h => by
    obtain ⟨δ, hδ, H⟩ := exists_path_eq_copyPath (Γ := Γ) (Γ' := Γ) continuous_id
      Function.injective_id e ρ (fun s => (h s).imp fun _ => congrArg Subtype.val) rfl rfl
    have e : ρ = δ := Path.ext (funext fun s => Subtype.ext (H s))
    rwa [e]
  exact (key h).trans (key h').symm

/-- A **map of tracks** from the `G`-graph `Q` to the `G`-graph `P`: a map of the complements that
carries the parallel copies of the arcs into those of the arcs of `P`.  The image of a track is led
to the middle of the parallel copy there. -/
structure GGraph.TrackMap (φ : FundamentalGroup.Concat X x ≃* G) (Q P : GGraph X x) where
  /-- The map of the complements of the graphs. -/
  map : C(↥Q.graph.supportᶜ, ↥P.graph.supportᶜ)
  map_mem (p : Q.Point) : (map p.1 : P.space.W) ∈ boundaryPoints P.space ∪ P.points
  /-- The image of an arc. -/
  arc : Fin Q.graph.arcs → Fin P.graph.arcs
  map_copyPoint (b q) :
    ∃ q', map (Q.graph.copyPoint (.inl b) q) = P.graph.copyPoint (.inl (arc b)) q'
  /-- The image of a detour. -/
  detour {p q : Q.Point} : Q.Detour p q → P.Detour ⟨_, map_mem p⟩ ⟨_, map_mem q⟩
  detour_eq {p q : Q.Point} (β : Q.Detour p q) : detour β = β.map map
  /-- The image of a track. -/
  track {p : Q.Point} {b : Fin Q.graph.arcs} :
    Q.Track p (.inl b) → P.Track ⟨_, map_mem p⟩ (.inl (arc b))
  track_eq {p : Q.Point} {b : Fin Q.graph.arcs} (γ : Q.Track p (.inl b))
    (ρ : Path (map (Q.graph.copy (.inl b))) (P.graph.copy (.inl (arc b)))) :
    (∀ s, ∃ q, ρ s = P.graph.copyPoint (.inl (arc b)) q) → track γ = (γ.map map).trans (.mk ρ)
  elem_detour {p q : Q.Point} (β : Q.Detour p q) : GGraph.elem φ (detour β) = GGraph.elem φ β

namespace GGraph.TrackMap

variable {φ : FundamentalGroup.Concat X x ≃* G} {P Q R : GGraph X x}

section

variable (D : TrackMap φ Q P)

/-- The image of a base point. -/
def point (p : Q.Point) : P.Point :=
  ⟨D.map p.1, D.map_mem p⟩

/-- There are paths to the middle of the parallel copy. -/
theorem exists_way (b : Fin Q.graph.arcs) :
    ∃ ρ : Path (D.map (Q.graph.copy (.inl b))) (P.graph.copy (.inl (D.arc b))),
      ∀ s, ∃ q, ρ s = P.graph.copyPoint (.inl (D.arc b)) q := by
  obtain ⟨q, hq⟩ := D.map_copyPoint b RibbonGraph.centre
  exact ⟨(P.graph.copyPath _ q RibbonGraph.centre).cast hq rfl, fun s => ⟨_, rfl⟩⟩

theorem detour_refl (p : Q.Point) : D.detour (.refl p.1) = .refl (D.point p).1 :=
  D.detour_eq _

theorem detour_trans {p q q' : Q.Point} (β : Q.Detour p q) (δ : Q.Detour q q') :
    D.detour (p := p) (q := q') (β.trans δ) = (D.detour β).trans (D.detour δ) := by
  rw [D.detour_eq, D.detour_eq, D.detour_eq]
  exact map_trans_class _ _ _

theorem detour_track {p q : Q.Point} {b : Fin Q.graph.arcs} (β : Q.Detour p q)
    (γ : Q.Track q (.inl b)) : (D.detour β).trans (D.track γ) = D.track (p := p) (β.trans γ) := by
  obtain ⟨ρ, hρ⟩ := D.exists_way b
  rw [D.track_eq _ ρ hρ, D.track_eq _ ρ hρ, D.detour_eq, map_trans_class]
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

theorem track_heq {p : Q.Point} {b b' : Fin Q.graph.arcs} (hb : b = b') {γ : Q.Track p (.inl b)}
    {γ' : Q.Track p (.inl b')} (h : γ ≍ γ') : D.track γ ≍ D.track γ' := by
  subst hb
  rw [eq_of_heq h]

end

/-- The identity. -/
def refl (P : GGraph X x) : TrackMap φ P P where
  map := .id _
  map_mem p := p.2
  arc := id
  map_copyPoint b q := ⟨q, rfl⟩
  detour := id
  detour_eq β := by
    induction β using Path.Homotopic.Quotient.ind with | mk β => rfl
  track := id
  track_eq γ ρ h := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    exact (Path.Homotopic.Quotient.trans_refl (.mk γ)).symm.trans
      (congrArg (Path.Homotopic.Quotient.trans (.mk γ))
        (RibbonGraph.mk_eq_of_copyPoint (ρ := .refl _) (fun s => ⟨_, rfl⟩) h))
  elem_detour _ := rfl

/-- The composite of two maps. -/
def comp (E : TrackMap φ Q P) (D : TrackMap φ R Q) : TrackMap φ R P where
  map := E.map.comp D.map
  map_mem p := E.map_mem (D.point p)
  arc r := E.arc (D.arc r)
  map_copyPoint b q := by
    obtain ⟨q', h⟩ := D.map_copyPoint b q
    obtain ⟨q'', h'⟩ := E.map_copyPoint (D.arc b) q'
    exact ⟨q'', (congrArg E.map h).trans h'⟩
  detour β := E.detour (D.detour β)
  detour_eq β := by
    rw [E.detour_eq, D.detour_eq]
    induction β using Path.Homotopic.Quotient.ind with | mk β => rfl
  track γ := E.track (D.track γ)
  track_eq {p b} γ ρ h := by
    obtain ⟨ρ₁, h₁⟩ := D.exists_way b
    obtain ⟨ρ₂, h₂⟩ := E.exists_way (D.arc b)
    rw [E.track_eq _ ρ₂ h₂, D.track_eq _ ρ₁ h₁]
    have e : Path.Homotopic.Quotient.mk ((ρ₁.map E.map.continuous).trans ρ₂) = .mk ρ := by
      refine RibbonGraph.mk_eq_of_copyPoint (e := .inl (E.arc (D.arc b))) (fun s => ?_) h
      rw [Path.trans_apply]
      split_ifs
      · obtain ⟨q, hq⟩ := h₁ _
        obtain ⟨q', hq'⟩ := E.map_copyPoint (D.arc b) q
        exact ⟨q', (congrArg E.map hq).trans hq'⟩
      · exact h₂ _
    refine ((congrArg (Path.Homotopic.Quotient.trans · _) (map_trans_class _ _ _)).trans
      (Path.Homotopic.Quotient.trans_assoc _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (Path.Homotopic.Quotient.trans _) e)
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl
  elem_detour β := (E.elem_detour _).trans (D.elem_detour β)

/-- The graph with an inserted coupon is mapped to the old one. -/
def ofInsertion {Γ' : RibbonGraph P.space} (J : P.graph.Insertion Γ')
    (h : Disjoint P.points Γ'.support) : TrackMap φ (P.stabilise J h) P where
  map := J.incl
  map_mem p := p.2
  arc := J.arc
  map_copyPoint b q := by
    obtain ⟨w, hw, t, ht, h⟩ := J.exists_arc b (p := (q.1.1, q.1.2, 1)) ⟨q.2.1, q.2.2, by norm_num⟩
    have h₀ := q.2.1.1
    have h₁ := q.2.1.2
    exact ⟨⟨(1 / 2 + w * (q.1.1 - 1 / 2), t),
      ⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩, ht⟩, Subtype.ext h⟩
  detour β := β.map J.incl
  detour_eq _ := rfl
  track := arcTrack J h
  track_eq {p b} γ ρ hρ := by
    have key : ∀ {a w w' v : ↥P.graph.supportᶜ} (e : w = w') (α : Path.Homotopic.Quotient a w)
        (κ : Path w' v), (α.cast rfl e.symm).trans (.mk κ) = α.trans (.mk (κ.cast e rfl)) := by
      rintro _ _ _ _ rfl α _
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    exact (key (J.incl_copy b) _ _).trans (congrArg (Path.Homotopic.Quotient.trans _)
      (RibbonGraph.mk_eq_of_copyPoint (e := .inl (J.arc b)) (fun s => ⟨_, rfl⟩) hρ))
  elem_detour := elem_stabilise φ J h

end GGraph.TrackMap

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : GGraph X x}

/-- The precolouring that is **pulled back** along a map of tracks that keeps the degrees. -/
def Precolouring.pull (u : Precolouring S φ P) (D : GGraph.TrackMap φ Q P)
    (hD : ∀ {p : Q.Point} {b : Fin Q.graph.arcs} (γ : Q.Track p (.inl b)),
      GGraph.degree φ (D.track γ) = GGraph.degree φ γ) : Precolouring S φ Q where
  colour γ := u.colour (D.track γ)
  colour_mem γ := hD γ ▸ u.colour_mem (D.track γ)
  iso β γ γ' hγ a ha := u.iso (D.detour β) (D.track γ) (D.track γ') (hγ ▸ D.detour_track β γ) a
    ((D.elem_detour β).trans ha)
  iso_refl {p r} γ hγ ha := by
    have key : ∀ (β : P.Detour (D.point p) (D.point p)), β = .refl (D.point p).1 → ∀ hγ ha,
        u.iso β (D.track γ) (D.track γ) hγ 1 ha =
          (S.action.unitIso.app (u.colour (D.track γ))).symm := by
      rintro _ rfl _ _
      exact u.iso_refl _ _ _
    exact key _ (D.detour_refl p) _ _
  iso_trans β δ _ _ _ _ _ _ _ _ _ _ _ :=
    u.iso_trans' _ _ _ (D.detour_trans β δ) _ _ _ _ _ _ _ _ _ _ _

variable [RightRigidCategory C]

/-- Morphisms of coupons that make up a colouring with a given precolouring. -/
structure Precolouring.Homs (u : Precolouring S φ P) where
  /-- The morphism of a track of a coupon. -/
  hom {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    u.base γ false ⟶ u.base γ true
  hom_natural {p q : P.Point} {c : Fin P.graph.coupons} (β : P.Detour p q) (γ : P.Track q (.inr c))
    (γ' : P.Track p (.inr c)) (hγ : β.trans γ = γ') (a : G) (ha : GGraph.elem φ β = a) :
    hom γ' ≫ (u.baseIso β γ γ' hγ a ha true).hom =
      (u.baseIso β γ γ' hγ a ha false).hom ≫ (S.action.F a).map (hom γ)

/-- The coloured graph. -/
def Precolouring.Homs.colour {u : Precolouring S φ P} (v : u.Homs) : ColouredXGraph S φ :=
  ⟨P, u, v.hom, v.hom_natural⟩

theorem Colouring.exists_hom_eq (v : Colouring S φ P) {p : P.Point} {c : Fin P.graph.coupons}
    {γ γ' : P.Track p (.inr c)} (h : γ = γ') :
    ∃ e e', v.hom γ = eqToHom e ≫ v.hom γ' ≫ eqToHom e' := by
  subst h
  exact ⟨rfl, rfl, by simp⟩

variable {M N : ColouredSurface S φ}

/-- The end `s` of a graph with a colouring that is pulled back along `D` is the end `r` of the
other graph, with the colours of the images of the tracks. -/
def ColouredSurface.EndIso.IsPulled {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)
    {D : GGraph.TrackMap φ Q P.toXGraph} {hD} {v : (P.colouring.toPrecolouring.pull D hD).Homs}
    (s : M.EndIso v.colour o) (j : Q.space.W → P.space.W) : Prop :=
  (∀ m, j (s.toFun m) = r.toFun m) ∧
  ∀ {p : M.Point} {q : Q.Point} {a : M.marks} (γ : M.Track p a) (τ : Q.Track q (.inl (s.tip a).1))
    (h : MarkedSurface.MapsTrack s.toFun γ τ), ∃ hb h',
      s.colourIso γ τ h = r.arcIso hb γ (D.track τ) h'

/-- A ribbon graph `Γ` in the manifold of the `G`-graph `P` that contains the graph of `P`, with the
restricted class of maps. -/
structure GGraph.Finer (P : GGraph X x) (Γ : RibbonGraph P.space) where
  support_subset : P.graph.support ⊆ Γ.support
  point_mem : ∀ p ∈ P.points, p ∉ Γ.support ∧
    Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary P.space.W) ∧
      (connectedComponent p ∩ Γ.support).Nonempty
  existsUnique_point : ∀ w ∈ Γ.support,
    Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.space.W) →
      ∃! p, p ∈ P.points ∧ p ∈ connectedComponent w
  mapClass : BasedMap.HomotopyClass X x ↥Γ.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))

/-- The finer `G`-graph. -/
abbrev GGraph.Finer.graph {P : GGraph X x} {Γ : RibbonGraph P.space} (F : P.Finer Γ) :
    GGraph X x :=
  ⟨P.space, Γ, P.points, F.point_mem, F.existsUnique_point, F.mapClass⟩

open GGraph (leg degree)

/-- The coloured cobordism `P` with **inserted coupons**.  With the graph of `P` they make up the
ribbon graph `Γ`.  It represents the same morphism. -/
structure ColouredCobordism.Refined (P : ColouredCobordism M N) (Γ : RibbonGraph P.space) extends
    toFiner : P.toXGraph.Finer Γ where
  /-- The map of the tracks. -/
  map : GGraph.TrackMap φ toFiner.graph P.toXGraph
  coe_map : ∀ w, (map.map w : P.space.W) = w
  mapClass_eq : mapClass = P.mapClass.comap map.map fun p hp => map.map_mem ⟨p, hp⟩
  degree_track {p : toFiner.graph.Point} {b : Fin Γ.arcs} (γ : toFiner.graph.Track p (.inl b)) :
    degree φ (map.track γ) = degree φ γ
  /-- The morphisms of the coupons. -/
  homs : (P.colouring.toPrecolouring.pull map degree_track).Homs
  source : M.EndIso homs.colour false
  target : N.EndIso homs.colour true
  isPulled_source : P.source.IsPulled source id
  isPulled_target : P.target.IsPulled target id
  same : P.SameMorphism ⟨homs.colour, source, target⟩
  /-- A coupon of `P`. -/
  old : Fin P.graph.coupons → Fin Γ.coupons
  coupon_old : ∀ d, EqOn (Γ.coupon (old d)) (P.graph.coupon d) box
  track_old {p : toFiner.graph.Point} {d : Fin P.graph.coupons}
    (γ : toFiner.graph.Track p (.inr (old d))) (e : P.graph.copy (.inr d) =
      map.map (Γ.copy (.inr (old d)))) (top : Bool) (i : Fin (Γ.legs (old d) top).length)
    (i' : Fin (P.graph.legs d top).length) : (i : ℕ) = i' →
      map.track (leg γ top i) ≍ leg (p := map.point p) ((γ.map map.map).cast rfl e) top i'
  hom_old {p : toFiner.graph.Point} {d : Fin P.graph.coupons}
    (γ : toFiner.graph.Track p (.inr (old d))) (e : P.graph.copy (.inr d) =
      map.map (Γ.copy (.inr (old d)))) : ∃ h₀ h₁, homs.hom γ = eqToHom h₀ ≫
        P.colouring.hom (p := map.point p) ((γ.map map.map).cast rfl e) ≫ eqToHom h₁
  track_new {d : Fin Γ.coupons} : d ∉ range old → ∀ {p : toFiner.graph.Point}
    (γ : toFiner.graph.Track p (.inr d)) (top top' : Bool) (i : Fin (Γ.legs d top).length)
    (i' : Fin (Γ.legs d top').length), map.track (leg γ top i) ≍ map.track (leg γ top' i')
  hom_new {d : Fin Γ.coupons} : d ∉ range old → ∀ {p : toFiner.graph.Point}
    (γ : toFiner.graph.Track p (.inr d)), ∃ h, homs.hom γ = eqToHom h

namespace ColouredCobordism.Refined

/-- The coloured cobordism itself. -/
def refl (P : ColouredCobordism M N) : P.Refined P.graph where
  support_subset := subset_rfl
  point_mem := P.point_mem
  existsUnique_point := P.existsUnique_point
  mapClass := P.mapClass
  map := .refl P.toXGraph
  coe_map _ := rfl
  mapClass_eq := comap_id _
  degree_track _ := rfl
  homs := ⟨P.colouring.hom, P.colouring.hom_natural⟩
  source := P.source
  target := P.target
  isPulled_source := ⟨fun _ => rfl, fun γ τ h => ⟨rfl, h, rfl⟩⟩
  isPulled_target := ⟨fun _ => rfl, fun γ τ h => ⟨rfl, h, rfl⟩⟩
  same := .refl _
  old := id
  coupon_old _ _ _ := rfl
  track_old {p d} γ e top i i' hi := by
    obtain rfl : i = i' := Fin.ext hi
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => exact .rfl
  hom_old {q d} γ e := by
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    exact ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  track_new h := (h ⟨_, rfl⟩).elim
  hom_new h := (h ⟨_, rfl⟩).elim

theorem arcIso_eq_of_isPulled {P : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o}
    {D : GGraph.TrackMap φ Q P.toXGraph} {hD} {v : (P.colouring.toPrecolouring.pull D hD).Homs}
    {s : M.EndIso v.colour o} {j : Q.space.W → P.space.W} (h : r.IsPulled s j) {p : M.Point}
    {q : Q.Point} {a : M.marks} {b : Fin Q.graph.arcs} (hb : (s.tip a).1 = b) (γ : M.Track p a)
    (τ : Q.Track q (.inl b)) (hτ : MarkedSurface.MapsTrack s.toFun γ τ) :
    ∃ hb' h', s.arcIso hb γ τ hτ = r.arcIso hb' γ (D.track τ) h' := by
  subst hb
  exact h.2 γ τ hτ

variable {P : ColouredCobordism M N} {Γ Γ' : RibbonGraph P.space} (F : P.Refined Γ)

/-- The coloured cobordism with the inserted coupons. -/
def toCobordism : ColouredCobordism M N :=
  ⟨F.homs.colour, F.source, F.target⟩

theorem map_couponTrack (J : Γ.Insertion Γ') (h : Disjoint P.points Γ'.support)
    {p : (F.toCobordism.toXGraph.stabilise J h).Point} {d : Fin P.graph.coupons}
    (γ : (F.toCobordism.toXGraph.stabilise J h).Track p (.inr (J.coupon (some (F.old d)))))
    (e) (e') : ((GGraph.couponTrack (P := F.toCobordism.toXGraph) J h γ).map F.map.map).cast rfl e =
      ((γ.map (F.map.map.comp J.incl)).cast rfl e' : Path.Homotopic.Quotient _
        (P.graph.copy (.inr d))) := by
  have key : ∀ {a b b' : ↥Γ.supportᶜ} {c : ↥P.graph.supportᶜ} (α : Path.Homotopic.Quotient a b)
      (h : b' = b) (h' : c = F.map.map b') (h'' : c = F.map.map b),
      ((α.cast rfl h).map F.map.map).cast rfl h' = (α.map F.map.map).cast rfl h'' := by
    rintro _ _ _ _ α rfl rfl _
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  refine (key _ _ _ e').trans ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl

/-- **One more coupon is inserted.** -/
def stabilise (J : Γ.Insertion Γ') (h : Disjoint P.points Γ'.support) : P.Refined Γ' where
  support_subset := F.support_subset.trans J.support_subset
  point_mem := (F.toCobordism.toXGraph.stabilise J h).point_mem
  existsUnique_point := (F.toCobordism.toXGraph.stabilise J h).existsUnique_point
  mapClass := (F.toCobordism.toXGraph.stabilise J h).mapClass
  map := F.map.comp (.ofInsertion (P := F.toCobordism.toXGraph) J h)
  coe_map w := F.coe_map (J.incl w)
  mapClass_eq := (congrArg (BasedMap.HomotopyClass.comap J.incl fun _ hp => hp)
    F.mapClass_eq).trans (comap_comap _ _ _ _ _)
  degree_track γ := (F.degree_track _).trans
    (GGraph.degree_arcTrack φ (P := F.toCobordism.toXGraph) J h γ)
  homs := ⟨(F.toCobordism.toColouredXGraph.stabilise J h).colouring.hom,
    (F.toCobordism.toColouredXGraph.stabilise J h).colouring.hom_natural⟩
  source := F.source.stabilise J h
  target := F.target.stabilise J h
  isPulled_source := ⟨F.isPulled_source.1, fun _ _ _ => arcIso_eq_of_isPulled F.isPulled_source ..⟩
  isPulled_target := ⟨F.isPulled_target.1, fun _ _ _ => arcIso_eq_of_isPulled F.isPulled_target ..⟩
  same := F.same.trans _ _ _ (SameMorphism.stabilisation (P := F.toCobordism) J h _ _
    ⟨F.source.carries_stabilise J h, F.target.carries_stabilise J h⟩)
  old := J.coupon ∘ some ∘ F.old
  coupon_old d := (J.coupon_eq _).trans (F.coupon_old d)
  track_old {p d} γ e top i i' hi := by
    have hl := GGraph.length_legs (P := F.toCobordism.toXGraph) J (F.old d) top
    refine (F.map.track_heq (congrArg Prod.fst (GGraph.get_legs (P := F.toCobordism.toXGraph) J
      (F.old d) top i)).symm (GGraph.arcTrack_leg (P := F.toCobordism.toXGraph) J h γ top i)).trans
        ((F.track_old _ (e.trans (congrArg F.map.map (J.incl_coupon (F.old d)))) top (i.cast hl) i'
          hi).trans ?_)
    exact heq_of_eq (congrArg (leg · top i') (F.map_couponTrack J h γ _ e))
  hom_old {q d} γ e := by
    obtain ⟨h₀, h₁, H⟩ := F.hom_old (GGraph.couponTrack (P := F.toCobordism.toXGraph) J h γ)
      (e.trans (congrArg F.map.map (J.incl_coupon (F.old d))))
    obtain ⟨h₀', h₁', H'⟩ := P.colouring.exists_hom_eq (p := F.map.point ⟨_,
      (GGraph.TrackMap.ofInsertion (φ := φ) (P := F.toCobordism.toXGraph) J h).map_mem q⟩)
        (F.map_couponTrack J h γ _ e)
    exact ⟨_, _, (F.toCobordism.colouring.stabiliseHom_some J h γ).trans
      (eqToHom_comp_comp _ _ (H.trans (eqToHom_comp_comp _ _ H')))⟩
  track_new {d} hd q γ top top' i i' := by
    obtain ⟨_ | d, rfl⟩ := J.coupon.surjective d
    · have hn : ∀ top i, F.map.track (GGraph.arcTrack (P := F.toCobordism.toXGraph) J h
          (leg γ top i)) ≍ F.map.track (GGraph.newTrack (P := F.toCobordism.toXGraph) J h γ) :=
        fun top i => F.map.track_heq (GGraph.get_new (P := F.toCobordism.toXGraph) J top i).1
          (GGraph.arcTrack_new (P := F.toCobordism.toXGraph) J h γ top i)
      exact (hn top i).trans (hn top' i').symm
    · have hn : ∀ top i, F.map.track (GGraph.arcTrack (P := F.toCobordism.toXGraph) J h
          (leg γ top i)) ≍ F.map.track (leg (GGraph.couponTrack (P := F.toCobordism.toXGraph) J h γ)
            top (i.cast (GGraph.length_legs (P := F.toCobordism.toXGraph) J d top))) :=
        fun top i => F.map.track_heq (congrArg Prod.fst (GGraph.get_legs
          (P := F.toCobordism.toXGraph) J d top i)).symm
            (GGraph.arcTrack_leg (P := F.toCobordism.toXGraph) J h γ top i)
      exact (hn top i).trans ((F.track_new (fun ⟨d', h'⟩ => hd ⟨d', congrArg (J.coupon ∘ some) h'⟩)
        _ _ _ _ _).trans (hn top' i').symm)
  hom_new {d} hd q γ := by
    obtain ⟨_ | d, rfl⟩ := J.coupon.surjective d
    · exact ⟨_, F.toCobordism.colouring.stabiliseHom_none J h γ⟩
    · obtain ⟨e, H⟩ := F.hom_new (fun ⟨d', h'⟩ => hd ⟨d', congrArg (J.coupon ∘ some) h'⟩)
        (GGraph.couponTrack (P := F.toCobordism.toXGraph) J h γ)
      exact ⟨_, (F.toCobordism.colouring.stabiliseHom_some J h γ).trans
        (eqToHom_comp_eqToHom_comp _ _ H)⟩

end ColouredCobordism.Refined

end FurtherTheory.GraphHQFT

end
