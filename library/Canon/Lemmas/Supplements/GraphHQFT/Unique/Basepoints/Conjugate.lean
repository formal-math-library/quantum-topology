/-
Conjugation and a push of the base points.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugateIso
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Slide

/-!
# Conjugation and a push of the base points

An isotopy moves the base points of a coloured `G`-graph.  If their ways are carried to loops in `X`
that have the elements by which the graph is conjugated, then the conjugated graph is isomorphic to
the given one with the new base points.

## Main definitions

* `Supplements.GraphHQFT.pushIso`: the isomorphism of coloured graphs.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB Clasper
open TopologicalSpace
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {Q : ColouredXGraph S φ} (κ : G)

open ColouredSurface.EndIso (pieces)

/-- The element that acts on the colours of a part of a conjugated graph. -/
def pieceWeight (φ : FundamentalGroup.Concat X x ≃* G) (κ : G) (b : Bool) : G :=
  bif b then (conjugationMap φ κ).1 else 1

/-- The colours of a part of a conjugated graph. -/
def pieceColour : ∀ (b : Bool) {p : Q.Point} {r : Fin Q.graph.arcs} (γ : Q.Track p (.inl r)),
    (pieces κ Q b).colour (p := p) γ ≅
      (S.action.F (pieceWeight φ κ b)).obj (Q.colouring.colour γ)
  | true, _, _, _ => Iso.refl _
  | false, _, _, γ => (S.action.unitIso.app (Q.colouring.colour γ)).symm

theorem compIso_pieceColour {b b' : Bool} (e : b' = b) {p q : Q.Point} {r : Fin Q.graph.arcs}
    (β : Q.Detour p q) (γ : Q.Track q (.inl r)) (γ' : Q.Track p (.inl r)) (hγ : β.trans γ = γ')
    {a c m : G} (ha) (hc : GGraph.elem φ β = c) (h₁ : a * pieceWeight φ κ b' = m)
    (h₂ : pieceWeight φ κ b * c = m) :
    S.action.compIso h₁ (pieceIso (pieces κ Q) e β γ γ' hγ a ha) (pieceColour κ b' γ) =
      S.action.compIso h₂ (pieceColour κ b γ') (Q.colouring.iso β γ γ' hγ c hc) := by
  subst e
  rw [pieceIso_rfl]
  cases b'
  · obtain rfl : a = m := (mul_one a).symm.trans h₁
    obtain rfl : c = a := (one_mul c).symm.trans h₂
    exact (S.action.compIso_unitIso h₁ _).trans (S.action.unitIso_compIso h₂ _).symm
  · exact (congrArg (S.action.compIso h₁ · _) (Q.colouring.conjugate_iso (conjugationMap φ κ).2
      β γ γ' hγ ha hc (h₂.trans h₁.symm))).trans (S.action.compIso_conjIso _ h₁ h₂ _)

theorem hom_pieceColour (b : Bool) {p : Q.Point} {d : Fin Q.graph.coupons}
    (γ : Q.Track p (.inr d)) :
    let E (top : Bool) : (pieces κ Q b).base (p := p) (c := d) γ top ≅
        (S.action.F (pieceWeight φ κ b)).obj (Q.colouring.base γ top) :=
      tensorIso _ rfl fun i => signedIso _ (pieceColour κ b (GGraph.leg γ top i)) rfl
    (pieces κ Q b).hom (p := p) (c := d) γ ≫ (E true).hom =
      (E false).hom ≫ (S.action.F (pieceWeight φ κ b)).map (Q.colouring.hom γ) := by
  intro E
  cases b
  · have h₁ : GGraph.elem φ (p := p) (q := p) (.refl p.1) = 1 := by
      obtain ⟨g, hg⟩ := Quotient.exists_rep Q.mapClass
      have h := MappedGraph.elem_trans_symm (p := p) (q := p)
        (P := { Q with map := g.1, map_basepoint := g.2, mk_map := hg }) φ (.refl p.1) (.refl p.1)
      rwa [Path.Homotopic.Quotient.trans_symm, quot_self] at h
    have h := Q.colouring.hom_natural (.refl p.1) γ γ (Path.Homotopic.Quotient.refl_trans γ) 1 h₁
    have hE : ∀ top, E top = Q.colouring.baseIso (.refl p.1) γ γ
        (Path.Homotopic.Quotient.refl_trans γ) 1 h₁ top := fun top =>
      congrArg (tensorIso _ _) (funext fun i => congrArg (signedIso _ · _)
        (Q.colouring.iso_refl _ _ _).symm)
    rw [hE, hE]
    exact h
  · let E' := Q.colouring.conjugateBase (conjugationMap φ κ).2 γ
    have key : ∀ {A A' B B' : C} (e : A ≅ B) (e' : A' ≅ B') (f : B ⟶ B'),
        (e.hom ≫ f ≫ e'.inv) ≫ e'.hom = e.hom ≫ f := fun e e' f => by simp
    exact key (E' false) (E' true) _

/-- The element that acts on the colours of tracks from `p` in a conjugated graph. -/
def weight (κ : G) (D : Clopens Q.space.W) (p : Q.Point) : G :=
  pieceWeight φ κ (GGraph.side D p)

variable (D : Clopens Q.space.W)

/-- The colours of a conjugated graph. -/
def conjColour {p : Q.Point} {r : Fin Q.graph.arcs} (γ : Q.Track p (.inl r)) :
    (Q.conjugateOn κ D).colouring.colour (p := p) γ ≅
      (S.action.F (weight (φ := φ) κ D p)).obj (Q.colouring.colour γ) :=
  pieceColour κ (GGraph.side D p) γ

theorem compIso_conjColour {p q : Q.Point} {r : Fin Q.graph.arcs}
    (β : Q.Detour p q) (γ : Q.Track q (.inl r)) (γ' : Q.Track p (.inl r)) (hγ : β.trans γ = γ')
    {a c m : G} (ha) (hc : GGraph.elem φ β = c) (h₁ : a * weight κ D q = m)
    (h₂ : weight κ D p * c = m) :
    S.action.compIso h₁ ((Q.conjugateOn κ D).colouring.iso (p := p) (q := q) β γ γ' hγ a ha)
        (conjColour κ D γ) =
      S.action.compIso h₂ (conjColour κ D γ') (Q.colouring.iso β γ γ' hγ c hc) :=
  compIso_pieceColour κ (GGraph.side_eq D β) β γ γ' hγ _ hc h₁ h₂

theorem hom_conjColour {p : Q.Point} {d : Fin Q.graph.coupons} (γ : Q.Track p (.inr d)) :
    let E (top : Bool) : (Q.conjugateOn κ D).colouring.base (p := p) (c := d) γ top ≅
        (S.action.F (weight (φ := φ) κ D p)).obj (Q.colouring.base γ top) :=
      tensorIso _ rfl fun i => signedIso _ (conjColour κ D (GGraph.leg γ top i)) rfl
    (Q.conjugateOn κ D).colouring.hom (p := p) (c := d) γ ≫ (E true).hom =
      (E false).hom ≫ (S.action.F (weight κ D p)).map (Q.colouring.hom γ) :=
  hom_pieceColour κ (GGraph.side D p) γ

variable {h : Q.mapClass.Rep} {B : Basing Q.toXGraph h} {v : Colouring S φ B.graph.toGGraph}
  (s : Shift Q B v) {ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W}
  (hψ : Disjoint ψ.support Q.graph.support) (hp : ψ.toFun 1 '' Q.points = B.points)
  (hm : ∃ g : (Q.conjugateOn κ D).mapClass.Rep, ∀ w, g.1.1 w = h.1.1 (slideAt hψ 1 w))
  (hw : ∀ p : Q.Point, GGraph.DiffersBy φ B.graph.rep h (.refl (slidePoint hψ hp p).1)
    (way hψ hp p) (weight κ D p))

/-- **The conjugation of a component is a push of its base point.** -/
def pushIso : (Q.conjugateOn κ D).Iso ⟨B.graph.toGGraph, v⟩ where
  toGraphIso := slideIso hψ hp hm
  colourIso {p q r r'} hr γ γ' H := conjColour κ D γ ≪≫ (s.iso γ' γ hr (weight κ D p)
    (differsBy_of_mapsTrack hψ hp hm (congrArg Sum.inl hr) H (hw p))).symm
  colourIso_detour {p p' q q' r r'} hr β β' hβ γ γ' h₁ ρ ρ' hρ hρ' h₂ b hb hb' := by
    have e₁ := differsBy_of_mapsTrack hψ hp hm (congrArg Sum.inl hr) h₁ (hw p)
    have e₂ := differsBy_of_mapsTrack hψ hp hm (congrArg Sum.inl hr) h₂ (hw p')
    have e₃ := DiffersBy.comp (DiffersBy.of_trans_eq _ hρ' hb') e₁
    have e₄ := DiffersBy.comp e₂ (DiffersBy.of_trans_eq h hρ rfl)
    have e₅ := differsBy_unique e₄ e₃
    refine (congrArg (· ≪≫ v.iso β' γ' ρ' hρ' b hb') ((S.action.compIso_trans_symm e₅
      (conjColour κ D ρ) (s.iso ρ' ρ hr _ e₂) (Q.colouring.iso β γ ρ hρ _ rfl)).symm.trans
        (congrArg₂ (fun i i' => i ≪≫ Iso.symm i')
          (compIso_conjColour κ D β γ ρ hρ hb rfl rfl e₅).symm
          ((s.iso_right ρ' β γ ρ hρ hr rfl e₂ e₃ e₅).trans
            (s.iso_left β' γ' ρ' hρ' γ hr hb' e₁ e₃ rfl).symm)))).trans ?_
    exact S.action.compIso_trans_symm_trans rfl _ _ _ _
  hom_comp {p q c} γ γ' hγ h₁ := by
    have e₁ := differsBy_of_mapsTrack hψ hp hm rfl hγ (hw p)
    have h₂ := s.hom_eq γ' γ _ e₁ fun top i => e₁.trans_mk _ _ fun _ => rfl
    have h₃ := hom_conjColour κ D γ
    extract_lets E₂ at h₂
    extract_lets E₃ at h₃
    intro E
    have key : ∀ top, E top ≪≫ E₃ top = E₂ top := fun top => by
      refine (tensorIso_trans _ _ _ _ _).trans (congrArg (tensorIso _ _) (funext fun i => ?_))
      refine (signedIso_trans _ _ _ _ _).trans (congrArg (signedIso _ · _) ?_)
      have aux : ∀ {A B D : C} (f : A ≅ B) (g : D ≅ B), (f ≪≫ g.symm).symm ≪≫ f = g :=
        fun f g => by
          ext
          simp
      exact aux _ _
    have aux : ∀ {A A' B B' Z Z' : C} {e : A ≅ B} {e' : A' ≅ B'} {f : B ≅ Z} {f' : B' ≅ Z'}
        {g : A ≅ Z} {g' : A' ≅ Z'} {l : A ⟶ A'} {m : B ⟶ B'} {n : Z ⟶ Z'} (_ : e ≪≫ f = g)
        (_ : e' ≪≫ f' = g') (_ : l ≫ g'.hom = g.hom ≫ n) (_ : m ≫ f'.hom = f.hom ≫ n),
        e.hom ≫ m = l ≫ e'.hom := by
      rintro _ _ _ _ _ _ e e' f f' _ _ l m n rfl rfl h h'
      rw [← cancel_mono f'.hom, Category.assoc, h', Category.assoc]
      exact ((Category.assoc _ _ _).symm.trans h.symm)
    exact aux (key false) (key true) h₂ h₃

end Supplements.GraphHQFT

end
