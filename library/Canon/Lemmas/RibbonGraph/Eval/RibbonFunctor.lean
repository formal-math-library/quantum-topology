/-
From an evaluation of diagrams between centred objects to the evaluation functor of Reshetikhin
and Turaev with all its properties (Cooke, Excision of skein categories and factorisation
homology, Proposition 1.8; Turaev, Theorem I.2.5).
-/
import Canon.Lemmas.RibbonGraph.Eval.Centring
import Canon.Lemmas.RibbonGraph.Eval.Full
import Canon.Lemmas.RibbonGraph.RigidStructure
import Canon.Lemmas.RibbonGraph.RibbonLaw

/-!
# The evaluation functor of an evaluation of diagrams

Let `V` be a linear ribbon category with ribbon structure `θ`. An evaluation of the `V`-coloured
ribbon diagrams over the square between centred objects gives the functor of Reshetikhin and
Turaev: on the linear ribbon category of these diagrams, with the structure of juxtaposition,
crossings, reversed directions and full turns, there is a full linear ribbon functor to `V`
that is surjective on objects, sends a single point of direction `+` to its colour and sends a
planar diagram with one coupon to the colour of the coupon.

The functor is the centring functor followed by the evaluation functor on centred objects. A
planar diagram with one coupon lies in a vertical plane, so its bottom and its top are flat
objects, which are centred by their slides to the centre line; the naturality of these slides
carries the diagram to its translate in the centre plane.

## Main results

* `RibbonGraphB.IsCentredEvaluation.arrow_evalHom_planar`: the value of a planar diagram with
  one coupon, at any depth.
* `RibbonGraphB.IsCentredEvaluation.exists_full_ribbon_functor`: the ribbon structure of the
  category of diagrams and the evaluation functor with its properties.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

namespace RibbonGraphB

/-- Two lists related entry by entry: every entry of the first list is related to an entry of
the second. -/
theorem exists_of_forall₂_of_mem {α β : Type*} {R : α → β → Prop} {l : List α} {u : List β}
    (h : List.Forall₂ R l u) {a : α} (ha : a ∈ l) : ∃ b ∈ u, R a b := by
  induction h with
  | nil => exact absurd ha List.not_mem_nil
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A free end of a ribbon at the height of a face of the cube is a point of the object on that
face, which is therefore not empty. -/
theorem nonempty_of_isFree (D : Diagram A B) {b : Fin D.graph.ribbons × Bool}
    (hb : D.graph.IsFree b) {top : Bool} (h : (D.strand b.1 (level b.2)).2.2 = level top) :
    (if top then B else A).pts.Nonempty := by
  obtain ⟨top', a, ha, -, -, hv, -⟩ := D.free_end b hb
  have e : level top' = level top := by rw [← h, hv]
  have et : top' = top := by
    cases top <;> cases top' <;> simp [level] at e ⊢
  subst et
  exact ⟨a, ha⟩

/-- An end of a ribbon that lies on a face of the cube is free, when the ribbon is not an
annulus: the bases of the coupons lie inside the cube. -/
theorem isFree_of_level (D : Diagram A B) {ρ : Fin D.graph.ribbons} {e top : Bool}
    (hann : D.graph.annular ρ = false) (h : (D.strand ρ (level e)).2.2 = level top) :
    D.graph.IsFree (ρ, e) := by
  refine ⟨hann, fun c top' hmem => ?_⟩
  obtain ⟨xs, -, hxs, hleg⟩ := D.legs_attached c top'
  obtain ⟨x, hx, hl⟩ := exists_of_forall₂_of_mem hleg hmem
  have hpl := D.plaque_mem_openCube c (x, level top')
    ⟨⟨(hxs x hx).1.le, (hxs x hx).2.le⟩, by cases top' <;> simp [level]⟩
  rw [← hl.1] at hpl
  have h2 := hpl.2
  rw [h] at h2
  cases top <;> simp [level] at h2

end Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [RightRigidCategory V]

open Boundary

namespace IsCentredEvaluation

variable {θ : 𝟭 V ≅ 𝟭 V}
  {ev : ∀ {A B : Boundary V}, A.IsCentred → B.IsCentred → Diagram A B →
    (A.evalObj ⟶ B.evalObj)}
  (hev : IsCentredEvaluation θ ev) (k : Type w) [CommRing k] [Preadditive V] [Linear k V]

include hev

/-- **The value of a planar diagram with one coupon.** A diagram of one coupon and two ribbons
of direction `+`, from a point of the bottom face to the bottom base of the coupon and from its
top base to a point of the top face, lying in one vertical plane and framed by the first
coordinate direction: conjugated by the chosen centrings of its bottom and of its top, it has
the colour of the coupon as value, as an arrow of `V`. -/
theorem arrow_evalHom_planar (A B : RibbonCat k V) (D : Diagram A B)
    (c : Fin D.graph.coupons) (r r' : Fin D.graph.ribbons) (h₁ : D.graph.ribbons = 2)
    (h₂ : D.graph.coupons = 1) (h₃ : D.graph.dir r = true) (h₄ : D.graph.dir r' = true)
    (h₅ : D.graph.legs c false = [(r, true)]) (h₆ : D.graph.legs c true = [(r', false)])
    (h₇ : (D.strand r 0).2.2 = 0) (h₈ : (D.strand r' 1).2.2 = 1) (x₀ : ℝ)
    (hs : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand ρ s).1 = x₀ ∧ D.framing ρ s = (1, 0, 0))
    (hp : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀) :
    Arrow.mk (hev.evalHom k (RibbonCat.centring k A).centred (RibbonCat.centring k B).centred
      ((RibbonCat.centring k A).iso.inv ≫ D.hom k ≫ (RibbonCat.centring k B).iso.hom)) =
      Arrow.mk (D.colouring.coupon c) := by
  have hc : ∀ c' : Fin D.graph.coupons, c' = c := fun c' =>
    Fin.ext (by have := c'.2; have := c.2; omega)
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := by
    have hq : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    rw [← hp _ hq]
    exact (D.plaque_mem_openCube c _ hq).1.1
  have hsupp : ∀ p ∈ D.support, p.1 = x₀ := by
    rintro p (hp' | hp')
    · obtain ⟨ρ, hρ⟩ := mem_iUnion.1 hp'
      obtain ⟨s, hs', rfl⟩ := hρ
      exact (hs ρ s hs').1
    · obtain ⟨c', hc'⟩ := mem_iUnion.1 hp'
      obtain ⟨q, hq, rfl⟩ := hc'
      rw [hc c']
      exact hp q hq
  obtain ⟨hA, hB⟩ := D.isFlat_of_planar hx₀ hs
  have hann : ∀ {ρ : Fin D.graph.ribbons} {e top : Bool}, (ρ, e) ∈ D.graph.legs c top →
      D.graph.annular ρ = false := fun {ρ e top} hmem => by
    by_contra hann
    exact D.graph.annular_not_leg ρ e c top (by simpa using hann) hmem
  have hAne : (Boundary.pts A).Nonempty := by
    have h7 : (D.strand r (level false)).2.2 = level false := by simpa [level] using h₇
    have h := D.nonempty_of_isFree (b := (r, false)) (top := false)
      (D.isFree_of_level (hann (e := true) (top := false)
        (by rw [h₅]; exact List.mem_singleton_self _)) h7) h7
    simpa using h
  have hBne : (Boundary.pts B).Nonempty := by
    have h8 : (D.strand r' (level true)).2.2 = level true := by simpa [level] using h₈
    have h := D.nonempty_of_isFree (b := (r', true)) (top := true)
      (D.isFree_of_level (hann (e := false) (top := true)
        (by rw [h₆]; exact List.mem_singleton_self _)) h8) h8
    simpa using h
  have key : ∀ (cA : RibbonCat.Centring k A) (cB : RibbonCat.Centring k B),
      cA = RibbonCat.flatCentring k hA → cB = RibbonCat.flatCentring k hB →
      Arrow.mk (hev.evalHom k cA.centred cB.centred (cA.iso.inv ≫ D.hom k ≫ cB.iso.hom)) =
        Arrow.mk (D.colouring.coupon c) := by
    rintro _ _ rfl rfl
    have hnat : D.hom k ≫ (RibbonCat.flatCentring k hB).iso.hom =
        (RibbonCat.flatCentring k hA).iso.hom ≫ (D.recentre hA hB hsupp).hom k :=
      RibbonCat.stackHom_toHom_centreHom k D hA hB hsupp
    have e : (RibbonCat.flatCentring k hA).iso.inv ≫ D.hom k ≫
        (RibbonCat.flatCentring k hB).iso.hom = (D.recentre hA hB hsupp).hom k := by
      rw [hnat]
      exact (RibbonCat.flatCentring k hA).iso.inv_hom_id_assoc _
    rw [e]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ((congrArg Arrow.mk (hev.evalHom_toHom k _ _ (D.recentre hA hB hsupp))).trans
      (hev.planarCoupon hA.isCentred_centre hB.isCentred_centre (D.recentre hA hB hsupp) c r r'
        h₁ h₂ h₃ h₄ h₅ h₆ ?_ ?_ ?_ ?_))
    · rw [D.strand_recentre hA hB hsupp r h0]
      exact h₇
    · rw [D.strand_recentre hA hB hsupp r' h1]
      exact h₈
    · intro ρ s hs'
      rw [D.strand_recentre hA hB hsupp ρ hs', D.framing_recentre hA hB hsupp ρ s]
      exact ⟨rfl, (hs ρ s hs').2⟩
    · intro q hq
      rw [D.plaque_recentre hA hB hsupp c hq]
  exact key _ _ (RibbonCat.centring_eq_flatCentring k hA hAne)
    (RibbonCat.centring_eq_flatCentring k hB hBne)

variable [MonoidalPreadditive V] [MonoidalLinear k V]

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.centringFunctorBraided functorBraided

/-- **The evaluation functor of an evaluation of diagrams.** Let `θ` be a ribbon structure of
the linear braided monoidal category `V` with duals, and let `ev` be an evaluation of the
`V`-coloured ribbon diagrams over the square between centred objects. The category of these
diagrams, with the monoidal structure of juxtaposition, the braiding of crossings, the duals of
reversed directions and the twist of full turns, is a ribbon category, and the centring functor
followed by the linear extension of `ev` is a linear braided monoidal functor from it to `V`
that carries the twist to `θ`. It is full and surjective on objects, sends an object with a
single point of direction `+` to the colour of the point, and sends a planar diagram with one
coupon and two ribbons of direction `+` to the colour of the coupon. -/
theorem exists_full_ribbon_functor (hθ : TensorCat.IsRibbon θ) :
    ∃ (M : MonoidalCategory (RibbonCat k V)) (Br : BraidedCategory (RibbonCat k V))
      (Rg : RightRigidCategory (RibbonCat k V)) (ϑ : 𝟭 (RibbonCat k V) ≅ 𝟭 (RibbonCat k V)),
      RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ TensorCat.IsRibbon ϑ ∧
      ∃ (F : RibbonCat k V ⥤ V) (_ : F.Braided) (_ : F.Additive), F.Linear k ∧
        TensorCat.IsRibbonFunctor F ϑ θ ∧ F.Full ∧ Function.Surjective F.obj ∧
        (∀ (A : RibbonCat k V) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool),
          Boundary.pts A = {a} → a.2.2.2 = true → F.obj A = a.2.2.1) ∧
        ∀ (A B : RibbonCat k V) (D : Diagram A B) (c : Fin D.graph.coupons)
          (r r' : Fin D.graph.ribbons), D.graph.ribbons = 2 → D.graph.coupons = 1 →
          D.graph.dir r = true → D.graph.dir r' = true →
          D.graph.legs c false = [(r, true)] → D.graph.legs c true = [(r', false)] →
          (D.strand r 0).2.2 = 0 → (D.strand r' 1).2.2 = 1 →
          (∃ x₀ : ℝ, (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1,
              (D.strand ρ s).1 = x₀ ∧ D.framing ρ s = (1, 0, 0)) ∧
            ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀) →
          Arrow.mk (F.map (D.hom k)) = Arrow.mk (D.colouring.coupon c) := by
  have hobj : ∀ A : RibbonCat k V,
      (RibbonCat.centringFunctor k V ⋙ hev.functor k).obj A = Boundary.evalObj A := fun A =>
    congrArg tensorList (RibbonCat.centring k A).points
  have := hev.functor_full k
  refine ⟨RibbonCat.monoidalCategory k V, RibbonCat.braidedCategory k V,
    RibbonCat.rightRigidCategory k V, RibbonCat.twistIso k V,
    RibbonCat.isCrossingTwist k V,
    RibbonCat.isRibbon_twistIso k V, RibbonCat.centringFunctor k V ⋙ hev.functor k,
    inferInstance, inferInstance, inferInstance,
    ⟨RibbonCat.isRibbon_twistIso k V, hθ, fun A => ?_⟩, inferInstance,
    fun X => ?_, fun A a hA ha => (hobj A).trans (evalObj_of_pts_eq_singleton hA ha),
    fun A B D c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⟨x₀, hs, hp⟩ =>
      hev.arrow_evalHom_planar k A B D c r r' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ x₀ hs hp⟩
  · have e : (RibbonCat.centringFunctor k V).map ((RibbonCat.twistIso k V).hom.app A) =
        (RibbonCat.centredTwist k V).hom.app ((RibbonCat.centringFunctor k V).obj A) := by
      refine ObjectProperty.hom_ext _ ?_
      have hn : (RibbonCat.centring k A).iso.hom ≫
          (RibbonCat.twistIso k V).hom.app (RibbonCat.centring k A).obj =
          (RibbonCat.twistIso k V).hom.app A ≫ (RibbonCat.centring k A).iso.hom :=
        (RibbonCat.twistIso k V).hom.naturality (RibbonCat.centring k A).iso.hom
      show (RibbonCat.centring k A).iso.inv ≫ (RibbonCat.twistIso k V).hom.app A ≫
          (RibbonCat.centring k A).iso.hom =
        (RibbonCat.twistIso k V).hom.app (RibbonCat.centring k A).obj
      rw [← hn, Iso.inv_hom_id_assoc]
    exact (congrArg (hev.functor k).map e).trans (hev.functor_map_twist k hθ.1 _)
  · exact ⟨Boundary.point (1 / 2, 1 / 2) half_mem_openSquare X true,
      (hobj _).trans (evalObj_of_pts_eq_singleton (a := ((1 / 2, 1 / 2), (1, 0), X, true))
        rfl rfl)⟩

end IsCentredEvaluation

end RibbonGraphB
