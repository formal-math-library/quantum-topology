import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFactors
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.TriangleImages

/-!
# Composition with points

Let a map forget the points of arrows.  Composition with a point is a functor of points that keeps
small colimits, and the composites generate the points of the composite arrow.  Here this is said in
the homotopy bicategory.

## Main results

* `Supplements.IsPointFamily.exists_compositeAfter`
* `Supplements.IsPointFamily.exists_compositeBefore`
* `Supplements.IsPointFamily.exists_composites_generate`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open Supplements.FamilyBicat
open SSet (Edge opFunctor opObjEquiv)

noncomputable section

namespace Supplements

variable {Ψ Φ : SimplicialObject SSet.{u}}

/-- The image of a comparison, with trivial comparisons of the factors. -/
theorem comp_refl_eq {B C : Type*} [Bicategory B] [Bicategory C] {π : Pseudofunctor B C} {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {k : a ⟶ c} {s : f ≫ g ⟶ k} {T : π.map f ≫ π.map g ⟶ π.map k}
    (h : π.map₂ s = (π.mapComp f g).hom ≫ T) :
    π.map₂ s ≫ (Iso.refl (π.map k)).hom =
      (compOver (Iso.refl (π.map f)) (Iso.refl (π.map g))).hom ≫ T := by
  simp [compOver_hom, h]

namespace FamilyBicat

variable {hΦ : IsSegalFamily Φ} {a b c : Φ _⦋0⦌ _⦋0⦌}

/-- Arrows are composed. -/
theorem exists_triangle (hΦ : IsSegalFamily Φ) (M : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌)
    (K : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌) :
    ∃ t : (triangles a b c) _⦋0⦌, (firstSide a b c).app _ t = M ∧
      (secondSide a b c).app _ t = K := by
  obtain ⟨E, h₁, h₂⟩ := hΦ.exists_triangles_edge (Edge.id M).edge (Edge.id K).edge
  exact ⟨(triangles a b c).δ 1 E,
    (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ h₁).trans (Edge.id M).src_eq),
    (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ h₂).trans (Edge.id K).src_eq)⟩

/-- Composition of a fixed arrow with a morphism of triangles. -/
theorem whiskerLeft_comp_sideIso {p : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
    {q q' : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌} {r r' : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌}
    {t t' : Φ _⦋2⦌ _⦋0⦌} (h : HasSides t p q r) (h' : HasSides t' p q' r') (E : Edge t t')
    (e₂ : Edge q q') (e₃ : Edge r r') (h₁ : (Φ.δ 2).app _ E.edge = (Edge.id p).edge.1)
    (h₂ : (Φ.δ 0).app _ E.edge = e₂.edge.1) (h₃ : (Φ.δ 1).app _ E.edge = e₃.edge.1) :
    Bicategory.whiskerLeft (arrow hΦ p) (cell hΦ e₂) ≫ (sideIso hΦ h').hom =
      (sideIso hΦ h).hom ≫ cell hΦ e₃ := by
  have := sideIso_naturality (hΦ := hΦ) h h' E (Edge.id p) e₂ e₃ h₁ h₂ h₃
  rwa [cell_id, Bicategory.id_whiskerRight, Category.id_comp] at this

/-- Composition of a morphism of triangles with a fixed arrow. -/
theorem whiskerRight_comp_sideIso {p p' : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
    {q : (arrowsBetween Φ b c : SSet.{u}) _⦋0⦌} {r r' : (arrowsBetween Φ a c : SSet.{u}) _⦋0⦌}
    {t t' : Φ _⦋2⦌ _⦋0⦌} (h : HasSides t p q r) (h' : HasSides t' p' q r') (E : Edge t t')
    (e₁ : Edge p p') (e₃ : Edge r r') (h₁ : (Φ.δ 2).app _ E.edge = e₁.edge.1)
    (h₂ : (Φ.δ 0).app _ E.edge = (Edge.id q).edge.1) (h₃ : (Φ.δ 1).app _ E.edge = e₃.edge.1) :
    Bicategory.whiskerRight (cell hΦ e₁) (arrow hΦ q) ≫ (sideIso hΦ h').hom =
      (sideIso hΦ h).hom ≫ cell hΦ e₃ := by
  have := sideIso_naturality (hΦ := hΦ) h h' E e₁ (Edge.id q) e₃ h₁ h₂ h₃
  rwa [cell_id, Bicategory.whiskerLeft_id, Category.id_comp] at this

end FamilyBicat

namespace IsPointFamily

variable {π : Ψ ⟶ Φ} (h : IsPointFamily.{w} π) {a b c : Ψ _⦋0⦌ _⦋0⦌}
  {M : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b) : SSet.{u}) _⦋0⦌}
  {K : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ b) ((π.app (op ⦋0⦌)).app _ c) : SSet.{u}) _⦋0⦌}

/-- The image of the comparison given by a triangle of points. -/
theorem map₂_sideIso_comp_over
    {L : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ c) : SSet.{u}) _⦋0⦌}
    {t : Φ _⦋2⦌ _⦋0⦌} (ht : HasSides t M K L) {z : Ψ _⦋2⦌ _⦋0⦌} {x : (pointsOver π a b M) _⦋0⦌}
    {y : (pointsOver π b c K) _⦋0⦌} {r : (pointsOver π a c L) _⦋0⦌} (hz : HasSides z x.1 y.1 r.1)
    (hzt : (π.app (op ⦋2⦌)).app _ z = t) :
    h.forget.map₂ (sideIso h.source hz).hom ≫ (h.over r).hom =
      (compOver (h.over x) (h.over y)).hom ≫ (sideIso h.target ht).hom := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨r, hr⟩ := r
  obtain rfl := (vertex_mem_fibre_iff (arrowsMap π a b) _ _).1 hx
  obtain rfl := (vertex_mem_fibre_iff (arrowsMap π b c) _ _).1 hy
  obtain rfl := (vertex_mem_fibre_iff (arrowsMap π a c) _ _).1 hr
  subst hzt
  exact comp_refl_eq (map₂_sideIso π h.source h.target hz)

/-- **Composition with a point on the left.** -/
theorem exists_compositeAfter (x : (pointsOver π a b M) _⦋0⦌) :
    ∃ (L : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ c) : SSet.{u}) _⦋0⦌)
      (T : arrow h.target M ≫ arrow h.target K ≅ arrow h.target L)
      (F : pointsOver π b c K ⟶ pointsOver π a c L),
      SSet.PreservesSmallColimits.{w} (opFunctor.map F) ∧
      ∃ s : ∀ y : (pointsOver π b c K) _⦋0⦌,
          arrow h.source x.1 ≫ arrow h.source y.1 ≅ arrow h.source (F.app _ y).1,
        (∀ y, h.forget.map₂ (s y).hom ≫ (h.over (F.app _ y)).hom =
          (compOver (h.over x) (h.over y)).hom ≫ T.hom) ∧
        ∀ {y y' : (pointsOver π b c K) _⦋0⦌} (v : Edge y y'),
          Bicategory.whiskerLeft (arrow h.source x.1) (cell h.source (v.map pointsι)) ≫ (s y').hom =
            (s y).hom ≫ cell h.source ((v.map F).map pointsι) := by
  obtain ⟨t, rfl, rfl⟩ := exists_triangle h.target M K
  obtain ⟨τ, F, h₀, h₁, h₂, h₃, hF⟩ := h.exists_after t x
  have k₀ {n : ℕ} (y : (pointsOver π b c ((secondSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₀
  have k₁ {n : ℕ} (y : (pointsOver π b c ((secondSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₁
  have k₂ {n : ℕ} (y : (pointsOver π b c ((secondSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₂
  have k₃ {n : ℕ} (y : (pointsOver π b c ((secondSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₃
  have hs (y : (pointsOver π b c ((secondSide _ _ _).app _ t)) _⦋0⦌) :
      HasSides (τ.app _ y).1 x.1 y.1 (F.app _ y).1 :=
    ⟨(firstSide_val _).symm.trans (congrArg Subtype.val ((k₁ y).trans (SSet.const_app_vertex _ _))),
      (secondSide_val _).symm.trans (congrArg Subtype.val (k₂ y)),
      (longSide_val _).symm.trans (congrArg Subtype.val (k₃ y))⟩
  refine ⟨_, sideIso h.target (hasSides_triangles t), F, hF, fun y => sideIso h.source (hs y),
    fun y => h.map₂_sideIso_comp_over _ (hs y)
      (congrArg Subtype.val ((k₀ y).trans (SSet.const_app_vertex _ _))), fun {y y'} v => ?_⟩
  refine whiskerLeft_comp_sideIso (hs y) (hs y') ((v.map τ).map (simplicesWith Ψ 2 ![a, b, c]).ι)
    (v.map pointsι) ((v.map F).map pointsι) ?_ ?_ ?_
  · exact (firstSide_val _).symm.trans
      (congrArg Subtype.val ((k₁ v.edge).trans (const_app_one _ _)))
  · exact (secondSide_val _).symm.trans (congrArg Subtype.val (k₂ v.edge))
  · exact (longSide_val _).symm.trans (congrArg Subtype.val (k₃ v.edge))

/-- **Composition with a point on the right.** -/
theorem exists_compositeBefore (x : (pointsOver π b c K) _⦋0⦌) :
    ∃ (L : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ c) : SSet.{u}) _⦋0⦌)
      (T : arrow h.target M ≫ arrow h.target K ≅ arrow h.target L)
      (F : pointsOver π a b M ⟶ pointsOver π a c L),
      SSet.PreservesSmallColimits.{w} (opFunctor.map F) ∧
      ∃ s : ∀ y : (pointsOver π a b M) _⦋0⦌,
          arrow h.source y.1 ≫ arrow h.source x.1 ≅ arrow h.source (F.app _ y).1,
        (∀ y, h.forget.map₂ (s y).hom ≫ (h.over (F.app _ y)).hom =
          (compOver (h.over y) (h.over x)).hom ≫ T.hom) ∧
        ∀ {y y' : (pointsOver π a b M) _⦋0⦌} (v : Edge y y'),
          Bicategory.whiskerRight (cell h.source (v.map pointsι)) (arrow h.source x.1) ≫
            (s y').hom = (s y).hom ≫ cell h.source ((v.map F).map pointsι) := by
  obtain ⟨t, rfl, rfl⟩ := exists_triangle h.target M K
  obtain ⟨τ, F, h₀, h₁, h₂, h₃, hF⟩ := h.exists_before t x
  have k₀ {n : ℕ} (y : (pointsOver π a b ((firstSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₀
  have k₁ {n : ℕ} (y : (pointsOver π a b ((firstSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₁
  have k₂ {n : ℕ} (y : (pointsOver π a b ((firstSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₂
  have k₃ {n : ℕ} (y : (pointsOver π a b ((firstSide _ _ _).app _ t)) _⦋n⦌) :=
    congrArg (fun f => f.app (op ⦋n⦌) y) h₃
  have hs (y : (pointsOver π a b ((firstSide _ _ _).app _ t)) _⦋0⦌) :
      HasSides (τ.app _ y).1 y.1 x.1 (F.app _ y).1 :=
    ⟨(firstSide_val _).symm.trans (congrArg Subtype.val (k₁ y)),
      (secondSide_val _).symm.trans
        (congrArg Subtype.val ((k₂ y).trans (SSet.const_app_vertex _ _))),
      (longSide_val _).symm.trans (congrArg Subtype.val (k₃ y))⟩
  refine ⟨_, sideIso h.target (hasSides_triangles t), F, hF, fun y => sideIso h.source (hs y),
    fun y => h.map₂_sideIso_comp_over _ (hs y)
      (congrArg Subtype.val ((k₀ y).trans (SSet.const_app_vertex _ _))), fun {y y'} v => ?_⟩
  refine whiskerRight_comp_sideIso (hs y) (hs y') ((v.map τ).map (simplicesWith Ψ 2 ![a, b, c]).ι)
    (v.map pointsι) ((v.map F).map pointsι) ?_ ?_ ?_
  · exact (firstSide_val _).symm.trans (congrArg Subtype.val (k₁ v.edge))
  · exact (secondSide_val _).symm.trans
      (congrArg Subtype.val ((k₂ v.edge).trans (const_app_one _ _)))
  · exact (longSide_val _).symm.trans (congrArg Subtype.val (k₃ v.edge))

variable (M K) in
/-- **Composites generate the points** of a composite arrow. -/
theorem exists_composites_generate :
    ∃ (L : (arrowsBetween Φ ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ c) : SSet.{u}) _⦋0⦌)
      (T : arrow h.target M ≫ arrow h.target K ≅ arrow h.target L),
      ∀ y : (opFunctor.obj (pointsOver π a c L)) _⦋0⦌,
        y ∈ Generation.smallColimitClosure.{w} _ {z | ∃ (r : (pointsOver π a c L) _⦋0⦌)
          (m : (pointsOver π a b M) _⦋0⦌) (k : (pointsOver π b c K) _⦋0⦌)
          (s : arrow h.source m.1 ≫ arrow h.source k.1 ≅ arrow h.source r.1),
          opObjEquiv.symm r = z ∧ h.forget.map₂ s.hom ≫ (h.over r).hom =
            (compOver (h.over m) (h.over k)).hom ≫ T.hom} := by
  obtain ⟨t, rfl, rfl⟩ := exists_triangle h.target M K
  refine ⟨_, sideIso h.target (hasSides_triangles t), fun y P hG hr hc =>
    h.generated t hr hc (fun z r hz hzr => hG ?_) y⟩
  have side {X : SSet.{u}} {f : triangles a b c ⟶ X} {Y : SSet.{u}} {g : X ⟶ Y}
      {f' : triangles ((π.app (op ⦋0⦌)).app _ a) ((π.app (op ⦋0⦌)).app _ b)
        ((π.app (op ⦋0⦌)).app _ c) ⟶ Y} (hf : f ≫ g = trianglesMap π a b c ≫ f') :
      g.app _ (f.app _ z) = f'.app _ t :=
    (congrArg (fun k => k.app (op ⦋0⦌) z) hf).trans (congrArg (f'.app _) hz)
  have hm : (arrowsMap π a b).app _ ((firstSide a b c).app _ z) = (firstSide _ _ _).app _ t :=
    side (simplicesWithMap_simplicesMap π _ _ _ _ rfl)
  have hk : (arrowsMap π b c).app _ ((secondSide a b c).app _ z) = (secondSide _ _ _).app _ t :=
    side (simplicesWithMap_simplicesMap π _ _ _ _ rfl)
  have hs : HasSides z.1 ((firstSide a b c).app _ z) ((secondSide a b c).app _ z) r.1 :=
    hzr ▸ hasSides_triangles z
  exact ⟨r, ⟨_, (vertex_mem_fibre_iff _ _ _).2 hm⟩, ⟨_, (vertex_mem_fibre_iff _ _ _).2 hk⟩,
    sideIso h.source hs, rfl, h.map₂_sideIso_comp_over (hasSides_triangles t)
      (x := ⟨_, (vertex_mem_fibre_iff _ _ _).2 hm⟩) (y := ⟨_, (vertex_mem_fibre_iff _ _ _).2 hk⟩) hs
      (congrArg Subtype.val hz)⟩

end IsPointFamily

end Supplements

end
