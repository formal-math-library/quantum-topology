/-
Comma objects at the point of the ∞-category of spaces.
-/
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Comma objects at the point of `S`

A simplex of the ∞-category `S` of spaces whose vertices are all the point is unique, so the
comma object of the point and a map `A ⟶ S` with all values the point is `A`
(`SSet.PointComma.nonempty_comma_point_iso`). Also: the ends of the arrow of a vertex of a comma
object.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory

noncomputable section

namespace SSet.PointComma

/-- The Kan complex `Δ⁰`. -/
abbrev pointKan : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩

/-- Two maps into the simplicial set of maps into `Δ⁰` agree. -/
theorem hom_ext_of_eq_pointKan {A : SSet.{u}}
    {X Y : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
    (hY : Y = pointKan.{u}) (f g : A ⟶ sHom X Y) : f = g := by
  subst hY
  ext n a
  refine Functor.functorHom_ext fun _ _ => ?_
  ext y
  exact (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- A simplex of `S` all of whose vertices are the point is unique. -/
theorem eq_of_vertices_eq_point {m : ℕ} (σ τ : kanComplexNerve.{u} _⦋m⦌)
    (hσ : ∀ f : ⦋0⦌ ⟶ ⦋m⦌, kanComplexNerve.{u}.map f.op σ = kanComplexNerve.point.{u})
    (hτ : ∀ f : ⦋0⦌ ⟶ ⦋m⦌, kanComplexNerve.{u}.map f.op τ = kanComplexNerve.point.{u}) :
    σ = τ := by
  have hobj : ∀ ρ : kanComplexNerve.{u} _⦋m⦌,
      (∀ f : ⦋0⦌ ⟶ ⦋m⦌, kanComplexNerve.{u}.map f.op ρ = kanComplexNerve.point.{u}) →
        ∀ X, ρ.obj X = pointKan.{u} := fun ρ hρ => by
    rintro ⟨⟨x⟩⟩
    exact congrArg (fun F : kanComplexNerve.{u} _⦋0⦌ => F.obj ⟨⟨0⟩⟩)
      (hρ (SimplexCategory.const ⦋0⦌ ⦋m⦌ x))
  exact EnrichedFunctor.ext _ (fun X => (hobj σ hσ X).trans (hobj τ hτ X).symm)
    fun X Y => hom_ext_of_eq_pointKan (hobj τ hτ Y) _ _

/-- Two maps to `S` that send every vertex to the point are equal. -/
theorem hom_eq_of_forall_eq_point {A : SSet.{u + 1}} {f g : A ⟶ kanComplexNerve.{u}}
    (hf : ∀ a : A _⦋0⦌, f.app _ a = kanComplexNerve.point)
    (hg : ∀ a : A _⦋0⦌, g.app _ a = kanComplexNerve.point) : f = g := by
  ext ⟨⟨m⟩⟩ a
  exact eq_of_vertices_eq_point _ _
    (fun i => (NatTrans.naturality_apply f i.op a).symm.trans (hf _))
    (fun i => (NatTrans.naturality_apply g i.op a).symm.trans (hg _))

/-- Evaluation of a simplex of `Fun(K, Y)` at a simplex of `K`. -/
def evalPair {K Y : SSet.{u}} {n : ℕ} (k : K _⦋n⦌) (F : ((ihom K).obj Y) _⦋n⦌) : Y _⦋n⦌ :=
  ((ihom.ev K).app Y).app _ (k, F)

/-- The uncurried map, on a pair of simplices. -/
theorem uncurry_app_pair {K Y W : SSet.{u}} (f : W ⟶ (ihom K).obj Y) {n : ℕ} (k : K _⦋n⦌)
    (w : W _⦋n⦌) : (uncurry f).app _ (k, w) = evalPair k (f.app _ w) := rfl

/-- Evaluation, for the curried map of `h`, is `h`. -/
theorem evalPair_curry {K Y W : SSet.{u}} (h : K ⊗ W ⟶ Y) {n : ℕ} (k : K _⦋n⦌) (w : W _⦋n⦌) :
    evalPair k ((curry h).app _ w) = h.app _ (k, w) := by
  conv_rhs => rw [← uncurry_curry h]
  rfl

/-- Evaluation at a vertex of `Δ¹`, read through `X^{Δ⁰}`. -/
theorem evalPair_evVertex {B : SSet.{u}} (i : Fin 2) (z : (Δ[0] : SSet.{u}) _⦋0⦌)
    (E : (sHom Δ[1] B) _⦋0⦌) :
    evalPair (K := Δ[0]) z ((B.evVertex i).app _ E) =
      evalPair (K := Δ[1]) (stdSimplex.obj₀Equiv.symm i) E :=
  (show evalPair (K := Δ[0]) z ((B.evVertex i).app _ E) =
    evalPair (K := Δ[1]) ((const (stdSimplex.obj₀Equiv.symm i)).app _ z) E from rfl).trans
      (congrArg (fun v => evalPair v E) (const_app_vertex _ _))

/-- Evaluation undoes `X ≅ X^{Δ⁰}`. -/
theorem evalPair_toEHom {B : SSet.{u}} (z : (Δ[0] : SSet.{u}) _⦋0⦌) (b : B _⦋0⦌) :
    evalPair (K := Δ[0]) z ((B.toEHomStdSimplexZero).app _ b) = b := by
  change B.map (𝟙 _) b = b
  simp

/-- The map of a vertex of `Fun(K, X)`, evaluated at a vertex. -/
theorem homOfVertex_app_eq_evalPair {K X : SSet.{u}} (w : ((ihom K).obj X) _⦋0⦌) (t : K _⦋0⦌) :
    (homOfVertex w).app _ t = evalPair t w :=
  (evalAt_app_eq_homOfVertex_app w t).symm.trans
    (congrArg (fun s => evalPair s w) (const_app_vertex t w))

/-- The arrow of a vertex of a comma object starts over the first map and ends over the second. -/
theorem evalPair_toArrow {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (v : (comma p q) _⦋0⦌) :
    evalPair (stdSimplex.obj₀Equiv.symm 0) ((comma.toArrow p q).app _ v) =
        p.app _ ((comma.toProd p q).app _ v).1 ∧
      evalPair (stdSimplex.obj₀Equiv.symm 1) ((comma.toArrow p q).app _ v) =
        q.app _ ((comma.toProd p q).app _ v).2 := by
  have h := congrArg (fun φ => φ.app _ v) (pullback.condition (f := lift (B.evVertex 0)
    (B.evVertex 1)) (g := (p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)))
  refine ⟨?_, ?_⟩
  · exact (evalPair_evVertex 0 (stdSimplex.obj₀Equiv.symm 0) _).symm.trans
      ((congrArg (evalPair (stdSimplex.obj₀Equiv.symm 0)) (congrArg Prod.fst h)).trans
        (evalPair_toEHom _ _))
  · exact (evalPair_evVertex 1 (stdSimplex.obj₀Equiv.symm 0) _).symm.trans
      ((congrArg (evalPair (stdSimplex.obj₀Equiv.symm 0)) (congrArg Prod.snd h)).trans
        (evalPair_toEHom _ _))

/-- The comma object of the point of `S` and a map sending every vertex to the point is the
source of that map. -/
theorem nonempty_comma_point_iso {A : SSet.{u + 1}} (q : A ⟶ kanComplexNerve.{u})
    (hq : ∀ a : A _⦋0⦌, q.app _ a = kanComplexNerve.point) :
    Nonempty (comma (const (X := (Δ[0] : SSet.{u + 1})) kanComplexNerve.point.{u}) q ≅ A) := by
  let p : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u} := const kanComplexNerve.point
  let e : A ⟶ (sHom Δ[1] kanComplexNerve.{u}) :=
    const (diagramVertex (const kanComplexNerve.point))
  have hp : ∀ z : (Δ[0] : SSet.{u + 1}) _⦋0⦌, p.app _ z = kanComplexNerve.point :=
    const_app_vertex _
  have he : ∀ (t : (Δ[1] : SSet.{u + 1}) _⦋0⦌) (a : A _⦋0⦌),
      evalPair t (e.app _ a) = kanComplexNerve.point := fun t a => by
    rw [show e.app _ a = _ from const_app_vertex _ a]
    exact (evalPair_curry _ _ _).trans (const_app_vertex _ _)
  have h : e ≫ lift (kanComplexNerve.{u}.evVertex 0) (kanComplexNerve.{u}.evVertex 1) =
      lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫
        ((p ≫ kanComplexNerve.{u}.toEHomStdSimplexZero) ⊗ₘ
          (q ≫ kanComplexNerve.{u}.toEHomStdSimplexZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    all_goals
      apply uncurry_injective
      apply hom_eq_of_forall_eq_point
    all_goals
      rintro ⟨t, a⟩
      refine (uncurry_app_pair _ _ _).trans ?_
      first
        | exact (evalPair_evVertex _ t _).trans (he _ a)
        | exact (evalPair_toEHom _ _).trans (hp _)
        | exact (evalPair_toEHom _ _).trans (hq _)
  refine ⟨⟨comma.toProd p q ≫ snd _ _, pullback.lift e _ h, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · refine (((Category.assoc _ _ _).trans (congrArg _ (pullback.lift_fst _ _ h))).trans ?_).trans
        (Category.id_comp _).symm
      apply uncurry_injective
      apply hom_eq_of_forall_eq_point
      · rintro ⟨t, v⟩
        refine (uncurry_app_pair _ _ _).trans ?_
        exact he t (((comma.toProd p q).app _ v).2)
      · rintro ⟨t, v⟩
        refine (uncurry_app_pair _ _ _).trans ?_
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
        fin_cases i
        · exact (evalPair_toArrow p q v).1.trans (hp _)
        · exact (evalPair_toArrow p q v).2.trans (hq _)
    · refine (((Category.assoc _ _ _).trans (congrArg _ (pullback.lift_snd _ _ h))).trans ?_).trans
        (Category.id_comp _).symm
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        ((Category.assoc _ _ _).trans ((congrArg _ (lift_snd _ _)).trans (Category.comp_id _)))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ snd (Δ[0] : SSet.{u + 1}) A) (pullback.lift_snd e _ h)).trans
        (lift_snd _ _))

end SSet.PointComma
