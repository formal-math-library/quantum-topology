import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.InvertibleObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.GradedAutomorphisms

/-!
# Universal arrows in tensored squares

Let a square of monoidal functors carry universal arrows to universal arrows after tensoring with
an object.  Then each functor that commutes with the tensored square, in any way, does so as well,
if the source is detected by invertible objects.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.tensoredSquareIso`: the tensored square.
* `SatakeTheory.CoarseFunctor.isUniversalArrowTo_map_comp_of_square`: universal arrows.
-/

open CategoryTheory MonoidalCategory Functor

namespace SatakeTheory.CoarseFunctor

variable {V T D E : Type*} [Category* V] [Category* T] [Category* D] [Category* E]
  [MonoidalCategory D] [MonoidalCategory E] {Q : V ⥤ T} {q : T ⥤ E} {r : V ⥤ D} {b : D ⥤ E}
  [b.Monoidal] (e : Q ⋙ q ≅ r ⋙ b) (x : D)

/-- The two ways around a square, tensored with an object. -/
def tensoredSquareIso : Q ⋙ q ⋙ tensorRight (b.obj x) ≅ (r ⋙ tensorRight x) ⋙ b :=
  isoWhiskerRight e (tensorRight (b.obj x)) ≪≫ isoWhiskerLeft r (Monoidal.commTensorRight b x)

/-- An arrow through the square, tensored with an object. -/
theorem map_comp_tensoredSquareIso {N : T} {H : V} (h : N ⟶ Q.obj H) :
    (q ⋙ tensorRight (b.obj x)).map h ≫ (tensoredSquareIso e x).hom.app H =
      (q.map h ≫ e.hom.app H) ▷ b.obj x ≫ LaxMonoidal.μ b (r.obj H) x := by
  simp [tensoredSquareIso]

variable [MonoidalCategory V] [MonoidalCategory T] [q.Monoidal] [Q.Monoidal] [Q.IsRightAdjoint]
  [(r ⋙ tensorRight x).IsLeftAdjoint]
  (hF : ∀ {N : T} {H : V} {h : N ⟶ Q.obj H}, Q.IsUniversalArrowTo h →
    b.IsUniversalArrowTo ((q.map h ≫ e.hom.app H) ▷ b.obj x ≫ LaxMonoidal.μ b (r.obj H) x))
  {ι : Type*} {S : ι → V} (hS : ∀ i, ∃ S', Nonempty (S i ⊗ S' ≅ 𝟙_ V) ∧ Nonempty (S' ⊗ S i ≅ 𝟙_ V))
  (hQ : ∀ {c : V} (z : Q.obj c ⟶ Q.obj c), (∀ i, ∃ a : Q.obj c ≅ Q.obj c, ∀ τ : S i ⟶ c,
    Q.map τ ≫ z = Q.map τ ≫ a.hom) → IsIso z)

include hF hS hQ in
/-- **Functors that commute with a tensored square keep universal arrows.** -/
theorem isUniversalArrowTo_map_comp_of_square {B C : Type*} [Category* B] [Category* C] {A : C ⥤ E}
    {p : B ⥤ C} {a : B ⥤ D} (α : p ⋙ A ≅ a ⋙ b) {F : T ⥤ C} {L : V ⥤ B} (ν : Q ⋙ F ≅ L ⋙ p)
    (u : F ⋙ A ≅ q ⋙ tensorRight (b.obj x)) (g : L ⋙ a ≅ r ⋙ tensorRight x) {N : T} {H : V}
    {h : N ⟶ Q.obj H} (hh : Q.IsUniversalArrowTo h) :
    b.IsUniversalArrowTo (A.map (F.map h ≫ ν.hom.app H) ≫ α.hom.app (L.obj H)) := by
  refine isUniversalArrowTo_map_comp (tensoredSquareIso e x)
    (fun hh' => (map_comp_tensoredSquareIso e x _) ▸ hF hh') (S := S) (fun i w => ?_) hQ hh α ν u g
  obtain ⟨S', ⟨j⟩, ⟨j'⟩⟩ := hS i
  exact exists_iso_app_eq q (b.obj x) (Monoidal.μIso Q _ _ ≪≫ Q.mapIso j ≪≫ (Monoidal.εIso Q).symm)
    (Monoidal.μIso Q _ _ ≪≫ Q.mapIso j' ≪≫ (Monoidal.εIso Q).symm) w

end SatakeTheory.CoarseFunctor
