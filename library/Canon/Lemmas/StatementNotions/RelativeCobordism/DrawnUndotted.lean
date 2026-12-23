/-
The reading of a framed tangle that a Kirby diagram draws, dot by dot.
-/
import Canon.Lemmas.Kirby.FluxColouring
import Canon.Lemmas.StatementNotions.RelativeCobordism.Drawn

/-!
# Diagrams without dots

A diagram whose dotted unknots are replaced by undotted circles draws the same framed tangles.  Read
back as a class of diagrams, a framed tangle that a diagram draws is the diagram without its dots.
So two diagrams that draw one class are 2-equivalent once the dots are erased, and a circle round a
strand is told from a circle beside it.

## Main results

* `StatementNotions.KirbyReading.exists_reading_eraseDots`: the reading of a class that is drawn.
* `StatementNotions.KirbyReading.not_twoDeformation_meridianCircle`: a circle round a strand does not
  come off it.
-/

open CategoryTheory MonoidalCategory
open TangleB (RibbonCat FT)
open TangleB.RibbonCat (ofList)
open Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions.KirbyReading

/-- The diagram without dots: a dotted unknot becomes an undotted circle round the same strands. -/
def eraseDots : {a b : ℕ} → KirbyDiagram a b → KirbyDiagram a b
  | _, _, .comp f g => (eraseDots f).comp (eraseDots g)
  | _, _, .tensor f g => (eraseDots f).tensor (eraseDots g)
  | _, _, .ring n => .meridianCircle n
  | _, _, f => f

theorem eraseDots_strands {a b : ℕ} (h : a = b) :
    eraseDots (KirbyDiagram.strands h) = KirbyDiagram.strands h := by
  subst h
  rfl

theorem eraseDots_meridianCircle (n : ℕ) :
    eraseDots (KirbyDiagram.meridianCircle n) = KirbyDiagram.meridianCircle n := by
  simp only [KirbyDiagram.meridianCircle, eraseDots, eraseDots_strands]

/-- The reading of a framed tangle that a Kirby diagram draws is the class of the diagram without
dots. -/
theorem exists_reading_eraseDots {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) :
    ∃ f : ofList v ⟶ ofList w, FT.classFunctor.map f = F ∧ List.length v = a ∧
      List.length w = b ∧ HEq (reading.map f) (homMk (eraseDots D)) := by
  induction h with
  | id v => exact ⟨𝟙 _, FT.classFunctor.map_id _, rfl, rfl, heq_of_eq (reading.map_id _)⟩
  | comp _ _ ihF ihG =>
    obtain ⟨f, rfl, rfl, rfl, hx⟩ := ihF
    obtain ⟨g, rfl, hb, rfl, hy⟩ := ihG
    refine ⟨f ≫ g, FT.classFunctor.map_comp f g, rfl, rfl, heq_of_eq ?_⟩
    exact (reading.map_comp f g).trans (congrArg₂ (· ≫ ·) (eq_of_heq hx) (eq_of_heq hy))
  | tensor _ _ ihF ihG =>
    obtain ⟨f, rfl, rfl, rfl, hx⟩ := ihF
    obtain ⟨g, rfl, rfl, rfl, hy⟩ := ihG
    refine ⟨f ⊗ₘ g, FT.classFunctor_map_tensorHom f g, List.length_append, List.length_append,
      (reading_tensorHom f g).trans (heq_of_eq ?_)⟩
    exact congrArg₂ (· ⊗ₘ ·) (eq_of_heq hx) (eq_of_heq hy)
  | crossing v w =>
    exact ⟨(β_ (ofList v) (ofList w)).hom, FT.classFunctor_map_braiding_hom v w, List.length_append,
      List.length_append, reading_braiding (ofList v) (ofList w)⟩
  | crossingInv v w =>
    refine ⟨(β_ (ofList v) (ofList w)).inv, ?_, List.length_append, List.length_append, ?_⟩
    · exact congrArg Iso.inv (a₁ := FT.classFunctor.mapIso (β_ (ofList v) (ofList w)))
        (a₂ := β_ (FT.of v) (FT.of w)) (Iso.ext (FT.classFunctor_map_braiding_hom v w))
    · exact inv_heq (e := reading.mapIso (β_ (ofList v) (ofList w)))
        (e' := β_ (KirbyTangleCat.mk v.length) (KirbyTangleCat.mk w.length))
        (reading_obj_tensor _ _) (reading_obj_tensor _ _) (reading_braiding (ofList v) (ofList w))
  | cup s =>
    exact ⟨RibbonCat.cup s, FT.classFunctor_map_cup s, rfl, rfl, heq_of_eq (reading_cup s)⟩
  | cap s =>
    exact ⟨RibbonCat.cap s, FT.classFunctor_map_cap s, rfl, rfl, heq_of_eq (reading_cap s)⟩
  | ring _ ih =>
    rw [eraseDots_meridianCircle] at ih
    exact ih

/-- Diagrams that draw one class are 2-equivalent once the dots are erased. -/
theorem twoDeformation_of_draws {a b : ℕ} {D E : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) (h' : DrawsClass E F) :
    KirbyDiagram.TwoDeformation (eraseDots D) (eraseDots E) := by
  obtain ⟨f, rfl, -, -, hD⟩ := exists_reading_eraseDots h
  obtain ⟨g, hg, -, -, hE⟩ := exists_reading_eraseDots h'
  obtain rfl := FT.classFunctor_map_injective hg
  exact Quotient.exact (eq_of_heq (hD.symm.trans hE))

open KirbyDiagram in
/-- The colourings of a circle round a strand that carries one unit of flux cancel. -/
theorem fluxValue_meridianCircle_one :
    fluxValue true (meridianCircle 1) (fun _ => 1) (fun _ => 1) = 0 := by
  have h : fluxValue true ((crossing 1 1).comp (crossing 1 1)) =
      fun x y => if x = y then phase (2 * (x 0 * x 1)) else 0 := by
    have h : ∀ x y : Fluxes 2, fluxEntry true ((crossing 1 1).comp (crossing 1 1)) x y =
        if x = y then phase (2 * (x 0 * x 1)) else 0 := by decide +kernel
    exact funext fun x => funext fun y => h x y
  have h' : fluxValue true ((KirbyDiagram.id 1).tensor ((crossing 1 1).comp (crossing 1 1))) =
      fun x y => (1 : Matrix (Fluxes 1) (Fluxes 1) (ZMod 5)) (x ∘ Fin.castAdd 2)
        (y ∘ Fin.castAdd 2) * if x ∘ Fin.natAdd 1 = y ∘ Fin.natAdd 1 then
          phase (2 * ((x ∘ Fin.natAdd 1) 0 * (x ∘ Fin.natAdd 1) 1)) else 0 :=
    funext fun x => funext fun y => congrArg (_ * ·) (congrFun (congrFun h _) _)
  have e : fluxValue true (meridianCircle 1) = fluxValue true (cup.tensor (KirbyDiagram.id 1)) *
      fluxValue true ((KirbyDiagram.id 1).tensor ((crossing 1 1).comp (crossing 1 1))) *
        fluxValue true (cap.tensor (KirbyDiagram.id 1)) := by
    change ((1 * fluxValue true (cup.tensor (KirbyDiagram.id 1)) * 1) *
      (fluxValue true ((KirbyDiagram.id 1).tensor ((crossing 1 1).comp (crossing 1 1))) * 1)) *
        (fluxValue true (cap.tensor (KirbyDiagram.id 1)) * 1) = _
    simp only [Matrix.mul_one, Matrix.one_mul]
  rw [e, h']
  decide +kernel

open KirbyDiagram in
/-- An undotted circle round a strand does not come off it. -/
theorem not_twoDeformation_meridianCircle :
    ¬ TwoDeformation (meridianCircle 1) ((meridianCircle 0).tensor (KirbyDiagram.id 1)) := by
  intro h
  have e := congrFun (congrFun (fluxValue_eq_of_twoDeformation (lk := true) h) fun _ => 1)
    fun _ => 1
  have ne : fluxEntry true ((meridianCircle 0).tensor (KirbyDiagram.id 1)) (fun _ => 1)
      (fun _ => 1) ≠ 0 := by decide +kernel
  exact ne (e.symm.trans fluxValue_meridianCircle_one)

end StatementNotions.KirbyReading

end
