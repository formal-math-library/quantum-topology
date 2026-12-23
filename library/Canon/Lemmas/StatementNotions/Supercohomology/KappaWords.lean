import Canon.Lemmas.StatementNotions.Supercohomology.KappaPassage

/-!
# Words of passages of endomorphisms of order two

Elements of multiples of 2-morphisms and of the products of lines, and the passage past an identity
of endomorphisms `κ` of order two of the objects of a linear Gray category.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign)
open UniversalMonoid (word)

variable {ι : Type} {i j l : ι}

section Words

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- Composites of 1-morphisms with the same words have the same word. -/
theorem word_comp_congr {a b c a' b' c' : B} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (h : word f = word f') (h' : word g = word g') : word (f ≫ g) = word (f' ≫ g') := by
  rw [UniversalMonoid.word_comp, UniversalMonoid.word_comp, h, h']

/-- A multiple of a 2-morphism is its composite with a multiple of an identity. -/
theorem mul_smul_id {x y : B} {f g g' : x ⟶ y} {η : f ⟶ g} {u : Cells B} (h : u = cell η) (r : k)
    (h' : g' = g) : u * cell (r • 𝟙 g') = cell (r • η) := by
  subst h'
  rw [h, ← cell_comp, Linear.comp_smul, Category.comp_id]

end Words

/-- Renaming the ends of a 2-morphism does not change its element. -/
theorem cell_rename {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b} (h : f = f')
    (η : f' ⟶ g') (h' : g' = g) : cell (eqToHom h ≫ η ≫ eqToHom h') = cell η := by
  rw [cell_comp, cell_comp, cell_eqToHom, cell_eqToHom, one_mul, mul_one]

/-- A 2-morphism with the element of an endomorphism has equal ends. -/
theorem ends_eq_of_cell {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {h : a' ⟶ b'}
    {η : f ⟶ g} {θ : h ⟶ h} (e : cell η = cell θ) : f = g := by
  let m {a b : B} {f g : a ⟶ b} (_ : f ⟶ g) : FreeGroup (Σ a b : B, (a ⟶ b)) :=
    (FreeGroup.of ⟨a, b, f⟩)⁻¹ * FreeGroup.of ⟨a, b, g⟩
  have h := congrArg (Cells.lift m (fun _ _ => by simp [m, mul_assoc]) fun _ => inv_mul_cancel _) e
  rw [lift_cell, lift_cell] at h
  have h' := FreeGroup.of_injective (inv_mul_eq_one.1 (h.trans (inv_mul_cancel _)))
  simpa using h'

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] {Y : CentralCat.{0, u} ℂ ι E} (F : FermionLines E)

/-- The element of a multiple of the product of two lines, from the central functor. -/
theorem cell_smul_lineMul' (x : Y.toGrayCat.hom i j) (r : ℂ) {a b c : ZMod 2} (h : a + b = c) :
    cell (r • lineMul Y F x h) = tensorLeft Y.toGrayCat x
      (cell (mulIso Y.central j (F.line a) (F.line b)).hom *
        cell ((Y.central.fn j).map (r • (F.mul h).hom))) := by
  have hl : (Y.central.fn j).Additive := (Y.central.linear j).1
  have hl' : (Y.central.fn j).Linear ℂ := (Y.central.linear j).2
  refine (cell_smul_lineMul x r h).trans (congrArg _ (Eq.trans ?_ (cell_comp _ _)))
  refine congrArg cell ?_
  rw [Functor.map_smul]
  exact (Linear.comp_smul _ _ _ _ _ _).symm

/-- The element of the unit and the line of zero, from the central functor. -/
theorem cell_lineOne' (x : Y.toGrayCat.hom i j) : cell (lineOne Y F x) = tensorLeft Y.toGrayCat x
    (cell (unitIso Y.central j).hom * cell ((Y.central.fn j).map F.unit.hom)) :=
  (cell_lineOne x).trans (congrArg _ (cell_comp _ _))

/-- The line of zero acts as the identity, as an isomorphism. -/
def lineOneIso (x : Y.toGrayCat.hom i j) : 𝟙 x ≅ lineAt Y F x 0 :=
  Functor.Monoidal.εIso (Y.central.fn j ⋙ Y.toGrayCat.actLeft x) ≪≫
    (Y.central.fn j ⋙ Y.toGrayCat.actLeft x).mapIso F.unit

namespace KappaPassage

variable {F} {w : ℂ} (P : KappaPassage Y F w)

/-- Tensoring a 2-morphism of identities with `κ i` commutes with the line of zero. -/
theorem lineOne_tensorLeft {x : Y.toGrayCat.hom i j} {f : x ⟶ x} (θ : 𝟙 x ⟶ f) :
    cell (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) x)) *
        right (lineAt Y F (Y.toGrayCat.tensor (P.kappa i) x) 0)
          (tensorLeft Y.toGrayCat (P.kappa i) (cell θ)) =
      tensorLeft Y.toGrayCat (P.kappa i) (cell θ) * left (P.before f)
        (cell (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) x))) := by
  have h := exchange (((Y.toGrayCat.left (P.kappa i)).map x x).map θ)
    (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) x))
  refine Eq.trans (congrArg (· * _) ?_) (h.trans (congrArg (· * _) (right_id_cell _)))
  exact (left_id_cell _).symm.trans (congrArg (left · _) (LinearTwoFun.map_id _ x).symm)

/-- The passage past an identity. -/
theorem cell_pass_id (x : Y.toGrayCat.hom i j) :
    cell (P.pass (𝟙 x)) = cell (lineOne Y F (Y.toGrayCat.tensor (P.kappa i) x)) := by
  have h := P.pass_natural (actUnit Y x).hom
  have h0 : right (lineAt Y F (Y.toGrayCat.tensor (P.kappa i) x) (P.degree x + P.degree x)) =
      right (lineAt Y F (Y.toGrayCat.tensor (P.kappa i) x) 0) :=
    congrArg (fun s => right (lineAt Y F _ s)) (CharTwo.add_self_eq_zero _)
  have h₁ : tensorRight Y.toGrayCat (P.kappa j) (cell (actUnit Y x).hom) *
      tensorRight Y.toGrayCat x (half Y (MonoidalCategory.tensorUnit E) (P.kappa i)) =
        tensorLeft Y.toGrayCat (P.kappa i) (cell (actUnit Y x).hom) := by
    rw [← tensorRight_endOne, ← tensorRight_tensor, ← P.comm, tensorRight_tensor, ← map_mul,
      half_unit, tensorLeft_tensorRight]
  rw [P.cell_pass_act, h0, ← mul_assoc, h₁, ← P.lineOne_tensorLeft, mapFun_cell, right_cell] at h
  exact (mul_cell_cancel (whiskerRightIso (((Y.toGrayCat.left (P.kappa i)).map x x).mapIso
    (actUnit Y x)) _) h).symm

/-- Endomorphisms of identities commute with `κ`. -/
theorem tensorRight_kappa {x : Y.toGrayCat.hom i j} {o : x ⟶ x} (ho : o = 𝟙 x) (θ : o ⟶ o) :
    tensorRight Y.toGrayCat (P.kappa j) (cell θ) = tensorLeft Y.toGrayCat (P.kappa i) (cell θ) := by
  subst ho
  have h := P.pass_natural θ
  have h0 : P.degree x + P.degree x = 0 := CharTwo.add_self_eq_zero _
  rw [P.cell_pass_id, h0, P.lineOne_tensorLeft] at h
  refine mul_cell_cancel (lineOneIso F (Y.toGrayCat.tensor (P.kappa i) x)) (h.trans ?_)
  refine congrArg (_ * ·) ((congrArg (left · _) (LinearTwoFun.map_id _ x)).trans (left_id_cell _))

/-- The passage past a composite, for other names of the 1-morphisms. -/
theorem pass_comp_of_eq {x y z : Y.toGrayCat.hom i j} (f : x ⟶ y) (g : y ⟶ z) {p} {q}
    (hp : p = P.after g) (hq : q = lineAt Y F (Y.toGrayCat.tensor (P.kappa i) z)
      (P.degree x + P.degree y)) {b} (hb : b = P.before f) {b'} (hb' : b' = P.before g) :
    cell (P.pass (f ≫ g)) = right p (cell (P.pass f)) * left b
      (cell (linePass Y F p (P.degree x + P.degree y)).hom * (right q (cell (P.pass g)) *
        left b' (cell (bitPhase w (P.degree x + P.degree y) (P.degree y + P.degree z) •
          lineMul Y F (Y.toGrayCat.tensor (P.kappa i) z)
            (add_cancel_middle (P.degree x) (P.degree y) (P.degree z)))))) := by
  subst hp hq hb hb'
  exact P.pass_comp f g

/-- Passing twice, for other names of the 1-morphisms. -/
theorem pass_twice_of_eq {x y : Y.toGrayCat.hom i j} (f : x ⟶ y) {p}
    (hp : p = ((Y.toGrayCat.right (P.kappa j)).map _ _).obj (P.before f)) {q}
    (hq : q = lineAt Y F y (P.degree x + P.degree y)) :
    Cells.tensorRight Y.toGrayCat (P.kappa j) (cell (P.pass f)) *
        left p (cell (lineBraiding Y F (Y.toGrayCat.tensor (P.kappa i) y) (P.kappa j)
          (P.degree x + P.degree y)).hom) *
        (right q (Cells.tensorLeft Y.toGrayCat (P.kappa i) (cell (P.pass f))) *
            left f (cell (lineMul Y F y (CharTwo.add_self_eq_zero (P.degree x + P.degree y))))) =
      left f (cell (lineOne Y F y)) := by
  subst hp hq
  exact P.pass_twice f

end KappaPassage

end StatementNotions
