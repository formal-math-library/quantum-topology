import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarLines
import Canon.Lemmas.ShortProofs.HigherFusion.EndUnitValues

/-!
# A central functor that is not full

On the lines with trivial interchange the functor that sends every line to the line of degree
zero and keeps the scalars is braided, and with trivial half-braidings it is a central functor.
It is not full: lines of different degrees have only the zero morphism and their images have
more.  So a category over `E` need not have a fully faithful functor.

Whatever the central functor on lines, monoidality in `e` makes the half-braiding of the unit
of `E` trivial.

## Main results

* `ShortProofs.HigherFusion.DegreeZero.exists_centralCat_not_full`
* `ShortProofs.HigherFusion.DegreeZero.halfBraiding_tensorUnit_val`
-/

open CategoryTheory MonoidalCategory HigherFusion HigherFusion.ScalarTwoCat

namespace ShortProofs.HigherFusion.DegreeZero

/-- The lines of degree zero. -/
def zeroObj : (ScalarTwoCat.lines 1).EndUnit 0 := 𝟙_ _

/-- Every line goes to the line of degree zero, a morphism to its scalar. -/
def toZero : (ScalarTwoCat.lines 1).EndUnit 0 ⥤ (ScalarTwoCat.lines 1).EndUnit 0 where
  obj _ := zeroObj
  map a := ⟨Cell.val a, fun h => absurd rfl h⟩
  map_id _ := cell_ext rfl
  map_comp _ _ := cell_ext rfl

theorem toZero_tensor : (zeroObj ⊗ zeroObj : (ScalarTwoCat.lines 1).EndUnit 0) = zeroObj :=
  Arrow.ext (zero_add _)

instance toZeroMonoidal : toZero.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => isoOfUnit _ _ 1 toZero_tensor
      μIso_hom_natural_left := fun _ _ => cell_ext ((mul_one _).trans (one_mul _).symm)
      μIso_hom_natural_right := fun _ _ => cell_ext ((mul_one _).trans (one_mul _).symm)
      associativity := fun a b c => cell_ext (by
        change (1 : ℚ) * (1 * Cell.val (α_ a b c).hom) =
          Cell.val (α_ zeroObj zeroObj zeroObj).hom * (1 * 1)
        erw [eqToHom_val (Arrow.ext (add_assoc _ _ _)),
          eqToHom_val (Arrow.ext (add_assoc _ _ _))])
      left_unitality := fun a => cell_ext (by
        change Cell.val (λ_ zeroObj).hom = (1 : ℚ) * (1 * Cell.val (λ_ a).hom)
        erw [eqToHom_val (Arrow.ext (zero_add _)), eqToHom_val (Arrow.ext (zero_add _))]
        norm_num)
      right_unitality := fun a => cell_ext (by
        change Cell.val (ρ_ zeroObj).hom = (1 : ℚ) * (1 * Cell.val (ρ_ a).hom)
        exact (one_mul (1 : ℚ)).symm.trans (congrArg (1 * ·) (one_mul (1 : ℚ)).symm)) }

instance toZeroBraided : toZero.Braided where
  braided X Y := cell_ext (by
    change (1 : ℚ) * Cell.val (β_ X Y).hom = Cell.val (β_ zeroObj zeroObj).hom * (1 : ℚ)
    erw [braiding_hom_val, braiding_hom_val]
    simp)

/-- The central functor to the line of degree zero, all half-braidings trivial. -/
def centralFunctor : (ScalarTwoCat.lines 1).CentralFunctor ((ScalarTwoCat.lines 1).EndUnit 0) where
  fn i := Fin.fin_one_eq_zero i ▸ toZero
  braided i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact toZeroBraided
  linear i := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨⟨fun {_ _ _ _} => cell_ext rfl⟩, ⟨fun _ _ => cell_ext rfl⟩⟩
  halfBraiding e {i j} x := isoOfUnit _ _ 1 (act_eq _ _ (by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl))
  natural e {i j x y} f := cell_ext (by
    obtain rfl : x = y := Arrow.eq f
    erw [comp_val, comp_val, swapLeft_val, swapRight_val]
    simp only [one_pow, inv_one, Units.val_one, mul_one, one_mul]
    rfl)
  tensor e {i j l} x y := cell_ext (by
    refine (Eq.trans (eqToHom_comp₃_val _ _ _ _ _) ?_).symm
    exact one_mul (1 : ℚ))
  natural_hom {e e'} a {i j} x := cell_ext (by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ((congrArg (· * _) (actRight_map_val x _)).trans ?_).trans
      (congrArg (_ * ·) (actLeft_map_val x _)).symm
    exact mul_comm _ _)
  monoidal e e' {i j} x := cell_ext (by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine Eq.trans ?_ (eqToHom_comp₂_val _ _ _ _ _).symm
    refine (congrArg (· * _) (actRight_map_val x _)).trans ?_
    refine Eq.trans ?_ (congrArg (_ * ·) (actLeft_map_val x _)).symm
    change (1 : ℚ) * 1 = 1 * 1 * 1
    simp)

/-- There is a category over `E` whose functor from `E` is not full. -/
theorem exists_centralCat_not_full :
    ∃ X : CentralCat.{0, 0} ℚ (Fin 1) ((ScalarTwoCat.lines 1).EndUnit 0), ¬ (X.central.fn 0).Full := by
  refine ⟨⟨ScalarTwoCat.lines 1, centralFunctor⟩, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h.map_surjective
    (X := (⟨1, rfl⟩ : (ScalarTwoCat.lines 1).EndUnit 0)) (Y := zeroObj)
    (⟨1, fun h => absurd rfl h⟩ : Cell (k := ℚ) (zeroObj) zeroObj)
  have h0 : Cell.val a = 0 := Cell.eq_zero a fun e => Nat.one_ne_zero (congrArg Arrow.val e)
  have h1 : Cell.val a = (1 : ℚ) := congrArg Cell.val ha
  exact zero_ne_one (h0.symm.trans h1)

/-- On lines a central functor gives the unit of `E` the trivial half-braiding. -/
theorem halfBraiding_tensorUnit_val {E : Type} [Category.{0} E] [Preadditive E] [Linear ℚ E]
    [MonoidalCategory E] [BraidedCategory E] (J : (ScalarTwoCat.lines 1).CentralFunctor E)
    (x : (ScalarTwoCat.lines 1).hom (0 : Fin 1) 0) :
    Cell.val (J.halfBraiding (𝟙_ E) x).hom = 1 := by
  set t := Cell.val (J.halfBraiding (𝟙_ E) x).hom with ht
  have hne : ∀ {z z' : (ScalarTwoCat.lines 1).EndUnit 0} (e : z ≅ z'),
      Cell.val e.hom ≠ (0 : ℚ) := fun e h => by
    have h' : Cell.val e.hom * Cell.val e.inv = (1 : ℚ) := congrArg Cell.val e.hom_inv_id
    rw [h, zero_mul] at h'
    exact zero_ne_one h'
  have ha : t ≠ 0 := fun h => by
    have h' : t * Cell.val (J.halfBraiding (𝟙_ E) x).inv = (1 : ℚ) :=
      congrArg Cell.val (J.halfBraiding (𝟙_ E) x).hom_inv_id
    rw [h, zero_mul] at h'
    exact zero_ne_one h'
  have hm : Cell.val (Functor.LaxMonoidal.μ (J.fn 0) (𝟙_ E) (𝟙_ E)) *
      Cell.val (J.halfBraiding (𝟙_ E ⊗ 𝟙_ E) x).hom =
        t * t * Cell.val (Functor.LaxMonoidal.μ (J.fn 0) (𝟙_ E) (𝟙_ E)) :=
    ((congrArg (· * _) (actRight_map_val x _)).symm.trans
      ((congrArg Cell.val (J.monoidal (𝟙_ E) (𝟙_ E) x)).trans
        (eqToHom_comp₂_val _ _ _ _ _))).trans (congrArg (_ * ·) (actLeft_map_val x _))
  have hc : Cell.val ((J.fn 0).map (λ_ (𝟙_ E)).hom) * t =
      Cell.val (J.halfBraiding (𝟙_ E ⊗ 𝟙_ E) x).hom * Cell.val ((J.fn 0).map (λ_ (𝟙_ E)).hom) :=
    ((congrArg (· * _) (actRight_map_val x _)).symm.trans
      (congrArg Cell.val (J.natural_hom (λ_ (𝟙_ E)).hom x))).trans
      (congrArg (_ * ·) (actLeft_map_val x _))
  have h1 := mul_right_cancel₀ (hne ((J.fn 0).mapIso (λ_ (𝟙_ E)))) ((mul_comm _ _).trans hc)
  have h2 := mul_left_cancel₀ (hne (Functor.Monoidal.μIso (J.fn 0) (𝟙_ E) (𝟙_ E)))
    (hm.trans (mul_comm _ _))
  exact (mul_eq_left₀ ha).1 (h2.symm.trans h1.symm)

end ShortProofs.HigherFusion.DegreeZero
