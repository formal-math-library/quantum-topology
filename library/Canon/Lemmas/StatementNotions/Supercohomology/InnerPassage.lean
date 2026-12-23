import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Inner
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCellParity
import Canon.Lemmas.StatementNotions.Supercohomology.KappaWords
import Canon.Lemmas.StatementNotions.Supercohomology.PassageMaps

/-!
# Conjugation by endomorphisms of order two keeps their passages

Let `κ` be endomorphisms of order two of the objects of a linear Gray category which pass all
1-morphisms up to a fermion.  The conjugation by the powers `κ ^ q i` keeps the passages with the
signs `q`.  So does the parity with the constant sign `1`.

## Main results

* `StatementNotions.KappaPassage.isMap_inner`: the conjugation.
* `StatementNotions.KappaPassage.isMap_parity`: the parity.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs Cells RelativeProduct
open FurtherProofs.EmergentFermions (FermionLines sign sign_zero sign_one bit_cases)
open GrayCategories (Gauge)

/-- A morphism is a *multiple of an identity*, up to the names of its ends. -/
def IsMultiple {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] (r : ℂ) {f g : C}
    (η : f ⟶ g) : Prop :=
  ∃ h : f = g, η = r • eqToHom h

namespace IsMultiple

section

variable {C D : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [Category* D] [Preadditive D]
  [Linear ℂ D] {r s : ℂ} {f g h : C} {η : f ⟶ g}

theorem eqToHom_comp (p : h = f) (hη : IsMultiple r η) : IsMultiple r (eqToHom p ≫ η) := by
  subst p
  rwa [eqToHom_refl, Category.id_comp]

theorem comp_eqToHom (p : g = h) (hη : IsMultiple r η) : IsMultiple r (η ≫ eqToHom p) := by
  subst p
  rwa [eqToHom_refl, Category.comp_id]

theorem map (F : C ⥤ D) [F.Additive] [F.Linear ℂ] (hη : IsMultiple r η) :
    IsMultiple r (F.map η) := by
  obtain ⟨rfl, rfl⟩ := hη
  exact ⟨rfl, by rw [F.map_smul, eqToHom_refl, F.map_id, eqToHom_refl]⟩

theorem inv {e : f ≅ g} (h : IsMultiple r e.hom) (hr : r * r = 1) : IsMultiple r e.inv := by
  obtain ⟨p, h⟩ := h
  refine ⟨p.symm, (Iso.hom_comp_eq_id e).1 ?_ |>.symm⟩
  rw [h, Linear.smul_comp, Linear.comp_smul, smul_smul, hr, one_smul, eqToHom_trans, eqToHom_refl]

end

variable {B : LinearTwoCat.{0, u} ℂ} {a b a' b' : B} {f g : a ⟶ b} {η : f ⟶ g} {r s : ℂ}

theorem mapFun {C : LinearTwoCat.{0, u} ℂ} {G : B → C} (Φ : LinearTwoFun B C G)
    (h : IsMultiple r η) : IsMultiple r ((Φ.map a b).map η) :=
  have := (Φ.linear a b).1
  have := (Φ.linear a b).2
  h.map _

theorem of_cell (h : cell η = cell (r • 𝟙 g)) : IsMultiple r η := by
  obtain rfl : f = g := ends_eq_of_cell h
  exact ⟨rfl, cell_injective h⟩

theorem cell_smul (h : IsMultiple r η) (hs : s * r = 1) : cell (s • η) = 1 := by
  obtain ⟨rfl, rfl⟩ := h
  rw [smul_smul, hs, one_smul, cell_eqToHom]

end IsMultiple

namespace KappaPassage

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ} (P : KappaPassage X F w) (q : ι → ZMod 2)

/-- The powers of the endomorphisms. -/
noncomputable abbrev gauge : Gauge X.toGrayCat := .power P.mul_self q

theorem isMultiple_halfBraiding (i : ι) (s : ZMod 2) : IsMultiple (sign (s * q i))
    (X.central.halfBraiding (F.line s) ((P.gauge q).obj i)).hom := by
  obtain h | h := bit_cases (q i)
  · have ha : (P.gauge q).obj i = X.toGrayCat.unit i := if_pos h
    rw [ha, h, mul_zero, sign_zero]
    refine .of_cell ?_
    rw [one_smul, cell_id]
    exact half_unitObj X _ i
  · have ha : (P.gauge q).obj i = P.kappa i := if_neg (by rw [h]; exact one_ne_zero)
    rw [ha, h, mul_one]
    exact .of_cell (P.half_kappa i s)

theorem isMultiple_compatIso_inner (i : ι) (s : ZMod 2) : IsMultiple (sign (s * q i))
    (compatIso (inner X (P.gauge q)) i (F.line s)).hom := by
  have h := ((P.isMultiple_halfBraiding q i s).inv (EmergentFermions.sign_mul_self _)).mapFun
    (X.toGrayCat.right ((P.gauge q).inv i))
  exact ((h.map (LinearTwoCat.castEnd ((P.gauge q).obj_inv i))).comp_eqToHom
    (castEnd_actRight X _ _)).eqToHom_comp (endMap_inner X _ _)

theorem degree_gauge (i : ι) : P.degree ((P.gauge q).obj i) = q i := by
  obtain h | h := bit_cases (q i)
  · have ha : (P.gauge q).obj i = X.toGrayCat.unit i := if_pos h
    rw [ha, h, P.degree_unit]
  · have ha : (P.gauge q).obj i = P.kappa i := if_neg (by rw [h]; exact one_ne_zero)
    rw [ha, h, P.degree_kappa]

/-- The comparison of lines is trivial up to a sign if the one of the values of the central functor
is. -/
theorem isMultiple_lineMap {Y : CentralCat.{0, u} ℂ ι E} {Φ : X ⟶ Y} {i j : ι}
    (x : X.toGrayCat.hom i j) {r : ℂ} {s : ZMod 2}
    (h : IsMultiple r (compatIso Φ j (F.line s)).hom) : IsMultiple r (lineMap Φ F x s).hom :=
  (h.map (Y.toGrayCat.actLeft _)).eqToHom_comp (Functor.congr_obj (Φ.functor.actLeft_comp_fn x) _)

/-- **Conjugation by powers keeps the passage**, with signs. -/
theorem isMap_inner : P.IsMap q P (inner X (P.gauge q)) where
  kappa i := by
    refine (congrArg (X.toGrayCat.tensor · _) (P.comm _).symm).trans ?_
    rw [X.toGrayCat.tensor_assoc, (P.gauge q).obj_inv, X.toGrayCat.tensor_unit]
  degree {i j} x := by
    refine (P.degree_tensor _ _).trans ((congrArg₂ (· + ·) (P.degree_tensor _ _)
      (P.degree_gauge q j)).trans ?_)
    rw [P.degree_gauge]
    ring
  pass {i j x y} f := by
    refine (P.pass_right _ ((P.gauge q).inv j)).trans (congrArg₂ (· * ·) ?_ ?_)
    · rw [P.pass_left]
      exact (mapFun_inner X (P.gauge q) _).symm
    · rw [P.degree_tensor_add]
      have h₁ (z : X.toGrayCat.hom i j) (s : ZMod 2) :
          cell (sign (s * P.degree ((P.gauge q).obj j)) •
            (lineBraiding X F z ((P.gauge q).obj j) s).hom) = 1 := by
        rw [P.degree_gauge]
        exact ((((P.isMultiple_halfBraiding q j s).mapFun (X.toGrayCat.left z)).comp_eqToHom
          (lineAt_tensor X F z _ s).symm).eqToHom_comp
            (X.toGrayCat.act_middle z _ _)).cell_smul (EmergentFermions.sign_mul_self _)
      have h₂ (z : X.toGrayCat.hom i j) (s : ZMod 2) :
          cell (sign (s * q j) • (lineMap (inner X (P.gauge q)) F z s).hom) = 1 :=
        (isMultiple_lineMap z (P.isMultiple_compatIso_inner q j s)).cell_smul
          (EmergentFermions.sign_mul_self _)
      exact (congrArg (left _) (h₁ _ _)).trans ((map_one _).trans
        ((congrArg (left _) (h₂ _ _)).trans (map_one _)).symm)

end KappaPassage

/-- **The parity keeps the passage** with the constant sign `1`. -/
theorem KappaPassage.isMap_parity {ι : Type} {X : CentralCat.{0, u} ℂ ι (SuperVec.{0} ℂ).1} {w : ℂ}
    (P : KappaPassage X superLines w) :
    P.IsMap 1 P ((CentralCat.twist (HigherFusion.parity ℂ)).app X) where
  kappa _ := rfl
  degree x := ((congrArg (P.degree x + ·) (CharTwo.add_self_eq_zero (1 : ZMod 2))).trans
    (add_zero _)).symm
  pass {i j x y} f := by
    have h (s : ZMod 2) : IsMultiple (sign (s * 1))
        (compatIso ((CentralCat.twist (HigherFusion.parity ℂ)).app X) j (superLines.line s)).hom :=
      ⟨rfl, by rw [mul_one]; exact EvenCells.compatIso_parity j s⟩
    have h' (z : X.toGrayCat.hom i j) (s : ZMod 2) : cell (sign (s * (1 : ι → ZMod 2) j) •
        (lineMap ((CentralCat.twist (HigherFusion.parity ℂ)).app X) superLines z s).hom) = 1 :=
      (isMultiple_lineMap z (h s)).cell_smul (EmergentFermions.sign_mul_self _)
    refine Eq.trans ?_ (congrArg (_ * ·) ((congrArg (left _) (h' _ _)).trans (map_one _))).symm
    exact (mul_one _).symm

end StatementNotions
