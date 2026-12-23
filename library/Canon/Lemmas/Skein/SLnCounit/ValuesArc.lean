/-
The values of turns of coloured strands.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Arcs
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry

/-!
# The values of turns

A turn of a strand of the vector representation over the centre of the square has, in either
direction, the entries of the cup matrix when its ends are on the top face and those of the cap
matrix when they are on the bottom face.

## Main results

* `Skein.SLnCounit.entry_valuation_cup`, `Skein.SLnCounit.entry_valuation_cap`: the generators.
* `Skein.SLnCounit.entry_centreArc_cup`, `Skein.SLnCounit.entry_centreArc_cap`: the drawings.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Autonomous Autonomous.WordCat

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- The inverse twist of a strand is the inverse constant of a curl. -/
theorem twist_inv_gen (x : Bool) :
    (VectorCat.twist R n v).inv.app ⟨.gen x⟩ =
      (↑(curlConst n v)⁻¹ : R) • 𝟙 (⟨.gen x⟩ : VectorCat R n v) := by
  rw [← cancel_epi ((VectorCat.twist R n v).hom.app ⟨.gen x⟩), Iso.hom_inv_id_app,
    Linear.comp_smul]
  erw [Category.comp_id]
  rw [VectorCat.twist_gen, smul_smul, Units.inv_mul, one_smul]
  rfl

/-- A turn through the opposite crossing is a curl. -/
theorem cupMat_crossing_inv (x : Bool) :
    cupMat v ≫ (crossing v (!x) x).inv =
      (curlConst n v : R) • (cupMat v : 𝟙_ _ ⟶ strandObj R n ⊗ strandObj R n) := by
  have hb : (crossing (R := R) (n := n) v (!x) x).hom = (crossing v x (!x)).hom := by
    simp only [crossing, crossWeight_symm v (!x) x]
  rw [Iso.comp_inv_eq, Linear.smul_comp, hb, cupMat_crossing, smul_smul, Units.mul_inv, one_smul]

/-- The entries of the coevaluation of a strand of either sign. -/
theorem entry_valuation_cup (x s : Bool) (a b : Fin n) :
    entry ((TangleB.RibbonCat.valuation (VectorCat.twist R n v)
        (⟨.gen x⟩ : VectorCat R n v)).gen (.cup s)) [] [a, b] = cupMat v PUnit.unit (a, b) := by
  refine ((Preserves.inv (Preserves.rightUnitor _)).whiskerLeft _).entry_comp_right _ _ _
    |>.trans ?_
  cases s
  · have h : (((VectorCat.cup (R := R) (n := n) v x ≫
        (β_ (⟨.gen !x⟩ : VectorCat R n v) ⟨.gen x⟩).inv) ≫
          (⟨.gen !x⟩ : VectorCat R n v) ◁ (VectorCat.twist R n v).inv.app ⟨.gen x⟩)).1.1 =
        cupMat v := by
      rw [twist_inv_gen, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
        Linear.comp_smul, Category.comp_id]
      show (↑(curlConst n v)⁻¹ : R) • ((cupMat v : 𝟙_ (RMat R) ⟶ strandObj R n ⊗ strandObj R n) ≫
        (crossing v (!x) x).inv) = cupMat v
      rw [cupMat_crossing_inv, smul_smul, Units.inv_mul, one_smul]
    exact (entry_stateList (X := (⟨.unit⟩ : VectorCat R n v))
      (Y := ⟨.tensor (.gen !x) (.gen x)⟩) _ PUnit.unit (a, b)).trans
        (congrFun (congrFun h PUnit.unit) (a, b))
  · exact entry_cup x a b

/-- The entries of the evaluation of a strand of either sign. -/
theorem entry_valuation_cap (x s : Bool) (a b : Fin n) :
    entry ((TangleB.RibbonCat.valuation (VectorCat.twist R n v)
        (⟨.gen x⟩ : VectorCat R n v)).gen (.cap s)) [a, b] [] = capMat v (a, b) PUnit.unit := by
  refine ((Preserves.rightUnitor _).whiskerLeft _).entry_comp_left _ _ _ |>.trans ?_
  cases s
  · have h : (((VectorCat.twist R n v).hom.app ⟨.gen x⟩ ▷ (⟨.gen !x⟩ : VectorCat R n v) ≫
        (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen !x⟩).hom ≫ VectorCat.cap v x)).1.1 =
        capMat v := by
      rw [VectorCat.twist_gen, MonoidalLinear.smul_whiskerRight]
      erw [id_whiskerRight]
      rw [Linear.smul_comp, Category.id_comp]
      show (curlConst n v : R) • ((crossing v x (!x)).hom ≫
        (capMat v : strandObj R n ⊗ strandObj R n ⟶ 𝟙_ (RMat R))) = capMat v
      rw [crossing_capMat, smul_smul, Units.mul_inv, one_smul]
    exact (entry_stateList (X := (⟨.tensor (.gen x) (.gen !x)⟩ : VectorCat R n v))
      (Y := ⟨.unit⟩) _ (a, b) PUnit.unit).trans (congrFun (congrFun h (a, b)) PUnit.unit)
  · exact entry_cap x a b

variable {v}

/-- The comparison with the product with a unit at the end keeps the states. -/
theorem Preserves.tensorListIso {S : Type*} (o : S → VectorCat R n v) : ∀ l : List S,
    Preserves (RibbonGraphB.tensorListIso o l).hom
  | [] => Preserves.id _
  | x :: l => by
    rw [tensorListIso_cons_hom]
    exact (Preserves.tensorListCons _ _).comp ((Preserves.tensorListIso o l).whiskerLeft _)

/-- The comparison of the evaluation of a boundary with its word keeps the states. -/
theorem Preserves.evalObjIso (A : Boundary (VectorCat R n v)) :
    Preserves (Boundary.evalObjIso A).hom :=
  (Preserves.eqToHom (congrArg tensorList A.map_ptObj_pointList)).comp
    (Preserves.tensorListIso TangleB.RibbonCat.signedObj A.colWord)

/-- The colours of the ends of an arc over the centre, from left to right. -/
theorem colWord_arcEnds {C : Type*} {B : Boundary C} {X : C} {d e : Bool}
    (h : B.pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, d),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, e)}) :
    B.colWord = [(X, d), (X, e)] := by
  rw [Set.iUnion_const] at h
  rw [Boundary.colWord, ← B.eq_pointList
    (l := [(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, d),
      (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), X, e)])
    (List.pairwise_pair.2 (Or.inl (by norm_num))) (fun a => by rw [h]; simp)]
  rfl

/-- The colours of a boundary without points. -/
theorem colWord_eq_nil {C : Type*} {A : Boundary C} (h : A.pts = ∅) : A.colWord = [] := by
  rw [Boundary.colWord, ← A.eq_pointList List.Pairwise.nil (fun a => by simp [h])]
  rfl

variable (x d : Bool) (A B : Boundary (VectorCat R n v)) (hA : A.IsCentred) (hB : B.IsCentred)

open TangleB.RibbonCat in
/-- **The value of a turn with its ends on the top.** -/
theorem entry_centreArc_cup (hfar : (if true then A else B).pts = ∅)
    (hnear : (if true then B else A).pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2),
          (⟨.gen x⟩ : VectorCat R n v), d == true),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), ⟨.gen x⟩, !d == true)})
    (a b : Fin n) :
    entry ((Diagram.centreArc true d (⟨.gen x⟩ : VectorCat R n v) A B hfar hnear).presentedVal
        (VectorCat.isRibbon_twist v) hA hB) [] [a, b] = cupMat v PUnit.unit (a, b) := by
  rw [Diagram.presentedVal_centreArc, (Preserves.evalObjIso A).entry_comp_left,
    (Preserves.inv (Preserves.evalObjIso B)).entry_comp_right, if_pos rfl]
  have key : ∀ {vb vt : List (VectorCat R n v × Bool)}, vb = [] →
      vt = [(⟨.gen x⟩, d), (⟨.gen x⟩, !d)] →
      entry ((genClass (Gen.cup (S := sig) d)).cval (VectorCat.isRibbon_twist v) vb vt) [] [a, b] =
        cupMat v PUnit.unit (a, b) := by
    rintro _ _ rfl rfl
    exact (congrArg (fun m => entry m [] [a, b])
      (TangleB.FramedHom.cval_cup (VectorCat.isRibbon_twist v) d (⟨.gen x⟩ : VectorCat R n v))).trans
        (entry_valuation_cup v x d a b)
  exact key (colWord_eq_nil hfar) ((colWord_arcEnds hnear).trans (by simp))

open TangleB.RibbonCat in
/-- **The value of a turn with its ends on the bottom.** -/
theorem entry_centreArc_cap (hfar : (if false then A else B).pts = ∅)
    (hnear : (if false then B else A).pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2),
          (⟨.gen x⟩ : VectorCat R n v), d == false),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), ⟨.gen x⟩, !d == false)})
    (a b : Fin n) :
    entry ((Diagram.centreArc false d (⟨.gen x⟩ : VectorCat R n v) A B hfar hnear).presentedVal
        (VectorCat.isRibbon_twist v) hA hB) [a, b] [] = capMat v (a, b) PUnit.unit := by
  rw [Diagram.presentedVal_centreArc, (Preserves.evalObjIso A).entry_comp_left,
    (Preserves.inv (Preserves.evalObjIso B)).entry_comp_right, if_neg Bool.false_ne_true]
  have key : ∀ {vb vt : List (VectorCat R n v × Bool)}, vb = [(⟨.gen x⟩, !d), (⟨.gen x⟩, d)] →
      vt = [] →
      entry ((genClass (Gen.cap (S := sig) d)).cval (VectorCat.isRibbon_twist v) vb vt) [a, b] [] =
        capMat v (a, b) PUnit.unit := by
    rintro _ _ rfl rfl
    exact (congrArg (fun m => entry m [a, b] [])
      (TangleB.FramedHom.cval_cap (VectorCat.isRibbon_twist v) d (⟨.gen x⟩ : VectorCat R n v))).trans
        (entry_valuation_cap v x d a b)
  exact key ((colWord_arcEnds hnear).trans (by simp)) (colWord_eq_nil hfar)

end Skein.SLnCounit

end
