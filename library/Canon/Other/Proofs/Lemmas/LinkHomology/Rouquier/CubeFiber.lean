import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Cube
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Commute

/-!
# A cube as a fibre of fibres of fibres

The total complex of a cube is the iterated fibre along its three directions, and applying a
crossing to the fibre of a square gives such an iterated fibre.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The permutation of the eight summands of a cube. -/
def cubeProdIso (A R M P L Q S E : GradedBimodule k n) :
    ((A.prod R).prod (M.prod P)).prod ((L.prod Q).prod (S.prod E)) ≅
      A.prod ((L.prod (M.prod R)).prod ((P.prod (Q.prod S)).prod E)) where
  hom := prodLift
    (fst ((A.prod R).prod (M.prod P)) ((L.prod Q).prod (S.prod E)) ≫ fst _ _ ≫ fst _ _)
    (prodLift
      (prodLift (snd _ _ ≫ fst _ _ ≫ fst _ _)
        (prodLift (fst _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _ ≫ fst _ _ ≫ snd _ _)))
      (prodLift
        (prodLift (fst _ _ ≫ snd _ _ ≫ snd _ _)
          (prodLift (snd _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)))
        (snd _ _ ≫ snd _ _ ≫ snd _ _)))
  inv := prodLift
    (prodLift (prodLift (fst A ((L.prod (M.prod R)).prod ((P.prod (Q.prod S)).prod E)))
        (snd _ _ ≫ fst _ _ ≫ snd _ _ ≫ snd _ _))
      (prodLift (snd _ _ ≫ fst _ _ ≫ snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ fst _ _)))
    (prodLift (prodLift (snd _ _ ≫ fst _ _ ≫ fst _ _)
        (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ snd _ _ ≫ fst _ _))
      (prodLift (snd _ _ ≫ snd _ _ ≫ fst _ _ ≫ snd _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
  hom_inv_id := by
    refine prod_hom_ext (prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_))
      (prod_hom_ext (prod_hom_ext ?_ ?_) (prod_hom_ext ?_ ?_)) <;> simp
  inv_hom_id := by
    refine prod_hom_ext ?_ (prod_hom_ext (prod_hom_ext ?_ (prod_hom_ext ?_ ?_))
      (prod_hom_ext (prod_hom_ext ?_ (prod_hom_ext ?_ ?_)) ?_)) <;> simp

section

variable {A R M P L Q S E A' R' M' P' L' Q' S' E' R₁ M₁ L₁ P₁ Q₁ S₁ E₁ P₂ Q₂ S₂ E₂ :
  GradedBimodule k n}
  (dA : A ⟶ A') (dR : R ⟶ R') (dM : M ⟶ M') (dP : P ⟶ P') (dL : L ⟶ L') (dQ : Q ⟶ Q')
  (dS : S ⟶ S') (dE : E ⟶ E')
  (aR : A ⟶ R₁) (aM : A ⟶ M₁) (aL : A ⟶ L₁) (cR : R₁ ⟶ R') (cM : M₁ ⟶ M') (cL : L₁ ⟶ L')
  (mP : M ⟶ P₂) (rP : R ⟶ P₂) (mS : M ⟶ S₂) (lS : L ⟶ S₂) (lQ : L ⟶ Q₂) (rQ : R ⟶ Q₂)
  (cP : P₂ ⟶ P') (cQ : Q₂ ⟶ Q') (cS : S₂ ⟶ S')
  (eP : P ⟶ E₂) (eQ : Q ⟶ E₂) (eS : S ⟶ E₂) (cE : E₂ ⟶ E')
  (cP' : P₁ ⟶ P') (cQ' : Q₁ ⟶ Q') (cS' : S₁ ⟶ S') (cE₁ : E₁ ⟶ E')

/-- The differential of the iterated fibre in terms of that of the total complex. -/
theorem cubeProdIso_comm :
    (cubeProdIso A R M P L Q S E).hom ≫
        prodLift (fst A ((L.prod (M.prod R)).prod ((P.prod (Q.prod S)).prod E)) ≫ dA)
          (fst _ _ ≫ prodLift (prodLift aL (prodLift aM aR))
              (0 : A ⟶ (P₁.prod (Q₁.prod S₁)).prod E₁) ≫
              prodLift (fst (L₁.prod (M₁.prod R₁)) ((P₁.prod (Q₁.prod S₁)).prod E₁) ≫
                  prodLift (fst _ _ ≫ cL) (snd _ _ ≫ prodLift (fst _ _ ≫ cM) (snd _ _ ≫ cR)))
                (snd _ _ ≫ prodLift (fst _ _ ≫
                    prodLift (fst _ _ ≫ cP') (snd _ _ ≫ prodLift (fst _ _ ≫ cQ') (snd _ _ ≫ cS')))
                  (snd _ _ ≫ cE₁)) -
            snd _ _ ≫ prodLift (fst (L.prod (M.prod R)) ((P.prod (Q.prod S)).prod E) ≫
                prodLift (fst _ _ ≫ dL) (snd _ _ ≫ prodLift (fst _ _ ≫ dM) (snd _ _ ≫ dR)))
              (fst _ _ ≫ prodLift
                  (prodLift (snd _ _ ≫ fst _ _ ≫ mP - snd _ _ ≫ snd _ _ ≫ rP)
                    (prodLift (fst _ _ ≫ lQ - snd _ _ ≫ snd _ _ ≫ rQ)
                      (fst _ _ ≫ lS - snd _ _ ≫ fst _ _ ≫ mS)))
                  (0 : L.prod (M.prod R) ⟶ E₂) ≫
                  prodLift (fst (P₂.prod (Q₂.prod S₂)) E₂ ≫
                      prodLift (fst _ _ ≫ cP) (snd _ _ ≫ prodLift (fst _ _ ≫ cQ) (snd _ _ ≫ cS)))
                    (snd _ _ ≫ cE) -
                snd _ _ ≫ prodLift (fst (P.prod (Q.prod S)) E ≫
                    prodLift (fst _ _ ≫ dP) (snd _ _ ≫ prodLift (fst _ _ ≫ dQ) (snd _ _ ≫ dS)))
                  (fst _ _ ≫ (fst _ _ ≫ eP - snd _ _ ≫ fst _ _ ≫ eQ + snd _ _ ≫ snd _ _ ≫ eS) ≫
                      cE - snd _ _ ≫ dE))) =
      prodLift
          (fst ((A.prod R).prod (M.prod P)) ((L.prod Q).prod (S.prod E)) ≫
            prodLift (fst _ _ ≫ prodLift (fst A R ≫ dA) (fst _ _ ≫ aR ≫ cR - snd _ _ ≫ dR))
              (fst _ _ ≫ prodLift (fst A R ≫ aM) (snd _ _ ≫ rP) ≫
                  prodLift (fst M₁ P₂ ≫ cM) (snd _ _ ≫ cP) -
                snd _ _ ≫ prodLift (fst M P ≫ dM) (fst _ _ ≫ mP ≫ cP - snd _ _ ≫ dP)))
          (fst _ _ ≫
              prodLift (fst _ _ ≫ prodLift (fst A R ≫ aL) (snd _ _ ≫ rQ))
                (snd _ _ ≫ prodLift (fst M P ≫ mS) (snd _ _ ≫ eP)) ≫
              prodLift (fst (L₁.prod Q₂) (S₂.prod E₂) ≫ prodLift (fst _ _ ≫ cL) (snd _ _ ≫ cQ))
                (snd _ _ ≫ prodLift (fst _ _ ≫ cS) (snd _ _ ≫ cE)) -
            snd _ _ ≫
              prodLift (fst _ _ ≫ prodLift (fst L Q ≫ dL) (fst _ _ ≫ lQ ≫ cQ - snd _ _ ≫ dQ))
                (fst _ _ ≫ prodLift (fst L Q ≫ lS) (snd _ _ ≫ eQ) ≫
                    prodLift (fst S₂ E₂ ≫ cS) (snd _ _ ≫ cE) -
                  snd _ _ ≫ prodLift (fst S E ≫ dS) (fst _ _ ≫ eS ≫ cE - snd _ _ ≫ dE))) ≫
        (cubeProdIso A' R' M' P' L' Q' S' E').hom := by
  dsimp only [cubeProdIso]
  refine prod_hom_ext ?_ (prod_hom_ext (prod_hom_ext ?_ (prod_hom_ext ?_ ?_))
    (prod_hom_ext (prod_hom_ext ?_ (prod_hom_ext ?_ ?_)) ?_)) <;>
    simp [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.comp_add,
      Preadditive.add_comp] <;> abel

end

variable {c : Corners k n}

theorem prodComplex_XIsoOfEq (A B : CochainComplex (GradedBimodule k n) ℤ) {a b : ℤ} (h : a = b) :
    ((prodComplex A B).XIsoOfEq h).hom =
      prodLift (fst _ _ ≫ (A.XIsoOfEq h).hom) (snd _ _ ≫ (B.XIsoOfEq h).hom) := by
  subst h
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  rfl

namespace Side

variable (D : Side c)

/-- The cube as an iterated fibre. -/
abbrev nested : CochainComplex (GradedBimodule k n) ℤ :=
  fiber
    (fiberMap (f := fiberMap (f := D.aU) (f' := D.m₁) D.aM c.us D.aM_m₁.symm)
      (f' := fiberMap (f := c.vt) (f' := c.es) c.vs c.et c.hv.symm)
      (fiberMap (f := D.aU) (f' := c.vt) D.aV c.ut D.aV_vt.symm)
      (fiberMap (f := D.m₁) (f' := c.es) D.m₃ c.es D.m_es)
      (by rw [fiberMap_comp, fiberMap_comp]; simp only [D.aM_m₃, c.hu]))

/-- The cube as an iterated fibre is its total complex. -/
def nestedIso : D.nested ≅ D.total :=
  HomologicalComplex.Hom.isoOfComponents
    (fun l ↦ cubeProdIso (D.A.X l) (c.U.X (l - 1)) (D.M.X (l - 1)) (c.S.X (l - 1 - 1))
      (c.V.X (l - 1)) (c.T.X (l - 1 - 1)) (c.S.X (l - 1 - 1)) (c.E.X (l - 1 - 1 - 1)))
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      have e₁ : i - 1 + 1 = i + 1 - 1 := by omega
      have e₂ : i - 1 - 1 + 1 = i + 1 - 1 - 1 := by omega
      change _ ≫ (fiber (fiberLift D.d₀ D.d₀_tail)).d i (i + 1) = _
      rw [fiber_d (fiberLift D.d₀ D.d₀_tail) rfl, fiber_d D.tail e₁, fiber_d (d₂ c) e₂,
        fiber_d (fiberMap (fiberMap D.aV c.ut _) _ _) rfl,
        fiber_d (fiberMap D.aM c.us _) rfl, fiber_d (fiberMap c.vs c.et _) e₁,
        fiber_d D.aU rfl, fiber_d D.m₁ e₁, fiber_d c.vt e₁, fiber_d c.es e₂]
      simp only [fiber_XIsoOfEq, prodComplex_XIsoOfEq]
      exact cubeProdIso_comm (D.A.d i (i + 1)) (c.U.d (i - 1) (i + 1 - 1))
        (D.M.d (i - 1) (i + 1 - 1)) (c.S.d (i - 1 - 1) (i + 1 - 1 - 1))
        (c.V.d (i - 1) (i + 1 - 1)) (c.T.d (i - 1 - 1) (i + 1 - 1 - 1))
        (c.S.d (i - 1 - 1) (i + 1 - 1 - 1)) (c.E.d (i - 1 - 1 - 1) (i + 1 - 1 - 1 - 1))
        (D.aU.f i) (D.aM.f i) (D.aV.f i) _ _ _ (D.m₁.f (i - 1)) (c.us.f (i - 1))
        (D.m₃.f (i - 1)) (c.vs.f (i - 1)) (c.vt.f (i - 1)) (c.ut.f (i - 1)) _ _ _
        (c.es.f (i - 1 - 1)) (c.et.f (i - 1 - 1)) (c.es.f (i - 1 - 1)) _ _ _ _ _

end Side

end Canon.Lemmas.LinkHomology
