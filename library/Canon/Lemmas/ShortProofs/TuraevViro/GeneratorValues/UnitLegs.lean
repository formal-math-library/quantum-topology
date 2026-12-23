/-
Words in which some legs are unit strands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseWords
import Canon.Lemmas.StringNet.BlockMap
import Canon.Lemmas.StringNet.ContractDress
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.Relabel

/-!
# Words padded with unit strands

Given which legs of a word are kept, and at every other leg a morphism out of the unit object, a
morphism into the product of the kept legs is padded to one into the whole word.  Padding commutes
with concatenation, turning and renaming, and two padded vertices contracted along a unit strand
are the two vertices side by side, padded.

## Main definitions

* `keep`, `padUnits`: the kept legs, and the padding.

## Main results

* `padUnits_append`, `turnList_comp_padUnits`, `padUnits_map`: concatenation, turning, renaming.
* `padUnits_comp_contractLeg`: contraction along a unit strand.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- The block over a leg: the leg itself if it is kept, and nothing otherwise. -/
def keep (K : ι → Bool) (x : ι) : List ι :=
  bif K x then [x] else []

/-- The block over a kept leg. -/
theorem keep_of_true {K : ι → Bool} {x : ι} (h : K x = true) : keep K x = [x] := by
  simp [keep, h]

/-- The block over a leg that is not kept. -/
theorem keep_of_false {K : ι → Bool} {x : ι} (h : K x = false) : keep K x = [] := by
  simp [keep, h]

/-- The kept legs of a renamed word. -/
theorem map_flatMap_keep {ι' : Type t} {K : ι → Bool} {K' : ι' → Bool} {p : ι' → ι}
    (hK : ∀ x, K' x = K (p x)) (W : List ι') :
    (W.flatMap (keep K')).map p = (W.map p).flatMap (keep K) := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, ih]
    refine congrArg (· ++ _) ?_
    simp only [keep, ← hK]
    cases K' x <;> rfl

variable {A : ι → C} {K : ι → Bool} (u : ∀ x, K x = false → (𝟙_ C ⟶ A x))

/-- The morphism at one leg, by cases. -/
def padLegAux (x : ι) : ∀ b : Bool, K x = b → (listObj A (bif b then [x] else []) ⟶ A x)
  | true, _ => (ρ_ (A x)).hom
  | false, h => u x h

/-- The morphism at one leg: the identity at a kept leg, the given morphism elsewhere. -/
def padLeg (x : ι) : listObj A (keep K x) ⟶ A x :=
  padLegAux u x (K x) rfl

/-- The padding of a word. -/
def padUnits (L : List ι) : listObj A (L.flatMap (keep K)) ⟶ listObj A L :=
  Autonomous.blockMap (keep K) (padLeg u) L

/-- At a kept leg the padding is the identity. -/
theorem padUnits_cons_true {x : ι} (h : K x = true) (L : List ι)
    (e : x :: L.flatMap (keep K) = (x :: L).flatMap (keep K)) :
    (castIso A e).hom ≫ padUnits u (x :: L) = A x ◁ padUnits u L := by
  have key : ∀ (b : Bool) (hb : K x = b), b = true →
      ∀ e' : x :: L.flatMap (keep K) = (bif b then [x] else []) ++ L.flatMap (keep K),
      (castIso A e').hom ≫ (appIso A _ _).hom ≫ (padLegAux u x b hb ⊗ₘ padUnits u L) =
        A x ◁ padUnits u L := by
    rintro b hb rfl e'
    rw [castIso_refl]
    change 𝟙 _ ≫ (A x ◁ (λ_ (listObj A (L.flatMap (keep K)))).inv ≫ (α_ _ _ _).inv) ≫
      ((ρ_ (A x)).hom ⊗ₘ padUnits u L) = _
    rw [Category.id_comp, tensorHom_def]
    monoidal
  exact key (K x) rfl h e

/-- At a leg that is not kept the padding is the given morphism. -/
theorem padUnits_cons_false {x : ι} (h : K x = false) (L : List ι)
    (e : L.flatMap (keep K) = (x :: L).flatMap (keep K)) :
    (castIso A e).hom ≫ padUnits u (x :: L) =
      (λ_ _).inv ≫ (u x h ⊗ₘ padUnits u L) := by
  have key : ∀ (b : Bool) (hb : K x = b), b = false →
      ∀ e' : L.flatMap (keep K) = (bif b then [x] else []) ++ L.flatMap (keep K),
      (castIso A e').hom ≫ (appIso A _ _).hom ≫ (padLegAux u x b hb ⊗ₘ padUnits u L) =
        (λ_ _).inv ≫ (u x h ⊗ₘ padUnits u L) := by
    rintro b hb rfl e'
    rw [castIso_refl]
    simp only [Iso.refl_hom, Category.id_comp]
    rfl
  exact key (K x) rfl h e

/-- **Padding a concatenation.** -/
theorem padUnits_append (L R : List ι) :
    padUnits u (L ++ R) ≫ (appIso A L R).hom =
      (castIso A List.flatMap_append).hom ≫
        (appIso A (L.flatMap (keep K)) (R.flatMap (keep K))).hom ≫
          (padUnits u L ⊗ₘ padUnits u R) :=
  (blockMap_append _ _ L R).symm

/-- Padding a renamed word. -/
theorem padUnits_map {ι' : Type t} {A' : ι' → C} {K' : ι' → Bool} {p : ι' → ι}
    (u' : ∀ x, K' x = false → (𝟙_ C ⟶ A' x)) (hA : ∀ x, A' x = A (p x))
    (hK : ∀ x, K' x = K (p x))
    (hu : ∀ x h, u' x h ≫ eqToHom (hA x) = u (p x) ((hK x).symm.trans h)) :
    ∀ {W' : List ι'} {W : List ι} (hW : W'.map p = W),
      padUnits u' W' ≫ eqToHom (listObj_eq_of_map hA hW) =
        eqToHom (listObj_eq_of_map hA ((map_flatMap_keep hK W').trans
          (congrArg (List.flatMap (keep K)) hW))) ≫ padUnits u W
  | [], _, rfl => (Category.comp_id _).trans (Category.id_comp _).symm
  | x :: W', _, rfl => by
    have ih := padUnits_map u' hA hK hu (W' := W') rfl
    by_cases hx : K' x = true
    · have hx' : K (p x) = true := (hK x).symm.trans hx
      have e₁ : x :: W'.flatMap (keep K') = (x :: W').flatMap (keep K') := by
        rw [List.flatMap_cons, keep_of_true hx]; rfl
      have e₂ : p x :: (W'.map p).flatMap (keep K) =
          (p x :: W'.map p).flatMap (keep K) := by
        rw [List.flatMap_cons, keep_of_true hx']; rfl
      rw [← cancel_epi (castIso A' e₁).hom, ← Category.assoc, padUnits_cons_true u' hx W' e₁]
      have hp := padUnits_cons_true u hx' (W'.map p) e₂
      simp only [castIso, eqToIso.hom] at hp ⊢
      rw [eqToHom_trans_assoc]
      have split : ∀ {P P' Q Q' : C} (hP : P = P') (hQ : Q = Q') (e : P ⊗ Q = P' ⊗ Q'),
          eqToHom e = eqToHom hP ▷ Q ≫ P' ◁ eqToHom hQ := by
        rintro P P' Q Q' rfl rfl e
        simp
      have hQ := listObj_eq_of_map hA ((map_flatMap_keep hK W').trans
        (congrArg (List.flatMap (keep K)) (rfl : W'.map p = W'.map p)))
      refine Eq.trans ?_ ((congrArg (eqToHom (congrArg₂ (· ⊗ ·) (hA x) hQ) ≫ ·) hp.symm).trans
        (eqToHom_trans_assoc _ _ _))
      refine (congrArg (A' x ◁ padUnits u' W' ≫ ·) (split (hA x) (listObj_eq_of_map hA rfl) _)).trans
        (Eq.trans ?_ (congrArg (· ≫ A (p x) ◁ padUnits u (W'.map p)) (split (hA x) hQ _).symm))
      rw [whisker_exchange_assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, ih]
    · have hx₀ : K' x = false := by simpa using hx
      have hx' : K (p x) = false := (hK x).symm.trans hx₀
      have e₁ : W'.flatMap (keep K') = (x :: W').flatMap (keep K') := by
        rw [List.flatMap_cons, keep_of_false hx₀]; rfl
      have e₂ : (W'.map p).flatMap (keep K) = (p x :: W'.map p).flatMap (keep K) := by
        rw [List.flatMap_cons, keep_of_false hx']; rfl
      rw [← cancel_epi (castIso A' e₁).hom, ← Category.assoc, padUnits_cons_false u' hx₀ W' e₁]
      have hp := padUnits_cons_false u hx' (W'.map p) e₂
      simp only [castIso, eqToIso.hom] at hp ⊢
      rw [eqToHom_trans_assoc, Category.assoc]
      have split : ∀ {P P' Q Q' : C} (hP : P = P') (hQ : Q = Q') (e : P ⊗ Q = P' ⊗ Q'),
          eqToHom e = eqToHom hP ⊗ₘ eqToHom hQ := by
        rintro P P' Q Q' rfl rfl e
        simp
      refine (congrArg (fun m => (λ_ _).inv ≫ (u' x hx₀ ⊗ₘ padUnits u' W') ≫ m)
        (split (hA x) (listObj_eq_of_map hA rfl) _)).trans ?_
      rw [tensorHom_comp_tensorHom, hu, ih]
      refine Eq.trans ?_ ((congrArg (eqToHom (listObj_eq_of_map hA ((map_flatMap_keep hK W').trans
        rfl)) ≫ ·) hp.symm).trans (eqToHom_trans_assoc _ _ _))
      rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp]

/-- A unit strand against a unit strand drops out of a contraction. -/
theorem comp_contractLeg_unit {P Q W W' : C} (ua : 𝟙_ C ⟶ P) (ub : 𝟙_ C ⟶ Q)
    (ev : Q ⊗ P ⟶ 𝟙_ C) (hev : (ub ⊗ₘ ua) ≫ ev = (ρ_ (𝟙_ C)).hom) (ψ : 𝟙_ C ⟶ W) (g : W ⟶ W') :
    ub ≫ contractLeg ev (ψ ≫ (λ_ W).inv ≫ (ua ⊗ₘ g)) = ψ ≫ g := by
  calc
    _ = 𝟙 _ ⊗≫ (ub ▷ 𝟙_ C ≫ Q ◁ ψ) ⊗≫ Q ◁ ua ▷ W ⊗≫ (ev ▷ W ≫ (𝟙_ C) ◁ g) ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      rw [tensorHom_def]
      rw [← whisker_exchange ev g]
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ ψ ⊗≫ ((ub ⊗ₘ ua) ≫ ev) ▷ W ⊗≫ (𝟙_ C) ◁ g ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, tensorHom_def]
      monoidal
    _ = _ := by
      rw [hev]
      monoidal

/-- **Two padded vertices contracted along a unit strand** are the two vertices side by side,
padded. -/
theorem padUnits_comp_contractLeg {a b : ι} {L R : List ι} (ha : K a = false) (hb : K b = false)
    (ev : A b ⊗ A a ⟶ 𝟙_ C) (hev : (u b hb ⊗ₘ u a ha) ≫ ev = (ρ_ (𝟙_ C)).hom)
    (φa : 𝟙_ C ⟶ listObj A ((a :: L).flatMap (keep K)))
    (φb : 𝟙_ C ⟶ listObj A ((b :: R).flatMap (keep K)))
    (eL : (a :: L).flatMap (keep K) = L.flatMap (keep K))
    (eR : (b :: R).flatMap (keep K) = R.flatMap (keep K)) :
    (φb ≫ padUnits u (b :: R)) ≫ contractLeg ev (φa ≫ padUnits u (a :: L)) ▷ listObj A R ≫
        (appIso A L R).inv =
      (λ_ (𝟙_ C)).inv ≫ ((φa ≫ (castIso A eL).hom) ⊗ₘ (φb ≫ (castIso A eR).hom)) ≫
        (appIso A (L.flatMap (keep K)) (R.flatMap (keep K))).inv ≫
          (castIso A List.flatMap_append.symm).hom ≫ padUnits u (L ++ R) := by
  obtain ⟨ψa, rfl⟩ : ∃ ψ, φa = ψ ≫ (castIso A eL.symm).hom := ⟨φa ≫ (castIso A eL).hom, by simp⟩
  obtain ⟨ψb, rfl⟩ : ∃ ψ, φb = ψ ≫ (castIso A eR.symm).hom := ⟨φb ≫ (castIso A eR).hom, by simp⟩
  simp only [Category.assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom, Category.comp_id]
  rw [padUnits_cons_false u ha L eL.symm,
    ← Category.assoc (castIso A eR.symm).hom, padUnits_cons_false u hb R eR.symm, Category.assoc,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    comp_contractLeg_unit (u a ha) (u b hb) ev hev ψa (padUnits u L)]
  have h : padUnits u (L ++ R) = (castIso A List.flatMap_append).hom ≫
      (appIso A (L.flatMap (keep K)) (R.flatMap (keep K))).hom ≫
        (padUnits u L ⊗ₘ padUnits u R) ≫ (appIso A L R).inv := by
    rw [← Category.comp_id (padUnits u (L ++ R)), ← (appIso A L R).hom_inv_id, ← Category.assoc,
      padUnits_append]
    simp only [Category.assoc]
  rw [h, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, ← Category.assoc ψb,
    leftUnitor_inv_naturality, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **Turning a padded vertex** turns the vertex. -/
theorem turnList_comp_padUnits {W W' : List ι} (L R : List ι) (e₁ : W = L ++ R)
    (e₂ : W' = R ++ L)
    (f₁ : W.flatMap (keep K) = L.flatMap (keep K) ++ R.flatMap (keep K))
    (f₂ : W'.flatMap (keep K) = R.flatMap (keep K) ++ L.flatMap (keep K))
    (φ : 𝟙_ C ⟶ listObj A (W.flatMap (keep K))) :
    turnList A L R e₁ e₂ (φ ≫ padUnits u W) =
      turnList A (L.flatMap (keep K)) (R.flatMap (keep K)) f₁ f₂ φ ≫ padUnits u W' := by
  subst e₁ e₂
  rw [turnList_apply, turnList_apply]
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
    castIso_inv, Category.assoc]
  rw [padUnits_append, ← Category.assoc (castIso A _).hom, ← Category.assoc φ,
    turnEquiv_comp_tensorHom, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono (appIso A R L).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, Category.assoc, padUnits_append, castIso_hom_trans_assoc, castIso_refl,
    Iso.refl_hom, Category.id_comp, Iso.inv_hom_id_assoc]

end ShortProofs.TuraevViroExtended

end
