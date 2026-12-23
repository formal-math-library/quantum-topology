import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.LabelledActions
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples

/-!
# Two colours that act in turn

Let the objects of a category be pairs of colours and a module. If the join of two colours acts on a
module without labels, then the first colour and the second one act on it in turn, with the same
value.

## Main results

* `SatakeTheory.MainEquivalence.joinPair_comp_heckeMap`: the operation of the join.
* `SatakeTheory.MainEquivalence.exists_actInTurn`: the colours act in turn.
-/

universe u

open CategoryTheory LanglandsStatement SatakeTheory.ModuleFibre LanglandsTheory LanglandsSpectral
open LanglandsTheory.RanTuples (wholeObj)
open HeckeActionOperad (pairObject actFirstMap actSecondMap leftLabel rightLabel convolveMap
  colourDiagonal heckeMap moduleDiagonal ofPoints compAct_of_none compAct_of_index)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operations

variable {r q n : ℕ}

/-- Labels change after the second of two colours has acted, or before. -/
theorem actSecondMap_comp_moduleDiagonal (p : Fin (r + q + 1 + 1) → Fin (n + 1)) :
    actSecondMap.{u} r q ≫ moduleDiagonal p =
      relabelModule _ (p ∘ leftLabel r q) ≫ colourAction q (p ∘ rightLabel r q) :=
  hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    (compAct_of_none (actSecondMap r q) (moduleDiagonal p) (a := a) rfl).trans
      (compAct_of_index (relabelModule _ (p ∘ leftLabel r q)) (colourAction q (p ∘ rightLabel r q))
        (a := a) (b := a) rfl).symm) rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- **The join of two colours** acts as these colours in turn. -/
theorem joinPair_comp_heckeMap {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (q + 1) → Fin (n + 1)}
    (h : AreJointlySurjective φ ψ) :
    ofPoints (actingPair.{u} r q ≫ joinPair h (Equiv.refl _)) id ≫ heckeMap n =
      actFirstMap r q ≫ relabelModule _ φ ≫ colourAction q ψ := by
  have e : r + q + 1 + 1 = r + 1 + (q + 1) := by omega
  obtain ⟨p, rfl, rfl⟩ : ∃ p : Fin (r + q + 1 + 1) → Fin (n + 1),
      p ∘ leftLabel r q = φ ∧ p ∘ rightLabel r q = ψ :=
    ⟨Fin.append φ ψ ∘ Fin.cast e, funext (Fin.append_left φ ψ), funext (Fin.append_right φ ψ)⟩
  have hp : Function.Surjective p := fun j => (h j).elim (fun ⟨_, h⟩ => ⟨_, h⟩) fun ⟨_, h⟩ => ⟨_, h⟩
  have h₁ : convolveMap r q ≫ colourDiagonal p hp ≫ heckeMap n =
      actFirstMap r q ≫ actSecondMap r q ≫ moduleDiagonal p := by
    rw [← heckeMap_comp_moduleDiagonal p hp, ← Category.assoc, convolveMap_comp_heckeMap,
      Category.assoc]
  refine (congrArg (ofPoints · id ≫ heckeMap n) (actingPair_joinPair hp rfl rfl h)).trans ?_
  refine (congrArg (· ≫ heckeMap n) (LanglandsTheory.withModule.map_comp _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (h₁.trans
    (congrArg (actFirstMap r q ≫ ·) (actSecondMap_comp_moduleDiagonal p)))

end Operations

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {r q n : ℕ} {φ : Fin (r + 1) → Fin (n + 1)}
  {ψ : Fin (q + 1) → Fin (n + 1)} {h : AreJointlySurjective φ ψ} {A V O T : 𝒳} {F N M : 𝒴}
  {x : T ⟶ A} {y : T ⟶ V} {o : T ⟶ O}

/-- A couple of colours comes from these colours beside each other. -/
theorem exists_isStronglyCocartesian_actingPair (hP : HasTuples P)
    (hx : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (0 : Fin 2)) x)
    (hy : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y) :
    ∃ (K : 𝒳) (t : K ⟶ T), P.IsStronglyCocartesian (actingPair r q) t := by
  have hA := IsHomLift.codomain_eq P (positionMap (pairColours.{u + 1} r q) (0 : Fin 2)) x
  have hV := IsHomLift.codomain_eq P (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y
  obtain ⟨K, π, -, hπ⟩ := hP.exists_tuple (pairObject.{u + 1} r q).points
    (Fin.cons A fun _ => V) (fun b : Fin 2 => match b with | 0 => hA | 1 => hV)
  have h₀ : P.IsStronglyCocartesian (actingPair r q ≫ positionMap (pairColours r q) (0 : Fin 2))
      (π (0 : Fin 2)) :=
    (positionMap_pairObject_zero.trans actingPair_positionMap_zero.symm) ▸ hπ (0 : Fin 2)
  have h₁ : P.IsStronglyCocartesian (actingPair r q ≫ positionMap (pairColours r q) (1 : Fin 2))
      (π (1 : Fin 2)) :=
    (positionMap_pairObject_one.trans actingPair_positionMap_one.symm) ▸ hπ (1 : Fin 2)
  have hs (b : Fin 2) : b = 0 ∨ b = 1 := by omega
  have hne : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨t, ⟨ht, htx, hty⟩, -⟩ := hP.existsUnique_hom_pair (actingPair.{u + 1} r q)
    (b₀ := (0 : Fin 2)) (b₁ := (1 : Fin 2)) hs x y hx hy (π (0 : Fin 2)) (π (1 : Fin 2))
    h₀.toIsHomLift h₁.toIsHomLift hne
  exact ⟨K, t, hP.isStronglyCocartesian_of_parts (actingPair.{u + 1} r q) (b₀ := (0 : Fin 2))
    (b₁ := (1 : Fin 2)) hs hne x y hx hy t ht (htx ▸ h₀) (hty ▸ h₁)⟩

/-- Cocartesian arrows of the colours and of the modules give one to a pair. -/
theorem exists_isStronglyCocartesian_pair (hc : IsColouring P P' c) {X Y : PlainOperator.{u + 1}}
    {g : Y ⟶ X} {Z : FactorisationOperad.{u + 1}} {s : Y.points ⟶ Z} {f : Z ⟶ X.points}
    (e : s ≫ f = PlainOperator.colours.map g) {W B : 𝒴} {t : c.obj W ⟶ T}
    (ht : P.IsStronglyCocartesian s t) {m : B ⟶ M} (hm : P'.IsStronglyCocartesian X.toModule m)
    {j : c.obj B ≅ A} (hj : P.IsHomLift (𝟙 X.points) j.hom) (hx : P.IsStronglyCocartesian f x)
    {b : W ⟶ M} (hb : P'.IsStronglyCocartesian (g ≫ X.toModule) b) :
    ∃ a : W ⟶ B, P'.IsStronglyCocartesian g a ∧ c.map a ≫ j.hom = t ≫ x ∧ a ≫ m = b := by
  have hj' : P.IsStronglyCocartesian (𝟙 X.points) j.inv := inferInstance
  have h : P.IsStronglyCocartesian (s ≫ f) (t ≫ x) := inferInstance
  obtain ⟨a, ha, hac, ham⟩ := hc.exists_isStronglyCocartesian hm
    ((e ▸ h : P.IsStronglyCocartesian _ (t ≫ x)).comp_right_id hj') hb
  exact ⟨a, ha, by rw [hac, Category.assoc, Iso.inv_hom_id, Category.comp_id], ham⟩

/-- **The join of two colours acts as the colours in turn.** -/
theorem exists_actInTurn (hc : IsColouring P P' c) (hP : HasTuples P)
    (hx : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (0 : Fin 2)) x)
    (hy : P.IsStronglyCocartesian (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y)
    (ho : P.IsStronglyCocartesian (joinPair.{u + 1} h (Equiv.refl _)) o)
    (E₁ : ModuleAction P P' c (id : Fin (r + 1) → Fin (r + 1)) Fin.elim0 A F M)
    (E : ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 O F N) :
    ∃ E₂ : ModuleAction P P' c ψ φ V M N, ActInTurn x y o E₁ E₂ E := by
  obtain ⟨K, t, ht⟩ := exists_isStronglyCocartesian_actingPair hP hx hy
  have hF : P'.obj F = PlainOperator.moduleObject 0 :=
    have := E₁.isStronglyCocartesian_module
    IsHomLift.codomain_eq P' (PlainOperator.toModule ⟨wholeObj.{u} r, 0⟩) E₁.module
  have hM : P'.obj M = PlainOperator.moduleObject (r + 1) :=
    have := E₁.isStronglyCocartesian_value
    IsHomLift.codomain_eq P' (actAt id Fin.elim0) E₁.value
  have hV := IsHomLift.codomain_eq P (positionMap (pairColours.{u + 1} r q) (1 : Fin 2)) y
  -- both colours beside the module, and the second one beside its value
  obtain ⟨W, m, γ, hm, hγ⟩ := hc.exists_pair ⟨(pairObject.{u + 1} r q).points, 0⟩ hF
    (IsHomLift.domain_eq P (actingPair r q) t)
  obtain ⟨B, m', j, hm', hj⟩ := hc.exists_pair ⟨wholeObj.{u} q, r + 1⟩ hM hV
  have ht' : P.IsStronglyCocartesian (actingPair r q) (γ.hom ≫ t) :=
    ht.comp_left_id (U := (pairObject r q).points) inferInstance
  have hk {Y : FactorisationOperad.{u + 1}} (f : (pairObject r q).points ⟶ Y) :
      P'.IsStronglyCocartesian (PlainOperator.besideModule.map f ≫ PlainOperator.toModule ⟨Y, 0⟩)
        m :=
    (congrArg (P'.IsStronglyCocartesian · m) ((PlainOperator.forgetColours.naturality f).trans
      (Category.comp_id _))).mpr hm
  have hcomp {X Y Z : PlainOperator.{u + 1}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Z} (e : f ≫ g = f')
      {v w z : 𝒴} {i : v ⟶ w} (hi : P'.IsStronglyCocartesian f i) {j : w ⟶ z}
      (hj : P'.IsStronglyCocartesian g j) : P'.IsStronglyCocartesian f' (i ≫ j) := e ▸ inferInstance
  obtain ⟨a, ha, hac, ham⟩ := exists_isStronglyCocartesian_pair hc actingPair_positionMap_zero ht'
    E₁.isStronglyCocartesian_module E₁.isHomLift_colour hx (hk (keepFirst r q))
  have h₁ : PlainOperator.besideModule.map (keepFirst r q) ≫ actAt id Fin.elim0 =
      actFirstMap r q ≫ forgetColours (wholeObj.{u} q) (r + 1) :=
    (congrArg (PlainOperator.besideModule.map (keepFirst r q) ≫ ·)
      (relabelModule_comp_colourAction r)).trans
        ((act_comp_toModule ⟨r, Fin.elim0⟩ ⟨q, Fin.elim0⟩).symm.trans
          (congrArg (· ≫ forgetColours (wholeObj q) (r + 1)) (NewLabels.actFirst_colour r q)))
  obtain ⟨b, hb, hbc, hbm⟩ := exists_isStronglyCocartesian_pair hc actingPair_positionMap_one ht'
    hm' hj hy (hcomp h₁ ha E₁.isStronglyCocartesian_value)
  obtain ⟨d, hd, hdc, hdm⟩ := exists_isStronglyCocartesian_pair hc rfl ht'
    E.isStronglyCocartesian_module E.isHomLift_colour ho
      (hk (actingPair r q ≫ joinPair h (Equiv.refl _)))
  have h₂ : PlainOperator.besideModule.map (actingPair r q ≫ joinPair h (Equiv.refl _)) ≫
      actAt id Fin.elim0 = actFirstMap r q ≫ relabelModule (wholeObj.{u} q) φ ≫ colourAction q ψ :=
    (congrArg (PlainOperator.besideModule.map _ ≫ ·) (relabelModule_comp_colourAction n)).trans
      (joinPair_comp_heckeMap h)
  have hv := hcomp h₂ hd E.isStronglyCocartesian_value
  obtain ⟨e, ⟨he, hbe⟩, -⟩ := hb.existsUnique_comp rfl hv.toIsHomLift
  exact ⟨⟨B, j, hj, m', hm', e, hb.of_comp_of_eq rfl he hv hbe⟩, W, a, b, d, γ.hom ≫ t, ha, hb,
    ht'.toIsHomLift, hac, hbc, hdc, hbm.symm, ham.trans hdm.symm, hbe⟩

end SatakeTheory.MainEquivalence

end
