import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor

/-!
# Unitary half-braidings

In a unitary spherical fusion category with positive dimensions every object of the Drinfeld
centre is isomorphic to one whose half-braiding is unitary: the average over the simple objects of
the identity, from the half-braiding's adjoint inverse to the half-braiding, is a positive
intertwiner, and conjugating by its square root makes the half-braiding unitary.

## Main statements

* `Canon.DrinfeldCenter.exists_iso_isUnitaryBraided`: the isomorphic object.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

namespace MonoidalUnitaryStructure

variable (U : MonoidalUnitaryStructure C)

/-- A positive multiple of a sum of positive endomorphisms is positive. -/
theorem isPositiveEnd_sum_smul {X : C} {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {a : ι → (X ⟶ X)} (ha : ∀ i, U.IsPositiveEnd (a i)) :
    U.IsPositiveEnd (∑ i, (w i : ℂ) • a i) := by
  refine ⟨?_, fun S _ f r h hf => ?_⟩
  · rw [U.dagger_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [U.dagger_smul, (ha i).1, Complex.conj_ofReal]
  · have hi : ∀ i, f ≫ a i ≫ U.dagger f = endScalar ℂ (f ≫ a i ≫ U.dagger f) • 𝟙 S :=
      fun i => (endScalar_smul_id _).symm
    have hsum : ∑ i, (w i : ℂ) * endScalar ℂ (f ≫ a i ≫ U.dagger f) = r := by
      refine smul_left_injective ℂ (id_nonzero S) (Eq.trans ?_ h)
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
        Finset.sum_smul, ← smul_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [← hi i]
    rw [← hsum, Complex.re_sum]
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [Complex.re_ofReal_mul]
    exact mul_pos (hw i) ((ha i).2 S f _ (hi i) hf)

variable [PivotalCategory C]

/-- Closing a simple strand of positive dimension with the pivotal structure is, up to a positive
factor after weighting by the dimension, closing it with the coevaluation and its adjoint. -/
theorem exists_evalVia_eq_smul_dagger (hU : U.IsPositiveDefinite) (S : C) [Simple S] {d : ℝ}
    (hd : 0 < d) (hS : catDim S = (d : ℂ) • 𝟙 (𝟙_ C)) :
    ∃ w : ℝ, 0 < w ∧ (∃ g : S ⊗ (Sᘁ : C) ⟶ 𝟙_ C, η_ S (Sᘁ : C) ≫ g = 𝟙 _) ∧
      (d : ℂ) • evalVia (PivotalCategory.pivotalIso S) =
        (w : ℂ) • U.dagger (η_ S (Sᘁ : C)) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := simple_unit ℂ (C := C)
  set η := η_ S (Sᘁ : C) with hη
  have hdim : η ≫ evalVia (PivotalCategory.pivotalIso S) = (d : ℂ) • 𝟙 (𝟙_ C) := hS
  have hη0 : η ≠ 0 := fun h0 => id_nonzero (𝟙_ C) <| by
    rw [h0, Limits.zero_comp] at hdim
    exact (smul_eq_zero.1 hdim.symm).resolve_left (by exact_mod_cast hd.ne')
  obtain ⟨n, hn, hnn⟩ : ∃ n : ℝ, 0 < n ∧ η ≫ U.dagger η = (n : ℂ) • 𝟙 (𝟙_ C) := by
    refine ⟨(U.homInner η η).re, U.re_homInner_pos hU hη0, ?_⟩
    rw [U.homInner_smul_id]
    congr 1
    exact (Complex.conj_eq_iff_re.1 (U.homInner_conj η η)).symm
  have hηd : U.dagger η ≠ 0 := fun h0 => hη0 <| by
    rw [← U.dagger_dagger η, h0, U.dagger_zero']
  have h1 : Module.finrank ℂ (S ⊗ (Sᘁ : C) ⟶ 𝟙_ C) = 1 := by
    rw [HomFinrank.finrank_hom_tensor_unit (Sᘁ : C) ((Sᘁ)ᘁ : C) S,
      HomFinrank.finrank_hom_congr (Iso.refl S) (PivotalCategory.pivotalIso S).symm]
    exact finrank_endomorphism_simple_eq_one ℂ S
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (U.dagger η) hηd).1 h1
    (evalVia (PivotalCategory.pivotalIso S))
  have hcn : c * (n : ℂ) = d := by
    rw [← hc, Linear.comp_smul, hnn, smul_smul] at hdim
    exact smul_left_injective ℂ (id_nonzero (𝟙_ C)) hdim
  refine ⟨d * d / n, div_pos (mul_pos hd hd) hn, ⟨(n : ℂ)⁻¹ • U.dagger η, ?_⟩, ?_⟩
  · rw [Linear.comp_smul, hnn, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  · rw [← hc, smul_smul]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Complex.ofReal_div, Complex.ofReal_mul, eq_div_iff this, mul_assoc, hcn]

/-- A weighted closed strand through `a ≫ a†` is positive when `a` is an isomorphism. -/
theorem exists_loopVia_eq_smul_positive (hU : U.IsPositiveDefinite) (S : C) [Simple S] {d : ℝ}
    (hd : 0 < d) (hS : catDim S = (d : ℂ) • 𝟙 (𝟙_ C)) {A Z : C} (a : A ⊗ S ⟶ Z) [IsIso a] :
    ∃ (w : ℝ) (b : A ⟶ A), 0 < w ∧ U.IsPositiveEnd b ∧
      (d : ℂ) • loopVia (PivotalCategory.pivotalIso S) (a ≫ U.dagger a) = (w : ℂ) • b := by
  obtain ⟨w, hw, ⟨g, hg⟩, he⟩ := U.exists_evalVia_eq_smul_dagger hU S hd hS
  let r : A ⟶ Z ⊗ (Sᘁ : C) :=
    (ρ_ A).inv ≫ A ◁ η_ S (Sᘁ : C) ≫ (α_ A S (Sᘁ : C)).inv ≫ a ▷ (Sᘁ : C)
  have hr : ∀ (T : C) (f : T ⟶ A), f ≫ r = 0 → f = 0 := fun T f h => by
    have h' := congrArg (· ≫ inv (a ▷ (Sᘁ : C)) ≫ (α_ A S (Sᘁ : C)).hom ≫ A ◁ g ≫ (ρ_ A).hom) h
    simpa [r, ← MonoidalCategory.whiskerLeft_comp_assoc, hg] using h'
  refine ⟨w, r ≫ U.dagger r, hw, U.isPositiveEnd_comp_dagger hU r hr, ?_⟩
  have hα : U.dagger (α_ A S (Sᘁ : C)).inv = (α_ A S (Sᘁ : C)).hom := by
    rw [← U.dagger_associator, U.dagger_dagger]
  have hρ : U.dagger (ρ_ A).inv = (ρ_ A).hom := by
    rw [← U.dagger_rightUnitor, U.dagger_dagger]
  simp only [loopVia, r, comp_whiskerRight, U.dagger_comp, U.dagger_whiskerLeft,
    U.dagger_whiskerRight, hα, hρ, Category.assoc]
  have he' : (d : ℂ) • (A ◁ evalVia (PivotalCategory.pivotalIso S) ≫ (ρ_ A).hom) =
      (w : ℂ) • (A ◁ U.dagger (η_ S (Sᘁ : C)) ≫ (ρ_ A).hom) := by
    rw [← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul, he,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  rw [← Linear.comp_smul, ← Linear.comp_smul, ← Linear.comp_smul, ← Linear.comp_smul,
    ← Linear.comp_smul, ← Linear.comp_smul, he']
  simp only [Linear.comp_smul]

end MonoidalUnitaryStructure

namespace DrinfeldCenter

variable (U : MonoidalUnitaryStructure C)

/-- The half-braiding of an object of the centre is unitary. -/
def IsUnitaryBraided (X : DrinfeldCenter C) : Prop :=
  ∀ W : C, U.dagger (X.2.β W).hom = (X.2.β W).inv

/-- The object of the centre whose half-braiding is the adjoint of the inverse half-braiding. -/
def adjointObj (X : DrinfeldCenter C) : DrinfeldCenter C :=
  ⟨X.1,
    { β := fun W =>
        { hom := U.dagger (X.2.β W).inv
          inv := U.dagger (X.2.β W).hom
          hom_inv_id := by rw [← U.dagger_comp, Iso.hom_inv_id, U.dagger_id']
          inv_hom_id := by rw [← U.dagger_comp, Iso.inv_hom_id, U.dagger_id'] }
      monoidal := fun V W => by
        have h : (X.2.β (V ⊗ W)).inv = (α_ V W X.1).hom ≫ V ◁ (X.2.β W).inv ≫
            (α_ V X.1 W).inv ≫ (X.2.β V).inv ▷ W ≫ (α_ X.1 V W).hom := by
          rw [← cancel_epi (X.2.β (V ⊗ W)).hom, Iso.hom_inv_id, X.2.monoidal]
          simp
        show U.dagger (X.2.β (V ⊗ W)).inv = _
        have hα : ∀ A B D : C, U.dagger (α_ A B D).inv = (α_ A B D).hom := fun A B D => by
          rw [← U.dagger_associator, U.dagger_dagger]
        simp only [h, U.dagger_comp, U.dagger_whiskerLeft, U.dagger_whiskerRight,
          U.dagger_associator, hα, Category.assoc]
      naturality := fun {V W} f => by
        have h : (X.2.β W).inv ≫ X.1 ◁ U.dagger f = U.dagger f ▷ X.1 ≫ (X.2.β V).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, X.2.naturality]
        have h' := congrArg U.dagger h
        simpa only [U.dagger_comp, U.dagger_whiskerLeft, U.dagger_whiskerRight, U.dagger_dagger]
          using h' }⟩

variable [PivotalCategory C] [IsSpherical C]

/-- In a unitary spherical fusion category with positive dimensions every object of the centre is
isomorphic to one with a unitary half-braiding. -/
theorem exists_iso_isUnitaryBraided (hU : U.IsPositiveDefinite) (hpos : HasPositiveDimensions C)
    (X : DrinfeldCenter C) :
    ∃ Y : DrinfeldCenter C, IsUnitaryBraided U Y ∧ Nonempty (Y ≅ X) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  have := simple_unit ℂ (C := C)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.mk (𝟙_ C)⟩
  cases nonempty_fintype (SimpleClass C)
  choose d hd hdim using fun s : SimpleClass C => hpos s.rep inferInstance
  have hq : ∀ s : SimpleClass C, qdim ℂ s.rep = d s := fun s => endScalar_eq_iff.2 (hdim s)
  -- the average of the identity
  let m : adjointObj U X ⟶ X :=
    averageHom (X := adjointObj U X) (Y := X) (isSplittingFamily_simpleRep ℂ)
      (id_nonzero (𝟙_ C)) (δ := fun s => qdim ℂ s.rep)
      (ψ := fun s => PivotalCategory.pivotalIso s.rep)
      (fun s => rightQuantumTrace_pivotalIso_inv s.rep) (𝟙 X.1)
  choose w b hw hb hwb using fun s : SimpleClass C =>
    have : IsIso (U.dagger (X.2.β s.rep).inv) :=
      ((adjointObj U X).2.β s.rep).isIso_hom
    U.exists_loopVia_eq_smul_positive hU s.rep (hd s) (hdim s) (U.dagger (X.2.β s.rep).inv)
  let M : X.1 ⟶ X.1 := m.f
  have hm : M = ∑ s, (w s : ℂ) • b s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← hwb s, hq s, U.dagger_dagger]
    refine congrArg (fun f => (d s : ℂ) • loopVia _ f) ?_
    show U.dagger (X.2.β s.rep).inv ≫ s.rep ◁ 𝟙 X.1 ≫ (X.2.β s.rep).inv = _
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hM : U.IsPositiveEnd M := hm ▸ U.isPositiveEnd_sum_smul hw hb
  obtain ⟨g, hg, hgg⟩ := U.exists_sqrt hU hM
  have := U.isIso_of_isPositiveEnd hU hg
  refine ⟨⟨X.1, halfBraidingOfIso X.2 (asIso g).symm⟩, fun W => ?_,
    ⟨Center.isoMk ⟨g, fun W => ?_⟩⟩⟩
  · have hgi : U.dagger (inv g) = inv g := by
      refine IsIso.eq_inv_of_hom_inv_id ?_
      have e := U.dagger_comp (inv g) g
      rw [IsIso.inv_hom_id, U.dagger_id', hg.1] at e
      exact e.symm
    -- `g ≫ g` intertwines the adjoint inverse with the half-braiding
    have h : M ▷ W ≫ (X.2.β W).hom = U.dagger (X.2.β W).inv ≫ W ◁ M := m.comm W
    have h' : U.dagger (X.2.β W).hom ≫ M ▷ W = W ◁ M ≫ (X.2.β W).inv := by
      rw [Iso.eq_comp_inv, Category.assoc, h, ← Category.assoc, ← U.dagger_comp,
        Iso.inv_hom_id, U.dagger_id', Category.id_comp]
    simp only [halfBraidingOfIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
      whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv,
      asIso_hom, asIso_inv, U.dagger_comp, U.dagger_whiskerLeft, U.dagger_whiskerRight, hg.1,
      hgi, Category.assoc]
    rw [← cancel_mono (g ▷ W), ← cancel_epi (W ◁ g)]
    simpa [← hgg, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp] using h'
  · simp [halfBraidingOfIso]

end DrinfeldCenter

end Canon

end
