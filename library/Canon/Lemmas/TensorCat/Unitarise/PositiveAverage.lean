/-
Averaging data with positive weights and dagger pairings.
-/
import Canon.Lemmas.Ocneanu.Weights
import Canon.Lemmas.TensorCat.CStar.DaggerPairing
import Canon.Lemmas.TensorCat.CStar.NormalizedPairing
import Canon.Lemmas.TensorCat.CStar.Polar
import Canon.Lemmas.TensorCat.Unitarise.ActionTrace
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Canon.TensorCat.CStarModule

/-!
# Positive averaging over a C*-fusion category

* `TensorCat.exists_positive_averagingData`: a C*-fusion category has averaging data in which the
  second pairing of every member is the dagger of the first, and the weights are positive.
* `TensorCat.isIso_of_forall_simple_pos`: a self-adjoint endomorphism that is positive definite on
  the morphisms out of simple objects is an isomorphism.
* `TensorCat.dagger_actionAvg_comp_dagger`, `TensorCat.actionAvg_comp_dagger_pos`: for such data
  and a unitary action, the average of `g U ≫ (g U)†` is self-adjoint, and positive definite when
  every `g U` is an isomorphism.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

/-- Averaging data are positive when the weights are positive and the second pairing of every
member is the dagger of the first, whose evaluation is then a non-zero multiple of a coisometry. -/
def Ocneanu.AveragingData.IsPositive {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] (d : Ocneanu.AveragingData ℂ C) : Prop :=
  Nonempty d.I ∧ ∀ i, (∃ r : ℝ, 0 < r ∧ d.w i = r) ∧
    (d.pairing' i).coevaluation' = dagger (d.pairing i).evaluation' ∧
    ∃ r : ℝ, 0 < r ∧ (d.pairing' i).coevaluation' ≫ (d.pairing i).evaluation' = (r : ℂ) • 𝟙 (𝟙_ C)

/-- A C*-fusion category has positive averaging data. -/
theorem exists_positive_averagingData (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] :
    ∃ d : Ocneanu.AveragingData ℂ C, d.IsPositive := by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨d, hsimple, hcomplete⟩ := Ocneanu.exists_averagingData_simple ℂ (C := C)
  choose q r hr hη hε using fun i =>
    have := hsimple i
    exists_exactPairing_normalized (d.pairing i)
  refine ⟨{
    I := d.I
    fintype := d.fintype
    S := d.S
    S' := d.S'
    pairing := q
    pairing' := fun i => @daggerExactPairing C _ _ _ _ _ _ _ (d.S i) (d.S' i) (q i)
    frame := d.frame
    frame' := d.frame'
    decomp := d.decomp
    decomp' := d.decomp'
    w := fun i => (r i : ℂ)
    link := ?_ }, ?_, fun i => ⟨⟨r i, hr i, rfl⟩, rfl, r i, hr i, hε i⟩⟩
  · intro i j X f _ s t h
    have hunit := id_nonzero (𝟙_ C)
    simp only [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at h
    change s • ((q i).coevaluation' ≫ dagger (q i).coevaluation') =
      t • ((q j).coevaluation' ≫ dagger (q j).coevaluation') at h
    rw [hη, hη, smul_smul, smul_smul] at h
    have := smul_id_injective ℂ hunit h
    rw [mul_comm, this, mul_comm]
  · exact ⟨(hcomplete (𝟙_ C) inferInstance).choose⟩

section Definite

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

/-- A self-adjoint endomorphism that is positive definite on the morphisms out of simple objects
is an isomorphism. -/
theorem isIso_of_forall_simple_pos {Y : D} (k : Y ⟶ Y) (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ Y), w ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) : IsIso k := by
  obtain ⟨dd, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  have hne : ∀ a, (μ a : ℂ) ≠ 0 := fun a h => by
    have hv : dd.v a ≠ 0 := fun h0 => by
      have h1 := dd.comp_dagger_self a
      rw [h0, Limits.zero_comp] at h1
      exact id_nonzero (dd.cls a).out h1.symm
    obtain ⟨r, hr, hr'⟩ := hpos (dd.cls a).out (dd.v a) hv
    rw [← Category.assoc, hμ a, h, zero_smul, Limits.zero_comp] at hr'
    have h2 := smul_id_injective ℂ (id_nonzero (dd.cls a).out)
      ((zero_smul ℂ _).trans hr')
    exact hr.ne' (Complex.ofReal_eq_zero.1 h2.symm)
  have hone : ∑ a, (1 : ℂ) • (dagger (dd.v a) ≫ dd.v a) = 𝟙 Y := by
    simp only [one_smul]
    exact dd.sum_dagger_comp
  rw [dd.eq_sum_smul_of_eigen hμ]
  refine ⟨⟨∑ a, (μ a : ℂ)⁻¹ • (dagger (dd.v a) ≫ dd.v a), ?_, ?_⟩⟩
  · rw [dd.sum_smul_comp_sum_smul, ← hone]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_inv_cancel₀ (hne a)]
  · rw [dd.sum_smul_comp_sum_smul, ← hone]
    exact Finset.sum_congr rfl fun a _ => by rw [inv_mul_cancel₀ (hne a)]

end Definite

section Average

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear ℂ N] [MonoidalLeftAction C N]
  [DaggerCategory N] [IsCStarModuleCategory C N]
  {d : Ocneanu.AveragingData ℂ C}

attribute [local instance] Ocneanu.AveragingData.fintype Ocneanu.AveragingData.pairing
  Ocneanu.AveragingData.pairing'

/-- Half of the partial trace of `g ≫ g†`: the morphism `m ⟶ S' ⊙ l` made of the coevaluation and
of `S' ⊴ g`. -/
def halfTrace (d : Ocneanu.AveragingData ℂ C) (i : d.I) {m l : N} (g : d.S i ⊙ₗ m ⟶ l) :
    m ⟶ d.S' i ⊙ₗ l :=
  (λₗ m).inv ≫ η_ (d.S' i) (d.S i) ⊵ₗ m ≫ (αₗ (d.S' i) (d.S i) m).hom ≫ d.S' i ⊴ₗ g

/-- For positive data the average of `g U ≫ (g U)†` is the weighted sum of the
`halfTrace ≫ halfTrace†`. -/
theorem actionAvg_comp_dagger_eq (hd : d.IsPositive) {m : N} {l : C → N}
    (g : ∀ U : C, U ⊙ₗ m ⟶ l U) :
    d.actionAvg (fun U => g U ≫ dagger (g U)) =
      ∑ i, d.w i • (halfTrace d i (g (d.S i)) ≫ dagger (halfTrace d i (g (d.S i)))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : dagger (η_ (d.S' i) (d.S i)) = ε_ (d.S i) (d.S' i) := by
    change dagger ((d.pairing' i).coevaluation') = _
    rw [(hd.2 i).2.1, dagger_dagger]
    rfl
  have hu : dagger (λₗ[C] m).inv = (λₗ[C] m).hom :=
    dagger_inv_of_dagger_hom _ (IsUnitaryModuleCategory.dagger_actionUnitIso m)
  simp only [halfTrace, ActionTrace.ptrace, dagger_comp,
    IsUnitaryModuleCategory.dagger_actionHomLeft, IsUnitaryModuleCategory.dagger_actionHomRight,
    IsUnitaryModuleCategory.dagger_actionAssocIso, h, hu, actionHomRight_comp, Category.assoc]

/-- For positive data the average of `g U ≫ (g U)†` is self-adjoint. -/
theorem dagger_actionAvg_comp_dagger (hd : d.IsPositive) {m : N} {l : C → N}
    (g : ∀ U : C, U ⊙ₗ m ⟶ l U) :
    dagger (d.actionAvg (fun U => g U ≫ dagger (g U))) =
      d.actionAvg (fun U => g U ≫ dagger (g U)) := by
  rw [actionAvg_comp_dagger_eq hd, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨r, -, hr⟩, -⟩ := hd.2 i
  rw [dagger_smul, dagger_comp, dagger_dagger, hr, Complex.conj_ofReal]

/-- For positive data and isomorphisms `g U` the average of `g U ≫ (g U)†` is positive
definite. -/
theorem actionAvg_comp_dagger_pos (hd : d.IsPositive) {m : N} {l : C → N}
    (g : ∀ U : C, U ⊙ₗ m ⟶ l U) [∀ U, IsIso (g U)] (S : N) [Simple S] (w : S ⟶ m) (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      w ≫ d.actionAvg (fun U => g U ≫ dagger (g U)) ≫ dagger w = (r : ℂ) • 𝟙 S := by
  have : IsLocallyFinite ℂ N := IsModuleCategory.toIsLocallyFinite (C := C)
  have : IsCStarCat N :=
    ⟨IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C),
      IsCStarModuleCategory.cstarPositive (C := C)⟩
  have : ActionLinear ℂ C N := IsModuleCategory.toActionLinear
  obtain ⟨⟨i₀⟩, hd₂⟩ := hd
  choose a ha haw using fun i => (hd₂ i).1
  let x : ∀ i, S ⟶ d.S' i ⊙ₗ l (d.S i) := fun i => w ≫ halfTrace d i (g (d.S i))
  have hx : ∀ i, x i ≠ 0 := fun i h => hw <| by
    obtain ⟨r, hr, hr'⟩ := (hd₂ i).2.2
    have h1 : (r : ℂ) • w = x i ≫ d.S' i ⊴ₗ inv (g (d.S i)) ≫ (αₗ (d.S' i) (d.S i) m).inv ≫
        ε_ (d.S i) (d.S' i) ⊵ₗ m ≫ (λₗ m).hom := by
      simp only [x, halfTrace, Category.assoc]
      rw [← actionHomRight_comp_assoc, IsIso.hom_inv_id, actionHomRight_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
        show η_ (d.S' i) (d.S i) ≫ ε_ (d.S i) (d.S' i) = (r : ℂ) • 𝟙 _ from hr',
        ActionLinear.smul_actionHomLeft, id_actionHomLeft, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp, Iso.inv_hom_id, Linear.comp_smul, Category.comp_id]
    rw [h, Limits.zero_comp] at h1
    exact (smul_eq_zero.1 h1).resolve_left (Complex.ofReal_ne_zero.2 hr.ne')
  refine ⟨∑ i, a i * (daggerInner (x i) (x i)).re, ?_, ?_⟩
  · refine Finset.sum_pos (fun i _ => mul_pos (ha i) ?_) ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨h0, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg (x i))
    refine lt_of_le_of_ne h0 fun h => hx i ((daggerInner_self_eq_zero_iff _).1 ?_)
    exact Complex.ext h.symm him.symm
  · rw [actionAvg_comp_dagger_eq ⟨⟨i₀⟩, hd₂⟩, Preadditive.sum_comp, Preadditive.comp_sum,
      Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨-, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg (x i))
    have hre : ((daggerInner (x i) (x i)).re : ℂ) = daggerInner (x i) (x i) :=
      Complex.ext rfl (by simpa using him)
    rw [Complex.ofReal_mul, hre, ← haw i, mul_smul, ← comp_dagger_eq_daggerInner_smul,
      Linear.smul_comp, Linear.comp_smul]
    simp only [x, dagger_comp, Category.assoc]

end Average

end TensorCat
