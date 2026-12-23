import Canon.Other.Proofs.Lemmas.Algebra.Separable.BaseChange
import Canon.Other.Proofs.Lemmas.Algebra.Separable.DivisionAlgebra
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.ScalarExtension.Basic
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# A semisimple category splits over an algebraically closed field

Over a perfect field the endomorphisms of a simple object form a separable algebra, which becomes
a product of matrix algebras over an algebraically closed extension of the field. The idempotents
of these matrix algebras split the idempotent completion of the extension of scalars.
-/

open CategoryTheory CategoryTheory.Idempotents Limits TensorProduct

namespace Canon.ScalarExtension

universe w v u

variable {k : Type w} [Field k] [PerfectField k] (K : Type v) [Field K] [IsAlgClosed K]
  [Algebra k K] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [IsSemisimpleCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)]

attribute [local instance] karoubiLinear

omit [IsSemisimpleCategory C] in
/-- Over an algebraically closed field the endomorphisms of a simple object become matrices:
there are idempotents, pairwise orthogonal up to scalars, through which the identity factors. -/
theorem exists_matrixUnits (X : C) [Simple X] :
    ∃ (n : ℕ) (P : Fin n → Karoubi (ScalarExtension k K C)),
      (∀ i j, i ≠ j → ∀ f : P i ⟶ P j, f = 0) ∧
      (∀ i (f : P i ⟶ P i), ∃ c : K, f = c • 𝟙 (P i)) ∧ (∀ i, 𝟙 (P i) ≠ 0) ∧
      (∀ i, (P i).X = ⟨X⟩) ∧
      ∃ (d : Fin n → ℕ) (u : ∀ i, Fin (d i) → (⟨⟨X⟩, 𝟙 _, Category.comp_id _⟩ ⟶ P i))
        (v : ∀ i, Fin (d i) → (P i ⟶ ⟨⟨X⟩, 𝟙 _, Category.comp_id _⟩)),
        ∑ i, ∑ a, u i a ≫ v i a = 𝟙 _ := by
  classical
  have : Module.Finite k (End X) := inferInstanceAs (Module.Finite k (X ⟶ X))
  have := isSemisimpleRing_tensorProduct K (isSeparableAlgebra_of_divisionRing k (End X))
  obtain ⟨n, d, hd, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (K ⊗[k] End X)
  let X' : ScalarExtension k K C := ⟨X⟩
  obtain ⟨hom, hhom⟩ : ∃ h : (K ⊗[k] End X) ≃ₗ[K] (X' ⟶ X'),
      ∀ (a : K) (f : End X), h (a ⊗ₜ[k] f) = homMk a f :=
    ⟨{ toFun := fun r => r
       invFun := fun r => r
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  have hmul : ∀ r s, hom (r * s) = hom s ≫ hom r := fun r s => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add r r' hr hr' => simp only [add_mul, map_add, Preadditive.comp_add, hr, hr']
    | tmul a f =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => simp only [mul_add, map_add, Preadditive.add_comp, hs, hs']
      | tmul b g =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hhom, hhom, hhom, homMk_comp, mul_comm a b]
        rfl
  let Y : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K → K ⊗[k] End X := fun i M =>
    φ.symm (Pi.single i M)
  have hY : ∀ i M M', Y i M * Y i M' = Y i (M * M') := fun i M M' => by
    simp only [Y, ← map_mul, Pi.single_mul]
  let e : ∀ i, Fin (d i) := fun i => @Fin.mk (d i) 0 (Nat.pos_of_ne_zero (hd i).out)
  let E : ∀ i, Fin (d i) → Fin (d i) → (X' ⟶ X') := fun i a b => hom (Y i (Matrix.single a b 1))
  have hE : ∀ i a b c, E i a b ≫ E i c a = E i c b := fun i a b c => by
    simp only [E, ← hmul, hY, Matrix.single_mul_single_same, mul_one]
  let P : Fin n → Karoubi (ScalarExtension k K C) := fun i => ⟨X', E i (e i) (e i), hE i _ _ _⟩
  refine ⟨n, P, fun i j hij f => ?_, fun i f => ?_, fun i h => ?_, fun i => rfl, d,
    fun i a => ⟨E i (e i) a, ?_⟩, fun i a => ⟨E i a (e i), ?_⟩, ?_⟩
  · refine Karoubi.hom_ext _ _ ?_
    rw [← Karoubi.p_comp f, ← Karoubi.comp_p f]
    rw [show (0 : P i ⟶ P j).f = hom 0 from (map_zero hom).symm]
    change E i (e i) (e i) ≫ f.f ≫ E j (e j) (e j) = hom 0
    obtain ⟨r, hr⟩ : ∃ r, f.f = hom r := ⟨hom.symm f.f, (hom.apply_symm_apply _).symm⟩
    rw [hr, ← hmul, ← hmul]
    refine congrArg hom (φ.injective (funext fun l => ?_))
    simp only [Y, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, map_zero, Pi.zero_apply]
    by_cases hl : l = j
    · subst hl; simp [Pi.single_eq_of_ne hij.symm]
    · simp [Pi.single_eq_of_ne hl]
  · obtain ⟨r, hr⟩ : ∃ r, f.f = hom r := ⟨hom.symm f.f, (hom.apply_symm_apply _).symm⟩
    refine ⟨φ r i (e i) (e i), Karoubi.hom_ext _ _ ?_⟩
    change f.f = φ r i (e i) (e i) • hom (Y i (Matrix.single (e i) (e i) 1))
    rw [← map_smul]
    rw [← Karoubi.p_comp f, ← Karoubi.comp_p f, hr]
    change hom (Y i (Matrix.single (e i) (e i) 1)) ≫ hom r ≫
        hom (Y i (Matrix.single (e i) (e i) 1)) = _
    rw [← hmul, ← hmul]
    refine congrArg hom (φ.injective (funext fun l => ?_))
    simp only [Y, map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, map_smul, Pi.smul_apply]
    by_cases hl : l = i
    · subst hl
      simp [Matrix.single_mul_mul_single, Matrix.smul_single]
    · simp [Pi.single_eq_of_ne hl]
  · have h0 : hom (Y i (Matrix.single (e i) (e i) 1)) = 0 := congrArg Karoubi.Hom.f h
    have h1 := congrFun (congrArg φ ((map_eq_zero_iff hom hom.injective).1 h0)) i
    simp only [Y, AlgEquiv.apply_symm_apply, Pi.single_eq_same, map_zero, Pi.zero_apply] at h1
    simpa using congrFun (congrFun h1 (e i)) (e i)
  · change 𝟙 X' ≫ E i (e i) a ≫ E i (e i) (e i) = _
    rw [Category.id_comp, hE]
  · change E i (e i) (e i) ≫ E i a (e i) ≫ 𝟙 X' = _
    rw [Category.comp_id, hE]
  · refine Karoubi.hom_ext _ _ ?_
    simp only [Karoubi.sum_hom, Karoubi.comp_f, hE]
    change ∑ i, ∑ a, hom (Y i (Matrix.single a a 1)) = 𝟙 X'
    rw [show 𝟙 X' = hom 1 from (hhom 1 1).symm]
    simp only [← map_sum]
    refine congrArg hom (φ.injective (funext fun l => ?_))
    simp only [Y, map_sum, AlgEquiv.apply_symm_apply, map_one, Pi.one_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single l (fun i _ hi => by simp [Pi.single_eq_of_ne hi.symm]) (by simp)]
    simp [Matrix.sum_single_one]

/-- The idempotent completion of the extension of scalars to an algebraically closed field is
split by a finite family. -/
theorem exists_finite_splittingFamily [Finite (SimpleClass C)] :
    ∃ (ι : Type u) (_ : Finite ι) (s : ι → Karoubi (ScalarExtension k K C)),
      IsSplittingFamily K s := by
  classical
  choose n P hzero hsmul hne hX d u v huv using
    fun s : SimpleClass C => exists_matrixUnits (k := k) K s.rep
  refine ⟨Σ s : SimpleClass C, Fin (n s), inferInstance, fun x => P x.1 x.2,
    { eq_zero := ?_, exists_smul := fun x => hsmul x.1 x.2, id_ne_zero := fun x => hne x.1 x.2,
      id_mem_span := ?_ }⟩
  · rintro ⟨s, i⟩ ⟨t, j⟩ hne' f
    by_cases hst : s = t
    · subst hst
      exact hzero s i j (fun h => hne' (by rw [h])) f
    · refine Karoubi.hom_ext _ _ ?_
      have hz : ∀ g : s.rep ⟶ t.rep, g = 0 := fun g => by
        by_contra hg
        have := isIso_of_hom_simple hg
        exact hst (SimpleClass.eq_of_iso (asIso g))
      have : ∀ g : (⟨s.rep⟩ : ScalarExtension k K C) ⟶ ⟨t.rep⟩, g = 0 := fun g => by
        induction g using induction_hom with
        | zero => rfl
        | tmul a g => rw [hz g]; exact TensorProduct.tmul_zero _ a
        | add g g' hg hg' => rw [hg, hg', add_zero]
      have hsub : ∀ (A B : ScalarExtension k K C), A = ⟨s.rep⟩ → B = ⟨t.rep⟩ →
          ∀ g : A ⟶ B, g = 0 := by
        rintro A B rfl rfl g; exact this g
      exact hsub _ _ (hX s i) (hX t j) f.f
  · intro Z
    obtain ⟨m, S, p, q, hS, -, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject Z.X.obj).exists_total
    let F := baseFunctor k K C
    let Z' : Karoubi (ScalarExtension k K C) := ⟨Z.X, 𝟙 _, Category.comp_id _⟩
    let i₀ : Z ⟶ Z' := ⟨Z.p, by simp [Z']⟩
    let p₀ : Z' ⟶ Z := ⟨Z.p, by simp [Z']⟩
    have hi₀ : i₀ ≫ p₀ = 𝟙 Z := Karoubi.hom_ext _ _ Z.idem
    let e : ∀ a, S a ≅ (@SimpleClass.mk C _ _ (S a) (hS a)).rep := fun a =>
      (@SimpleClass.rep_mk C _ _ (S a) (hS a)).some.symm
    let c : ∀ a, SimpleClass C := fun a => @SimpleClass.mk C _ _ (S a) (hS a)
    let R : ∀ s : SimpleClass C, Karoubi (ScalarExtension k K C) := fun s =>
      ⟨⟨s.rep⟩, 𝟙 _, Category.comp_id _⟩
    let π : ∀ a, Z' ⟶ R (c a) := fun a =>
      ⟨F.map (p a ≫ (e a).hom), (Category.id_comp _).trans (Category.comp_id _)⟩
    let ι : ∀ a, R (c a) ⟶ Z' := fun a =>
      ⟨F.map ((e a).inv ≫ q a), (Category.id_comp _).trans (Category.comp_id _)⟩
    have hsum : ∑ a, π a ≫ ι a = 𝟙 Z' := Karoubi.hom_ext _ _ <| by
      rw [Karoubi.sum_hom]
      change ∑ a, F.map (p a ≫ (e a).hom) ≫ F.map ((e a).inv ≫ q a) = _
      refine Eq.trans ?_ ((congrArg F.map htot).trans (F.map_id _))
      simp only [← F.map_comp, F.map_sum, Category.assoc, Iso.hom_inv_id_assoc]
    have hid : 𝟙 Z = ∑ a, ∑ i, ∑ b,
        (i₀ ≫ π a ≫ u (c a) i b) ≫ (v (c a) i b ≫ ι a ≫ p₀) := by
      calc 𝟙 Z = i₀ ≫ (∑ a, π a ≫ (∑ i, ∑ b, u (c a) i b ≫ v (c a) i b) ≫ ι a) ≫ p₀ := by
            have h1 : ∀ a, π a ≫ (∑ i, ∑ b, u (c a) i b ≫ v (c a) i b) ≫ ι a = π a ≫ ι a :=
              fun a => congrArg (π a ≫ ·) ((congrArg (· ≫ ι a) (huv (c a))).trans
                (Category.id_comp _))
            rw [Finset.sum_congr rfl fun a _ => h1 a, hsum, Category.id_comp, hi₀]
        _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [hid]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨⟨c a, i⟩, _, _, rfl⟩

end Canon.ScalarExtension
