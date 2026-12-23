import Canon.Lemmas.TensorCat.GCentre.Induction
import Canon.Lemmas.TensorCat.GCentre.Pivotal
import Canon.Lemmas.TensorCat.GCentre.Regular
import Canon.Lemmas.TensorCat.PivotalRigid
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The `G`-centre of a spherical fusion graded category is a fusion graded category

Let the dimension of the neutral component be non-zero. The averaging map shows that pairwise
non-isomorphic simple objects of one component of the centre give linearly independent families
of morphisms `S ⊗ sᵢ ⟶ sᵢ ⊗ S`, so each component has finitely many of them
(`Grading.IsGFusion.centre_card_le`); it has one since it has an induced object.

* `Grading.IsGFusion.centre_isGFusion`: the grading of the centre is `G`-fusion.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C}

namespace GCentre

variable {n : ℕ} (s s' : Fin n → C) (hs : ∀ i, γ.component 1 (s i))
  [∀ i, ExactPairing (s i) (s' i)] [∀ i, ExactPairing (s' i) (s i)] (d : Fin n → k)

omit [MonoidalLinear k C] in
/-- The average is additive. -/
theorem average_sum {J : Type*} (t : Finset J) (A B : γ.GCentre) (f : J → (A.1 ⟶ B.1)) :
    average s s' hs d A B (∑ j ∈ t, f j) = ∑ j ∈ t, average s s' hs d A B (f j) := by
  simp only [average]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, ← Pivotal.rightPartialTrace_sum]
  congr 2
  simp [conj, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The average of a composite through `P`, cut into the parts belonging to the two objects. -/
theorem comp_average_comp (A B : γ.GCentre) {P : C} (f : P ⟶ A.1) (q : A.1 ⟶ P)
    (f' : P ⟶ B.1) (q' : B.1 ⟶ P) :
    f ≫ average s s' hs d A B (q ≫ f') ≫ q' =
      ∑ i, d i • Pivotal.rightPartialTrace (s i) (s' i)
        ((f ▷ s i ≫ (A.2.β (s i) (hs i)).hom ≫ s i ◁ q) ≫
          s i ◁ f' ≫ (B.2.β (s i) (hs i)).inv ≫ q' ▷ s i) := by
  rw [average, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul, conj, ← Pivotal.rightPartialTrace_comp_right,
    ← Pivotal.rightPartialTrace_comp_left]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end GCentre

namespace IsGFusion

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] (hγ : γ.IsGFusion k)
  (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
    ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0)

include hγ hdim in
/-- A component of the centre has only boundedly many pairwise non-isomorphic simple objects. -/
theorem centre_card_le (g : G) : ∃ M : ℕ, ∀ (N : ℕ) (B : Fin N → γ.GCentre),
    (∀ a, γ.component g (B a).1) → (∀ a, 𝟙 (B a) ≠ 0) →
    (∀ a (f : B a ⟶ B a), ∃ c : k, f = c • 𝟙 (B a)) →
    (∀ a b, a ≠ b → ∀ f : B a ⟶ B b, f = 0) → N ≤ M := by
  classical
  let s := hγ.simples 1
  let P := hγ.simples g
  have hs := (hγ.isRepresentativeSimples 1).mem
  let _ : ∀ i, ExactPairing ((s i)ᘁ : C) (s i) := fun i => PivotalCategoryB.leftDualPairing (s i)
  let s' : Fin (hγ.rank 1) → C := fun i => ((s i)ᘁ : C)
  obtain ⟨d, hd, hd', hD⟩ := hγ.exists_dims hdim
  refine ⟨Module.finrank k (∀ j i, (P j ⊗ s i ⟶ s i ⊗ P j)), fun N B hB h0 hend horth => ?_⟩
  have : ∀ j i, Module.Finite k (P j ⊗ s i ⟶ s i ⊗ P j) := fun j i => hγ.finite_hom _ _
  have hu := hγ.exists_simples_iso_unit
  let avg : ∀ (A A' : γ.GCentre), (A.1 ⟶ A'.1) → (A ⟶ A') := fun A A' x =>
    ⟨GCentre.average s s' hs d A A' x,
      GCentre.average_comm s s' d (hγ.isRepresentativeSimples 1) hd hu A A' x⟩
  have key : ∀ a, ∃ (j : Fin (hγ.rank g)) (f : P j ⟶ (B a).1) (q : (B a).1 ⟶ P j) (r : k),
      r ≠ 0 ∧ f ≫ GCentre.average s s' hs d (B a) (B a) (q ≫ f) ≫ q = r • 𝟙 (P j) := by
    intro a
    obtain ⟨D⟩ := (hγ.isRepresentativeSimples g).nonempty_decomposition (hB a)
    obtain ⟨l, hl⟩ : ∃ l, avg (B a) (B a) (D.π l ≫ D.ι l) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine h0 a (GCentre.hom_ext ?_)
      have h1 := GCentre.average_map s s' hs d d hd' (𝟙 (B a))
      rw [GCentre.id_f, ← D.total, GCentre.average_sum,
        Finset.sum_eq_zero fun l _ => congrArg (fun x => x.f) (hcon l), D.total] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left hD
    obtain ⟨r, hr⟩ := hend a (avg (B a) (B a) (D.π l ≫ D.ι l))
    refine ⟨D.idx l, D.ι l, D.π l, r, fun hr0 => hl (by rw [hr, hr0, zero_smul]), ?_⟩
    have hr' : GCentre.average s s' hs d (B a) (B a) (D.π l ≫ D.ι l) = r • 𝟙 (B a).1 :=
      congrArg (fun x => x.f) hr
    rw [hr', Linear.smul_comp, Linear.comp_smul, Category.id_comp, D.ι_π]
  choose jj f q r hr hfq using key
  let T : Fin N → ∀ j i, (P j ⊗ s i ⟶ s i ⊗ P j) := fun b => Pi.single (jj b) fun i =>
    f b ▷ s i ≫ ((B b).2.β (s i) (hs i)).hom ≫ s i ◁ q b
  have hli : LinearIndependent k T := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    let U : ∀ i, s i ⊗ P (jj a) ⟶ (B a).1 ⊗ s i := fun i =>
      s i ◁ f a ≫ ((B a).2.β (s i) (hs i)).inv
    let Φ : (∀ i, (P (jj a) ⊗ s i ⟶ s i ⊗ P (jj a))) → (P (jj a) ⟶ P (jj a)) := fun x =>
      ∑ i, d i • Pivotal.rightPartialTrace (s i) (s' i) (x i ≫ U i ≫ q a ▷ s i)
    have hΦ : Φ (∑ b, c b • T b (jj a)) = ∑ b, c b • Φ (T b (jj a)) := by
      simp only [Φ, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, Preadditive.sum_comp,
        Linear.smul_comp, Pivotal.rightPartialTrace_sum, Pivotal.rightPartialTrace_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => smul_comm _ _ _
    have hoff : ∀ b, b ≠ a → Φ (T b (jj a)) = 0 := by
      intro b hb
      have : ∀ (j : Fin (hγ.rank g)) (f' : P j ⟶ (B a).1) (q' : (B a).1 ⟶ P j),
          ∑ i, d i • Pivotal.rightPartialTrace (s i) (s' i)
            (T b j i ≫ s i ◁ f' ≫ ((B a).2.β (s i) (hs i)).inv ≫ q' ▷ s i) = 0 := by
        intro j f' q'
        by_cases hj : j = jj b
        · subst hj
          simp only [T, Pi.single_eq_same]
          rw [← GCentre.comp_average_comp,
            show GCentre.average s s' hs d (B b) (B a) (q b ≫ f') = 0 from
              congrArg (fun x => x.f) (horth b a hb (avg (B b) (B a) (q b ≫ f')))]
          simp
        · have : T b j = 0 := Pi.single_eq_of_ne hj _
          simp [this, Pivotal.rightPartialTrace]
      simpa only [Φ, U, Category.assoc] using this (jj a) (f a) (q a)
    have hdiag : Φ (T a (jj a)) = r a • 𝟙 (P (jj a)) := by
      simp only [Φ, U, T, Pi.single_eq_same, Category.assoc]
      rw [← hfq a, GCentre.comp_average_comp]
      simp only [Category.assoc]
    have h1 : Φ (∑ b, c b • T b (jj a)) = 0 := by
      have h2 := congrFun hc (jj a)
      rw [Finset.sum_apply] at h2
      simp only [Pi.smul_apply] at h2
      rw [h2]
      simp [Φ, Pivotal.rightPartialTrace]
    rw [hΦ, Finset.sum_eq_single a (fun b _ hb => by rw [hoff b hb, smul_zero])
      (fun h => absurd (Finset.mem_univ a) h), hdiag, smul_smul] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact (mul_eq_zero.1 h2).resolve_right (hr a)
    · exact absurd h2 (hγ.simples_id_ne_zero g _)
  simpa using hli.fintype_card_le_finrank

variable [IsAlgClosed k]

include hγ hdim in
/-- Each component of the centre has a finite representative set of simple objects. -/
theorem centre_exists_simples [IsIdempotentComplete C] (g : G) :
    ∃ (n : ℕ) (B : Fin n → γ.GCentre), 0 < n ∧ (g = 1 → ∃ a, B a = 𝟙_ γ.GCentre) ∧
      (∀ a, γ.component g (B a).1) ∧ (∀ a, Function.Bijective (algebraMap k (End (B a)))) ∧
      (∀ a b, a ≠ b → ∀ f : B a ⟶ B b, f = 0) ∧
      ∀ X : γ.GCentre, γ.component g X.1 → ∃ (m : ℕ) (t : Fin m → Fin n)
        (b : Bicone fun l => B (t l)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  classical
  have := GCentre.isIdempotentComplete (γ := γ)
  have := hγ.hasFiniteBiproducts
  have hreg : ∀ {A B : γ.GCentre} (f : A ⟶ B), ∃ f', f ≫ f' ≫ f = f :=
    fun f => hγ.centre_exists_regular hdim f
  let P : ℕ → Prop := fun N => ∃ B : Fin N → γ.GCentre,
    (∀ a, γ.component g (B a).1) ∧ (∀ a, 𝟙 (B a) ≠ 0) ∧
    (∀ a (f : B a ⟶ B a), ∃ c : k, f = c • 𝟙 (B a)) ∧
    (∀ a b, a ≠ b → ∀ f : B a ⟶ B b, f = 0) ∧ (g = 1 → ∃ a, B a = 𝟙_ γ.GCentre)
  obtain ⟨M, hM⟩ := hγ.centre_card_le hdim g
  have hex : ∃ N, ¬ P (N + 1) := ⟨M, fun ⟨B, h1, h2, h3, h4, _⟩ =>
    absurd (hM _ B h1 h2 h3 h4) (by omega)⟩
  have hP : P (Nat.find hex) := by
    cases hN : Nat.find hex with
    | zero =>
      by_cases hg : g = 1
      · -- the unit object is a family with one member
        have h1 : P 1 := by
          have hu := GCentre.algebraMap_end_unit_bijective (γ := γ) hγ.unit_end
          refine ⟨fun _ => 𝟙_ γ.GCentre, fun _ => hg ▸ γ.unit_mem, fun _ h => one_ne_zero (α := k)
            (hu.1 (by rw [map_one, map_zero]; exact h)), fun _ f => ?_,
            fun a b hab => absurd (Subsingleton.elim a b) hab, fun _ => ⟨0, rfl⟩⟩
          obtain ⟨c, hc⟩ := hu.2 f
          exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
        exact absurd h1 (by simpa [hN] using Nat.find_spec hex)
      · exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
          fun h => absurd h hg⟩
    | succ m => exact not_not.1 (Nat.find_min hex (by omega))
  obtain ⟨B, hB, hB0, hBend, hBorth, hBunit⟩ := hP
  have hmax : ∀ X : γ.GCentre, γ.component g X.1 → 𝟙 X ≠ 0 →
      (∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) → ∃ a, Nonempty (X ≅ B a) := by
    intro X hX hX0 hXend
    by_contra hcon
    push Not at hcon
    have hz : ∀ a, (∀ f : X ⟶ B a, f = 0) ∧ ∀ f : B a ⟶ X, f = 0 := fun a =>
      ⟨fun f => by
        by_contra hf
        have := SemisimpleAbelian.isIso_of_regular_of_scalar k hreg hXend (hBend a) f hf
        exact (hcon a).false (asIso f),
      fun f => by
        by_contra hf
        have := SemisimpleAbelian.isIso_of_regular_of_scalar k hreg (hBend a) hXend f hf
        exact (hcon a).false (asIso f).symm⟩
    refine Nat.find_spec hex ⟨Fin.cons X B, Fin.cases hX hB, Fin.cases hX0 hB0,
      Fin.cases hXend hBend, ?_,
      fun h => (hBunit h).elim fun a ha => ⟨a.succ, (Fin.cons_succ _ _ a).trans ha⟩⟩
    intro a
    induction a using Fin.cases with
    | zero =>
      intro b
      induction b using Fin.cases with
      | zero => exact fun h => absurd rfl h
      | succ b => exact fun _ => (hz b).1
    | succ a =>
      intro b
      induction b using Fin.cases with
      | zero => exact fun _ => (hz a).2
      | succ b => exact fun h => hBorth a b fun e => h (congrArg Fin.succ e)
  have hdec : ∀ X : γ.GCentre, γ.component g X.1 →
      ∃ (m : ℕ) (t : Fin m → Fin (Nat.find hex)) (b : Bicone fun l => B (t l)),
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
    intro X hX
    obtain ⟨m, S, ι, π, hS, hS0, h1, h2, h3⟩ :=
      SemisimpleAbelian.exists_split_decomposition_of_regular k hreg X
        (GCentre.finite_hom hγ.finite_hom X X)
    have hSg : ∀ l, γ.component g (S l).1 := fun l =>
      γ.of_retract (ι l).f (π l).f (congrArg (fun f => f.f) (h1 l)) hX
    choose t ht using fun l => hmax (S l) (hSg l) (hS0 l) (hS l)
    let φ : ∀ l, S l ≅ B (t l) := fun l => (ht l).some
    let b : Bicone fun l => B (t l) :=
      { pt := X
        π := fun l => π l ≫ (φ l).hom
        ι := fun l => (φ l).inv ≫ ι l
        ι_π := fun l l' => by
          by_cases hll : l = l'
          · subst hll
            simp [reassoc_of% h1 l]
          · rw [dif_neg hll, Category.assoc, reassoc_of% h2 l l' hll, zero_comp, comp_zero] }
    refine ⟨m, t, b, ⟨isBilimitOfTotal b ?_⟩, ⟨Iso.refl X⟩⟩
    simpa [b] using h3
  refine ⟨_, B, ?_, hBunit, hB, fun a => ⟨fun x y hxy => ?_, fun f => ?_⟩, hBorth, hdec⟩
  · have := hasZeroObject_of_hasFiniteBiproducts C
    obtain ⟨A, hA, hA0⟩ := GCentre.exists_obj_ne_zero (hγ.isRepresentativeSimples 1)
      (hγ.simples g ⟨0, hγ.rank_pos g⟩) ((hγ.isRepresentativeSimples g).mem _)
      (hγ.simples_id_ne_zero g _) hγ.exists_simples_iso_unit
    obtain ⟨m, t, b, ⟨hb⟩, ⟨e⟩⟩ := hdec A hA
    rcases m with _ | m
    · refine absurd ?_ hA0
      have hp : 𝟙 b.pt = 0 := by
        rw [← IsBilimit.total hb]
        exact Finset.sum_eq_zero fun l _ => l.elim0
      calc 𝟙 A = e.hom ≫ 𝟙 b.pt ≫ e.inv := by simp
        _ = 0 := by rw [hp]; simp
    · exact (t 0).pos
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hxy
    exact smul_left_injective k (hB0 a) hxy
  · obtain ⟨c, hc⟩ := hBend a f
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc.symm⟩

include hγ hdim in
/-- The centre of a spherical fusion graded category with neutral component of non-zero dimension
is a fusion graded category. -/
theorem centre_isGFusion [IsIdempotentComplete C] :
    letI := GCentre.rightRigid γ
    letI := GCentre.pivotal γ
    (GCentre.grading γ).IsGFusion k := by
  let _ := GCentre.rightRigid γ
  let _ := GCentre.pivotal γ
  have := hγ.hasFiniteBiproducts
  choose n B hpos hunit hmem hend horth hdec using hγ.centre_exists_simples hdim
  exact
    { linear := inferInstanceAs (MonoidalLinear k γ.GCentre)
      dual_mem := (GCentre.grading γ).dual_mem
      hasFiniteBiproducts := GCentre.hasFiniteBiproducts
      exists_representativeSet := ⟨n, B, isRepresentativeSet_of_components hpos (hunit 1 rfl)
        hmem hend horth hdec⟩ }

end IsGFusion

end TensorCat.Grading
