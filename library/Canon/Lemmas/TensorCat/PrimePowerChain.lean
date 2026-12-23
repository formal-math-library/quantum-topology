import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PrimePowerGrading
import Canon.Lemmas.TensorCat.Subcategory

/-!
# The chain of fusion subcategories of a fusion category of prime power dimension

Let `C` be a fusion category over an algebraically closed field of characteristic zero.

* `TensorCat.exists_thickMonoidal_tensor_dual_mem_of_FPdimCat_eq_prime_pow`: a fusion subcategory
  of dimension `p ^ i` contains a fusion subcategory of dimension `p ^ (i - 1)` that contains
  `X ⊗ Y` for every simple object `X` of the first with right dual `Y`;
* `TensorCat.exists_descending_thickMonoidal_of_FPdimCat_eq_prime_pow`: if `FPdim C = p ^ n`,
  there is a chain of fusion subcategories from `C` with this property at each step, whose `n`-th
  term has no simple object other than the unit, so that an upper central series of `C` lies
  below it term by term.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

omit [IsAlgClosed k] [IsFusion k C] in
/-- The objects of a fusion subcategory `Q` of a fusion subcategory `P` form a fusion
subcategory of the ambient category. -/
theorem isThickMonoidal_exists_fullSubcategory (P : ObjectProperty C) [IsThickMonoidal P]
    (Q : ObjectProperty P.FullSubcategory) [IsThickMonoidal Q] :
    IsThickMonoidal (fun X : C => ∃ hX : P X, Q ⟨X, hX⟩) where
  prop_unit := ⟨P.prop_unit, Q.prop_unit⟩
  prop_tensor X Y := fun ⟨hX, hX'⟩ ⟨hY, hY'⟩ =>
    ⟨P.prop_tensor hX hY, Q.prop_tensor (X₁ := ⟨X, hX⟩) (X₂ := ⟨Y, hY⟩) hX' hY'⟩
  of_retract {X Y} r := fun ⟨hY, hY'⟩ => by
    refine ⟨P.prop_of_retract r hY, Q.prop_of_retract ?_ hY'⟩
    exact { i := ObjectProperty.homMk r.i
            r := ObjectProperty.homMk r.r
            retract := ObjectProperty.hom_ext _ r.retract }
  prop_biprod {X Y} b hb := fun ⟨hX, hX'⟩ ⟨hY, hY'⟩ => by
    let b' : BinaryBicone (⟨X, hX⟩ : P.FullSubcategory) ⟨Y, hY⟩ :=
      { pt := ⟨b.pt, IsThickMonoidal.prop_biprod b hb hX hY⟩
        fst := ObjectProperty.homMk b.fst
        snd := ObjectProperty.homMk b.snd
        inl := ObjectProperty.homMk b.inl
        inr := ObjectProperty.homMk b.inr
        inl_fst := ObjectProperty.hom_ext _ b.inl_fst
        inl_snd := ObjectProperty.hom_ext _ b.inl_snd
        inr_fst := ObjectProperty.hom_ext _ b.inr_fst
        inr_snd := ObjectProperty.hom_ext _ b.inr_snd }
    have hb' : b'.IsBilimit := isBinaryBilimitOfTotal b'
      (ObjectProperty.hom_ext _ (IsBilimit.binary_total hb))
    exact ⟨IsThickMonoidal.prop_biprod b hb hX hY, IsThickMonoidal.prop_biprod b' hb' hX' hY'⟩

variable [CharZero k]

/-- A fusion subcategory `P` of dimension `p ^ i` contains a fusion subcategory of dimension
`p ^ (i - 1)` that contains the product of each simple object of `P` with its right dual. -/
theorem exists_thickMonoidal_tensor_dual_mem_of_FPdimCat_eq_prime_pow {p i : ℕ} (hp : p.Prime)
    (P : ObjectProperty C) [IsThickMonoidal P] [IsFusion k P.FullSubcategory]
    (h : FPdimCat k P.FullSubcategory = (p : ℝ) ^ i) :
    ∃ (Q : ObjectProperty C) (_ : IsThickMonoidal Q) (_ : IsFusion k Q.FullSubcategory), Q ≤ P ∧
      FPdimCat k Q.FullSubcategory = (p : ℝ) ^ (i - 1) ∧
      ∀ (X Y : C) [ExactPairing X Y], Simple X → P X → Q (X ⊗ Y) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨P, inferInstance, inferInstance, le_rfl, h,
      fun X Y _ _ hX => P.prop_tensor hX (IsThickMonoidal.prop_rightDual k P (X := X) hX)⟩
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P.FullSubcategory)
  obtain ⟨G, _, _, γ, hγ, -, hfus, hdim⟩ :=
    exists_grading_prime_card_of_FPdimCat_eq_prime_pow k hp hi.ne' h
  let Q : ObjectProperty C := fun X => ∃ hX : P X, γ.component 1 ⟨X, hX⟩
  have hQ : IsThickMonoidal Q := isThickMonoidal_exists_fullSubcategory P (γ.component 1)
  refine ⟨Q, hQ, IsThickMonoidal.isFusion_fullSubcategory k Q, fun X hX => hX.1, ?_, fun X Y _ hs hX => ?_⟩
  · have := IsThickMonoidal.isFusion_fullSubcategory k Q
    have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    have hfinP : Finite (SimpleClass P.FullSubcategory) :=
      SimpleClass.finite_of_isFiniteAbelian k _
    let _ : Fintype (SimpleClass P.FullSubcategory) := Fintype.ofFinite _
    obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
    rw [← hdim, FPdimCat_fullSubcategory k (γ.component 1), FPdimCat_fullSubcategory k Q]
    have hQP : ∀ a : SimpleClass P.FullSubcategory, γ.component 1 a.out ↔ Q (e a).1.out := by
      intro a
      obtain ⟨f⟩ := he a
      refine ⟨fun ha => ⟨(e a).2, γ.of_iso (P.isoMk f) ha⟩, ?_⟩
      rintro ⟨hX, ha⟩
      exact γ.of_iso (P.isoMk f).symm ha
    calc ∑ a : SimpleClass C, (if Q a.out then FPdim a.out ^ 2 else 0)
        = ∑ a : {a : SimpleClass C // P a.out}, (if Q a.1.out then FPdim a.1.out ^ 2 else 0) := by
          rw [← Finset.sum_subtype (Finset.univ.filter fun a : SimpleClass C => P a.out)
            (fun a => by simp) (fun a => if Q a.out then FPdim a.out ^ 2 else 0),
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : P a.out
          · rw [if_pos ha]
          · rw [if_neg ha, if_neg fun hq => ha hq.1]
      _ = ∑ a : SimpleClass P.FullSubcategory,
            (if Q (e a).1.out then FPdim (e a).1.out ^ 2 else 0) := (e.sum_comp _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun a _ => if_congr (hQP a).symm ?_ rfl
          rw [FPdim_fullSubcategory k P a.out, FrobeniusPerron.FPdim_eq_of_iso (he a).some]
  · have hY : P Y := IsThickMonoidal.prop_rightDual k P (X := X) hX
    have hs' : Simple (⟨X, hX⟩ : P.FullSubcategory) :=
      (SemisimpleAbelian.simple_fullSubcategory_iff k P _).mpr hs
    have := IsLocallyFinite.hasKernels k P.FullSubcategory
    obtain ⟨g, hg⟩ := γ.exists_component_of_simple (⟨X, hX⟩ : P.FullSubcategory)
    have hpair : ExactPairing (⟨X, hX⟩ : P.FullSubcategory) ⟨Y, hY⟩ :=
      P.exactPairingFullSubcategory ⟨X, hX⟩ ⟨Y, hY⟩
    have h1 := γ.tensor_mem hg (γ.of_exactPairing_right (⟨X, hX⟩ : P.FullSubcategory) ⟨Y, hY⟩ hg)
    rw [mul_inv_cancel] at h1
    exact ⟨P.prop_tensor hX hY, h1⟩

/-- **The descending chain.** If `FPdim C = p ^ n`, there is a chain of fusion subcategories
starting at `C`, each containing the products of the simple objects of the one before it with
their right duals, whose `n`-th term has only the unit as simple object. -/
theorem exists_descending_thickMonoidal_of_FPdimCat_eq_prime_pow {p n : ℕ} (hp : p.Prime)
    (h : FPdimCat k C = (p : ℝ) ^ n) :
    ∃ Q : ℕ → ObjectProperty C, Q 0 = ⊤ ∧ (∀ m, IsThickMonoidal (Q m)) ∧
      (∀ m, ∀ (X Y : C) [ExactPairing X Y], Simple X → Q m X → Q (m + 1) (X ⊗ Y)) ∧
      ∀ X : C, Simple X → Q n X → Nonempty (X ≅ 𝟙_ C) := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have key : ∀ m, ∀ P : {P : ObjectProperty C // ∃ (_ : IsThickMonoidal P) (_ : IsFusion k P.FullSubcategory),
      FPdimCat k P.FullSubcategory = (p : ℝ) ^ (n - m)},
      ∃ Q : {Q : ObjectProperty C // ∃ (_ : IsThickMonoidal Q) (_ : IsFusion k Q.FullSubcategory),
        FPdimCat k Q.FullSubcategory = (p : ℝ) ^ (n - (m + 1))},
        ∀ (X Y : C) [ExactPairing X Y], Simple X → P.1 X → Q.1 (X ⊗ Y) := by
    rintro m ⟨P, hP, hPf, hdim⟩
    obtain ⟨Q, hQ, hQf, -, hQdim, hmem⟩ :=
      exists_thickMonoidal_tensor_dual_mem_of_FPdimCat_eq_prime_pow k hp P hdim
    exact ⟨⟨Q, hQ, hQf, hQdim.trans (by rw [Nat.sub_sub])⟩, hmem⟩
  choose step hstep using key
  have htop : ∃ (_ : IsThickMonoidal (⊤ : ObjectProperty C))
      (_ : IsFusion k (⊤ : ObjectProperty C).FullSubcategory), FPdimCat k (⊤ : ObjectProperty C).FullSubcategory = (p : ℝ) ^ (n - 0) := by
    refine ⟨inferInstance, IsThickMonoidal.isFusion_fullSubcategory k (⊤ : ObjectProperty C), ?_⟩
    rw [Nat.sub_zero, ← h, FPdimCat_fullSubcategory k, FPdimCat, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun a _ => if_pos trivial
  let R : ∀ m, {P : ObjectProperty C // ∃ (_ : IsThickMonoidal P) (_ : IsFusion k P.FullSubcategory),
      FPdimCat k P.FullSubcategory = (p : ℝ) ^ (n - m)} :=
    Nat.rec ⟨⊤, htop⟩ fun m P => step m P
  refine ⟨fun m => (R m).1, rfl, fun m => (R m).2.fst, fun m => hstep m (R m), fun X hX hQX => ?_⟩
  obtain ⟨hth, hfus, hsum⟩ := (R n).2
  replace hsum : FPdimCat k (R n).1.FullSubcategory = 1 := hsum.trans (by simp)
  rw [FPdimCat_fullSubcategory k] at hsum
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  by_contra hne
  have hcls : SimpleClass.mk X ≠ SimpleClass.unit k C := fun hcl =>
    hne ⟨eX.symm ≪≫ eqToIso (congrArg SimpleClass.out hcl) ≪≫ eu⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun a : SimpleClass C => if (R n).1 a.out then FPdim a.out ^ 2 else 0)
    (Finset.subset_univ {SimpleClass.mk X, SimpleClass.unit k C})
    (fun a _ _ => by split_ifs <;> positivity)
  rw [Finset.sum_pair hcls, if_pos (IsThickMonoidal.prop_of_iso _ eX.symm hQX),
    if_pos (IsThickMonoidal.prop_of_iso _ eu.symm (R n).1.prop_unit),
    FrobeniusPerron.FPdim_unit_out k, hsum] at hle
  have := FrobeniusPerron.one_le_FPdim k (SimpleClass.mk X).out (Simple.not_isZero _)
  nlinarith

end TensorCat
