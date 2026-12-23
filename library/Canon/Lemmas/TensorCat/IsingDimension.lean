/-
Fusion categories of Frobenius–Perron dimension four that are not pointed have the Ising
fusion rules.
-/
import Canon.Lemmas.TensorCat.HasFusionRulesFPdim
import Canon.Lemmas.TensorCat.InvertibleSimple

/-!
# Fusion categories of Frobenius–Perron dimension four that are not pointed

Let `C` be a fusion category over an algebraically closed field.

* `TensorCat.FrobeniusPerron.two_le_FPdim_sq_of_ne_one`: a simple object whose
  Frobenius–Perron dimension is not `1` has dimension at least `√2`.
* `TensorCat.exists_ising_rules_of_FPdimCat_eq_four`: if `C` has Frobenius–Perron dimension `4`
  and is not pointed, then it has exactly three simple objects `𝟙`, `δ`, `X` up to isomorphism,
  with `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X ≅ X ⊗ δ` and `X ⊗ X ≅ 𝟙 ⊕ δ` (Drinfeld, Gelaki, Nikshych and
  Ostrik, Proposition B.3 with the fusion rules (140)).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

namespace FrobeniusPerron

include k in
/-- In a fusion category, a simple object `X` whose Frobenius–Perron dimension is not `1` has
`FPdim X ^ 2 ≥ 2`: the unit object is a proper subobject of `X ⊗ X*`, and the quotient, being
non-zero, has dimension at least `1`. -/
theorem two_le_FPdim_sq_of_ne_one (X : C) [Simple X] (h : FPdim X ≠ 1) : 2 ≤ FPdim X ^ 2 := by
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hunit := IsFusion.simple_unit k C
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hY : FPdim (Xᘁ) = FPdim X :=
    GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k X (Xᘁ)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hne : η_ X (Xᘁ) ≠ 0 :=
    CategoryTheory.Semisimple.coevaluation_ne_zero X (Xᘁ) (id_nonzero X)
  have hmono : Mono (η_ X (Xᘁ)) := mono_of_nonzero_from_simple hne
  have hS : (ShortComplex.mk (η_ X (Xᘁ)) (cokernel.π _) (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      hmono inferInstance
  have h1 := FPdim_shortExact k hS
  change FPdim (X ⊗ Xᘁ) = FPdim (𝟙_ C) + FPdim (cokernel (η_ X (Xᘁ))) at h1
  rw [FPdim_tensor k, FPdim_unit k, hY] at h1
  by_cases h0 : IsZero (cokernel (η_ X (Xᘁ)))
  · rw [FPdim_of_isZero h0, add_zero] at h1
    exact absurd (by nlinarith [FPdim_nonneg X]) h
  · have h2 := one_le_FPdim k _ h0
    nlinarith

end FrobeniusPerron

open FrobeniusPerron

variable [IsAlgClosed k]

include k in
/-- In a fusion category in which every simple object of Frobenius–Perron dimension other than
`1` is isomorphic to `X`, the unit object occurs exactly once in `X ⊗ X`: the dual of `X` is
isomorphic to `X`. -/
theorem fusionCoeff_self_unit_of_forall_iso (X : C) [Simple X] (hX1 : FPdim X ≠ 1)
    (hcl : ∀ Y : C, Simple Y → FPdim Y ≠ 1 → Nonempty (Y ≅ X)) :
    fusionCoeff k X X (𝟙_ C) = 1 := by
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hs : Simple (Xᘁ) := simple_of_exactPairing_left k X (Xᘁ)
  have hY : FPdim (Xᘁ) = FPdim X :=
    GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k X (Xᘁ)
  obtain ⟨e⟩ := hcl (Xᘁ) hs (by rw [hY]; exact hX1)
  rw [fusionCoeff_congr k (Iso.refl X) e.symm (Iso.refl (𝟙_ C))]
  exact finrank_unit_hom_tensor_dual k X (Xᘁ)

include k in
/-- **A fusion category of Frobenius–Perron dimension `4` that is not pointed has the Ising
fusion rules** (Drinfeld, Gelaki, Nikshych and Ostrik, Proposition B.3 and (140)): its unit
object is simple and there are simple objects `δ`, not isomorphic to the unit, and `X` such
that every simple object is isomorphic to `𝟙`, `δ` or `X`, and `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X`,
`X ⊗ δ ≅ X`, `X ⊗ X ≅ 𝟙 ⊕ δ`. -/
theorem exists_ising_rules_of_FPdimCat_eq_four (h4 : FPdimCat k C = 4) (hnp : ¬ IsPointed C) :
    Simple (𝟙_ C) ∧ ∃ δ X : C, Simple δ ∧ Simple X ∧ IsEmpty (δ ≅ 𝟙_ C) ∧
      (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ X)) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ X ≅ X) ∧ Nonempty (X ⊗ δ ≅ X) ∧
      ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (X ⊗ X ≅ b.pt) := by
  classical
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit k C
  -- a simple object `X` of dimension other than `1`; its dimension is at least `√2`
  obtain ⟨X, hX, hX1⟩ : ∃ X : C, Simple X ∧ FPdim X ≠ 1 := by
    by_contra hcon
    push Not at hcon
    exact hnp ((isPointed_iff_forall_simple_FPdim_eq_one k).2 hcon)
  have hd2 := two_le_FPdim_sq_of_ne_one k X hX1
  have hd0 := FPdim_nonneg X
  -- the dimension of the category as a finite sum
  have hfa := (inferInstance : IsFusion k C).toIsMultifusion.toIsFiniteAbelian
  have hfin := SimpleClass.finite_of_isFiniteAbelian k C
  cases nonempty_fintype (SimpleClass C)
  rw [FPdimCat, finsum_eq_sum_of_fintype] at h4
  have hout : ∀ (Y : C) [Simple Y], FPdim (SimpleClass.mk Y).out = FPdim Y := fun Y _ => by
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso Y
    exact FPdim_eq_of_iso i
  have hge : ∀ a : SimpleClass C, 1 ≤ FPdim a.out ^ 2 := fun a =>
    one_le_pow₀ (one_le_FPdim k a.out (Simple.not_isZero _))
  have hux : SimpleClass.mk (𝟙_ C) ≠ SimpleClass.mk X := fun h =>
    hX1 (by rw [← hout X, ← h, hout, FPdim_unit k])
  -- the classes other than those of `𝟙` and `X`: there is at most one
  obtain ⟨S, hS⟩ : ∃ S : Finset (SimpleClass C),
      S = (Finset.univ.erase (SimpleClass.mk (𝟙_ C))).erase (SimpleClass.mk X) := ⟨_, rfl⟩
  have hsplit : FPdim (SimpleClass.mk (𝟙_ C)).out ^ 2 +
      (FPdim (SimpleClass.mk X).out ^ 2 + ∑ a ∈ S, FPdim a.out ^ 2) = 4 := by
    rw [← h4, hS,
      Finset.add_sum_erase _ (fun a : SimpleClass C => FPdim a.out ^ 2)
        (Finset.mem_erase.2 ⟨Ne.symm hux, Finset.mem_univ _⟩),
      Finset.add_sum_erase _ (fun a : SimpleClass C => FPdim a.out ^ 2) (Finset.mem_univ _)]
  rw [hout, hout, FPdim_unit k, one_pow] at hsplit
  have hmem : ∀ a : SimpleClass C,
      a = SimpleClass.mk (𝟙_ C) ∨ a = SimpleClass.mk X ∨ a ∈ S := by
    intro a
    by_cases h1 : a = SimpleClass.mk (𝟙_ C)
    · exact Or.inl h1
    · by_cases h2 : a = SimpleClass.mk X
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by
          rw [hS]
          exact Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩))
  have hcardle : (S.card : ℝ) ≤ ∑ a ∈ S, FPdim a.out ^ 2 := by
    have := Finset.card_nsmul_le_sum S (fun a => FPdim a.out ^ 2) 1 (fun a _ => hge a)
    simpa using this
  have hc : S.card ≤ 1 := by
    have : (S.card : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · -- no further class: `FPdim X ^ 2 = 3`, which the fusion rules exclude
    exfalso
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.sum_empty, add_zero] at hsplit
    have hd3 : FPdim X ^ 2 = 3 := by linarith
    have hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ X) := by
      intro Y hY
      rcases hmem (SimpleClass.mk Y) with h | h | h
      · exact Or.inl ((SimpleClass.mk_eq_mk_iff Y (𝟙_ C)).1 h)
      · exact Or.inr ((SimpleClass.mk_eq_mk_iff Y X).1 h)
      · rw [h0] at h
        exact absurd h (Finset.notMem_empty _)
    have hcl : ∀ Y : C, Simple Y → FPdim Y ≠ 1 → Nonempty (Y ≅ X) := by
      intro Y hY hY1
      rcases hall Y hY with ⟨⟨e⟩⟩ | h
      · exact absurd (by rw [FPdim_eq_of_iso e, FPdim_unit k]) hY1
      · exact h
    have hN0 := fusionCoeff_self_unit_of_forall_iso k X hX1 hcl
    let L : Fin 2 → C := ![𝟙_ C, X]
    have hL : RealisesFusionRules k (fun i j l => fusionCoeff k (L i) (L j) (L l)) L := by
      refine ⟨⟨Iso.refl _⟩, fun i => ?_, fun i j ⟨e⟩ => ?_, fun Y hY => ?_, fun _ _ _ => rfl⟩
      · fin_cases i
        · exact hunit
        · exact hX
      · have hF := FPdim_eq_of_iso e
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd (hF.symm.trans (FPdim_unit k)) hX1
        · exact absurd (hF.trans (FPdim_unit k)) hX1
        · rfl
      · rcases hall Y hY with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    have hmul := hL.FPdim_mul 1 1
    rw [Fin.sum_univ_two] at hmul
    change FPdim X * FPdim X = (fusionCoeff k X X (𝟙_ C) : ℝ) * FPdim (𝟙_ C) +
      (fusionCoeff k X X X : ℝ) * FPdim X at hmul
    rw [hN0, FPdim_unit k, Nat.cast_one, mul_one] at hmul
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = fusionCoeff k X X X := ⟨_, rfl⟩
    rw [← hm] at hmul
    have hmd : (m : ℝ) * FPdim X = 2 := by linarith
    have hsq : ((m : ℝ) * FPdim X) ^ 2 = 4 := by rw [hmd]; norm_num
    rw [mul_pow, hd3] at hsq
    have h3 : m ^ 2 * 3 = 4 := by exact_mod_cast hsq
    have hm1 : m ≤ 1 := by nlinarith
    interval_cases m <;> omega
  · -- one further class `δ`: `FPdim δ = 1` and `FPdim X ^ 2 = 2`
    obtain ⟨c, hc1⟩ := Finset.card_eq_one.1 h1
    rw [hc1, Finset.sum_singleton] at hsplit
    have hcS : c ∈ S := by
      rw [hc1]
      exact Finset.mem_singleton_self c
    have hc2 := hge c
    have hδsq : FPdim c.out ^ 2 = 1 := by linarith
    have hdsq : FPdim X ^ 2 = 2 := by linarith
    have hδ1 : FPdim c.out = 1 := by
      have := FPdim_nonneg c.out
      nlinarith
    have hd1 : 1 < FPdim X := by nlinarith
    have hcu : c ≠ SimpleClass.mk (𝟙_ C) := by
      rw [hS] at hcS
      exact (Finset.mem_erase.1 (Finset.mem_erase.1 hcS).2).1
    have hδu : IsEmpty (c.out ≅ 𝟙_ C) := ⟨fun e => hcu (by
      rw [← SimpleClass.mk_out c]
      exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩)⟩
    have hall : ∀ Y : C, Simple Y →
        Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ c.out) ∨ Nonempty (Y ≅ X) := by
      intro Y hY
      rcases hmem (SimpleClass.mk Y) with h | h | h
      · exact Or.inl ((SimpleClass.mk_eq_mk_iff Y (𝟙_ C)).1 h)
      · exact Or.inr (Or.inr ((SimpleClass.mk_eq_mk_iff Y X).1 h))
      · rw [hc1, Finset.mem_singleton] at h
        refine Or.inr (Or.inl ?_)
        rw [← SimpleClass.mk_out c] at h
        exact (SimpleClass.mk_eq_mk_iff Y c.out).1 h
    have hcl : ∀ Y : C, Simple Y → FPdim Y ≠ 1 → Nonempty (Y ≅ X) := by
      intro Y hY hY1
      rcases hall Y hY with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h
      · exact absurd (by rw [FPdim_eq_of_iso e, FPdim_unit k]) hY1
      · exact absurd (by rw [FPdim_eq_of_iso e, hδ1]) hY1
      · exact h
    have hinv : IsInvertible c.out := (isInvertible_iff_FPdim_eq_one k c.out).2 hδ1
    refine ⟨hunit, c.out, X, inferInstance, hX, hδu, hall, ?_, ?_, ?_, ?_⟩
    · -- `δ ⊗ δ` is simple of dimension `1` and is not `δ`
      have hs : Simple (c.out ⊗ c.out) := hinv.simple_tensor_left k c.out
      rcases hall _ hs with h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact h
      · exfalso
        obtain ⟨Y, p, hε, hη⟩ := hinv
        exact hδu.false ((ρ_ c.out).symm ≪≫ whiskerLeftIso c.out (asIso (η_ c.out Y)) ≪≫
          (α_ c.out c.out Y).symm ≪≫ whiskerRightIso e Y ≪≫ (asIso (η_ c.out Y)).symm)
      · exfalso
        have := FPdim_eq_of_iso e
        rw [FPdim_tensor k, hδ1] at this
        linarith
    · have hs : Simple (c.out ⊗ X) := hinv.simple_tensor_left k X
      exact hcl _ hs (by rw [FPdim_tensor k, hδ1, one_mul]; exact hX1)
    · have hs : Simple (X ⊗ c.out) := hinv.simple_tensor_right k X
      exact hcl _ hs (by rw [FPdim_tensor k, hδ1, mul_one]; exact hX1)
    · -- the fusion rules give `X ⊗ X ≅ 𝟙 ⊕ δ`
      have hN0 := fusionCoeff_self_unit_of_forall_iso k X hX1 hcl
      have hXu : IsEmpty (X ≅ 𝟙_ C) :=
        ⟨fun e => hX1 (by rw [FPdim_eq_of_iso e, FPdim_unit k])⟩
      have hXδ : IsEmpty (X ≅ c.out) := ⟨fun e => hX1 (by rw [FPdim_eq_of_iso e, hδ1])⟩
      let L : Fin 3 → C := ![𝟙_ C, c.out, X]
      have hL : RealisesFusionRules k (fun i j l => fusionCoeff k (L i) (L j) (L l)) L := by
        refine ⟨⟨Iso.refl _⟩, fun i => ?_, fun i j ⟨e⟩ => ?_, fun Y hY => ?_, fun _ _ _ => rfl⟩
        · fin_cases i
          · exact hunit
          · exact (inferInstance : Simple c.out)
          · exact hX
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | exact (hδu.false e).elim
            | exact (hδu.false e.symm).elim
            | exact (hXu.false e).elim
            | exact (hXu.false e.symm).elim
            | exact (hXδ.false e).elim
            | exact (hXδ.false e.symm).elim
        · rcases hall Y hY with h | h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
      have hmul := hL.FPdim_mul 2 2
      rw [Fin.sum_univ_three] at hmul
      change FPdim X * FPdim X = (fusionCoeff k X X (𝟙_ C) : ℝ) * FPdim (𝟙_ C) +
        (fusionCoeff k X X c.out : ℝ) * FPdim c.out + (fusionCoeff k X X X : ℝ) * FPdim X
        at hmul
      rw [hN0, FPdim_unit k, hδ1, Nat.cast_one, mul_one, mul_one] at hmul
      have hN2 : fusionCoeff k X X X = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (fusionCoeff k X X X : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
        have h2 : (0 : ℝ) ≤ (fusionCoeff k X X c.out : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hN1 : fusionCoeff k X X c.out = 1 := by
        rw [hN2, Nat.cast_zero, zero_mul, add_zero] at hmul
        have : (fusionCoeff k X X c.out : ℝ) = 1 := by nlinarith
        exact_mod_cast this
      obtain ⟨n, cc, b, ⟨hb⟩, ⟨e⟩, hcount⟩ := hL.exists_bicone 2 2
      have hc0 : Nat.card {a // cc a = 0} = 1 := (hcount 0).trans hN0
      have hc1' : Nat.card {a // cc a = 1} = 1 := (hcount 1).trans hN1
      have hc2' : Nat.card {a // cc a = 2} = 0 := (hcount 2).trans hN2
      obtain ⟨hsub0, ⟨⟨a₀, ha₀⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 hc0
      obtain ⟨hsub1, ⟨⟨a₁, ha₁⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 hc1'
      have hu0 : ∀ a, cc a = 0 → a = a₀ := fun a ha =>
        congrArg Subtype.val (hsub0.elim ⟨a, ha⟩ ⟨a₀, ha₀⟩)
      have hu1 : ∀ a, cc a = 1 → a = a₁ := fun a ha =>
        congrArg Subtype.val (hsub1.elim ⟨a, ha⟩ ⟨a₁, ha₁⟩)
      have hno2 : ∀ a, cc a ≠ 2 := fun a ha => by
        have : IsEmpty {a // cc a = 2} := (Nat.card_eq_zero.1 hc2').resolve_right
          (not_infinite_iff_finite.2 inferInstance)
        exact this.false ⟨a, ha⟩
      have ha01 : a₀ ≠ a₁ := fun h => by
        rw [h, ha₁] at ha₀
        exact absurd ha₀ (by decide)
      have hall2 : ∀ a, a = a₀ ∨ a = a₁ := fun a => by
        have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases h3 (cc a) with h | h | h
        · exact Or.inl (hu0 a h)
        · exact Or.inr (hu1 a h)
        · exact absurd h (hno2 a)
      have htot : b.π a₀ ≫ b.ι a₀ + b.π a₁ ≫ b.ι a₁ = 𝟙 b.pt := by
        rw [← IsBilimit.total hb]
        exact (Fintype.sum_eq_add (f := fun j => b.π j ≫ b.ι j) a₀ a₁ ha01 fun a ha => by
          rcases hall2 a with h | h
          · exact absurd h ha.1
          · exact absurd h ha.2).symm
      have key : ∀ (l : Fin 3) (a : Fin n), cc a = l → ∃ (p : b.pt ⟶ L l) (i : L l ⟶ b.pt),
          i ≫ p = 𝟙 _ ∧ p ≫ i = b.π a ≫ b.ι a ∧ ∀ a', a' ≠ a → i ≫ b.π a' = 0 := by
        rintro l a rfl
        exact ⟨b.π a, b.ι a, bicone_ι_π_self b a, rfl, fun a' ha' =>
          bicone_ι_π_ne b (Ne.symm ha')⟩
      have key0 : ∃ (p : b.pt ⟶ 𝟙_ C) (i : 𝟙_ C ⟶ b.pt),
          i ≫ p = 𝟙 _ ∧ p ≫ i = b.π a₀ ≫ b.ι a₀ ∧ ∀ a', a' ≠ a₀ → i ≫ b.π a' = 0 :=
        key 0 a₀ ha₀
      have key1 : ∃ (p : b.pt ⟶ c.out) (i : c.out ⟶ b.pt),
          i ≫ p = 𝟙 _ ∧ p ≫ i = b.π a₁ ≫ b.ι a₁ ∧ ∀ a', a' ≠ a₁ → i ≫ b.π a' = 0 :=
        key 1 a₁ ha₁
      obtain ⟨p₀, i₀, h₀, h₀', h₀''⟩ := key0
      obtain ⟨p₁, i₁, h₁, h₁', h₁''⟩ := key1
      let bb : BinaryBicone (𝟙_ C) c.out :=
        { pt := b.pt
          fst := p₀
          snd := p₁
          inl := i₀
          inr := i₁
          inl_fst := h₀
          inl_snd := by
            have : i₀ ≫ p₁ = (i₀ ≫ b.π a₁) ≫ b.ι a₁ ≫ p₁ := by
              rw [Category.assoc, ← Category.assoc (b.π a₁), ← h₁', Category.assoc, h₁,
                Category.comp_id]
            rw [this, h₀'' a₁ (Ne.symm ha01), zero_comp]
          inr_fst := by
            have : i₁ ≫ p₀ = (i₁ ≫ b.π a₀) ≫ b.ι a₀ ≫ p₀ := by
              rw [Category.assoc, ← Category.assoc (b.π a₀), ← h₀', Category.assoc, h₀,
                Category.comp_id]
            rw [this, h₁'' a₀ ha01, zero_comp]
          inr_snd := h₁ }
      refine ⟨bb, ⟨isBinaryBilimitOfTotal bb ?_⟩, ⟨e⟩⟩
      change p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 b.pt
      rw [h₀', h₁', htot]

end TensorCat
