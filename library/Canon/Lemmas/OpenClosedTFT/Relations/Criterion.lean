/-
A criterion for contractions with connected result.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Contraction
import Canon.Lemmas.OpenClosedTFT.Data.DisjointUnion
import Canon.Lemmas.OpenClosedTFT.Data.Generation
import Canon.Lemmas.OpenClosedTFT.Data.Word
import Canon.Lemmas.OpenClosedTFT.Data.ContractionStep

/-!
# Contractions with connected result

When all components of a datum without windows are linked by the glued pairs and every boundary
cycle meets a piece which remains, the contraction is connected and has no windows, so that it
is determined by the first returns and by the total Euler characteristic.  The hypotheses are
stated with iterates, so that on explicit finite data they can be decided.

## Main definitions

* `OpenClosedTFT.SurfaceDatum.totalChar`: the sum of the Euler characteristics of the components.
* `OpenClosedTFT.SurfaceDatum.numCycles`: the computable number of cycles.

## Main results

* `OpenClosedTFT.SurfaceDatum.cycleCount_univ`: cycles counted by orbits.
* `OpenClosedTFT.SurfaceDatum.isContraction_connected`: the criterion.
* `OpenClosedTFT.SurfaceDatum.isContraction_middle_connected`: the criterion for the gluing of
  two data along their middle pieces.
-/

open Set Equiv Equiv.Perm Function

namespace OpenClosedTFT.SurfaceDatum

/-- The Euler characteristic of all components together. -/
noncomputable def totalChar {γ α : Type} (d : SurfaceDatum.{0, 0, 0} γ α) : ℤ :=
  ∑ᶠ p, d.eulerChar p

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of cycles of a permutation, fixed points included, computed from the orbits. -/
def numCycles (σ : Perm α) : ℕ :=
  (Finset.univ.image fun a => (Finset.range (Fintype.card α + 2)).image fun i => σ^[i] a).card

/-- The computed number of cycles is the cycle count. -/
theorem cycleCount_univ (σ : Perm α) : cycleCount σ univ = numCycles σ := by
  let f : α → Finset α := fun a =>
    (Finset.range (Fintype.card α + 2)).image fun i => σ^[i] a
  have hmem : ∀ a b, b ∈ f a ↔ σ.SameCycle a b := by
    intro a b
    simp only [f, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨i, _, hi⟩ => ⟨i, by rw [zpow_natCast, coe_pow, hi]⟩, fun h => ?_⟩
    obtain ⟨i, -, hi, rfl⟩ := h.exists_pow_eq
    exact ⟨i, Nat.lt_succ_of_le (hi.trans (Nat.succ_le_succ (Finset.card_le_univ _))),
      by rw [coe_pow]⟩
  let F : Quotient (SameCycle.setoid σ) → Finset α := Quotient.lift f fun a b h =>
    Finset.ext fun c => (hmem a c).trans
      (Iff.trans ⟨fun h' => h.symm.trans h', fun h' => SameCycle.trans h h'⟩ (hmem b c).symm)
  have hF : Injective F := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ a =>
      induction q using Quotient.inductionOn with
      | _ b =>
        intro h
        refine Quotient.sound (SameCycle.symm ((hmem b a).1 ?_))
        exact (show f a = f b from h) ▸ (hmem a a).2 (SameCycle.refl _ _)
  rw [cycleCount, ← ncard_image_of_injective _ hF, image_image,
    show (fun a => F (Quotient.mk _ a)) = f from rfl, ← Finset.coe_univ, ← Finset.coe_image,
    ncard_coe_finset]
  rfl

end Count

section TotalChar

variable {γ γ' α α' : Type}

/-- The total Euler characteristic of a connected datum. -/
theorem totalChar_connected [Finite γ] (σ : Perm α) (w g : ℕ) :
    (connected γ σ w g).totalChar =
      2 - 2 * (g : ℤ) - (Nat.card γ + w + cycleCount σ univ : ℕ) := by
  rw [totalChar, finsum_eq_single _ () (fun _ h => absurd rfl h)]
  simp only [eulerChar, boundaryCount]
  rw [show (fun _ : γ => ()) ⁻¹' {()} = univ from eq_univ_of_forall fun _ => rfl,
    show (fun _ : α => ()) ⁻¹' {()} = univ from eq_univ_of_forall fun _ => rfl, ncard_univ]

/-- The total Euler characteristic of a disjoint union. -/
theorem totalChar_disjointUnion [Finite α] [Finite α'] (d : SurfaceDatum.{0, 0, 0} γ α)
    (e : SurfaceDatum.{0, 0, 0} γ' α') :
    (d.disjointUnion e).totalChar = d.totalChar + e.totalChar := by
  let := Fintype.ofFinite d.Comp
  let := Fintype.ofFinite e.Comp
  let : Fintype (d.disjointUnion e).Comp := inferInstanceAs (Fintype (d.Comp ⊕ e.Comp))
  simp only [totalChar, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_sum_type _).trans ?_
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => eulerChar_disjointUnion_inl d e p)
    (Finset.sum_congr rfl fun p _ => eulerChar_disjointUnion_inr d e p)

/-- Renaming keeps the total Euler characteristic. -/
theorem totalChar_relabel [Finite α] (d : SurfaceDatum.{0, 0, 0} γ α) (ec : γ ≃ γ')
    (ea : α ≃ α') : (d.relabel ec ea).totalChar = d.totalChar :=
  finsum_congr fun p => eulerChar_relabel (d := d) ec.symm ea.symm p

/-- A cylinder has Euler characteristic one for every interval and zero for every circle. -/
theorem totalChar_cylinderDatum [Finite γ] [Finite α] (ec : γ ≃ γ') (ea : α ≃ α') :
    (cylinderDatum ec ea).totalChar = Nat.card α := by
  let := Fintype.ofFinite γ
  let := Fintype.ofFinite α
  let : Fintype (cylinderDatum ec ea).Comp := inferInstanceAs (Fintype (γ ⊕ α))
  rw [totalChar, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_sum_type _).trans ?_
  have hc : ∀ c, (cylinderDatum ec ea).eulerChar (Sum.inl c) = 0 := by
    intro c
    have h₁ : (Sum.elim Sum.inl (Sum.inl ∘ ec.symm) : γ ⊕ γ' → γ ⊕ α) ⁻¹' {Sum.inl c} =
        {Sum.inl c, Sum.inr (ec c)} := by
      ext (x | x) <;> simp [symm_apply_eq]
    have h₂ : (Sum.elim Sum.inr (Sum.inr ∘ ea.symm) : α ⊕ α' → γ ⊕ α) ⁻¹' {Sum.inl c} = ∅ := by
      ext (x | x) <;> simp
    change (2 : ℤ) - 2 * ((0 : ℕ) : ℤ) -
      (((Sum.elim Sum.inl (Sum.inl ∘ ec.symm) : γ ⊕ γ' → γ ⊕ α) ⁻¹' {Sum.inl c}).ncard + 0 +
        cycleCount (cylinderDatum ec ea).succ
          ((Sum.elim Sum.inr (Sum.inr ∘ ea.symm) : α ⊕ α' → γ ⊕ α) ⁻¹' {Sum.inl c}) : ℕ) = 0
    rw [h₁, h₂, ncard_pair Sum.inl_ne_inr, cycleCount, image_empty, ncard_empty]
    norm_num
  have ha : ∀ a, (cylinderDatum ec ea).eulerChar (Sum.inr a) = 1 := by
    intro a
    have h₁ : (Sum.elim Sum.inl (Sum.inl ∘ ec.symm) : γ ⊕ γ' → γ ⊕ α) ⁻¹' {Sum.inr a} = ∅ := by
      ext (x | x) <;> simp
    have h₂ : (Sum.elim Sum.inr (Sum.inr ∘ ea.symm) : α ⊕ α' → γ ⊕ α) ⁻¹' {Sum.inr a} =
        {Sum.inl a, Sum.inr (ea a)} := by
      ext (x | x) <;> simp [symm_apply_eq]
    have h₃ : cycleCount (cylinderDatum ec ea).succ {Sum.inl a, Sum.inr (ea a)} = 1 := by
      rw [cycleCount, image_pair, ncard_eq_one]
      refine ⟨Quotient.mk _ (Sum.inl a), ?_⟩
      rw [show Quotient.mk (SameCycle.setoid (cylinderDatum ec ea).succ) (Sum.inr (ea a)) =
        Quotient.mk _ (Sum.inl a) from
          Quotient.sound (SameCycle.symm ⟨1, by simp [cylinderDatum]⟩)]
      exact Set.pair_eq_singleton _
    change (2 : ℤ) - 2 * ((0 : ℕ) : ℤ) -
      (((Sum.elim Sum.inl (Sum.inl ∘ ec.symm) : γ ⊕ γ' → γ ⊕ α) ⁻¹' {Sum.inr a}).ncard + 0 +
        cycleCount (cylinderDatum ec ea).succ
          ((Sum.elim Sum.inr (Sum.inr ∘ ea.symm) : α ⊕ α' → γ ⊕ α) ⁻¹' {Sum.inr a}) : ℕ) = 1
    rw [h₁, h₂, h₃, ncard_empty]
    norm_num
  simp [hc, ha, Nat.card_eq_fintype_card]

end TotalChar

section Criterion

variable {γ γ' α α' : Type} {d : SurfaceDatum.{0, 0, 0} γ α} {gc : Perm γ}
  {ga : Perm α} {ic : γ' → γ} {ia : α' → α}

/-- **Contractions with connected result.** -/
theorem isContraction_connected (hgc : Involutive gc) (hga : Involutive ga) (hic : Injective ic)
    (hia : Injective ia) (hrc : range ic = {c | gc c = c}) (hra : range ia = {a | ga a = a})
    (σ : Perm α') (N g : ℕ)
    (hret : ∀ a, ∃ k < N, (⇑(d.succ * ga))^[k + 1] (ia a) = ia (σ a) ∧
      ∀ j < k, ∀ b, (⇑(d.succ * ga))^[j + 1] (ia a) ≠ ia b)
    (hmeet : ∀ a, ∃ k < N, ga ((⇑(d.succ * ga))^[k] a) = (⇑(d.succ * ga))^[k] a)
    (hne : Nonempty d.Comp) (hconn : ∀ x y, Relation.EqvGen (d.glueRel gc ga) x y)
    (hw : ∀ x, d.windows x = 0)
    (hχ : 2 * (connected γ' σ 0 g).totalChar + ({a | ga a ≠ a}.ncard : ℤ) = 2 * d.totalChar) :
    d.IsContraction (connected γ' σ 0 g) gc ga ic ia where
  involutive_circles := hgc
  involutive_intervals := hga
  injective_circles := hic
  injective_intervals := hia
  range_circles := hrc
  range_intervals := hra
  isFirstReturn a := by
    obtain ⟨k, -, hk, hlt⟩ := hret a
    refine ⟨k + 1, k.succ_pos, by rw [coe_pow]; exact hk, fun j hj hj' => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [coe_pow]
    rintro ⟨b, hb⟩
    exact hlt i (by omega) b hb.symm
  exists_merge := by
    refine ⟨fun _ => (), fun _ => hne.elim fun x => ⟨x, rfl⟩, fun _ => rfl, fun _ => rfl,
      fun x y => iff_of_true rfl (hconn x y), fun p => ?_⟩
    have hpre : (fun _ : d.Comp => ()) ⁻¹' {p} = univ := eq_univ_of_forall fun _ => rfl
    constructor
    · have hS : {a | () = p ∧ ∀ b, (d.succ * ga).SameCycle a b → ga b ≠ b} = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => ?_
        obtain ⟨k, -, hk⟩ := hmeet a
        exact ha.2 _ ⟨k, by rw [zpow_natCast, coe_pow]⟩ hk
      rw [hpre, finsum_mem_univ, finsum_eq_zero_of_forall_eq_zero hw, hS, cycleCount, image_empty,
        ncard_empty]
    · rw [hpre, finsum_mem_univ]
      have : (connected γ' σ 0 g).totalChar = (connected γ' σ 0 g).eulerChar p :=
        finsum_eq_single _ p (fun _ h => absurd rfl h)
      rw [← this]
      simpa [totalChar] using hχ

end Criterion

section Middle

variable {C₁ C₂ C₃ I₁ I₂ I₃ : Type} [Finite I₁] [Finite I₂] [Finite I₃]
  {d : SurfaceDatum.{0, 0, 0} (C₁ ⊕ C₂) (I₁ ⊕ I₂)}
  {e : SurfaceDatum.{0, 0, 0} (C₂ ⊕ C₃) (I₂ ⊕ I₃)}

/-- The successor followed by the exchange of the middle intervals. -/
abbrev middleStep (d : SurfaceDatum.{0, 0, 0} (C₁ ⊕ C₂) (I₁ ⊕ I₂))
    (e : SurfaceDatum.{0, 0, 0} (C₂ ⊕ C₃) (I₂ ⊕ I₃)) :
    (I₁ ⊕ I₂) ⊕ (I₂ ⊕ I₃) → (I₁ ⊕ I₂) ⊕ (I₂ ⊕ I₃) :=
  ⇑((d.disjointUnion e).succ * middleSwap I₁ I₂ I₃)

/-- Two data are linked when all their components are joined through the middle pieces. -/
def IsLinked (d : SurfaceDatum.{0, 0, 0} (C₁ ⊕ C₂) (I₁ ⊕ I₂))
    (e : SurfaceDatum.{0, 0, 0} (C₂ ⊕ C₃) (I₂ ⊕ I₃)) : Prop :=
  ∀ x y, Relation.EqvGen
    ((d.disjointUnion e).glueRel (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃)) x y

omit [Finite I₁] [Finite I₂] [Finite I₃] in
/-- The components of a middle circle are joined. -/
theorem eqvGen_circle (b : C₂) : Relation.EqvGen
    ((d.disjointUnion e).glueRel (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃))
    (Sum.inl (d.circ (Sum.inr b))) (Sum.inr (e.circ (Sum.inl b))) :=
  .rel _ _ (Or.inl ⟨Sum.inl (Sum.inr b), rfl, rfl⟩)

omit [Finite I₁] [Finite I₂] [Finite I₃] in
/-- The components of a middle interval are joined. -/
theorem eqvGen_interval (b : I₂) : Relation.EqvGen
    ((d.disjointUnion e).glueRel (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃))
    (Sum.inl (d.intv (Sum.inr b))) (Sum.inr (e.intv (Sum.inl b))) :=
  .rel _ _ (Or.inr ⟨Sum.inl (Sum.inr b), rfl, rfl⟩)

omit [Finite I₁] [Finite I₂] [Finite I₃] in
/-- A connected second datum which every component of the first one meets links them. -/
theorem isLinked_of_subsingleton_right [Subsingleton e.Comp] (p : e.Comp)
    (h : ∀ x, (∃ b, d.circ (Sum.inr b) = x) ∨ ∃ b, d.intv (Sum.inr b) = x) : IsLinked d e := by
  have key : ∀ z, Relation.EqvGen
      ((d.disjointUnion e).glueRel (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃)) z
      (Sum.inr p) := by
    rintro (x | y)
    · rcases h x with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Subsingleton.elim (e.circ (Sum.inl b)) p ▸ eqvGen_circle b
      · exact Subsingleton.elim (e.intv (Sum.inl b)) p ▸ eqvGen_interval b
    · exact Subsingleton.elim y p ▸ .refl _
  exact fun x y => .trans _ _ _ (key x) (.symm _ _ (key y))

omit [Finite I₁] [Finite I₂] [Finite I₃] in
/-- A connected first datum which every component of the second one meets links them. -/
theorem isLinked_of_subsingleton_left [Subsingleton d.Comp] (p : d.Comp)
    (h : ∀ x, (∃ b, e.circ (Sum.inl b) = x) ∨ ∃ b, e.intv (Sum.inl b) = x) : IsLinked d e := by
  have key : ∀ z, Relation.EqvGen
      ((d.disjointUnion e).glueRel (middleSwap C₁ C₂ C₃) (middleSwap I₁ I₂ I₃))
      (Sum.inl p) z := by
    rintro (y | x)
    · exact Subsingleton.elim y p ▸ .refl _
    · rcases h x with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact Subsingleton.elim (d.circ (Sum.inr b)) p ▸ eqvGen_circle b
      · exact Subsingleton.elim (d.intv (Sum.inr b)) p ▸ eqvGen_interval b
  exact fun x y => .trans _ _ _ (.symm _ _ (key x)) (key y)

/-- **Linked data glued along their middle pieces.**  The Euler characteristics add, less one for
every middle interval. -/
theorem isContraction_middle_connected (hlink : IsLinked d e) (hne : Nonempty d.Comp)
    (hd : ∀ x, d.windows x = 0) (he : ∀ x, e.windows x = 0) (σ : Perm (I₁ ⊕ I₃)) (N g : ℕ)
    (hret : ∀ a, ∃ k < N, (middleStep d e)^[k + 1] (Sum.map Sum.inl Sum.inr a) =
        Sum.map Sum.inl Sum.inr (σ a) ∧
      ∀ j < k, ∀ b, (middleStep d e)^[j + 1] (Sum.map Sum.inl Sum.inr a) ≠
        Sum.map Sum.inl Sum.inr b)
    (hmeet : ∀ a, ∃ k < N,
      middleSwap I₁ I₂ I₃ ((middleStep d e)^[k] a) = (middleStep d e)^[k] a)
    (hχ : (connected (C₁ ⊕ C₃) σ 0 g).totalChar + (Nat.card I₂ : ℤ) =
      d.totalChar + e.totalChar) :
    (d.disjointUnion e).IsContraction (connected (C₁ ⊕ C₃) σ 0 g) (middleSwap C₁ C₂ C₃)
      (middleSwap I₁ I₂ I₃) (Sum.map Sum.inl Sum.inr) (Sum.map Sum.inl Sum.inr) := by
  refine isContraction_connected involutive_middleSwap involutive_middleSwap
    (Sum.inl_injective.sumMap Sum.inr_injective) (Sum.inl_injective.sumMap Sum.inr_injective)
    (Set.ext fun x => (middleSwap_eq_self_iff x).symm)
    (Set.ext fun x => (middleSwap_eq_self_iff x).symm) σ N g hret hmeet
    (hne.map Sum.inl) hlink (Sum.forall.2 ⟨hd, he⟩) ?_
  have hmoved : {a | middleSwap I₁ I₂ I₃ a ≠ a} =
      range (Sum.map Sum.inr Sum.inl : I₂ ⊕ I₂ → (I₁ ⊕ I₂) ⊕ (I₂ ⊕ I₃)) := by
    ext ((a | b) | (b | c)) <;> simp [middleSwap]
  rw [hmoved, ncard_range_of_injective (Sum.inr_injective.sumMap Sum.inl_injective),
    Nat.card_sum, totalChar_disjointUnion, ← hχ]
  push_cast
  ring

end Middle

end OpenClosedTFT.SurfaceDatum
