/-
A disc side without marked circles has at most one branching vertex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Branching in a disc side

Let the pattern have no loose ends and let a side of a surface crossing it at most three times
contain no marked circle. Then the marked edges inside the side are fewer than their vertices, the
edges leaving it are at most the crossings, and at every vertex two edges meet at least. So at
most one vertex branches, and an open disc is a trivial side.

## Main results

* `PatternedComplex.Pattern.IsColouring.isTrivialSide_of_no_circle`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function

variable {C : PatternedComplex} {P : C.Pattern} {col : Place P.count → Bool}

/-- The marked edges of a side leaving the disc are at most the crossings. -/
theorem IsColouring.card_leaving_le (hcol : P.IsColouring col) (hsep : C.HasSeparateCaps) :
    Nat.card {d // P.IsMarkedTail col d ∧ P.count d ≠ 0} ≤ P.crossings := by
  classical
  let M : Finset (Fin C.size) := {d | P.IsMarkedTail col d}
  have hmem : ∀ {d}, d ∈ M ↔ P.IsMarkedTail col d := fun {d} => by simp [M]
  let K : Finset (Fin C.size) := M.filter fun d => ¬ P.count d = 0
  suffices hleave : K.card ≤ P.crossings by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine le_trans (le_of_eq (congrArg Finset.card (Finset.ext fun d => ?_))) hleave
    simp [K, M]
  have h2 := P.two_mul_crossings
  let ind : Fin C.size → ℕ := fun d => if d ∈ K then 1 else 0
  have hK : K.card = ∑ d with C.mark d ∧ C.kind d = .lake, ind d := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine congrArg Finset.card (Finset.ext fun d => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨(hmem.1 (Finset.mem_filter.1 h).1).1,
      (hmem.1 (Finset.mem_filter.1 h).1).2.1⟩, h⟩, And.right⟩
  have hclosed : ∀ d, C.mark d = true ∧ C.kind d = .lake →
      C.mark (C.boundaryMate d) = true ∧ C.kind (C.boundaryMate d) = .lake := fun d hd =>
    ⟨(mark_boundaryMate d).trans hd.1, hsep d hd.2⟩
  have hK' : ∑ d with C.mark d ∧ C.kind d = .lake, ind (C.boundaryMate d) = K.card := by
    rw [hK]
    refine Finset.sum_equiv C.boundaryMate (fun d => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hclosed d, fun h => by simpa [boundaryMate_boundaryMate] using hclosed _ h⟩
  have hle : ∑ d with C.mark d ∧ C.kind d = .lake, (ind d + ind (C.boundaryMate d)) ≤
      ∑ d with C.mark d ∧ C.kind d = .lake, P.count d := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hdk := (Finset.mem_filter.1 hd).2.2
    have hmk : ∀ {e}, e ∈ K → P.count e ≠ 0 ∧ col ⟨e, 0⟩ = true := fun h =>
      ⟨(Finset.mem_filter.1 h).2, (hmem.1 (Finset.mem_filter.1 h).1).2.2⟩
    by_cases hboth : d ∈ K ∧ C.boundaryMate d ∈ K
    · suffices 2 ≤ P.count d by simp only [ind, if_pos hboth.1, if_pos hboth.2]; omega
      have hd0 := (hmk hboth.1).1
      by_contra hlt
      have hc1 : P.count d = 1 := by omega
      let p : Point P.count := ⟨d, ⟨0, by omega⟩⟩
      have hp := hcol.point p hdk
      have e1 : p.place = P.mateGap ⟨C.boundaryMate d, 0⟩ :=
        Place.ext_val (boundaryMate_boundaryMate d).symm
          (by simp [val_mateGap, P.count_boundaryMate, hc1, Point.place, p])
      rw [e1, hcol.apply_mateGap (hsep d hdk), (hmk hboth.2).2,
        show P.gapBefore p = ⟨d, 0⟩ from rfl, (hmk hboth.1).2] at hp
      exact absurd hp (by decide)
    · simp only [ind]
      split_ifs with ha hb' hb'
      · exact absurd ⟨ha, hb'⟩ hboth
      · have := (hmk ha).1
        omega
      · have := (hmk hb').1
        rw [P.count_boundaryMate] at this
        omega
      · exact Nat.zero_le _
  rw [Finset.sum_add_distrib, ← hK, hK', ← h2] at hle
  omega

open scoped Classical in
/-- In the pattern two marked tails meet at every vertex, and three at each of two branches. -/
private theorem IsColouring.two_mul_card_vertices_add_two_le (hcol : P.IsColouring col)
    (hsep : C.HasSeparateCaps) (hM : C.HasClosedMarks) {b₁ b₂ : Fin C.size}
    (h₁ : P.IsBranch col b₁) (h₂ : P.IsBranch col b₂) (hne : ¬ C.vertexSetoid b₁ b₂) :
    2 * (({d | P.IsMarkedTail col d} : Finset (Fin C.size)).image
        fun d => (⟦d⟧ : Quotient C.vertexSetoid)).card + 2 ≤
      ({d | P.IsMarkedTail col d} : Finset (Fin C.size)).card := by
  let mk : Fin C.size → Quotient C.vertexSetoid := fun d => ⟦d⟧
  let M : Finset (Fin C.size) := {d | P.IsMarkedTail col d}
  let V : Finset (Quotient C.vertexSetoid) := M.image mk
  show 2 * V.card + 2 ≤ M.card
  have hmem : ∀ {d}, d ∈ M ↔ P.IsMarkedTail col d := fun {d} => by simp [M]
  have hfib : ∀ d, (M.filter fun e => mk e = mk d).card =
      Nat.card {e // P.IsMarkedTail col e ∧ C.vertexSetoid d e} := fun d => by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
    simp only [Finset.mem_filter, hmem, mk, Quotient.eq]
    exact and_congr_right fun _ => ⟨Setoid.symm' _, Setoid.symm' _⟩
  have hv₁ : mk b₁ ∈ V := Finset.mem_image_of_mem _ (hmem.2 h₁.1)
  have hv₂ : mk b₂ ∈ V := Finset.mem_image_of_mem _ (hmem.2 h₂.1)
  let extra : Quotient C.vertexSetoid → ℕ := fun v =>
    (if v = mk b₁ then 1 else 0) + if v = mk b₂ then 1 else 0
  have hsum : ∑ v ∈ V, extra v = 2 := by
    simp [extra, Finset.sum_add_distrib, Finset.sum_ite_eq', hv₁, hv₂]
  calc 2 * V.card + 2 = ∑ v ∈ V, (2 + extra v) := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ V, (M.filter fun e => mk e = v).card := Finset.sum_le_sum fun v hv => ?_
    _ = M.card := (Finset.card_eq_sum_card_image mk M).symm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hv
  have htwo : 2 ≤ (M.filter fun e => mk e = mk d).card := by
    obtain ⟨hdm, hdk, hdc⟩ := hmem.1 hd
    obtain ⟨e, hed, ⟨hem, hek⟩, hde⟩ := hM d ⟨hdm, hdk⟩
    obtain ⟨-, hec, hv'⟩ := hcol.colour_eq_of_sameCycle hsep hdk hde
    refine Finset.one_lt_card.2 ⟨d, by simp [hd], e, ?_, hed.symm⟩
    simp only [Finset.mem_filter, hmem]
    exact ⟨⟨hem, hek, hec.trans hdc⟩, (Quotient.sound hv').symm⟩
  have hthree : ∀ {b}, P.IsBranch col b → mk d = mk b →
      3 ≤ (M.filter fun e => mk e = mk d).card := fun {b} hb e => by
    rw [e, hfib]
    exact hb.2
  by_cases hd₁ : mk d = mk b₁
  · have := hthree h₁ hd₁
    have hd₂ : mk d ≠ mk b₂ := fun e => hne (Quotient.exact (hd₁.symm.trans e))
    simp only [extra, if_pos hd₁, if_neg hd₂]
    omega
  · by_cases hd₂ : mk d = mk b₂
    · have := hthree h₂ hd₂
      simp only [extra, if_neg hd₁, if_pos hd₂]
      omega
    · simp only [extra, if_neg hd₁, if_neg hd₂]
      omega

open scoped Classical in
/-- Without marked circles the marked edges inside a side are fewer than their vertices. -/
private theorem IsColouring.card_inner_add_two_le (hcol : P.IsColouring col)
    (hsep : C.HasSeparateCaps) {b₁ : Fin C.size} (hb₀ : P.IsMarkedTail col b₁)
    (hno : ∀ A : Set (Fin C.size),
      (∀ d ∈ A, P.IsMarkedTail col d ∧ P.count d = 0 ∧
        ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
      (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) → A = ∅) :
    2 + (({d | P.IsMarkedTail col d} : Finset (Fin C.size)).filter fun d => P.count d = 0).card ≤
      2 * (({d | P.IsMarkedTail col d} : Finset (Fin C.size)).image
        fun d => (⟦d⟧ : Quotient C.vertexSetoid)).card := by
  let mk : Fin C.size → Quotient C.vertexSetoid := fun d => ⟦d⟧
  let M : Finset (Fin C.size) := {d | P.IsMarkedTail col d}
  let V : Finset (Quotient C.vertexSetoid) := M.image mk
  let M₀ : Finset (Fin C.size) := M.filter fun d => P.count d = 0
  show 2 + M₀.card ≤ 2 * V.card
  have hmem : ∀ {d}, d ∈ M ↔ P.IsMarkedTail col d := fun {d} => by simp [M]
  have hmate : ∀ d ∈ M₀, C.boundaryMate d ∈ M₀ := fun d hd => by
    obtain ⟨hd, h0⟩ := Finset.mem_filter.1 hd
    obtain ⟨hdm, hdk, hdc⟩ := hmem.1 hd
    refine Finset.mem_filter.2
      ⟨hmem.2 ⟨(mark_boundaryMate d).trans hdm, hsep d hdk, ?_⟩,
        by rw [P.count_boundaryMate, h0]⟩
    rw [← hdc, ← hcol.apply_mateGap (x := ⟨d, 0⟩) hdk]
    exact congrArg col (Place.ext_val rfl (by simp [val_mateGap, h0]))
  let b : Perm {d // d ∈ M₀} := Involutive.toPerm
    (fun d => ⟨C.boundaryMate d.1, hmate d.1 d.2⟩)
    fun d => Subtype.ext (boundaryMate_boundaryMate _)
  have hb : ∀ x, b (b x) = x := fun x => Subtype.ext (boundaryMate_boundaryMate _)
  have hbne : ∀ x, b x ≠ x := fun x e => boundaryMate_ne
    (by rw [(hmem.1 (Finset.mem_filter.1 x.2).1).2.1]; decide) (congrArg Subtype.val e)
  let E := Quotient (Perm.SameCycle.setoid b)
  let edge : {d // d ∈ M₀} → E := Quotient.mk _
  have hedge : ∀ x, edge (b x) = edge x := fun x =>
    Quotient.sound (Perm.SameCycle.symm ⟨1, by simp⟩)
  let v₀ : V := ⟨mk b₁, Finset.mem_image_of_mem _ (hmem.2 hb₀)⟩
  let δ : ((E → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
    { toFun := fun g v => (∑ x with mk x.1 = v.1, g.1 (edge x)) + if v = v₀ then g.2 else 0
      map_add' := fun g h => funext fun v => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
        split_ifs <;> abel
      map_smul' := fun r g => funext fun v => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum, mul_add, mul_ite, mul_zero] }
  have hinj : Injective δ := (injective_iff_map_eq_zero δ).2 fun g hg => by
    have htotal : ∑ v : V, ∑ x with mk x.1 = v.1, g.1 (edge x) = 0 := by
      let gv : {d // d ∈ M₀} → V := fun x =>
        ⟨mk x.1, Finset.mem_image_of_mem _ (Finset.mem_filter.1 x.2).1⟩
      have := Finset.sum_fiberwise Finset.univ gv fun x => g.1 (edge x)
      simp only [gv, Subtype.ext_iff] at this
      rw [this]
      exact Finset.sum_involution (fun x _ => b x)
        (fun x _ => by rw [hedge, CharTwo.add_self_eq_zero]) (fun x _ _ => hbne x)
        (fun _ _ => Finset.mem_univ _) fun x _ => hb x
    have hc : g.2 = 0 := by
      have h : ∑ v : V, δ g v = 0 := Finset.sum_eq_zero fun v _ => congrFun hg v
      simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib, htotal, zero_add,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    let A : Set (Fin C.size) := {d | ∃ h : d ∈ M₀, g.1 (edge ⟨d, h⟩) = 1}
    have hA : A = ∅ := by
      refine hno A (fun d ⟨hd, hg1⟩ => ?_) fun d ⟨hd, hg1⟩ => ?_
      · obtain ⟨hdM, h0⟩ := Finset.mem_filter.1 hd
        have hd' := hmem.1 hdM
        refine ⟨hd', h0, C.boundaryMate d,
          ⟨hmate d hd, (congrArg g.1 (hedge ⟨d, hd⟩)).trans hg1⟩,
          boundaryMate_ne (by rw [hd'.2.1]; decide), ?_⟩
        refine (P.gapSetoid_iff_mateGap (by rw [hd'.2.1]; decide)
          (kind_boundaryMate_ne (by rw [hd'.2.1]; decide))).2 (Or.inr ?_)
        exact Place.ext_val rfl (by simp [val_mateGap, h0])
      · have hv : mk d ∈ V := Finset.mem_image_of_mem _ (Finset.mem_filter.1 hd).1
        have h := congrFun hg ⟨mk d, hv⟩
        simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, hc, ite_self, add_zero,
          Pi.zero_apply] at h
        have hval : ∀ t : ZMod 2, t = if t = 1 then 1 else 0 := by decide
        rw [Finset.sum_congr rfl fun x _ => hval _, Finset.sum_boole,
          ZMod.natCast_eq_zero_iff_even, ← Nat.card_eq_finsetCard] at h
        convert h using 1
        refine Nat.card_congr (Equiv.ofBijective
          (fun e : {e // e ∈ A ∧ C.vertexSetoid d e} =>
            (⟨⟨e.1, e.2.1.1⟩, ?_⟩ : {x // x ∈ _})) ⟨fun e e' h => ?_, fun x => ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(Quotient.sound e.2.2).symm, e.2.1.2⟩
        · exact Subtype.ext (congrArg (fun x => x.1.1) h)
        · have hx := x.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨⟨x.1.1, ⟨x.1.2, hx.2⟩, Setoid.symm' _ (Quotient.exact hx.1)⟩, rfl⟩
    refine Prod.ext (funext fun q => ?_) hc
    induction q using Quotient.inductionOn with
    | _ x =>
      have hz : ∀ t : ZMod 2, t ≠ 1 → t = 0 := by decide
      exact hz _ fun h1 => Set.eq_empty_iff_forall_notMem.1 hA x.1 ⟨x.2, h1⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← Nat.card_eq_fintype_card] at hle
  have h2 := two_mul_card_cycles_of_involutive hb hbne
  rw [Nat.card_eq_finsetCard] at h2
  simp only [E] at hle
  omega


/-- **A disc side without marked circles is trivial**, when the pattern has no loose ends and the
surface crosses it at most three times. -/
theorem IsColouring.isTrivialSide_of_no_circle (hcol : P.IsColouring col)
    (hsep : C.HasSeparateCaps) (hM : C.HasClosedMarks) (hcr : P.crossings ≤ 3)
    (hdisc : P.IsDiscSide col)
    (hno : ∀ A : Set (Fin C.size),
      (∀ d ∈ A, P.IsMarkedTail col d ∧ P.count d = 0 ∧
        ∃ e ∈ A, e ≠ d ∧ P.gapSetoid ⟨d, 0⟩ ⟨e, 0⟩) →
      (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) → A = ∅) :
    P.IsTrivialSide col := by
  classical
  refine ⟨hcol, hdisc, fun b₁ b₂ h₁ h₂ => ?_, hno⟩
  by_contra hne
  let M : Finset (Fin C.size) := {d | P.IsMarkedTail col d}
  have hdeg := hcol.two_mul_card_vertices_add_two_le hsep hM h₁ h₂ hne
  have hforest := hcol.card_inner_add_two_le hsep h₁.1 hno
  have hleave : (M.filter fun d => ¬ P.count d = 0).card ≤ P.crossings := by
    refine le_trans (le_of_eq ?_) (hcol.card_leaving_le hsep)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun d => by simp [M])
  have hsplit : (M.filter fun d => P.count d = 0).card +
      (M.filter fun d => ¬ P.count d = 0).card = M.card :=
    Finset.card_filter_add_card_filter_not (fun d => P.count d = 0)
  simp only [M] at hleave hsplit
  omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
