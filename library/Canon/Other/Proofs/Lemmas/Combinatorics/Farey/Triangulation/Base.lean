import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Cover
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Descent

/-!
# The Farey tessellation as a triangulation of the model

When each group has finite index and rotates no triangle, the Farey edges form a triangulation
of the model; every other one has a flip that lowers the weight. The deck groups of the darts of
a finite gluing are such groups.

## Main definitions

* `Canon.Farey.Triangulation.base`
* `Canon.Farey.Triangulation.baseDeck`

## Main results

* `Canon.Farey.Triangulation.exists_descending_of_ne_base`
-/

namespace Canon

open FareyCusp

namespace ModularWord

/-- The base triangle is met in the positive order. -/
lemma sbtw_base : sbtw FareyCusp.infty (ofInt 0) (ofInt 1) := by
  rw [sbtw_iff]; simp [turn, FareyCusp.det, FareyCusp.infty, ofInt]

/-- Every Farey edge has a Farey triangle on its left. -/
lemma exists_triangle {a b : FareyCusp} (h : IsEdge a b) :
    ∃ w : ModularWord, w • FareyCusp.infty = a ∧ w • ofInt 0 = b ∧
      sbtw a b (w • ofInt 1) ∧ IsEdge b (w • ofInt 1) ∧ IsEdge (w • ofInt 1) a := by
  obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := existsUnique_smul_eq h
  refine ⟨w, rfl, rfl, (ModularWord.sbtw_smul w).2 sbtw_base, ?_, ?_⟩ <;>
    rw [ModularWord.isEdge_smul] <;>
    simp [IsEdge, FareyCusp.det, FareyCusp.infty, ofInt]

/-- A word rotating a Farey triangle is conjugate to the rotation. -/
lemma exists_eq_conj_rotGen {g : ModularWord} {a b c : FareyCusp} (h : sbtw a b c)
    (hab : IsEdge a b) (hbc : IsEdge b c) (hca : IsEdge c a) (e₁ : g • a = b) (e₂ : g • b = c) :
    ∃ w : ModularWord, g = w * rotGen * w⁻¹ := by
  obtain ⟨w, hw₁, hw₂, hs, hbc', hca'⟩ := exists_triangle hab
  have hc : c = w • ofInt 1 :=
    eq_of_noncrossing (r := IsEdge) (fun _ _ _ _ h h' => h.not_crosses h') h hbc hca.symm hs hbc'
      hca'.symm
  refine ⟨w, eq_mul_inv_iff_mul_eq.2 (eq_of_smul_eq ?_ ?_)⟩
  · rw [mul_smul, mul_smul, hw₁, e₁, rotGen_smul_infty, hw₂]
  · rw [mul_smul, mul_smul, hw₂, e₂, rotGen_smul_zero, hc]

end ModularWord

namespace Farey.Triangulation

variable {I : Type*} [Finite I] {G : I → Subgroup ModularWord}

/-- The Farey edges as a triangulation of the model, for groups of finite index none of which
contains a rotation of a triangle. -/
def base (hfin : ∀ i, (G i).FiniteIndex)
    (hrot : ∀ i, ∀ w : ModularWord, w * ModularWord.rotGen * w⁻¹ ∉ G i) : Triangulation G where
  chord _ := IsEdge
  symm _ _ _ := IsEdge.symm
  ne _ _ _ := IsEdge.ne
  noncrossing _ _ _ _ _ h h' := h.not_crosses h'
  finite_crossing _ a b := finite_setOf_crosses a b
  exists_apex _ _ _ h := by
    obtain ⟨w, -, -, hs, hbc, hca⟩ := ModularWord.exists_triangle h
    exact ⟨_, hs, hbc, hca⟩
  invariant _ g _ _ _ h := (ModularWord.isEdge_smul g).2 h
  finite_orbits := by
    have : ∀ i, Finite (ModularWord ⧸ G i) := fun i => by
      have := hfin i; exact Subgroup.finite_quotient_of_finiteIndex
    refine ⟨Set.range fun p : Σ i, ModularWord ⧸ G i =>
      (p.1, p.2.out⁻¹ • FareyCusp.infty, p.2.out⁻¹ • ofInt 0), Set.finite_range _,
      fun i a b h => ?_⟩
    obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := ModularWord.existsUnique_smul_eq h
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul (G i) w⁻¹
    refine ⟨(x : ModularWord)⁻¹, inv_mem x.2, ⟨i, QuotientGroup.mk w⁻¹⟩, ?_⟩
    simp [hx, mul_smul]
  free i g hg _ _ _ h hab hbc hca e₁ e₂ := by
    obtain ⟨w, rfl⟩ := ModularWord.exists_eq_conj_rotGen h hab hbc hca e₁ e₂
    exact hrot i w hg
  halfTurn _ _ _ _ _ h _ _ := h
  nonempty _ := ⟨FareyCusp.infty, ofInt 0, by simp [IsEdge, det, FareyCusp.infty, ofInt]⟩

/-- The chords of the base triangulation are the Farey edges. -/
@[simp] lemma base_chord (hfin : ∀ i, (G i).FiniteIndex)
    (hrot : ∀ i, ∀ w : ModularWord, w * ModularWord.rotGen * w⁻¹ ∉ G i) (i : I)
    (a b : FareyCusp) : (base hfin hrot).chord i a b ↔ IsEdge a b :=
  Iff.rfl

variable {P : Triangulation G}

omit [Finite I] in
/-- A component all of whose chords are Farey edges has all Farey edges as chords. -/
lemma chord_of_isEdge {i : I} (hall : ∀ a b, P.chord i a b → IsEdge a b) {a b : FareyCusp}
    (h : IsEdge a b) : P.chord i a b := by
  let C : ModularWord → Prop := fun w => P.chord i (w • FareyCusp.infty) (w • ofInt 0)
  have hr : ∀ w, C w → C (w * ModularWord.rotGen) := fun w hw => by
    obtain ⟨c, hc, h₁, h₂⟩ := P.exists_apex _ _ _ hw
    obtain ⟨v, hv₁, hv₂, hs, hbc, hca⟩ := ModularWord.exists_triangle (hall _ _ hw)
    obtain rfl := ModularWord.eq_of_smul_eq hv₁ hv₂
    obtain rfl : c = v • ofInt 1 :=
      eq_of_noncrossing (r := IsEdge) (fun _ _ _ _ h h' => h.not_crosses h') hc (hall _ _ h₁)
        (hall _ _ h₂).symm hs hbc hca.symm
    show P.chord i _ _
    rwa [mul_smul, mul_smul, ModularWord.rotGen_smul_infty, ModularWord.rotGen_smul_zero]
  have hf : ∀ w, C w → C (w * ModularWord.flipGen) := fun w hw => by
    show P.chord i _ _
    rw [mul_smul, mul_smul, ModularWord.flipGen_smul_infty, ModularWord.flipGen_smul_zero]
    exact P.symm _ _ _ hw
  have hC : ∀ v w, C w → C (w * v) := by
    intro v
    refine Monoid.CoprodI.induction_on (motive := fun v : ModularWord => ∀ w, C w → C (w * v))
      v (fun w hw => by simpa using hw) (fun b m => ?_) fun v u hv hu w hw => by
        rw [← mul_assoc]; exact hu _ (hv _ hw)
    have key : ∀ (γ : ModularWord), (∀ w, C w → C (w * γ)) → ∀ (n : ℕ) w, C w → C (w * γ ^ n) := by
      intro γ hγ n
      induction n with
      | zero => intro w hw; simpa using hw
      | succ n ih => intro w hw; rw [pow_succ, ← mul_assoc]; exact hγ _ (ih w hw)
    have hm : ∀ (g : Multiplicative (ZMod (modularOrder b))) (γ : ModularWord),
        Monoid.CoprodI.of (M := fun b => Multiplicative (ZMod (modularOrder b)))
          (Multiplicative.ofAdd (1 : ZMod (modularOrder b))) = γ →
        ∃ n : ℕ, Monoid.CoprodI.of (M := fun b => Multiplicative (ZMod (modularOrder b))) g =
          γ ^ n := by
      intro g γ hγ
      have : NeZero (modularOrder b) := ⟨by cases b <;> simp [modularOrder]⟩
      refine ⟨(Multiplicative.toAdd g).val, ?_⟩
      rw [← hγ, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    cases b with
    | true => obtain ⟨n, hn⟩ := hm m ModularWord.rotGen rfl; rw [hn]; exact key _ hr n
    | false => obtain ⟨n, hn⟩ := hm m ModularWord.flipGen rfl; rw [hn]; exact key _ hf n
  obtain ⟨a₀, b₀, h₀⟩ := P.nonempty i
  obtain ⟨w₀, ⟨rfl, rfl⟩, -⟩ := ModularWord.existsUnique_smul_eq (hall _ _ h₀)
  obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := ModularWord.existsUnique_smul_eq h
  simpa [C] using hC (w₀⁻¹ * w) w₀ h₀

/-- Every triangulation other than the Farey tessellation has a flip that lowers the weight. -/
theorem exists_descending_of_ne_base {hfin : ∀ i, (G i).FiniteIndex}
    {hrot : ∀ i, ∀ w : ModularWord, w * ModularWord.rotGen * w⁻¹ ∉ G i}
    (hP : P ≠ base hfin hrot) :
    ∃ x : P.Dart, P.faceAt x ≠ P.faceAt x.rev ∧ x.delta < 0 := by
  by_contra hn
  refine hP (ext fun i a b => ?_)
  have hall : ∀ i a b, P.chord i a b → IsEdge a b := fun i a b h => by
    by_contra he
    exact hn (exists_descending h he)
  exact ⟨hall i a b, chord_of_isEdge (hall i)⟩

end Farey.Triangulation

namespace TriangleGluing

variable {E F : Type*} (G₀ : TriangleGluing E F)

/-- The deck group of a dart of a finite gluing has finite index. -/
lemma finiteIndex_deck [Finite F] (d : F × Fin 3) : (G₀.deck d).FiniteIndex := by
  have : Finite (ModularWord ⧸ G₀.deck d) := by
    refine Finite.of_injective (fun q => G₀.develop d (Quotient.out q)⁻¹) fun q q' h => ?_
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    have := (G₀.develop_eq_iff).1 h
    rwa [inv_inv] at this
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A deck group contains no rotation of a triangle. -/
lemma conj_rotGen_notMem_deck (d : F × Fin 3) (w : ModularWord) :
    w * ModularWord.rotGen * w⁻¹ ∉ G₀.deck d := by
  rw [← develop_eq_iff, develop_mul, develop_rotGen]
  intro h
  simpa using congrArg Prod.snd h

end TriangleGluing

namespace Farey.Triangulation

/-- The Farey edges as a triangulation of the model of darts of a finite gluing. -/
noncomputable def baseDeck {I E F : Type*} [Finite I] [Finite F] (G₀ : TriangleGluing E F)
    (d : I → F × Fin 3) :
    Triangulation fun i => G₀.deck (d i) :=
  base (fun i => G₀.finiteIndex_deck (d i)) fun i => G₀.conj_rotGen_notMem_deck (d i)

end Farey.Triangulation

end Canon
