/-
The idempotent of a row in the skein algebra is the symmetriser of the Hecke relation.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose
import Canon.Lemmas.QuiverSeries.RibbonSkein.HeckeObject
import Canon.Lemmas.QuiverSeries.SkeinModel.RibbonTrace

/-!
# The idempotent of a row

For a diagram with one row the element of Aiston and Morton at `x = 1` absorbs every crossing
with the eigenvalue `q`, so it is a multiple of the symmetriser, and the idempotent of the row
acts on a tensor power of a Hecke object as the symmetrising idempotent.

## Main results

* `QuiverSeries.SkeinModel.smul_aistonMortonSum_row`: the idempotent is the symmetriser.
* `QuiverSeries.SkeinModel.repSkein_rowSym`: it acts as `RibbonSkein.symPow`.
* `QuiverSeries.SkeinModel.card_symmetricColour`: the row of `r` cells has `r` cells.
-/

open CategoryTheory MonoidalCategory Braid
open QuiverSeries.RibbonSkein (IsBraidSeq sym symPow AbsorbsLeft)

noncomputable section

namespace QuiverSeries.SkeinModel

universe w v u

variable {K : Type w} [Field K] (q : Kˣ)

/-- The skein algebra at `x = 1`, `s = q`. -/
abbrev skeinAlg (r : ℕ) := Homfly.SkeinAlgebra K ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) r

/-- The generators as units of the skein algebra. -/
def skeinUnit (r i : ℕ) : (skeinAlg q r)ˣ :=
  (Homfly.SkeinAlgebra.ofBraid ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹)).toHomUnits
    (BraidGroup.σNat r i)

/-- The generator is the class of the crossing. -/
theorem val_skeinUnit (r i : ℕ) : (skeinUnit q r i : skeinAlg q r) =
    Homfly.SkeinAlgebra.ofBraid _ _ (BraidGroup.σNat r i) :=
  rfl

/-- The generators satisfy the braid relations. -/
theorem isBraidSeq_skeinUnit (r : ℕ) : IsBraidSeq (skeinUnit q r) r where
  comm i j hij hj := by
    simp only [skeinUnit, ← map_mul]
    rw [(BraidGroup.σNat_rel r).comm i j hij (by omega)]
  braid i hi := by
    simp only [skeinUnit, ← map_mul]
    rw [(BraidGroup.σNat_rel r).braid i (by omega)]

/-- The generators satisfy the Hecke relation. -/
theorem skeinUnit_sub (r i : ℕ) (hi : i + 1 < r) :
    (skeinUnit q r i : skeinAlg q r) - (((skeinUnit q r i)⁻¹ : (skeinAlg q r)ˣ) : skeinAlg q r) =
      ((q : K) - (q : K)⁻¹) • 1 := by
  have h := Homfly.SkeinAlgebra.ofBraid_skein ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹)
    (⟨i, by omega⟩ : Fin (r - 1))
  simp only [Units.val_one, inv_one, one_smul] at h
  rw [← h, skeinUnit, BraidGroup.σNat_of_lt (show i < r - 1 by omega)]
  rfl

/-- The symmetrising idempotent of the skein algebra. -/
def rowSym (r : ℕ) : skeinAlg q r := sym (skeinUnit q r) (q : K) 0 r

variable (hp : ∀ n, 0 < n → ((q : K) ^ 2) ^ n ≠ 1)
include hp

/-- The symmetriser is idempotent. -/
theorem rowSym_mul_self (r : ℕ) : rowSym q r * rowSym q r = rowSym q r :=
  (RibbonSkein.absorbsRight_sym hp q.ne_zero (isBraidSeq_skeinUnit q r) (skeinUnit_sub q r)
    (s := 0) (n := r) (by omega)).mul_sym hp le_rfl le_rfl

/-- A product with the symmetriser is a multiple of it. -/
theorem exists_rowSym_mul_eq (r : ℕ) (u : MonoidAlgebra K (BraidGroup r)) :
    ∃ c : K, rowSym q r * Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) r u =
      c • rowSym q r := by
  have hbr : ∀ β : BraidGroup r, ∃ c : K, c ≠ 0 ∧
      rowSym q r * Homfly.SkeinAlgebra.ofBraid _ _ β = c • rowSym q r := fun β => by
    induction β using BraidGroup.induction_σ with
    | one => exact ⟨1, one_ne_zero, by rw [map_one, mul_one, one_smul]⟩
    | gen i =>
      refine ⟨q, q.ne_zero, ?_⟩
      have h := RibbonSkein.absorbsRight_sym hp q.ne_zero (isBraidSeq_skeinUnit q r)
        (skeinUnit_sub q r) (s := 0) (n := r) (by omega) i.val (Nat.zero_le _)
        (by have := i.isLt; omega)
      rwa [val_skeinUnit, BraidGroup.σNat_of_lt i.isLt] at h
    | mul x y hx hy =>
      obtain ⟨c, hc, hx⟩ := hx
      obtain ⟨d, hd, hy⟩ := hy
      exact ⟨c * d, mul_ne_zero hc hd,
        by rw [map_mul, ← mul_assoc, hx, smul_mul_assoc, hy, smul_smul]⟩
    | inv x hx =>
      obtain ⟨c, hc, hx⟩ := hx
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      calc rowSym q r * Homfly.SkeinAlgebra.ofBraid _ _ x⁻¹
          = c⁻¹ • ((c • rowSym q r) * Homfly.SkeinAlgebra.ofBraid _ _ x⁻¹) := by
            rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = _ := by rw [← hx, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  induction u using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, mul_zero, zero_smul]⟩
  | add a b ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨d, hb⟩ := hb
    exact ⟨c + d, by rw [map_add, mul_add, ha, hb, add_smul]⟩
  | single β t =>
    obtain ⟨c, -, hc⟩ := hbr β
    exact ⟨t * c, by rw [Homfly.braidSkeinClass_single, mul_smul_comm, hc, smul_smul]⟩

omit hp

/-- The element of a diagram with one row is the sum over all permutations. -/
theorem aistonMortonSum_of_oneRow {R : Type*} [CommRing R] (x s : Rˣ) {μ : YoungDiagram}
    (hμ : ∀ p ∈ μ, p.1 = 0) :
    Homfly.aistonMortonSum x s μ =
      Homfly.rowSum ((↑(x⁻¹ * s) : R)) μ (rfl : μ.cells.card = μ.cells.card) := by
  rw [Homfly.aistonMortonSum, Homfly.SymColour.transposeReading_row hμ,
    Homfly.SymColour.rowSum_column hμ, Homfly.SymColour.positivePermBraid_one', inv_one,
    ← MonoidAlgebra.one_def, one_mul, one_mul, one_mul]

include hp in
/-- **The idempotent of a row is the symmetriser.** -/
theorem smul_aistonMortonSum_row {μ : YoungDiagram} (hμ : ∀ p ∈ μ, p.1 = 0) {α : K}
    (hA : Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) _
      (Homfly.aistonMortonSum 1 q μ) ≠ 0)
    (hα : Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) _
          (Homfly.aistonMortonSum 1 q μ) *
        Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) _
          (Homfly.aistonMortonSum 1 q μ) =
      α • Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) _
          (Homfly.aistonMortonSum 1 q μ)) :
    α⁻¹ • Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) _
        (Homfly.aistonMortonSum 1 q μ) = rowSym q μ.cells.card := by
  set A := Homfly.braidSkeinClass ((1 : Kˣ) : K)⁻¹ ((q : K) - (q : K)⁻¹) _
    (Homfly.aistonMortonSum 1 q μ) with hAdef
  have hE : rowSym q μ.cells.card * A = A := by
    rcases Nat.eq_zero_or_pos μ.cells.card with h0 | hpos
    · have : ∀ (n : ℕ), n = 0 → sym (skeinUnit q μ.cells.card) (q : K) 0 n = 1 := by
        rintro n rfl; rfl
      rw [rowSym, this _ h0, one_mul]
    obtain ⟨m, hm⟩ : ∃ m, μ.cells.card = m + 1 := ⟨μ.cells.card - 1, by omega⟩
    refine AbsorbsLeft.sym_mul hp q.ne_zero (isBraidSeq_skeinUnit q _) (skeinUnit_sub q _)
      (s := 0) (t := μ.cells.card) (fun i _ hi => ?_) le_rfl (by omega) (by omega)
    rw [val_skeinUnit, BraidGroup.σNat_of_lt (show i < μ.cells.card - 1 by omega), hAdef,
      aistonMortonSum_of_oneRow 1 q hμ]
    have hz : ((q : K) - (q : K)⁻¹) = (q : K) - ((q⁻¹ : Kˣ) : K) := by
      rw [Units.val_inv_eq_inv_val]
    have key : ∀ (n : ℕ) (hn : μ.cells.card = n) (hi' : i < n - 1),
        Homfly.SkeinAlgebra.ofBraid ((1⁻¹ : Kˣ) : K) ((q : K) - (q : K)⁻¹)
            (BraidGroup.σ (n := n) ⟨i, hi'⟩) *
          Homfly.braidSkeinClass _ _ n (Homfly.rowSum ((↑((1 : Kˣ)⁻¹ * q) : K)) μ hn) =
        (q : K) • Homfly.braidSkeinClass _ _ n
          (Homfly.rowSum ((↑((1 : Kˣ)⁻¹ * q) : K)) μ hn) := by
      intro n hn hi'
      obtain rfl : n = m + 1 := hn.symm.trans hm
      have e1 := Homfly.braidSkeinClass_rowSum (1 : Kˣ) q hz 1 μ hn
      rw [one_mul] at e1
      rw [e1]
      have hcol : (Homfly.readingCell μ hn (Fin.castSucc (⟨i, hi'⟩ : Fin m))).1 =
          (Homfly.readingCell μ hn (Fin.succ (⟨i, hi'⟩ : Fin m))).1 := by
        have h0 : ∀ b, (Homfly.readingCell μ hn b).1 = 0 := fun b => by
          obtain ⟨p, hp', hpb⟩ := Finset.mem_map.1 (μ.readingEquiv hn b).2
          rw [Homfly.readingCell, ← hpb]
          exact hμ p ((YoungDiagram.mem_cells _).1 hp')
        rw [h0, h0]
      have h := congrArg (Homfly.heckeToSkeinHom (1 : Kˣ) q hz (m + 1))
        (Garside.Perm.gen_mul_stabSum (c := (1 : K)) (i := (⟨i, hi'⟩ : Fin m))
          (f := fun a => (Homfly.readingCell μ hn a).1)
          (HeckeAlgebraB.ContentRep.braidRel_genT (q * q))
          (HeckeAlgebraB.ContentRep.genT_mul_self (q * q))
          (show (1 : K) * 1 * ((q * q : Kˣ) : K) = 1 + 1 * (((q * q : Kˣ) : K) - 1) by ring)
          hcol)
      rw [map_mul, map_smul, one_mul, HeckeAlgebraB.ContentRep.genT,
        Homfly.heckeToSkeinHom_T, smul_mul_assoc,
        show ((1 : Kˣ)⁻¹ * q) = q by simp] at h
      exact smul_right_injective _ q.ne_zero
        (h.trans ((congrArg (· • _) (Units.val_mul q q)).trans (mul_smul _ _ _)))
    suffices h : ∀ x0 : K, x0 = ((1⁻¹ : Kˣ) : K) →
        Homfly.SkeinAlgebra.ofBraid x0 ((q : K) - (q : K)⁻¹)
            (BraidGroup.σ (n := μ.cells.card) ⟨i, by omega⟩) *
          Homfly.braidSkeinClass _ _ _ (Homfly.rowSum ((↑((1 : Kˣ)⁻¹ * q) : K)) μ rfl) =
        (q : K) • Homfly.braidSkeinClass _ _ _
          (Homfly.rowSum ((↑((1 : Kˣ)⁻¹ * q) : K)) μ rfl) from
      h _ (Units.val_inv_eq_inv_val 1).symm
    rintro _ rfl
    exact key _ rfl (by omega)
  obtain ⟨P, hP⟩ := exists_rowSym_mul_eq q hp μ.cells.card (Homfly.aistonMortonSum 1 q μ)
  rw [← hAdef, hE] at hP
  have hP0 : P ≠ 0 := fun h => hA (by rw [hP, h, zero_smul])
  have hEE := rowSym_mul_self q hp μ.cells.card
  rw [hP, smul_mul_smul_comm, hEE, smul_smul] at hα
  have hsym : rowSym q μ.cells.card ≠ 0 := fun h => hA (by rw [hP, h, smul_zero])
  have hαP : α = P := (mul_right_cancel₀ hP0 (smul_left_injective K hsym hα)).symm
  rw [hP, hαP, smul_smul, inv_mul_cancel₀ hP0, one_smul]

omit hp

/-- The row of `r` cells has `r` cells. -/
theorem card_symmetricColour (r : ℕ) : (Homfly.symmetricColour r).cells.card = r := by
  have h : (Homfly.symmetricColour r).cells = {0} ×ˢ Finset.range r := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      Homfly.SymColour.rowLen_symmetricColour, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range]
    by_cases hi : i = 0 <;> simp [hi]
  rw [h, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear K C] [MonoidalPreadditive C] [MonoidalLinear K C] {X : C}

/-- **The symmetriser acts as the symmetrising idempotent.** -/
theorem repSkein_rowSym
    (hskein : (β_ X X).hom - (β_ X X).inv = ((q : K) - (q : K)⁻¹) • 𝟙 (X ⊗ X)) (r : ℕ) :
    repSkein hskein r (rowSym q r) = symPow X (q : K) r :=
  RibbonSkein.map_sym (repSkein hskein r) fun i hi => by
    rw [val_skeinUnit, repSkein_ofBraid, RibbonSkein.val_strandUnit, Nat.zero_add,
      BraidGroup.σNat_of_lt (show i < r - 1 by omega), repEnd_σ]

end QuiverSeries.SkeinModel
