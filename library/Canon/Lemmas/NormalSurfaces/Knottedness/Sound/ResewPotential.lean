/-
Potentials on the cells of the complex cut along a pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides
import Mathlib.Tactic.Group

/-!
# Potentials on the pieces of the cells

The curves of a pattern cut the sphere of a cell into pieces that form a tree, as every curve has
two sides.  So values in a group on crossing the discs, inverse from the two sides and one on each
side of a disc, are the changes of a potential on the pieces.

## Main results

* `PatternedComplex.Pattern.exists_piecePotential`: values on the discs have potentials.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- A side label of places as a label of the darts of the cut: one on each of its cells. -/
theorem IsSideLabel.exists_cutLabel {S : Point P.count → Prop} {ℓ : Place P.count → ZMod 2}
    (h : P.IsSideLabel S ℓ) :
    ∃ s : P.CutDart → ZMod 2, (∀ u, s (P.cutNext u) = s u) ∧ (∀ u, s (P.cutFlip u) = s u) ∧
      (∀ q, S q → s (.beside (P.arc q)) = s (.beside q) + 1) ∧
      ∀ q, ¬ S q → s (.beside (P.arc q)) = s (.beside q) := by
  have hbefore : ∀ q, ℓ (P.gapBefore (P.arc q)) = ℓ q.place := fun q => by
    rw [← h.arc, P.arc_arc]
  refine ⟨fun u => match u with
    | .seg x => ℓ x
    | .along p => ℓ (P.gapBefore p)
    | .beside p => ℓ (P.gapBefore p), fun u => ?_, fun u => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases u with x | p | p
    · by_cases hi : x.2.1 < P.count x.1
      · rw [cutNext, dif_pos hi]
        exact congrArg ℓ (Place.ext_val rfl rfl)
      · rw [cutNext, dif_neg hi]
        refine (h.corner x.1).trans (congrArg ℓ (Place.ext_val rfl ?_))
        have := x.2.2
        simp only [Fin.val_last]
        omega
    · exact h.arc p
    · show ℓ (P.gapBefore (P.arc (P.flipPoint p))) = ℓ (P.gapBefore p)
      rw [hbefore, ← h.flip, flipPoint_flipPoint]
  · rcases u with x | p | p
    · show ℓ _ = ℓ x
      by_cases hi : x.2.1 = 0
      · have hx : x = ⟨x.1, 0⟩ := Place.ext_val rfl hi
        have h' := h.flip_tail x.1
        rw [← hx] at h'
        refine Eq.trans (congrArg ℓ ?_) h'
        exact Place.ext_val rfl (by simp [P.count_flip, hi])
      · have := x.2.2
        let q : Point P.count := ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩
        have hx : q.place = x := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hi)
        refine (congrArg ℓ (Place.ext_val (P.fst_flipPoint q).symm ?_)).trans
          ((h.flip q).trans (congrArg ℓ hx))
        simp only [gapBefore, Fin.val_castSucc, val_flipPoint, q]
        omega
    · rfl
    · rfl
  · exact (hbefore q).trans (h.cross q hq)
  · exact (hbefore q).trans (h.pass q hq)

variable (P) in
/-- **Values on the discs have potentials on the pieces**, when the cells are balls. -/
theorem exists_piecePotential (hC : C.IsSpherical) {H : Type*} [Group H]
    (J : Point P.count → H) (harc : ∀ q, J (P.arc q) = (J q)⁻¹)
    (hflip : ∀ q, J (P.flipPoint q) = (J q)⁻¹) :
    ∃ φ : P.CutDart → H, (∀ u, φ (P.cutNext u) = φ u) ∧ (∀ u, φ (P.cutFlip u) = φ u) ∧
      ∀ q, φ (.beside q) = J q * φ (.beside (P.arc q)) := by
  classical
  suffices ∀ T : Finset (Point P.count), (∀ q, P.arc q ∈ T ↔ q ∈ T) →
      (∀ q, P.flipPoint q ∈ T ↔ q ∈ T) →
      ∃ φ : P.CutDart → H, (∀ u, φ (P.cutNext u) = φ u) ∧ (∀ u, φ (P.cutFlip u) = φ u) ∧
        (∀ q ∈ T, φ (.beside q) = J q * φ (.beside (P.arc q))) ∧
        ∀ q ∉ T, φ (.beside q) = φ (.beside (P.arc q)) by
    obtain ⟨φ, h₁, h₂, h₃, -⟩ := this Finset.univ (by simp) (by simp)
    exact ⟨φ, h₁, h₂, fun q => h₃ q (Finset.mem_univ q)⟩
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTa hTf
    rcases T.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
    · exact ⟨fun _ => 1, fun _ => rfl, fun _ => rfl, by simp, fun _ _ => rfl⟩
    let S : Point P.count → Prop := P.SameCurve q₀
    have hSa : ∀ q, S (P.arc q) ↔ S q := fun q =>
      ⟨fun h => h.trans (P.sameCurve_arc q).symm, fun h => h.trans (P.sameCurve_arc q)⟩
    have hSf : ∀ q, S (P.flipPoint q) ↔ S q := fun q =>
      ⟨fun h => h.trans (P.sameCurve_flipPoint q).symm, fun h => h.trans (P.sameCurve_flipPoint q)⟩
    have hsub : T.filter (fun q => ¬ S q) ⊂ T :=
      Finset.filter_ssubset.2 ⟨q₀, hq₀, by simpa [S] using SameCurve.refl (P := P) q₀⟩
    obtain ⟨φ, hn, hf, hin, hout⟩ := ih _ hsub
      (fun q => by simp only [Finset.mem_filter, hTa, hSa])
      (fun q => by simp only [Finset.mem_filter, hTf, hSf])
    have hST : ∀ q, S q → q ∈ T := fun q hq => by
      have := circleSetoid_le (r := Setoid.ker (· ∈ T)) (fun x => propext (hTa x).symm)
        (fun x => propext (hTf x).symm) (show circleSetoid P.arc P.flipPoint q₀ q from hq)
      exact (Eq.mp this hq₀ :)
    have hSout : ∀ q, S q → φ (.beside q) = φ (.beside (P.arc q)) := fun q hq =>
      hout q (by simp [hq])
    -- on the curve the old potential is one value
    set b := φ (.beside q₀) with hb
    have hcurve : ∀ q, S q → φ (.beside q) = b := fun q hq => by
      have := circleSetoid_le (r := Setoid.ker fun x => if S x then φ (.beside x) else b)
        (fun x => ?_) (fun x => ?_) (show circleSetoid P.arc P.flipPoint q₀ q from hq)
      · simpa [Setoid.ker_def, hq, show S q₀ from SameCurve.refl q₀] using this.symm
      · show (if S x then _ else b) = if S (P.arc x) then _ else b
        by_cases hx : S x
        · rw [if_pos hx, if_pos ((hSa x).2 hx), hSout x hx]
        · rw [if_neg hx, if_neg fun e => hx ((hSa x).1 e)]
      · show (if S x then _ else b) = if S (P.flipPoint x) then _ else b
        by_cases hx : S x
        · rw [if_pos hx, if_pos ((hSf x).2 hx), hSout x hx, ← hn (.beside (P.flipPoint x))]
          simp [cutNext]
        · rw [if_neg hx, if_neg fun e => hx ((hSf x).1 e)]
    obtain ⟨ℓ, hℓ⟩ := P.exists_isSideLabel hC hSa hSf
    obtain ⟨s, hsn, hsf, hscross, hspass⟩ := hℓ.exists_cutLabel
    let ε : Point P.count → H := fun q => if s (.beside q) = 0 then (J q)⁻¹ else J q
    have htwo : ∀ z : ZMod 2, z + 1 = 0 ↔ z ≠ 0 := by decide
    have hεa : ∀ x, S x → ε (P.arc x) = ε x := fun x hx => by
      simp only [ε, hscross x hx, harc, htwo, inv_inv]
      by_cases h : s (.beside x) = 0 <;> simp [h]
    have hεf : ∀ x, S x → ε (P.flipPoint x) = ε x := fun x hx => by
      have h : s (.beside (P.flipPoint x)) = s (.beside x) + 1 := by
        rw [← hscross x hx, ← hsn (.beside (P.flipPoint x))]
        simp [cutNext]
      simp only [ε, h, hflip, htwo, inv_inv]
      by_cases h' : s (.beside x) = 0 <;> simp [h']
    have hε : ∀ q, S q → ε q = ε q₀ := fun q hq => by
      have := circleSetoid_le (r := Setoid.ker fun x => if S x then ε x else ε q₀)
        (fun x => ?_) (fun x => ?_) (show circleSetoid P.arc P.flipPoint q₀ q from hq)
      · simpa [Setoid.ker_def, hq, show S q₀ from SameCurve.refl q₀] using this.symm
      · show (if S x then _ else ε q₀) = if S (P.arc x) then _ else ε q₀
        by_cases hx : S x
        · rw [if_pos hx, if_pos ((hSa x).2 hx), hεa x hx]
        · rw [if_neg hx, if_neg fun e => hx ((hSa x).1 e)]
      · show (if S x then _ else ε q₀) = if S (P.flipPoint x) then _ else ε q₀
        by_cases hx : S x
        · rw [if_pos hx, if_pos ((hSf x).2 hx), hεf x hx]
        · rw [if_neg hx, if_neg fun e => hx ((hSf x).1 e)]
    refine ⟨fun u => φ u * if s u = 0 then 1 else b⁻¹ * ε q₀ * b, fun u => by simp only [hn, hsn],
      fun u => by simp only [hf, hsf], fun q hq => ?_, fun q hq => ?_⟩
    · by_cases hS : S q
      · simp only [hscross q hS, htwo, ← hSout q hS, hcurve q hS, ← hε q hS, ε]
        by_cases h : s (.beside q) = 0 <;> simp only [h, ↓reduceIte, ne_eq, not_true_eq_false,
          not_false_eq_true] <;> group
      · simp only [hspass q hS, ← mul_assoc, ← hin q (Finset.mem_filter.2 ⟨hq, hS⟩)]
    · have hS : ¬ S q := fun h => hq (hST q h)
      simp only [hspass q hS, hout q fun h => hq (Finset.mem_filter.1 h).1]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
