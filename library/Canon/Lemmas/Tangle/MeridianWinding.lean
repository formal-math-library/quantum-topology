/-
The winding numbers of the meridian loops of a string link around the end points of the strings,
for functions that are only known on the top face of the box.
-/
import Canon.Lemmas.Tangle.LongitudeWinding

/-!
# Winding of the meridian loops in the top face

The meridian loop of the `l`-th string of a string link lies in the top face of its box.  For a
function that on the top face is the horizontal position `x + i y` relative to the initial point
of the `i`-th string, a continuous logarithm changes along that loop by `-2 π i` if `l = i` and
does not change otherwise.  In `Canon.Lemmas.Tangle.LongitudeWinding` this is proved for
functions without zeros on the whole complement; here nothing is asked of the function off the
top face, so the statement applies to the horizontal position itself, which vanishes on the
vertical line through the end point.

## Main results

* `TangleB.IsStringLink.pathLogChange_meridianLoop_of_top`: the change of the logarithm along a
  meridian loop is the sum of the changes along its five segments, for a function without zeros
  on the part of the top face that lies in the complement.
* `TangleB.IsStringLink.logChange_meridianLoop_of_top`: the values `-2 π i` and `0` for a function
  that on the top face is the horizontal position relative to an end point.
* `TangleB.IsStringLink.pathLogChange_planePhase_meridianLoop`: the same for the horizontal
  position `TangleB.planePhase` itself.
-/

open Set
open scoped Real

namespace Complex

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ x₃ x₄ x₅ : X}

/-- A property that holds along two paths holds along their concatenation. -/
theorem forall_trans_apply {P : X → Prop} (γ : Path x₀ x₁) (γ' : Path x₁ x₂)
    (h : ∀ t, P (γ t)) (h' : ∀ t, P (γ' t)) (t : unitInterval) : P ((γ.trans γ') t) := by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

/-- The change of the logarithm along a concatenation of five paths, for a function without
zeros on these paths. -/
theorem pathLogChange_trans₅_of_ne {φ : X → ℂ} (hφ : Continuous φ)
    (γ₁ : Path x₀ x₁) (γ₂ : Path x₁ x₂) (γ₃ : Path x₂ x₃) (γ₄ : Path x₃ x₄) (γ₅ : Path x₄ x₅)
    (h₁ : ∀ t, φ (γ₁ t) ≠ 0) (h₂ : ∀ t, φ (γ₂ t) ≠ 0) (h₃ : ∀ t, φ (γ₃ t) ≠ 0)
    (h₄ : ∀ t, φ (γ₄ t) ≠ 0) (h₅ : ∀ t, φ (γ₅ t) ≠ 0) :
    pathLogChange φ (γ₁.trans (γ₂.trans (γ₃.trans (γ₄.trans γ₅)))) =
      pathLogChange φ γ₁ + (pathLogChange φ γ₂ + (pathLogChange φ γ₃ +
        (pathLogChange φ γ₄ + pathLogChange φ γ₅))) := by
  have h45 := forall_trans_apply (P := fun q => φ q ≠ 0) γ₄ γ₅ h₄ h₅
  have h345 := forall_trans_apply (P := fun q => φ q ≠ 0) γ₃ (γ₄.trans γ₅) h₃ h45
  have h2345 := forall_trans_apply (P := fun q => φ q ≠ 0) γ₂ (γ₃.trans (γ₄.trans γ₅)) h₂ h345
  rw [pathLogChange_trans_of_ne hφ _ _ h₁ h2345, pathLogChange_trans_of_ne hφ _ _ h₂ h345,
    pathLogChange_trans_of_ne hφ _ _ h₃ h45, pathLogChange_trans_of_ne hφ _ _ h₄ h₅]

end Complex

namespace TangleB

open unitInterval

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- A point of a segment between two points of the same height has that height. -/
theorem segPoint_height {x y : ℝ × ℝ × ℝ} {z : ℝ} (hx : x.2.2 = z) (hy : y.2.2 = z) (t : ℝ) :
    (segPoint x y t).2.2 = z := by
  change (1 - t) * x.2.2 + t * y.2.2 = z
  rw [hx, hy]
  ring

namespace IsStringLink

/-- The horizontal position relative to the initial point of a string does not vanish on the part
of the top face that lies in the complement of a string link. -/
theorem planePhase_ne_zero_of_mem_complement_top (hL : L.IsStringLink p) (i : Fin n)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ L.complement) (hz : q.2.2 = L.height) : planePhase (p i) q ≠ 0 := by
  intro h0
  have hre := planePhase_re (p i) q
  have him := planePhase_im (p i) q
  rw [h0] at hre him
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  apply hq.2
  refine Or.inl (mem_iUnion.2 ⟨i, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩)
  rw [(hL.2 i).1]
  ext
  · change p i = q.1
    linarith
  · change (0 : ℝ) = q.2.1
    exact him
  · change L.height = q.2.2
    exact hz.symm

/-- The change of the logarithm along the meridian loop is the sum of the changes along the
five segments of a rectangle in the top face, for a function without zeros on the part of the
top face that lies in the complement. -/
theorem pathLogChange_meridianLoop_of_top (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ}
    (hφ : Continuous φ) (h0 : ∀ q ∈ L.complement, q.2.2 = L.height → φ q ≠ 0) (l : Fin n) :
    Complex.pathLogChange (fun q : L.complement => φ q) (hL.meridianLoop l) =
      rectLogChange φ L.height (L.width / 2) (p l - gap p l) (p l + gap p l) := by
  have hφ' : Continuous fun q : L.complement => φ q := hφ.comp continuous_subtype_val
  have key : ∀ (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ L.complement),
      x.2.2 = L.height → y.2.2 = L.height → ∀ t : I, φ (segPath x y h t) ≠ 0 :=
    fun x y h hx hy t => h0 _ (h t) (segPoint_height hx hy t)
  unfold meridianLoop
  exact Complex.pathLogChange_trans₅_of_ne hφ' _ _ _ _ _ (key _ _ _ rfl rfl)
    (key _ _ _ rfl rfl) (key _ _ _ rfl rfl) (key _ _ _ rfl rfl) (key _ _ _ rfl rfl)

/-- The change of the logarithm along the meridian loop of the `l`-th string, for a function
that on the top face is the horizontal position relative to the initial point of the `i`-th
string: one clockwise turn for `l = i`, and no turn otherwise.  Nothing is asked of the function
off the top face. -/
theorem logChange_meridianLoop_of_top (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ}
    (hφ : Continuous φ) (i : Fin n)
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase (p i) q) (l : Fin n) :
    Complex.pathLogChange (fun q : L.complement => φ q) (hL.meridianLoop l) =
      if l = i then -(2 * π * Complex.I) else 0 := by
  have hg := gap_pos hL.point_injective hL.point_mem l
  rw [hL.pathLogChange_meridianLoop_of_top hφ
    (fun q hq hz => by rw [htop q hz]; exact hL.planePhase_ne_zero_of_mem_complement_top i hq hz)
    l]
  by_cases hli : l = i
  · subst hli
    rw [if_pos rfl]
    exact rectLogChange_of_lt_of_lt htop (by linarith) (by linarith)
  · rw [if_neg hli]
    have hgl := gap_le p l (x := p i) (Or.inr (Or.inr ⟨i, fun h => hli h.symm, rfl⟩))
    rcases lt_or_gt_of_ne (fun h : p i = p l => hli (hL.point_injective h).symm) with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hgl
      exact rectLogChange_of_lt htop (by linarith) (by linarith)
    · rw [abs_of_pos (by linarith)] at hgl
      exact rectLogChange_of_gt htop (by linarith) (by linarith)

/-- A continuous logarithm of the horizontal position `x + i y` relative to the initial point of
the `i`-th string changes by `-2 π i` along the meridian loop of the `i`-th string, and does not
change along the meridian loop of another string. -/
theorem pathLogChange_planePhase_meridianLoop (hL : L.IsStringLink p) (i l : Fin n) :
    Complex.pathLogChange (fun q : L.complement => planePhase (p i) q) (hL.meridianLoop l) =
      if l = i then -(2 * π * Complex.I) else 0 :=
  hL.logChange_meridianLoop_of_top (by unfold planePhase; fun_prop) i (fun _ _ => rfl) l

end IsStringLink

end TangleB
