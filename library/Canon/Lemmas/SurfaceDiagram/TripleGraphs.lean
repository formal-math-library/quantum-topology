/-
Link diagrams on a surface: the third Reidemeister move for three graphs.
-/
import Canon.Lemmas.SurfaceDiagram.TripleIsotopy
import Canon.Lemmas.SurfaceDiagram.GraphPictureChart
import Canon.Lemmas.SurfaceDiagram.GraphPictureCongr
import Canon.Lemmas.PlaneIsotopy.SteepPush
import Canon.Lemmas.SurfaceDiagram.LinesSteep

/-!
# The third Reidemeister move for three graphs

Two link diagrams on a surface which, in a window of a smooth chart, are graph pictures of three
graphs crossing pairwise once, with the same signs, and which agree outside the window have the
same class in the module of link diagrams, whatever the orders of their crossings, as long as
one of the three strands is over the two others or under both:
`Skein.LoopSkein.mk_eq_of_isTripleCrossing`.

If the crossings of the two pictures come in the same order, the diagrams are isotopic
(`Skein.SurfaceDiagram.IsGraphPicture.exists_isotopic_of_isTripleCrossing`).  Otherwise a model
of two lines and a steep strand is implanted in the middle of both pictures, in affine
coordinates (`Skein.SurfaceDiagram.IsTripleCrossing.blend`), each diagram is isotopic to the
one with the model, and the two models differ by the third move for two lines and a steep
strand (`Skein.LoopSkein.mk_eq_of_lines_of_steep`).  The case in which the first
graph is the strand over or under the two others is reduced to the case of the last graph by
reflecting the window (`Skein.SurfaceDiagram.IsGraphPicture.rev`,
`Skein.SurfaceDiagram.IsTripleCrossing.flip`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}

/-! ### Graphs listed in the opposite order -/

/-- A graph picture with its graphs listed in the opposite order. -/
theorem IsGraphPicture.rev [IsManifold (𝓡∂ 2) ∞ F]
    {n : ℕ} {f : Fin n → ℝ → ℝ} {δ : Fin n → Fin n → ℝ → ℝ}
    {D : SurfaceDiagram B} (hD : IsGraphPicture e z₀ r₁ r₂ f δ D) :
    IsGraphPicture e z₀ r₁ r₂ (fun i => f i.rev) (fun i j => δ j.rev i.rev) D := by
  refine ⟨fun i => hD.contDiff _, fun i => hD.abs_sub_lt _, fun q hq h0 h1 => ?_,
    fun i j hij x hx hfx => ?_⟩
  · rw [hD.mem_iff q hq h0 h1]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, by rwa [Fin.rev_rev]⟩, fun ⟨i, hi⟩ => ⟨i.rev, hi⟩⟩
  · have hfx' : f i.rev x = f j.rev x := hfx
    have m := hD.mark_eq j.rev i.rev (Fin.rev_lt_rev.2 hij) x hx hfx'.symm
    have hpt : e.symm !₂[x, f j.rev x] = e.symm !₂[x, f i.rev x] := by rw [hfx']
    refine (mark_congr D hpt _).1 ?_
    rw [m, germ_eq_iff]
    exact Filter.Eventually.of_forall fun q => by
      rw [mul_comm (e q 1 - f j.rev (e q 0))]

/-! ### Three graphs which cross pairwise once -/

section TripleCrossing

variable {c r r₁ : ℝ} {f : Fin 3 → ℝ → ℝ} {a₀₁ a₀₂ a₁₂ : ℝ}

/-- The crossings of three graphs which cross pairwise once lie over every larger middle
range. -/
theorem IsTripleCrossing.mono (hf : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) {r' : ℝ}
    (h : r ≤ r') : IsTripleCrossing c r' r₁ f a₀₁ a₀₂ a₁₂ :=
  ⟨hf.abs_lt₀₁.trans_le h, hf.abs_lt₀₂.trans_le h, hf.abs_lt₁₂.trans_le h, hf.pos₀₁, hf.pos₀₂,
    hf.pos₁₂, hf.deriv_lt₀₁, hf.deriv_lt₀₂, hf.deriv_lt₁₂⟩

/-- Three graphs which cross pairwise once are disjoint outside the middle range. -/
theorem IsTripleCrossing.ne (hf : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) {i j : Fin 3}
    (hij : i < j) {x : ℝ} (hx : r ≤ |x - c|) (hx₁ : |x - c| ≤ r₁) : f i x ≠ f j x := by
  have key : ∀ {a : ℝ} {φ : ℝ → ℝ}, |a - c| < r →
      (∀ x, |x - c| ≤ r₁ → x ≠ a → 0 < (x - a) * φ x) → φ x ≠ 0 := by
    intro a φ ha hφ h0
    have hxa : x ≠ a := by
      rintro rfl
      exact absurd hx (not_le.2 ha)
    have := hφ x hx₁ hxa
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact fun h => key hf.abs_lt₀₁ hf.pos₀₁ (sub_eq_zero.2 h.symm)
    | exact fun h => key hf.abs_lt₀₂ hf.pos₀₂ (sub_eq_zero.2 h.symm)
    | exact fun h => key hf.abs_lt₁₂ hf.pos₁₂ (sub_eq_zero.2 h.symm)

/-- **Implanting a model.**  Let `f` and `N` be two triples of functions whose graphs cross
pairwise once over the same range, and let `b` be a function with values in `[0, 1]` which is
`1` over the middle range.  Then the graphs of the functions `(1 - b) * f i + b * N i` cross
pairwise once, over the same points as those of `N`. -/
theorem IsTripleCrossing.blend (hf : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂)
    {N : Fin 3 → ℝ → ℝ} {A₀₁ A₀₂ A₁₂ : ℝ} (hN : IsTripleCrossing c r r₁ N A₀₁ A₀₂ A₁₂)
    {b : ℝ → ℝ} (hb0 : ∀ x, 0 ≤ b x) (hb1 : ∀ x, b x ≤ 1) (hbr : ∀ x, |x - c| ≤ r → b x = 1) :
    IsTripleCrossing c r r₁ (fun i x => (1 - b x) * f i x + b x * N i x) A₀₁ A₀₂ A₁₂ := by
  have hpos : ∀ {a A : ℝ} {φ ψ : ℝ → ℝ}, |a - c| < r → |A - c| < r →
      (∀ x, |x - c| ≤ r₁ → x ≠ a → 0 < (x - a) * φ x) →
      (∀ x, |x - c| ≤ r₁ → x ≠ A → 0 < (x - A) * ψ x) →
      ∀ x, |x - c| ≤ r₁ → x ≠ A → 0 < (x - A) * ((1 - b x) * φ x + b x * ψ x) := by
    intro a A φ ψ ha hA hφ hψ x hx hxA
    rcases le_or_gt |x - c| r with h | h
    · rw [hbr x h]
      simpa using hψ x hx hxA
    · have hxa : x ≠ a := by
        rintro rfl
        exact absurd h (not_lt.2 ha.le)
      have h1 := hφ x hx hxa
      have h2 := hψ x hx hxA
      have ha' := abs_lt.1 ha
      have hA' := abs_lt.1 hA
      have hb' : 0 ≤ 1 - b x := sub_nonneg.2 (hb1 x)
      rcases lt_abs.1 h with h3 | h3
      · have h4 : 0 < x - a := by linarith
        have h5 : 0 < x - A := by linarith
        have h6 : 0 < φ x := (mul_pos_iff_of_pos_left h4).1 h1
        have h7 : 0 < ψ x := (mul_pos_iff_of_pos_left h5).1 h2
        refine mul_pos h5 ?_
        rcases (hb0 x).eq_or_lt with h8 | h8
        · rw [← h8]
          simpa using h6
        · have := mul_pos h8 h7
          have := mul_nonneg hb' h6.le
          linarith
      · have h4 : x - a < 0 := by linarith
        have h5 : x - A < 0 := by linarith
        have h6 : φ x < 0 := by
          by_contra hcon
          have := mul_nonpos_of_nonpos_of_nonneg h4.le (not_lt.1 hcon)
          linarith
        have h7 : ψ x < 0 := by
          by_contra hcon
          have := mul_nonpos_of_nonpos_of_nonneg h5.le (not_lt.1 hcon)
          linarith
        refine mul_pos_of_neg_of_neg h5 ?_
        rcases (hb0 x).eq_or_lt with h8 | h8
        · rw [← h8]
          simpa using h6
        · have := mul_neg_of_pos_of_neg h8 h7
          have := mul_nonpos_of_nonneg_of_nonpos hb' h6.le
          linarith
  have hder : ∀ {A : ℝ} (i : Fin 3), |A - c| < r →
      deriv (fun x => (1 - b x) * f i x + b x * N i x) A = deriv (N i) A := by
    intro A i hA
    apply Filter.EventuallyEq.deriv_eq
    have ho : IsOpen {x : ℝ | |x - c| < r} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hA] with x hx
    rw [hbr x (le_of_lt hx)]
    ring
  have hsub : ∀ (i j : Fin 3) (x : ℝ), (1 - b x) * f j x + b x * N j x -
      ((1 - b x) * f i x + b x * N i x) =
      (1 - b x) * (f j x - f i x) + b x * (N j x - N i x) := fun i j x => by ring
  refine ⟨hN.abs_lt₀₁, hN.abs_lt₀₂, hN.abs_lt₁₂, fun x hx hxA => ?_, fun x hx hxA => ?_,
    fun x hx hxA => ?_, ?_, ?_, ?_⟩
  · show 0 < _ * ((1 - b x) * f 1 x + b x * N 1 x - ((1 - b x) * f 0 x + b x * N 0 x))
    rw [hsub]
    exact hpos hf.abs_lt₀₁ hN.abs_lt₀₁ hf.pos₀₁ hN.pos₀₁ x hx hxA
  · show 0 < _ * ((1 - b x) * f 2 x + b x * N 2 x - ((1 - b x) * f 0 x + b x * N 0 x))
    rw [hsub]
    exact hpos hf.abs_lt₀₂ hN.abs_lt₀₂ hf.pos₀₂ hN.pos₀₂ x hx hxA
  · show 0 < _ * ((1 - b x) * f 2 x + b x * N 2 x - ((1 - b x) * f 1 x + b x * N 1 x))
    rw [hsub]
    exact hpos hf.abs_lt₁₂ hN.abs_lt₁₂ hf.pos₁₂ hN.pos₁₂ x hx hxA
  · show deriv (fun x => (1 - b x) * f 0 x + b x * N 0 x) A₀₁ <
      deriv (fun x => (1 - b x) * f 1 x + b x * N 1 x) A₀₁
    rw [hder 0 hN.abs_lt₀₁, hder 1 hN.abs_lt₀₁]
    exact hN.deriv_lt₀₁
  · show deriv (fun x => (1 - b x) * f 0 x + b x * N 0 x) A₀₂ <
      deriv (fun x => (1 - b x) * f 2 x + b x * N 2 x) A₀₂
    rw [hder 0 hN.abs_lt₀₂, hder 2 hN.abs_lt₀₂]
    exact hN.deriv_lt₀₂
  · show deriv (fun x => (1 - b x) * f 1 x + b x * N 1 x) A₁₂ <
      deriv (fun x => (1 - b x) * f 2 x + b x * N 2 x) A₁₂
    rw [hder 1 hN.abs_lt₁₂, hder 2 hN.abs_lt₁₂]
    exact hN.deriv_lt₁₂

/-- Three graphs which cross pairwise once over a range centred at the origin, in the
coordinates `(x, y)` with `(u, v) = (α * (x - x₀), β * (y - y₀))`, `α > 0`, `β > 0`. -/
theorem IsTripleCrossing.comp_affine {M : Fin 3 → ℝ → ℝ} {u₀₁ u₀₂ u₁₂ α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (x₀ y₀ : ℝ) (hM : IsTripleCrossing 0 (α * r) (α * r₁) M u₀₁ u₀₂ u₁₂) :
    IsTripleCrossing x₀ r r₁ (fun i x => y₀ + M i (α * (x - x₀)) / β) (x₀ + u₀₁ / α)
      (x₀ + u₀₂ / α) (x₀ + u₁₂ / α) := by
  have habs : ∀ {u : ℝ}, |u - 0| < α * r → |x₀ + u / α - x₀| < r := by
    intro u hu
    rw [sub_zero] at hu
    rw [add_sub_cancel_left, abs_div, abs_of_pos hα, div_lt_iff₀ hα, mul_comm]
    exact hu
  have hpos : ∀ {u₀ : ℝ} {φ : ℝ → ℝ}, (∀ u, |u - 0| ≤ α * r₁ → u ≠ u₀ → 0 < (u - u₀) * φ u) →
      ∀ x, |x - x₀| ≤ r₁ → x ≠ x₀ + u₀ / α →
        0 < (x - (x₀ + u₀ / α)) * (φ (α * (x - x₀)) / β) := by
    intro u₀ φ hφ x hx hxu
    have h1 : |α * (x - x₀) - 0| ≤ α * r₁ := by
      rw [sub_zero, abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hx hα.le
    have h2 : α * (x - x₀) ≠ u₀ := by
      intro h
      apply hxu
      rw [← h]
      field_simp
      ring
    have h3 := hφ _ h1 h2
    have h4 : (x - (x₀ + u₀ / α)) * (φ (α * (x - x₀)) / β) =
        (α * (x - x₀) - u₀) * φ (α * (x - x₀)) / (α * β) := by
      field_simp
      ring
    rw [h4]
    positivity
  have hder : ∀ (i : Fin 3) (u : ℝ),
      deriv (fun x => y₀ + M i (α * (x - x₀)) / β) (x₀ + u / α) = α / β * deriv (M i) u := by
    intro i u
    rw [deriv_const_add, deriv_div_const, deriv_comp_sub_const (fun t => M i (α * t)) x₀,
      deriv_comp_mul_left α (M i)]
    have h2 : α * (x₀ + u / α - x₀) = u := by
      field_simp
      ring
    rw [h2, smul_eq_mul]
    ring
  have hsub : ∀ (i j : Fin 3) (x : ℝ), y₀ + M j (α * (x - x₀)) / β -
      (y₀ + M i (α * (x - x₀)) / β) = (M j (α * (x - x₀)) - M i (α * (x - x₀))) / β :=
    fun i j x => by ring
  have hαβ : 0 < α / β := div_pos hα hβ
  refine ⟨habs hM.abs_lt₀₁, habs hM.abs_lt₀₂, habs hM.abs_lt₁₂, fun x hx hxu => ?_,
    fun x hx hxu => ?_, fun x hx hxu => ?_, ?_, ?_, ?_⟩
  · show 0 < _ * (y₀ + M 1 (α * (x - x₀)) / β - (y₀ + M 0 (α * (x - x₀)) / β))
    rw [hsub]
    exact hpos (φ := fun u => M 1 u - M 0 u) hM.pos₀₁ x hx hxu
  · show 0 < _ * (y₀ + M 2 (α * (x - x₀)) / β - (y₀ + M 0 (α * (x - x₀)) / β))
    rw [hsub]
    exact hpos (φ := fun u => M 2 u - M 0 u) hM.pos₀₂ x hx hxu
  · show 0 < _ * (y₀ + M 2 (α * (x - x₀)) / β - (y₀ + M 1 (α * (x - x₀)) / β))
    rw [hsub]
    exact hpos (φ := fun u => M 2 u - M 1 u) hM.pos₁₂ x hx hxu
  · show deriv (fun x => y₀ + M 0 (α * (x - x₀)) / β) _ <
      deriv (fun x => y₀ + M 1 (α * (x - x₀)) / β) _
    rw [hder, hder]
    exact mul_lt_mul_of_pos_left hM.deriv_lt₀₁ hαβ
  · show deriv (fun x => y₀ + M 0 (α * (x - x₀)) / β) _ <
      deriv (fun x => y₀ + M 2 (α * (x - x₀)) / β) _
    rw [hder, hder]
    exact mul_lt_mul_of_pos_left hM.deriv_lt₀₂ hαβ
  · show deriv (fun x => y₀ + M 1 (α * (x - x₀)) / β) _ <
      deriv (fun x => y₀ + M 2 (α * (x - x₀)) / β) _
    rw [hder, hder]
    exact mul_lt_mul_of_pos_left hM.deriv_lt₁₂ hαβ

/-- Three graphs which cross pairwise once, reflected in a horizontal line, with the first
coordinate measured from the centre of the range and listed in the opposite order, cross
pairwise once. -/
theorem IsTripleCrossing.flip (hf : IsTripleCrossing c r r₁ f a₀₁ a₀₂ a₁₂) (y₀ : ℝ) :
    IsTripleCrossing 0 r r₁ (fun i u => -(f i.rev (c + u) - y₀)) (a₁₂ - c) (a₀₂ - c)
      (a₀₁ - c) := by
  have hder : ∀ (i : Fin 3) (a : ℝ),
      deriv (fun u => -(f i (c + u) - y₀)) (a - c) = -deriv (f i) a := by
    intro i a
    rw [deriv.fun_neg, deriv_sub_const, deriv_comp_const_add (f i) c, add_sub_cancel]
  have hx : ∀ u, |u - 0| ≤ r₁ → |c + u - c| ≤ r₁ := by
    intro u hu
    simpa using hu
  refine ⟨by simpa using hf.abs_lt₁₂, by simpa using hf.abs_lt₀₂, by simpa using hf.abs_lt₀₁,
    fun u hu hua => ?_, fun u hu hua => ?_, fun u hu hua => ?_, ?_, ?_, ?_⟩
  · have := hf.pos₁₂ (c + u) (hx u hu) (by
      intro h
      apply hua
      linarith)
    show 0 < (u - (a₁₂ - c)) * (-(f 1 (c + u) - y₀) - -(f 2 (c + u) - y₀))
    have e : (u - (a₁₂ - c)) * (-(f 1 (c + u) - y₀) - -(f 2 (c + u) - y₀)) =
        (c + u - a₁₂) * (f 2 (c + u) - f 1 (c + u)) := by ring
    rw [e]
    exact this
  · have := hf.pos₀₂ (c + u) (hx u hu) (by
      intro h
      apply hua
      linarith)
    show 0 < (u - (a₀₂ - c)) * (-(f 0 (c + u) - y₀) - -(f 2 (c + u) - y₀))
    have e : (u - (a₀₂ - c)) * (-(f 0 (c + u) - y₀) - -(f 2 (c + u) - y₀)) =
        (c + u - a₀₂) * (f 2 (c + u) - f 0 (c + u)) := by ring
    rw [e]
    exact this
  · have := hf.pos₀₁ (c + u) (hx u hu) (by
      intro h
      apply hua
      linarith)
    show 0 < (u - (a₀₁ - c)) * (-(f 0 (c + u) - y₀) - -(f 1 (c + u) - y₀))
    have e : (u - (a₀₁ - c)) * (-(f 0 (c + u) - y₀) - -(f 1 (c + u) - y₀)) =
        (c + u - a₀₁) * (f 1 (c + u) - f 0 (c + u)) := by ring
    rw [e]
    exact this
  · show deriv (fun u => -(f 2 (c + u) - y₀)) (a₁₂ - c) <
      deriv (fun u => -(f 1 (c + u) - y₀)) (a₁₂ - c)
    rw [hder, hder]
    exact neg_lt_neg hf.deriv_lt₁₂
  · show deriv (fun u => -(f 2 (c + u) - y₀)) (a₀₂ - c) <
      deriv (fun u => -(f 0 (c + u) - y₀)) (a₀₂ - c)
    rw [hder, hder]
    exact neg_lt_neg hf.deriv_lt₀₂
  · show deriv (fun u => -(f 1 (c + u) - y₀)) (a₀₁ - c) <
      deriv (fun u => -(f 0 (c + u) - y₀)) (a₀₁ - c)
    rw [hder, hder]
    exact neg_lt_neg hf.deriv_lt₀₁

/-- The lines of slopes `-1` and `1` through the origin and the graph of a function with
derivative larger than `1` cross pairwise once. -/
theorem isTripleCrossing_lines_steep {k : ℝ → ℝ} (hk : ∀ u, 1 < deriv k u)
    {ρ ρ₁ u₀₂ u₁₂ : ℝ} (hρ : 0 < ρ) (h₀₂ : |u₀₂| < ρ) (h₁₂ : |u₁₂| < ρ) (hk₀₂ : k u₀₂ = -u₀₂)
    (hk₁₂ : k u₁₂ = u₁₂) :
    IsTripleCrossing 0 ρ ρ₁ ![fun u => -u, fun u => u, k] 0 u₀₂ u₁₂ := by
  have hkd : Differentiable ℝ k := fun u =>
    differentiableAt_of_deriv_ne_zero (by linarith [hk u])
  have hmono₁ : StrictMono fun u => k u - u := by
    apply strictMono_of_deriv_pos
    intro u
    have : HasDerivAt (fun u => k u - u) (deriv k u - 1) u :=
      (hkd u).hasDerivAt.sub (hasDerivAt_id u)
    rw [this.deriv]
    linarith [hk u]
  have hmono₀ : StrictMono fun u => k u + u := by
    apply strictMono_of_deriv_pos
    intro u
    have : HasDerivAt (fun u => k u + u) (deriv k u + 1) u :=
      (hkd u).hasDerivAt.add (hasDerivAt_id u)
    rw [this.deriv]
    linarith [hk u]
  refine ⟨by simpa using hρ, by simpa using h₀₂, by simpa using h₁₂, fun u _ hu => ?_,
    fun u _ hu => ?_, fun u _ hu => ?_, ?_, ?_, ?_⟩
  · show 0 < (u - 0) * (u - -u)
    have : (u - 0) * (u - -u) = 2 * u ^ 2 := by ring
    rw [this]
    positivity
  · show 0 < (u - u₀₂) * (k u - -u)
    rcases lt_or_gt_of_ne hu with h | h
    · have := hmono₀ h
      simp only [] at this
      exact mul_pos_of_neg_of_neg (sub_neg.2 h) (by linarith)
    · have := hmono₀ h
      simp only [] at this
      exact mul_pos (sub_pos.2 h) (by linarith)
  · show 0 < (u - u₁₂) * (k u - u)
    rcases lt_or_gt_of_ne hu with h | h
    · have := hmono₁ h
      simp only [] at this
      exact mul_pos_of_neg_of_neg (sub_neg.2 h) (by linarith)
    · have := hmono₁ h
      simp only [] at this
      exact mul_pos (sub_pos.2 h) (by linarith)
  · show deriv (fun u : ℝ => -u) 0 < deriv (fun u : ℝ => u) 0
    simp
  · show deriv (fun u : ℝ => -u) u₀₂ < deriv k u₀₂
    have : deriv (fun u : ℝ => -u) u₀₂ = -1 := by simp
    rw [this]
    linarith [hk u₀₂]
  · show deriv (fun u : ℝ => u) u₁₂ < deriv k u₁₂
    have : deriv (fun u : ℝ => u) u₁₂ = 1 := by simp
    rw [this]
    exact hk u₁₂

end TripleCrossing

end SurfaceDiagram

/-! ### The third Reidemeister move -/

open SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ} {T : Set F → Prop} (R : Type*) [CommRing R]
  (A : Rˣ)

/-- The third Reidemeister move for three graphs, when the third graph is over the two others
or under both, the first and the third graph of the first diagram meet before the first two,
and the first two graphs of the second diagram meet before the first and the third. -/
private theorem LoopSkein.mk_eq_of_isTripleCrossing_aux [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (he : IsSmoothChart (𝓡 2) e) {r : ℝ} (hr : r < r₁)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f g : Fin 3 → ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f (fun i j _ => δ i j) D)
    (hD' : IsGraphPicture e z₀ r₁ r₂ g (fun i j _ => δ i j) D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D')
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ} (hf : IsTripleCrossing (z₀ 0) r r₁ f a₀₁ a₀₂ a₁₂)
    (hg : IsTripleCrossing (z₀ 0) r r₁ g b₀₁ b₀₂ b₁₂) (ha : a₀₂ < a₀₁) (hb : b₀₁ < b₀₂)
    (hδ₀₁ : δ 0 1 = 1 ∨ δ 0 1 = -1) (hδ₁₂ : δ 1 2 = 1 ∨ δ 1 2 = -1) (hδc : δ 0 2 = δ 1 2) :
    LoopSkein.mk T R A D = LoopSkein.mk T R A D' := by
  have hr0 : 0 < r := (abs_nonneg _).trans_lt hf.abs_lt₀₁
  have hr₁0 : 0 < r₁ := hr0.trans hr
  have hr₂ : 0 < r₂ := (abs_nonneg _).trans_lt (hD.abs_sub_lt 0 (z₀ 0) (by
    rw [sub_self, abs_zero]
    exact hr₁0.le))
  -- the steep strand after the move, and before it
  obtain ⟨L, κ, hL, hκ, hκd, hκin, hκout⟩ :=
    PlaneIsotopy.exists_steep_push (m := 2) (c := 1) one_lt_two one_pos
  have hL0 : 0 < L := by linarith
  have hk : ContDiff ℝ ∞ fun u : ℝ => 2 * u + 2 := PlaneIsotopy.contDiff_mul_add_const 2 2
  have hkd : ∀ u : ℝ, 1 < deriv (fun u : ℝ => 2 * u + 2) u := fun u => by
    rw [PlaneIsotopy.deriv_mul_add_const]
    exact one_lt_two
  have hκm : StrictMono κ := strictMono_of_deriv_pos fun u => by linarith [hκd u]
  -- the crossing of the strand after the move with the second line
  obtain ⟨w, hw, hκw⟩ : ∃ w ∈ Icc (1 : ℝ) L, κ w = w := by
    have hcont : ContinuousOn (fun u => κ u - u) (Icc 1 L) :=
      (hκ.continuous.sub continuous_id).continuousOn
    have h1 : κ 1 - 1 ≤ 0 := by
      rw [hκin 1 (by rw [abs_one])]
      norm_num
    have h2 : 0 ≤ κ L - L := by
      rw [hκout L (by rw [abs_of_pos hL0])]
      linarith
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hL.le hcont ⟨h1, h2⟩
    exact ⟨w, hw, sub_eq_zero.1 hw0⟩
  -- the window of the model, and the scales
  set ρ : ℝ := L + 2 with hρ_def
  have hρL : L ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ3 : 3 < ρ := by linarith
  set α : ℝ := 3 * ρ / r with hα_def
  have hα : 0 < α := by positivity
  have hαr : α * r = 3 * ρ := by
    rw [hα_def]
    field_simp
  have hU : 3 * ρ < α * r₁ := by
    rw [← hαr]
    exact mul_lt_mul_of_pos_left hr hα
  set β : ℝ := (2 * (α * r₁) + 3) / r₂ with hβ_def
  have hβ : 0 < β := by positivity
  have hβr : β * r₂ = 2 * (α * r₁) + 3 := by
    rw [hβ_def]
    field_simp
  -- the two models
  set M : Fin 3 → ℝ → ℝ := ![fun u => -u, fun u => u, fun u => 2 * u + 2] with hM_def
  set M' : Fin 3 → ℝ → ℝ := ![fun u => -u, fun u => u, κ] with hM'_def
  have hMs : ∀ i, ContDiff ℝ ∞ (M i) := by
    intro i
    fin_cases i
    · exact contDiff_neg
    · exact contDiff_id
    · exact hk
  have hM's : ∀ i, ContDiff ℝ ∞ (M' i) := by
    intro i
    fin_cases i
    · exact contDiff_neg
    · exact contDiff_id
    · exact hκ
  have hMb : ∀ V, L ≤ V → ∀ i u, |u| ≤ V → |M i u| ≤ 2 * V + 2 := by
    intro V hV i u hu
    have hu' := abs_le.1 hu
    fin_cases i
    · show |(-u)| ≤ _
      rw [abs_neg]
      linarith
    · show |u| ≤ _
      linarith
    · show |2 * u + 2| ≤ _
      rw [abs_le]
      constructor <;> linarith
  have hM'b : ∀ V, L ≤ V → ∀ i u, |u| ≤ V → |M' i u| ≤ 2 * V + 2 := by
    intro V hV i u hu
    have hu' := abs_le.1 hu
    have hV0 : 0 ≤ V := hL0.le.trans hV
    fin_cases i
    · show |(-u)| ≤ _
      rw [abs_neg]
      linarith
    · show |u| ≤ _
      linarith
    · show |κ u| ≤ _
      have h1 : κ V = 2 * V + 2 * 1 := hκout V (by rwa [abs_of_nonneg hV0])
      have h2 : κ (-V) = 2 * (-V) + 2 * 1 := hκout (-V) (by rwa [abs_neg, abs_of_nonneg hV0])
      have h3 := hκm.monotone hu'.1
      have h4 := hκm.monotone hu'.2
      rw [abs_le]
      constructor <;> linarith
  have hMM' : ∀ i u, L ≤ |u| → M i u = M' i u := by
    intro i u hu
    fin_cases i
    · rfl
    · rfl
    · show 2 * u + 2 = κ u
      rw [hκout u hu]
      ring
  have hMt : IsTripleCrossing 0 (α * r) (α * r₁) M 0 (-(2 / 3)) (-2) :=
    isTripleCrossing_lines_steep hkd (by rw [hαr]; positivity)
      (by rw [hαr, abs_neg, abs_of_pos (by norm_num)]; linarith)
      (by rw [hαr, abs_neg, abs_of_pos (by norm_num)]; linarith) (by norm_num) (by norm_num)
  have hM't : IsTripleCrossing 0 (α * r) (α * r₁) M' 0 (2 / 3) w :=
    isTripleCrossing_lines_steep hκd (by rw [hαr]; positivity)
      (by rw [hαr, abs_of_pos (by norm_num)]; linarith)
      (by rw [hαr, abs_of_pos (by linarith [hw.1])]; linarith [hw.2])
      (by rw [hκin _ (by rw [abs_of_pos (by norm_num)]; norm_num)]; norm_num) hκw
  have hNt := hMt.comp_affine hα hβ (z₀ 0) (z₀ 1)
  have hN't := hM't.comp_affine hα hβ (z₀ 0) (z₀ 1)
  -- the models implanted over the middle range
  let b : ContDiffBump (z₀ 0) := ⟨r, (r + r₁) / 2, hr0, by linarith⟩
  have hbs : ContDiff ℝ ∞ b := b.contDiff
  have hb1 : ∀ x, |x - z₀ 0| ≤ r → b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  have hb0 : ∀ x, (r + r₁) / 2 ≤ |x - z₀ 0| → b x = 0 := fun x hx =>
    b.zero_of_le_dist (by rwa [Real.dist_eq])
  set P : Fin 3 → ℝ → ℝ := fun i x =>
    (1 - b x) * f i x + b x * (z₀ 1 + M i (α * (x - z₀ 0)) / β) with hP_def
  set P' : Fin 3 → ℝ → ℝ := fun i x =>
    (1 - b x) * g i x + b x * (z₀ 1 + M' i (α * (x - z₀ 0)) / β) with hP'_def
  have hPt := hf.blend hNt (fun _ => b.nonneg) (fun _ => b.le_one) hb1
  have hP't := hg.blend hN't (fun _ => b.nonneg) (fun _ => b.le_one) hb1
  have hPs : ∀ i, ContDiff ℝ ∞ (P i) := fun i =>
    ((contDiff_const.sub hbs).mul (hD.contDiff i)).add (hbs.mul (contDiff_const.add
      (((hMs i).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)))
  have hP's : ∀ i, ContDiff ℝ ∞ (P' i) := fun i =>
    ((contDiff_const.sub hbs).mul (hD'.contDiff i)).add (hbs.mul (contDiff_const.add
      (((hM's i).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)))
  have hconv : ∀ t p q : ℝ, 0 ≤ t → t ≤ 1 → |p| < r₂ → |q| < r₂ →
      |(1 - t) * p + t * q| < r₂ := by
    intro t p q ht0 ht1 hp hq
    have ht1' : 0 ≤ 1 - t := sub_nonneg.2 ht1
    calc |(1 - t) * p + t * q| ≤ |(1 - t) * p| + |t * q| := abs_add_le _ _
      _ = (1 - t) * |p| + t * |q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ht1']
      _ ≤ (1 - t) * max |p| |q| + t * max |p| |q| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1')
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = max |p| |q| := by ring
      _ < r₂ := max_lt hp hq
  have hNW : ∀ M₀ : Fin 3 → ℝ → ℝ, (∀ V, L ≤ V → ∀ i u, |u| ≤ V → |M₀ i u| ≤ 2 * V + 2) →
      ∀ i x, |x - z₀ 0| ≤ r₁ → |z₀ 1 + M₀ i (α * (x - z₀ 0)) / β - z₀ 1| < r₂ := by
    intro M₀ hM₀ i x hx
    rw [add_sub_cancel_left, abs_div, abs_of_pos hβ, div_lt_iff₀ hβ, mul_comm r₂ β, hβr]
    have h1 : |α * (x - z₀ 0)| ≤ α * r₁ := by
      rw [abs_mul, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hx hα.le
    have := hM₀ (α * r₁) (by linarith) i _ h1
    linarith
  have hPW : ∀ i x, |x - z₀ 0| ≤ r₁ → |P i x - z₀ 1| < r₂ := by
    intro i x hx
    have e1 : P i x - z₀ 1 = (1 - b x) * (f i x - z₀ 1) +
        b x * (z₀ 1 + M i (α * (x - z₀ 0)) / β - z₀ 1) := by
      rw [hP_def]
      ring
    rw [e1]
    exact hconv _ _ _ b.nonneg b.le_one (hD.abs_sub_lt i x hx) (hNW M hMb i x hx)
  have hP'W : ∀ i x, |x - z₀ 0| ≤ r₁ → |P' i x - z₀ 1| < r₂ := by
    intro i x hx
    have e1 : P' i x - z₀ 1 = (1 - b x) * (g i x - z₀ 1) +
        b x * (z₀ 1 + M' i (α * (x - z₀ 0)) / β - z₀ 1) := by
      rw [hP'_def]
      ring
    rw [e1]
    exact hconv _ _ _ b.nonneg b.le_one (hD'.abs_sub_lt i x hx) (hNW M' hM'b i x hx)
  have hPN : ∀ i x, |x - z₀ 0| ≤ r → P i x = z₀ 1 + M i (α * (x - z₀ 0)) / β := by
    intro i x hx
    show (1 - b x) * f i x + b x * _ = _
    rw [hb1 x hx]
    ring
  have hP'N : ∀ i x, |x - z₀ 0| ≤ r → P' i x = z₀ 1 + M' i (α * (x - z₀ 0)) / β := by
    intro i x hx
    show (1 - b x) * g i x + b x * _ = _
    rw [hb1 x hx]
    ring
  have hPP' : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → P i x = P' i x := by
    intro i x hx hx₁
    show (1 - b x) * f i x + b x * _ = (1 - b x) * g i x + b x * _
    rw [hside i x hx hx₁, hMM' i (α * (x - z₀ 0)) (by
      rw [abs_mul, abs_of_pos hα]
      have := mul_le_mul_of_nonneg_left hx hα.le
      linarith)]
  -- the two isotopies
  have hmid : r < (r + r₁) / 2 := by linarith
  have hmid₁ : (r + r₁) / 2 < r₁ := by linarith
  obtain ⟨D₁, hiso, hD₁, hoff₁⟩ := hD.exists_isotopic_of_isTripleCrossing hB he hW hPs hPW
    hmid₁
    (fun i x hx _ => by
      show f i x = (1 - b x) * f i x + b x * _
      rw [hb0 x hx]
      ring)
    (hf.mono hmid.le) (hPt.mono hmid.le) (Or.inr ⟨ha, by
      have : -(2 / 3) / α < 0 / α := div_lt_div_of_pos_right (by norm_num) hα
      linarith⟩)
  obtain ⟨D₁', hiso', hD₁', hoff₁'⟩ := hD'.exists_isotopic_of_isTripleCrossing hB he hW hP's
    hP'W hmid₁
    (fun i x hx _ => by
      show g i x = (1 - b x) * g i x + b x * _
      rw [hb0 x hx]
      ring)
    (hg.mono hmid.le) (hP't.mono hmid.le) (Or.inl ⟨hb, by
      have : 0 / α < 2 / 3 / α := div_lt_div_of_pos_right (by norm_num) hα
      linarith⟩)
  -- the coordinates of the model
  have hδ' : ∀ i j : Fin 3, i < j →
      δ i j = (![![0, δ 0 1, δ 1 2], ![0, 0, δ 1 2], 0] : Fin 3 → Fin 3 → ℝ) i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | rfl
      | exact hδc
  have hx : ∀ u : ℝ, |u| ≤ 3 * ρ → |z₀ 0 + u / α - z₀ 0| ≤ r := by
    intro u hu
    rw [add_sub_cancel_left, abs_div, abs_of_pos hα, div_le_iff₀ hα, mul_comm r α, hαr]
    exact hu
  have hx' : ∀ u : ℝ, |u| < 3 * ρ → |z₀ 0 + u / α - z₀ 0| < r := by
    intro u hu
    rw [add_sub_cancel_left, abs_div, abs_of_pos hα, div_lt_iff₀ hα, mul_comm r α, hαr]
    exact hu
  have hy : ∀ v : ℝ, |v| ≤ 6 * ρ + 3 → |z₀ 1 + v / β - z₀ 1| ≤ r₂ := by
    intro v hv
    rw [add_sub_cancel_left, abs_div, abs_of_pos hβ, div_le_iff₀ hβ, mul_comm r₂ β, hβr]
    linarith
  have hW' := window_subset_target_transAffine hα.ne' hβ.ne' hW
    (fun u hu => (hx u hu).trans hr.le) hy
  have hpic : ∀ {M₀ P₀ : Fin 3 → ℝ → ℝ} {D₀ : SurfaceDiagram B},
      IsGraphPicture e z₀ r₁ r₂ P₀ (fun i j _ => δ i j) D₀ → (∀ i, ContDiff ℝ ∞ (M₀ i)) →
      (∀ V, L ≤ V → ∀ i u, |u| ≤ V → |M₀ i u| ≤ 2 * V + 2) →
      (∀ i x, |x - z₀ 0| ≤ r → P₀ i x = z₀ 1 + M₀ i (α * (x - z₀ 0)) / β) →
      IsGraphPicture (e.transHomeomorph (planeAffine α β (z₀ 0) (z₀ 1) hα.ne' hβ.ne')) 0
        (3 * ρ) (6 * ρ + 3) M₀ (fun i j _ => ![![0, δ 0 1, δ 1 2], ![0, 0, δ 1 2], 0] i j)
        D₀ := by
    intro M₀ P₀ D₀ hD₀ hM₀s hM₀b hP₀
    have hval : ∀ i u, |u| ≤ 3 * ρ → β * (P₀ i (z₀ 0 + u / α) - z₀ 1) = M₀ i u := by
      intro i u hu
      have hxu : α * (z₀ 0 + u / α - z₀ 0) = u := by
        field_simp
        ring
      rw [hP₀ i _ (hx u hu), hxu, add_sub_cancel_left]
      field_simp
    refine (hD₀.transAffine hα.ne' hβ.ne' (fun u hu => (hx u hu).trans hr.le)
      (fun u hu => (hx' u hu).trans hr) hy (fun i u hu => ?_)).congr hW' hM₀s
      (fun i u hu => ?_) (fun i j hij u _ _ => ?_)
    · rw [hval i u hu]
      have := hM₀b (3 * ρ) (by linarith) i u hu
      linarith
    · have hu' : |u| ≤ 3 * ρ := by simpa using hu
      exact (hval i u hu').symm
    · exact (hδ' i j hij).symm
  -- the two diagrams agree outside the window of the model
  have hoffS : AgreeOff e z₀ r ((6 * ρ + 3) / β) D₁ D₁' := by
    have hin : ∀ M₀ : Fin 3 → ℝ → ℝ, (∀ V, L ≤ V → ∀ i u, |u| ≤ V → |M₀ i u| ≤ 2 * V + 2) →
        ∀ i x, |x - z₀ 0| < r →
          |z₀ 1 + M₀ i (α * (x - z₀ 0)) / β - z₀ 1| < (6 * ρ + 3) / β := by
      intro M₀ hM₀ i x hx
      rw [add_sub_cancel_left, abs_div, abs_of_pos hβ, div_lt_div_iff_of_pos_right hβ]
      have h2 : |α * (x - z₀ 0)| ≤ 3 * ρ := by
        rw [abs_mul, abs_of_pos hα, ← hαr]
        exact mul_le_mul_of_nonneg_left hx.le hα.le
      have := hM₀ (3 * ρ) (by linarith) i _ h2
      linarith
    exact hD₁.agreeOff_of_eqOn he hW hD₁' ((hoff₁.symm.trans hoff).trans hoff₁')
      (fun i x hx₁ hx => hPP' i x hx hx₁)
      (fun i x _ hx => by
        rw [hPN i x hx.le]
        exact hin M hMb i x hx)
      (fun i x _ hx => by
        rw [hP'N i x hx.le]
        exact hin M' hM'b i x hx)
      (fun _ _ _ _ _ _ _ => rfl)
      (fun i j hij x hx₁ hx => hPt.ne hij hx.ge hx₁.le)
  -- the move in the model
  have key : LoopSkein.mk T R A D₁ = LoopSkein.mk T R A D₁' :=
    LoopSkein.mk_eq_of_lines_of_steep R A hB hT (he.transAffine hα.ne' hβ.ne') (r := ρ) hρ0
      (by linarith) hW' hkd hκd
      (fun u hu => by
        rw [hκout u (hρL.trans hu)]
        ring)
      (by norm_num)
      (by rw [hκin 0 (by rw [abs_zero]; exact zero_le_one)]; norm_num)
      (by show 2 * (-ρ) + 2 < -ρ; linarith)
      (by rw [hκout ρ (by rwa [abs_of_pos hρ0])]; linarith)
      (by show -(3 * ρ) < 2 * (-ρ) + 2; linarith)
      (by show 2 * ρ + 2 < 3 * ρ; linarith)
      hδ₀₁ hδ₁₂ (hpic hD₁ hMs hMb hPN) (hpic hD₁' hM's hM'b hP'N)
      (AgreeOff.transAffine hα.ne' hβ.ne' hoffS fun x y hx hy => ⟨by
        rw [abs_mul, abs_of_pos hα, ← hαr]
        exact mul_lt_mul_of_pos_left hx hα, by
        rw [abs_mul, abs_of_pos hβ]
        exact (lt_div_iff₀' hβ).1 hy⟩)
  rw [LoopSkein.mk_eq_of_isotopic T R A hiso, key, ← LoopSkein.mk_eq_of_isotopic T R A hiso']

/-- The third Reidemeister move for three graphs, when the third graph is over the two others
or under both and the crossings of the two diagrams are in opposite orders. -/
private theorem LoopSkein.mk_eq_of_isTripleCrossing_of_last [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (he : IsSmoothChart (𝓡 2) e) {r : ℝ} (hr : r < r₁)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f g : Fin 3 → ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f (fun i j _ => δ i j) D)
    (hD' : IsGraphPicture e z₀ r₁ r₂ g (fun i j _ => δ i j) D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D')
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ} (hf : IsTripleCrossing (z₀ 0) r r₁ f a₀₁ a₀₂ a₁₂)
    (hg : IsTripleCrossing (z₀ 0) r r₁ g b₀₁ b₀₂ b₁₂)
    (hord : (a₀₂ < a₀₁ ∧ b₀₁ < b₀₂) ∨ (a₀₁ < a₀₂ ∧ b₀₂ < b₀₁))
    (hδ₀₁ : δ 0 1 = 1 ∨ δ 0 1 = -1) (hδ₁₂ : δ 1 2 = 1 ∨ δ 1 2 = -1) (hδc : δ 0 2 = δ 1 2) :
    LoopSkein.mk T R A D = LoopSkein.mk T R A D' := by
  rcases hord with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact LoopSkein.mk_eq_of_isTripleCrossing_aux R A hB hT he hr hW hD hD' hoff hside hf hg ha hb
      hδ₀₁ hδ₁₂ hδc
  · exact (LoopSkein.mk_eq_of_isTripleCrossing_aux R A hB hT he hr hW hD' hD hoff.symm
      (fun i x h1 h2 => (hside i x h1 h2).symm) hg hf hb ha hδ₀₁ hδ₁₂ hδc).symm

/-- **The third Reidemeister move for three graphs.**  Let `D` and `D'` be graph pictures, in
the same window of a smooth chart and with the same signs, of three graphs which cross pairwise
once, with the first two crossings over different abscissae, and agree near the two sides of
the window; let the signs be those of three strands at three different heights: the sign of
the first and the third graph is the sign of the first two or the sign of the last two.  If `D`
and `D'` agree outside the open window, they have the same class (whether or not the triangle
of the three graphs has been turned over). -/
theorem LoopSkein.mk_eq_of_isTripleCrossing [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    (he : IsSmoothChart (𝓡 2) e) {r : ℝ} (hr : r < r₁)
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {f g : Fin 3 → ℝ → ℝ} {δ : Fin 3 → Fin 3 → ℝ} {D D' : SurfaceDiagram B}
    (hD : IsGraphPicture e z₀ r₁ r₂ f (fun i j _ => δ i j) D)
    (hD' : IsGraphPicture e z₀ r₁ r₂ g (fun i j _ => δ i j) D')
    (hoff : AgreeOff e z₀ r₁ r₂ D D')
    (hside : ∀ i x, r ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x)
    {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ} (hf : IsTripleCrossing (z₀ 0) r r₁ f a₀₁ a₀₂ a₁₂)
    (hg : IsTripleCrossing (z₀ 0) r r₁ g b₀₁ b₀₂ b₁₂) (ha : a₀₁ ≠ a₀₂) (hb : b₀₁ ≠ b₀₂)
    (hδ : ∀ i j, i < j → δ i j = 1 ∨ δ i j = -1) (hδc : δ 0 2 = δ 0 1 ∨ δ 0 2 = δ 1 2) :
    LoopSkein.mk T R A D = LoopSkein.mk T R A D' := by
  by_cases hord : (a₀₁ < a₀₂ ∧ b₀₁ < b₀₂) ∨ (a₀₂ < a₀₁ ∧ b₀₂ < b₀₁)
  · -- the crossings are in the same order: the diagrams are isotopic
    obtain ⟨D'', hiso, hD'', hoff''⟩ := hD.exists_isotopic_of_isTripleCrossing hB he hW
      hD'.contDiff hD'.abs_sub_lt hr hside hf hg hord
    rw [LoopSkein.mk_eq_of_isotopic T R A hiso,
      hD''.eq_of_agreeOff he hW hD' (hoff''.symm.trans hoff)]
  · have hord' : (a₀₂ < a₀₁ ∧ b₀₁ < b₀₂) ∨ (a₀₁ < a₀₂ ∧ b₀₂ < b₀₁) := by
      rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
      · exact absurd (Or.inl ⟨h1, h2⟩) hord
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd (Or.inr ⟨h1, h2⟩) hord
    rcases hδc with hδc | hδc
    · -- the first graph is over or under the two others: reflect the window
      have hfc : ∀ i, Continuous (f i) := fun i => (hD.contDiff i).continuous
      have hgc : ∀ i, Continuous (g i) := fun i => (hD'.contDiff i).continuous
      have hord'' : (a₀₂ - z₀ 0 < a₁₂ - z₀ 0 ∧ b₁₂ - z₀ 0 < b₀₂ - z₀ 0) ∨
          (a₁₂ - z₀ 0 < a₀₂ - z₀ 0 ∧ b₀₂ - z₀ 0 < b₁₂ - z₀ 0) := by
        rcases hord' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨sub_lt_sub_right (hf.lt_of_gt hfc hr.le h1) _,
            sub_lt_sub_right (hg.lt_of_lt hgc hr.le h2) _⟩
        · exact Or.inl ⟨sub_lt_sub_right (hf.lt_of_lt hfc hr.le h1) _,
            sub_lt_sub_right (hg.lt_of_gt hgc hr.le h2) _⟩
      have hm1 : (-1 : ℝ) ≠ 0 := by norm_num
      have hx : ∀ u : ℝ, |u| ≤ r₁ → |z₀ 0 + u / 1 - z₀ 0| ≤ r₁ := fun u hu => by
        rwa [div_one, add_sub_cancel_left]
      have hx' : ∀ u : ℝ, |u| < r₁ → |z₀ 0 + u / 1 - z₀ 0| < r₁ := fun u hu => by
        rwa [div_one, add_sub_cancel_left]
      have hy : ∀ v : ℝ, |v| ≤ r₂ → |z₀ 1 + v / (-1) - z₀ 1| ≤ r₂ := fun v hv => by
        rwa [div_neg, div_one, add_sub_cancel_left, abs_neg]
      have hpic : ∀ {f₀ : Fin 3 → ℝ → ℝ} {D₀ : SurfaceDiagram B},
          IsGraphPicture e z₀ r₁ r₂ f₀ (fun i j _ => δ i j) D₀ →
          IsGraphPicture (e.transHomeomorph (planeAffine 1 (-1) (z₀ 0) (z₀ 1) one_ne_zero hm1))
            0 r₁ r₂ (fun i u => -(f₀ i.rev (z₀ 0 + u) - z₀ 1)) (fun i j _ => δ j.rev i.rev)
            D₀ := by
        intro f₀ D₀ hD₀
        have h := (hD₀.transAffine one_ne_zero hm1 hx hx' hy (fun i u hu => by
          rw [neg_one_mul, abs_neg, div_one]
          exact hD₀.abs_sub_lt i _ (by rwa [add_sub_cancel_left]))).rev
        simpa only [div_one, neg_one_mul] using h
      exact LoopSkein.mk_eq_of_isTripleCrossing_of_last R A hB hT
        (he.transAffine one_ne_zero hm1) hr
        (window_subset_target_transAffine one_ne_zero hm1 hW hx hy) (hpic hD) (hpic hD')
        (AgreeOff.transAffine one_ne_zero hm1 hoff fun x y hx hy =>
          ⟨by rwa [one_mul], by rwa [neg_one_mul, abs_neg]⟩)
        (fun i u h1 h2 => by
          have h1' : r ≤ |z₀ 0 + u - z₀ 0| := by
            rw [add_sub_cancel_left]
            simpa using h1
          have h2' : |z₀ 0 + u - z₀ 0| ≤ r₁ := by
            rw [add_sub_cancel_left]
            simpa using h2
          show -(f i.rev (z₀ 0 + u) - z₀ 1) = -(g i.rev (z₀ 0 + u) - z₀ 1)
          rw [hside i.rev _ h1' h2'])
        (hf.flip (z₀ 1)) (hg.flip (z₀ 1)) hord'' (hδ 1 2 (by decide)) (hδ 0 1 (by decide)) hδc
    · exact LoopSkein.mk_eq_of_isTripleCrossing_of_last R A hB hT he hr hW hD hD' hoff hside hf
        hg hord' (hδ 0 1 (by decide)) (hδ 1 2 (by decide)) hδc

end Skein
