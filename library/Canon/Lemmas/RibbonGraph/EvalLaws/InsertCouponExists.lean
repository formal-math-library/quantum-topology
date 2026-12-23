/-
Cuts of a ribbon diagram exist at every interior point of every ribbon: sheared squares.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponMark
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureChain
import Canon.Lemmas.RibbonGraph.EvalLaws.ShearedSquare

/-!
# The existence of cuts

Through every interior point of a ribbon of a diagram there is a small square that meets the
diagram in one arc of that ribbon, a chord of the square: a sheared square of the ribbon. It is
swept by a short piece of the ribbon moved along a fixed direction `V0`, which is not in the
plane of the velocity and the framing vector at the point and points upwards, and it is sheared
so that the ribbon enters through the bottom base and leaves through the top base.

## Main results

* `RibbonGraphB.Diagram.exists_cut_shearedSquare`: a sheared square of a ribbon which is an
  injective immersion, lies in the open cube, misses the plaques and meets the ribbons only
  along its chord, in a window of that ribbon, with the framing in front, is the square of a
  cut, with all data prescribed, and the arc of the cut is a chord.
* `RibbonGraphB.Diagram.exists_shearedSquare_strand`: such sheared squares exist in every
  neighbourhood of every interior point of a ribbon.
* `RibbonGraphB.Diagram.exists_cut`: every interior point of a ribbon lies on the arc of a cut,
  in a given neighbourhood, whose arc is a chord of its square.
* `RibbonGraphB.Diagram.exists_isErasure_of_mem_nhds`: the same without cuts: a mark through
  every interior point of every ribbon, in a given neighbourhood.
* `RibbonGraphB.Diagram.exists_erases_of_isOpen`: every diagram is obtained, by erasing marks
  one after the other in a given open set that meets every annulus, from a diagram without
  annular ribbons.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

section

variable {γ : ℝ → ℝ × ℝ × ℝ} {V0 : ℝ × ℝ × ℝ} {s0 a b ς : ℝ}

/-- On its diagonal the sheared square is the curve. -/
theorem shearedSquare_diagonal (hς : ς = 1 ∨ ς = -1) (t : ℝ) :
    shearedSquare γ V0 s0 a b ς (1 / 2 + ς * t / 2, 1 / 2 + t) = γ (s0 + a * t / 2) := by
  have h := shearedSquare_of_chord γ V0 s0 a b hς (q := (1 / 2 + ς * t / 2, 1 / 2 + t))
    (by show (1 / 2 + ς * t / 2 - 1 / 2 : ℝ) = ς * (1 / 2 + t - 1 / 2) / 2; ring)
  rw [h]
  congr 1
  show s0 + a * (1 / 2 + t - 1 / 2) / 2 = s0 + a * t / 2
  ring

/-- The determinant of the two partial derivatives of a sheared square with a third vector. -/
theorem det3_fderiv_shearedSquare (hγ : Differentiable ℝ γ) (q : ℝ × ℝ) (w : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (shearedSquare γ V0 s0 a b ς) q (1, 0))
      (fderiv ℝ (shearedSquare γ V0 s0 a b ς) q (0, 1)) w =
      ς * a * b * det3 (deriv γ (s0 + ς * a * (q.1 - 1 / 2))) V0 w := by
  rw [fderiv_shearedSquare_one_zero (hγ _), fderiv_shearedSquare_zero_one (hγ _)]
  simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The velocity of the curve through the two partial derivatives of a sheared square. -/
theorem deriv_eq_fderiv_shearedSquare (hγ : Differentiable ℝ γ) (ha : a ≠ 0)
    (hς : ς = 1 ∨ ς = -1) (q : ℝ × ℝ) :
    deriv γ (s0 + ς * a * (q.1 - 1 / 2)) =
      (ς / a) • fderiv ℝ (shearedSquare γ V0 s0 a b ς) q (1, 0) +
        (2 / a) • fderiv ℝ (shearedSquare γ V0 s0 a b ς) q (0, 1) := by
  have h2 : ς * ς = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
  rw [fderiv_shearedSquare_one_zero (hγ _), fderiv_shearedSquare_zero_one (hγ _), smul_sub,
    smul_smul, smul_smul, smul_smul]
  have e1 : ς / a * (ς * a) = 1 := by
    field_simp
    linarith
  have e2 : ς / a * (ς * 2 * b) = 2 / a * b := by
    field_simp
    linear_combination b * h2
  rw [e1, e2, one_smul, sub_add_cancel]

/-- The points of the diagonal of the unit square. -/
theorem diagonal_mem_unitSquare (hς : ς = 1 ∨ ς = -1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ((1 / 2 + ς * t / 2, 1 / 2 + t) : ℝ × ℝ) ∈ unitSquare := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · show (0 : ℝ) ≤ 1 / 2 + ς * t / 2
    rcases hς with h | h <;> rw [h] <;> linarith
  · show 1 / 2 + ς * t / 2 ≤ (1 : ℝ)
    rcases hς with h | h <;> rw [h] <;> linarith
  · show (0 : ℝ) ≤ 1 / 2 + t
    linarith
  · show 1 / 2 + t ≤ (1 : ℝ)
    linarith

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- **A sheared square is the square of a cut.** Let the sheared square of the ribbon `r` of a
diagram at the parameter `s₀`, with an upward direction `V`, the sizes `a ≤ ρ`, `b` and the
sign `ς`, be an injective immersion of the unit square which lies in the open cube, misses the
plaques and meets the ribbons only in points of `r` with parameters in the window of radius `ρ`
about `s₀`, which is inside `(0, 1)`; let it meet the window exactly along its chord, and let
the determinant of the velocity of the ribbon with `V` and the framing have the sign `ς` on the
window. Then the sheared square is the square of a cut of `r` between the parameters
`s₀ - a / 4` and `s₀ + a / 4`, from the bottom base to the top base, and the arc of this cut is
a chord. -/
theorem exists_cut_shearedSquare (D : Diagram A B) (r : Fin D.graph.ribbons)
    {V : ℝ × ℝ × ℝ} {s₀ a b ς ρ : ℝ} (hV : 0 < V.2.2) (hς : ς = 1 ∨ ς = -1) (ha : 0 < a)
    (haρ : a ≤ ρ) (hb : 0 < b) (hlo : 0 < s₀ - ρ) (hhi : s₀ + ρ < 1)
    (hinj : InjOn (shearedSquare (D.strand r) V s₀ a b ς) unitSquare)
    (himm : ∀ q ∈ unitSquare,
      Function.Injective (fderiv ℝ (shearedSquare (D.strand r) V s₀ a b ς) q))
    (hiff : ∀ q ∈ unitSquare, ∀ s, |s - s₀| ≤ ρ →
      (D.strand r s = shearedSquare (D.strand r) V s₀ a b ς q ↔
        q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 ∧ s = s₀ + a * (q.2 - 1 / 2) / 2))
    (hfr : ∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (D.strand r) s) V (D.framing r s))
    (hcube : ∀ q ∈ unitSquare, shearedSquare (D.strand r) V s₀ a b ς q ∈ openCube)
    (hpl : ∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare,
      shearedSquare (D.strand r) V s₀ a b ς q ≠ D.plaque c q')
    (hrest : ∀ q ∈ unitSquare, ∀ r' s, s ∈ Icc (0 : ℝ) 1 →
      D.strand r' s = shearedSquare (D.strand r) V s₀ a b ς q → r' = r ∧ |s - s₀| ≤ ρ) :
    ∃ x : D.Cut, x.r = r ∧ x.lo = s₀ - a / 4 ∧ x.hi = s₀ + a / 4 ∧ x.up = true ∧
      x.square = shearedSquare (D.strand r) V s₀ a b ς ∧ x.xin = 1 / 2 - ς / 4 ∧
      x.xout = 1 / 2 + ς / 4 ∧ x.IsChord := by
  have hγ := D.strand_contDiff r
  have hγd : Differentiable ℝ (D.strand r) := hγ.differentiable (by simp)
  have hςς : ς * ς = 1 := by rcases hς with h | h <;> rw [h] <;> norm_num
  have hmeet : ∀ q ∈ unitSquare, ∀ s, |s - s₀| ≤ ρ →
      D.strand r s = shearedSquare (D.strand r) V s₀ a b ς q →
      q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 ∧ s = s₀ + a * (q.2 - 1 / 2) / 2 :=
    fun q hq s hs h => (hiff q hq s hs).1 h
  have hdiag : ∀ t, |t - s₀| ≤ a / 4 → ∃ q ∈ unitSquare,
      shearedSquare (D.strand r) V s₀ a b ς q = D.strand r t := by
    intro t ht
    have ht' : |2 * (t - s₀) / a| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos ha, abs_of_pos (zero_lt_two' ℝ), div_le_iff₀ ha]
      linarith
    refine ⟨_, diagonal_mem_unitSquare hς ht', ?_⟩
    rw [shearedSquare_diagonal hς]
    congr 1
    field_simp
    ring
  have hpar : ∀ q : ℝ × ℝ, q.1 - 1 / 2 = ς * (q.2 - 1 / 2) / 2 →
      s₀ + ς * a * (q.1 - 1 / 2) = s₀ + a * (q.2 - 1 / 2) / 2 := by
    intro q hq
    rw [hq]
    linear_combination (a * (q.2 - 1 / 2) / 2) * hςς
  have hfront : ∀ t, |t - s₀| ≤ a / 4 → ∀ q ∈ unitSquare,
      shearedSquare (D.strand r) V s₀ a b ς q = D.strand r t →
      s₀ + ς * a * (q.1 - 1 / 2) = t ∧
      0 < det3 (fderiv ℝ (shearedSquare (D.strand r) V s₀ a b ς) q (1, 0))
        (fderiv ℝ (shearedSquare (D.strand r) V s₀ a b ς) q (0, 1)) (D.framing r t) := by
    intro t ht q hq h
    have htρ : |t - s₀| ≤ ρ := by linarith
    obtain ⟨h1, h2⟩ := hmeet q hq t htρ h.symm
    have h3 : s₀ + ς * a * (q.1 - 1 / 2) = t := (hpar q h1).trans h2.symm
    refine ⟨h3, ?_⟩
    rw [det3_fderiv_shearedSquare hγd, h3]
    have := hfr t htρ
    have hab : 0 < a * b := mul_pos ha hb
    nlinarith
  have hlo' : |s₀ - a / 4 - s₀| ≤ a / 4 := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
  have hhi' : |s₀ + a / 4 - s₀| ≤ a / 4 := by
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have hent : shearedSquare (D.strand r) V s₀ a b ς (1 / 2 - ς / 4, 0) =
      D.strand r (s₀ - a / 4) := by
    have h := shearedSquare_diagonal (γ := D.strand r) (V0 := V) (s0 := s₀) (a := a) (b := b)
      hς (-1 / 2)
    have e1 : ((1 / 2 + ς * (-1 / 2) / 2, 1 / 2 + -1 / 2) : ℝ × ℝ) = (1 / 2 - ς / 4, 0) :=
      Prod.ext (by show (1 / 2 + ς * (-1 / 2) / 2 : ℝ) = 1 / 2 - ς / 4; ring)
        (by show (1 / 2 + -1 / 2 : ℝ) = 0; norm_num)
    have e2 : s₀ + a * (-1 / 2) / 2 = s₀ - a / 4 := by ring
    rw [e1, e2] at h
    exact h
  have hext : shearedSquare (D.strand r) V s₀ a b ς (1 / 2 + ς / 4, 1) =
      D.strand r (s₀ + a / 4) := by
    have h := shearedSquare_diagonal (γ := D.strand r) (V0 := V) (s0 := s₀) (a := a) (b := b)
      hς (1 / 2)
    have e1 : ((1 / 2 + ς * (1 / 2) / 2, 1 / 2 + 1 / 2) : ℝ × ℝ) = (1 / 2 + ς / 4, 1) :=
      Prod.ext (by show (1 / 2 + ς * (1 / 2) / 2 : ℝ) = 1 / 2 + ς / 4; ring)
        (by show (1 / 2 + 1 / 2 : ℝ) = 1; norm_num)
    have e2 : s₀ + a * (1 / 2) / 2 = s₀ + a / 4 := by ring
    rw [e1, e2] at h
    exact h
  have hent_mem : ((1 / 2 - ς / 4, 0) : ℝ × ℝ) ∈ unitSquare := by
    refine ⟨⟨?_, ?_⟩, ⟨le_rfl, zero_le_one⟩⟩
    · show (0 : ℝ) ≤ 1 / 2 - ς / 4
      rcases hς with h | h <;> rw [h] <;> norm_num
    · show 1 / 2 - ς / 4 ≤ (1 : ℝ)
      rcases hς with h | h <;> rw [h] <;> norm_num
  have hext_mem : ((1 / 2 + ς / 4, 1) : ℝ × ℝ) ∈ unitSquare := by
    refine ⟨⟨?_, ?_⟩, ⟨zero_le_one, le_rfl⟩⟩
    · show (0 : ℝ) ≤ 1 / 2 + ς / 4
      rcases hς with h | h <;> rw [h] <;> norm_num
    · show 1 / 2 + ς / 4 ≤ (1 : ℝ)
      rcases hς with h | h <;> rw [h] <;> norm_num
  have htan : ∀ q : ℝ × ℝ, ∃ a' : ℝ, ∃ b' > 0, deriv (D.strand r) (s₀ + ς * a * (q.1 - 1 / 2)) =
      a' • fderiv ℝ (shearedSquare (D.strand r) V s₀ a b ς) q (1, 0) +
        (b' * outward true) • fderiv ℝ (shearedSquare (D.strand r) V s₀ a b ς) q (0, 1) := by
    intro q
    refine ⟨ς / a, 2 / a, by positivity, ?_⟩
    rw [show outward true = 1 from rfl, mul_one]
    exact deriv_eq_fderiv_shearedSquare hγd ha.ne' hς q
  obtain ⟨x, hxr, hxlo, hxhi, hxup, hxsq, hxin, hxout⟩ : ∃ x : D.Cut, x.r = r ∧
      x.lo = s₀ - a / 4 ∧ x.hi = s₀ + a / 4 ∧ x.up = true ∧
      x.square = shearedSquare (D.strand r) V s₀ a b ς ∧ x.xin = 1 / 2 - ς / 4 ∧
      x.xout = 1 / 2 + ς / 4 := by
    refine ⟨{
      r := r
      lo := s₀ - a / 4
      hi := s₀ + a / 4
      up := true
      square := shearedSquare (D.strand r) V s₀ a b ς
      xin := 1 / 2 - ς / 4
      xout := 1 / 2 + ς / 4
      lo_pos := by linarith
      lo_lt_hi := by linarith
      hi_lt_one := by linarith
      square_contDiff := contDiff_shearedSquare hγ V s₀ a b ς
      square_upward := fun q _ => by
        rw [fderiv_shearedSquare_zero_one (hγd _)]
        exact mul_pos hb hV
      square_immersion := himm
      square_injOn := hinj
      square_mem_openCube := hcube
      square_ne_plaque := hpl
      xin_mem := by rcases hς with h | h <;> rw [h] <;> constructor <;> norm_num
      xout_mem := by rcases hς with h | h <;> rw [h] <;> constructor <;> norm_num
      square_entry := by simpa [level] using hent
      square_exit := by simpa [level] using hext
      arc_subset := fun t ht =>
        hdiag t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      meets := fun q hq r' s hs h => by
        obtain ⟨hr', hsρ⟩ := hrest q hq r' s hs h
        subst hr'
        refine ⟨rfl, ?_⟩
        obtain ⟨-, h5⟩ := hmeet q hq s hsρ h
        have h6 := mul_nonneg ha.le hq.2.1
        have h7 := mul_le_mul_of_nonneg_left hq.2.2 ha.le
        constructor <;> linarith
      tangent_lo := by
        obtain ⟨h1, -⟩ := hfront _ hlo' _ hent_mem hent
        have h2 := htan (1 / 2 - ς / 4, 0)
        rw [h1] at h2
        simpa [level] using h2
      tangent_hi := by
        obtain ⟨h1, -⟩ := hfront _ hhi' _ hext_mem hext
        have h2 := htan (1 / 2 + ς / 4, 1)
        rw [h1] at h2
        simpa [level] using h2
      front_lo := by simpa [level] using (hfront _ hlo' _ hent_mem hent).2
      front_hi := by simpa [level] using (hfront _ hhi' _ hext_mem hext).2 }, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  refine ⟨x, hxr, hxlo, hxhi, hxup, hxsq, hxin, hxout, ?_⟩
  have hbot : x.xbot = 1 / 2 - ς / 4 := by rw [Cut.xbot, hxup, if_pos rfl, hxin]
  have htop : x.xtop = 1 / 2 + ς / 4 := by rw [Cut.xtop, hxup, if_pos rfl, hxout]
  have hchord : ∀ q : ℝ, x.square (chord x.xbot x.xtop q) =
      D.strand r (s₀ + a * (q - 1 / 2) / 2) := by
    intro q
    rw [hxsq, hbot, htop, ← shearedSquare_diagonal (γ := D.strand r) (V0 := V) (s0 := s₀)
      (a := a) (b := b) hς (q - 1 / 2)]
    congr 1
    refine Prod.ext ?_ ?_
    · show 1 / 2 - ς / 4 + q * (1 / 2 + ς / 4 - (1 / 2 - ς / 4)) = 1 / 2 + ς * (q - 1 / 2) / 2
      ring
    · show q = 1 / 2 + (q - 1 / 2)
      ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hxr, hxlo, hxhi]
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨1 / 2 + 2 * (t - s₀) / a, ⟨?_, ?_⟩, ?_⟩
      · have : -(1 / 2) < 2 * (t - s₀) / a := by
          rw [lt_div_iff₀ ha]
          linarith [ht.1]
        linarith
      · have : 2 * (t - s₀) / a < 1 / 2 := by
          rw [div_lt_iff₀ ha]
          linarith [ht.2]
        linarith
      · show x.square (chord x.xbot x.xtop _) = _
        rw [hchord]
        congr 1
        field_simp
        ring
    · rintro ⟨q, hq, rfl⟩
      refine ⟨s₀ + a * (q - 1 / 2) / 2, ⟨?_, ?_⟩, (hchord q).symm⟩
      · nlinarith [hq.1]
      · nlinarith [hq.2]
  · intro t ht q hq h
    rw [hxlo, hxhi] at ht
    rw [hxr, hxsq] at h ⊢
    obtain ⟨h1, -⟩ := hfront t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) q hq h
    rw [det3_fderiv_shearedSquare hγd, h1]
    simp only [det3]
    ring
  · intro t ht q hq h
    rw [hxlo, hxhi] at ht
    rw [hxr, hxsq] at h ⊢
    exact (hfront t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) q hq h).2

/-- **Sheared squares of a ribbon exist.** Every neighbourhood `U` of an interior point of a
ribbon `r` of a diagram contains a sheared square of `r` at that point, with an upward
direction, which lies in the open cube, misses the plaques and meets the ribbons only in points
of `r` with parameters in the open window of radius `ρ` about the parameter `s₀` of the point;
the window is inside `(0, 1)`, and on it the determinants of the velocity of the ribbon with
the direction and the framing vector at `s₀`, and with the direction and the framing, have the
sign of the square. -/
theorem exists_shearedSquare_strand (D : Diagram A B) (r : Fin D.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (D.strand r s₀)) :
    ∃ V0 : ℝ × ℝ × ℝ, 0 < V0.2.2 ∧ ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ ρ a b : ℝ, 0 < a ∧ a ≤ ρ ∧
      0 < b ∧ 0 < s₀ - ρ ∧ s₀ + ρ < 1 ∧
      (∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (D.strand r) s) V0 (D.framing r s₀)) ∧
      (∀ s, |s - s₀| ≤ ρ → 0 < ς * det3 (deriv (D.strand r) s) V0 (D.framing r s)) ∧
      (∀ q ∈ unitSquare, shearedSquare (D.strand r) V0 s₀ a b ς q ∈ U) ∧
      (∀ q ∈ unitSquare, shearedSquare (D.strand r) V0 s₀ a b ς q ∈ openCube) ∧
      (∀ q ∈ unitSquare, ∀ c, ∀ q' ∈ unitSquare,
        shearedSquare (D.strand r) V0 s₀ a b ς q ≠ D.plaque c q') ∧
      ∀ q ∈ unitSquare, ∀ r' s, s ∈ Icc (0 : ℝ) 1 →
        D.strand r' s = shearedSquare (D.strand r) V0 s₀ a b ς q → r' = r ∧ |s - s₀| < ρ := by
  have hγ := D.strand_contDiff r
  have hγ1 : ContDiff ℝ 1 (D.strand r) := hγ.of_le (by norm_cast)
  have hs₀' : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀.1.le, hs₀.2.le⟩
  obtain ⟨V0, hV0, ς, hς, ρ, hρ, hW, hfr⟩ := exists_shearedSquare_window hγ1
    (D.framing_contDiff r).continuous s₀ (D.framing_independent r s₀ hs₀')
  obtain ⟨δ, hδ0, hδρ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ δ < s₀ ∧ δ < 1 - s₀ := by
    refine ⟨min ρ (min s₀ (1 - s₀)) / 2, ?_, ?_, ?_, ?_⟩
    · exact half_pos (lt_min hρ (lt_min hs₀.1 (sub_pos.2 hs₀.2)))
    · have := min_le_left ρ (min s₀ (1 - s₀))
      linarith
    · have := (min_le_right ρ (min s₀ (1 - s₀))).trans (min_le_left _ _)
      linarith [hs₀.1]
    · have := (min_le_right ρ (min s₀ (1 - s₀))).trans (min_le_right _ _)
      linarith [hs₀.2]
  -- the square is taken in a neighbourhood that misses the rest of the diagram
  have e1 : ∀ᶠ p in 𝓝 (D.strand r s₀), ∀ r', r' ≠ r → ∀ s ∈ Icc (0 : ℝ) 1,
      D.strand r' s ≠ p := by
    rw [Filter.eventually_all]
    intro r'
    by_cases hr' : r' = r
    · exact Filter.Eventually.of_forall fun _ h => absurd hr' h
    · have hc : IsClosed (D.strand r' '' Icc 0 1) :=
        (isCompact_Icc.image (D.strand_contDiff r').continuous).isClosed
      have hn : D.strand r s₀ ∉ D.strand r' '' Icc 0 1 := by
        rintro ⟨s, hs, h⟩
        exact hr' (D.strand_injective r' r s s₀ hs hs₀' h).1
      filter_upwards [hc.isOpen_compl.mem_nhds hn] with p hp _ s hs h
      exact hp ⟨s, hs, h⟩
  have e2 : ∀ᶠ p in 𝓝 (D.strand r s₀), ∀ c, ∀ q ∈ unitSquare, D.plaque c q ≠ p := by
    rw [Filter.eventually_all]
    intro c
    have hc : IsClosed (D.plaque c '' unitSquare) :=
      ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed
    have hn : D.strand r s₀ ∉ D.plaque c '' unitSquare := by
      rintro ⟨q, hq, h⟩
      obtain ⟨e, top, -, he, -⟩ := D.strand_plaque r c s₀ q hs₀' hq h.symm
      cases e
      · exact hs₀.1.ne' (by simpa [level] using he)
      · exact hs₀.2.ne (by simpa [level] using he)
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with p hp q hq h
    exact hp ⟨q, hq, h⟩
  have e3 : ∀ᶠ p in 𝓝 (D.strand r s₀), ∀ s ∈ Icc (0 : ℝ) 1 \ Ioo (s₀ - δ) (s₀ + δ),
      D.strand r s ≠ p := by
    have hc : IsClosed (D.strand r '' (Icc 0 1 \ Ioo (s₀ - δ) (s₀ + δ))) :=
      ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed
    have hn : D.strand r s₀ ∉ D.strand r '' (Icc 0 1 \ Ioo (s₀ - δ) (s₀ + δ)) := by
      rintro ⟨s, ⟨hs, hs'⟩, h⟩
      rcases (D.strand_injective r r s s₀ hs hs₀' h).2 with h1 | ⟨-, h1⟩
      · exact hs' (h1 ▸ ⟨by linarith, by linarith⟩)
      · have := abs_lt.2 (⟨by linarith [hs.1, hs₀.2], by linarith [hs.2, hs₀.1]⟩ :
          -1 < s - s₀ ∧ s - s₀ < 1)
        exact this.ne h1
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with p hp s hs h
    exact hp ⟨s, hs, h⟩
  have e4 : ∀ᶠ p in 𝓝 (D.strand r s₀), p ∈ openCube := by
    have hO : IsOpen openCube := by
      have h : openCube = (fun p : ℝ × ℝ × ℝ => p.1) ⁻¹' Ioo 0 1 ∩
          ((fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Ioo 0 1 ∩
            (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioo 0 1) := by
        ext p
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, mem_inter_iff,
          mem_preimage]
        tauto
      rw [h]
      exact (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)))
    refine hO.mem_nhds (D.strand_mem_openCube r s₀ hs₀' fun e _ => ?_)
    cases e
    · simpa [level] using hs₀.1.ne'
    · simpa [level] using hs₀.2.ne
  obtain ⟨a, b, ha, haδ, hb, hmem⟩ := exists_forall_shearedSquare_mem hγ1.continuous V0 s₀ hδ0
    (e1.and (e2.and (e3.and (e4.and hU))))
  refine ⟨V0, hV0, ς, hς, δ, a, b, ha, haδ, hb, by linarith, by linarith,
    fun s hs => hW s (by linarith), fun s hs => hfr s (by linarith),
    fun q hq => (hmem ς hς q hq).2.2.2.2, fun q hq => (hmem ς hς q hq).2.2.2.1,
    fun q hq c q' hq' h => (hmem ς hς q hq).2.1 c q' hq' h.symm, fun q hq r' s hs h => ?_⟩
  obtain ⟨h1, -, h3, -, -⟩ := hmem ς hς q hq
  have hr' : r' = r := by
    by_contra hne
    exact h1 r' hne s hs h
  subst hr'
  refine ⟨rfl, ?_⟩
  have hs' : s ∈ Ioo (s₀ - δ) (s₀ + δ) := by
    by_contra hns
    exact h3 s ⟨hs, hns⟩ h
  exact abs_lt.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

/-- Every interior point of a ribbon of a diagram lies on the arc of a cut whose square is in a
given neighbourhood of the point and whose arc is a chord of the square. -/
theorem exists_cut (D : Diagram A B) (r : Fin D.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (D.strand r s₀)) :
    ∃ x : D.Cut, x.r = r ∧ x.lo < s₀ ∧ s₀ < x.hi ∧ x.square '' unitSquare ⊆ U ∧ x.IsChord := by
  obtain ⟨V0, hV0, ς, hς, ρ, a, b, ha, haρ, hb, hlo, hhi, hW, hdet, hmem, hcube, hpl, hrest⟩ :=
    D.exists_shearedSquare_strand r hs₀ hU
  have hγd : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  have haρ' : a ≤ 2 * ρ := by linarith
  obtain ⟨x, hxr, hxlo, hxhi, -, hxsq, -, -, hx⟩ := D.exists_cut_shearedSquare r hV0 hς ha haρ hb
    hlo hhi (injOn_shearedSquare hγd hς hW ha haρ' hb)
    (fun q hq => injective_fderiv_shearedSquare hγd hς hW ha haρ' hb hq)
    (fun q hq s hs => eq_shearedSquare_iff hγd hς hW ha haρ' hb hq hs) hdet hcube hpl
    fun q hq r' s hs h => ⟨(hrest q hq r' s hs h).1, (hrest q hq r' s hs h).2.le⟩
  refine ⟨x, hxr, by rw [hxlo]; linarith, by rw [hxhi]; linarith, ?_, hx⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [hxsq]
  exact hmem q hq

/-! ### Chains of erasures to a diagram without annular ribbons -/

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-- The diagram of a cut whose arc is a chord is obtained by erasing the mark on the square of
the cut. -/
theorem erasesIn (h : x.IsChord) {K : Set (ℝ × ℝ × ℝ)} (hK : x.square '' unitSquare ⊆ K) :
    ErasesIn K x.diagram D :=
  ⟨x.coupon, x.xbot, x.xtop, x.isErasure_diagram h, by rw [plaque_coupon]; exact hK⟩

/-- An annulus of the diagram with a coupon inserted at a cut passes through a point of an
annulus of the diagram, other than the ribbon of the cut. -/
theorem exists_strand_eq_of_annular {ρ : Fin x.diagram.graph.ribbons}
    (hρ : x.diagram.graph.annular ρ = true) :
    ∃ r', D.graph.annular r' = true ∧ r' ≠ x.r ∧ ∃ s, x.diagram.strand ρ 0 = D.strand r' s := by
  obtain ⟨r', hr', hne, hst⟩ := x.exists_annular_of_annular hρ
  refine ⟨r', hr', hne, ?_⟩
  have h1 := x.assembly.strand_apply ρ (x.assembly.M.len_pos _) (u := 0)
    (left_mem_Icc.2 zero_le_one)
  have h2 : x.diagram.strand ρ 0 = x.assembly.strand ρ 0 := rfl
  rw [h2]
  have h3 : ((0 : ℕ) + (0 : ℝ)) / (x.assembly.M.len (x.assembly.chain ρ) : ℝ) = 0 := by simp
  rw [h3, x.assembly.M.piece_zero, hst] at h1
  exact ⟨_, h1⟩

/-- Every annulus of the diagram with a coupon inserted at a cut contains an annulus of the
diagram. -/
theorem exists_range_subset_of_annular {ρ : Fin x.diagram.graph.ribbons}
    (hρ : x.diagram.graph.annular ρ = true) :
    ∃ r', D.graph.annular r' = true ∧ range (D.strand r') ⊆ x.diagram.strand ρ '' Icc 0 1 := by
  obtain ⟨r', hr', hne, s, hs⟩ := x.exists_strand_eq_of_annular hρ
  refine ⟨r', hr', ?_⟩
  -- the annulus `r'` of the diagram lies on the ribbons of the diagram with the coupon
  have hsub : range (D.strand r') ⊆ ⋃ ρ', x.diagram.strand ρ' '' Icc 0 1 := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := exists_fract_eq t
    have ht : t + n ∈ Icc (0 : ℝ) 1 := ⟨hn.1, hn.2.le⟩
    have hz : (D.strand r' (t + n),
        ((1 : ℝ) * outward (D.graph.dir r')) • deriv (D.strand r') (t + n),
        (1 : ℝ) • D.framing r' (t + n) + (0 : ℝ) • deriv (D.strand r') (t + n),
        D.colouring.ribbon r') ∈ x.diagram.figure.1 := by
      rw [x.figure_diagram_fst]
      refine ⟨⟨r', t + n, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
      rintro ⟨t', ht', h'⟩
      exact hne (D.strand_injective x.r r' t' (t + n)
        ⟨by linarith [ht'.1, x.lo_pos], by linarith [ht'.2, x.hi_lt_one]⟩ ht h').1.symm
    obtain ⟨ρ', s', hs', a, -, b, -, c, he⟩ := hz
    refine mem_iUnion.2 ⟨ρ', s', hs', ?_⟩
    rw [← D.strand_add_intCast hr' t n]
    exact (congrArg Prod.fst he).symm
  obtain ⟨ρ', -, hρ'⟩ := x.diagram.exists_annular_of_range_subset
    (D.strand_contDiff r').continuous (D.annular_periodic r' hr').1
    (fun _ _ h => D.exists_int_of_strand_eq hr' h) hsub
  -- that ribbon is `ρ`
  obtain ⟨s', hs', he⟩ := hρ' ⟨s, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have := (x.diagram.strand_injective ρ' ρ s' 0 hs' h0 (he.trans hs.symm)).1
  rwa [this] at hρ'

/-- If every annulus of a diagram meets a set, so does every annulus of the diagram with a
coupon inserted at a cut. -/
theorem exists_strand_mem_of_annular {K : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ r, D.graph.annular r = true → ∃ s, D.strand r s ∈ K)
    {ρ : Fin x.diagram.graph.ribbons} (hρ : x.diagram.graph.annular ρ = true) :
    ∃ s, x.diagram.strand ρ s ∈ K := by
  obtain ⟨r', hr', hsub⟩ := x.exists_range_subset_of_annular hρ
  obtain ⟨s, hs⟩ := hK r' hr'
  obtain ⟨s', -, he⟩ := hsub ⟨s, rfl⟩
  exact ⟨s', by rw [he]; exact hs⟩

end Cut

/-- **A mark through any point.** Every neighbourhood of an interior point of a ribbon of a
diagram contains the square of a mark, on a diagram from which the given one is obtained by
erasing the mark, such that the point lies on the chord of the mark. -/
theorem exists_isErasure_of_mem_nhds (D : Diagram A B) (r : Fin D.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (D.strand r s₀)) :
    ∃ (W : Diagram A B) (c : Fin W.graph.coupons) (x₀ x₁ : ℝ), W.IsErasure c x₀ x₁ D ∧
      W.plaque c '' unitSquare ⊆ U ∧
      D.strand r s₀ ∈ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1 := by
  obtain ⟨x, hxr, hlo, hhi, hxU, hx⟩ := D.exists_cut r hs₀ hU
  refine ⟨x.diagram, x.coupon, x.xbot, x.xtop, x.isErasure_diagram hx, ?_, ?_⟩
  · rw [Cut.plaque_coupon]
    exact hxU
  · rw [Cut.plaque_coupon, ← hx.arc_eq, hxr]
    exact ⟨s₀, ⟨hlo, hhi⟩, rfl⟩

/-- **Marked presentations exist.** Let `K` be an open set that meets every annulus of a
diagram. Then the diagram is obtained from a diagram without annular ribbons by erasing marks
one after the other, the squares of which lie in `K`. -/
theorem exists_erases_of_isOpen (D : Diagram A B) {K : Set (ℝ × ℝ × ℝ)} (hK : IsOpen K)
    (hD : ∀ r, D.graph.annular r = true → ∃ s, D.strand r s ∈ K) :
    ∃ W : Diagram A B, Relation.ReflTransGen (ErasesIn K) W D ∧
      ∀ r, W.graph.annular r = false := by
  induction hn : D.graph.numCircles using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hall : ∀ r, D.graph.annular r = false
    · exact ⟨D, Relation.ReflTransGen.refl, hall⟩
    · push Not at hall
      obtain ⟨r, hr⟩ := hall
      have hr : D.graph.annular r = true := by simpa using hr
      -- a point of the annulus in `K` with a parameter strictly between `0` and `1`
      obtain ⟨s₀, hs₀, hs₀K⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) 1, D.strand r s₀ ∈ K := by
        obtain ⟨s, hs⟩ := hD r hr
        have hopen : IsOpen (D.strand r ⁻¹' K) := hK.preimage (D.strand_contDiff r).continuous
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen s hs
        by_cases hfr : Int.fract s = 0
        · -- move the parameter off the integers
          set δ : ℝ := min (ε / 2) (1 / 2) with hδ
          have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
          have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
          have hδε : δ ≤ ε / 2 := min_le_left _ _
          have hmem : D.strand r (s + δ) ∈ K := by
            refine hball ?_
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
            linarith
          have hsfl : s = ⌊s⌋ := by
            have := Int.self_sub_floor s
            rw [hfr] at this
            linarith
          refine ⟨δ, ⟨hδ0, by linarith⟩, ?_⟩
          have h1 := D.strand_add_intCast hr δ ⌊s⌋
          rw [← h1]
          have h2 : δ + (⌊s⌋ : ℝ) = s + δ := by
            rw [add_comm]
            congr 1
            exact hsfl.symm
          rw [h2]
          exact hmem
        · refine ⟨Int.fract s, ⟨lt_of_le_of_ne (Int.fract_nonneg s) (Ne.symm hfr),
            Int.fract_lt_one s⟩, ?_⟩
          have h1 := D.strand_add_intCast hr s (-⌊s⌋)
          have h2 : s + ((-⌊s⌋ : ℤ) : ℝ) = Int.fract s := by
            rw [Int.cast_neg, Int.fract]
            ring
          rw [h2] at h1
          rw [h1]
          exact hs
      obtain ⟨x, hxr, -, -, hxK, hchord⟩ := D.exists_cut r hs₀ (hK.mem_nhds hs₀K)
      have hlt : x.diagram.graph.numCircles < n := by
        rw [← hn]
        exact x.numCircles_diagram_lt (by rw [hxr]; exact hr)
      obtain ⟨W, hW, hWa⟩ := ih _ hlt x.diagram
        (fun ρ hρ => x.exists_strand_mem_of_annular hD hρ) rfl
      exact ⟨W, hW.tail (x.erasesIn hchord hxK), hWa⟩

end Diagram

end RibbonGraphB

end
