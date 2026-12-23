/-
One ribbon of a smooth family of ribbons without coupons is replaced on a window of its
parameters by another smooth family of framed arcs.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ReplaceStrands

/-!
# Replacing a window of one ribbon in a family

Let `γ r (s, ·)`, framed by `ν r (s, ·)`, be a smooth family of curves numbered by the ribbons of
a diagram `E` without coupons, with the ends of `E`. It need not be embedded: one ribbon `ρ` may
meet the others on a window `[t₁, t₂]` of its parameters. The window is replaced by a smooth
family of framed arcs `G (s, ·)`, `N (s, ·)` that agrees with `γ ρ`, `ν ρ` outside the window.
If, for every parameter, the new arc is embedded and misses the rest of the family, and the rest
of the family is embedded, the new curves are the ribbons of diagrams with the graph of `E`, and
the tangles of the diagrams of any two parameters are fixed-end isotopic.

* `RibbonGraphB.Diagram.replaceStrand`: the family with the ribbon `ρ` replaced (continued with
  the period `1` when `ρ` is an annulus).
* `RibbonGraphB.Diagram.contDiffOn_comp_fract`: the continuation with the period `1` of a
  family of curves that agrees outside a window of `(0, 1)` with a family of periodic curves is
  smooth.
* `RibbonGraphB.Diagram.exists_fixedEndIsotopic_of_windowFamily`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-! ### Continuation with the period `1` -/

/-- A number within `min t₁ (1 - t₂)` of an integer has its fractional part outside
`[t₁, t₂]`. -/
theorem fract_notMem_Icc {t₁ t₂ t₀ t : ℝ} (hf : Int.fract t₀ = 0)
    (h : |t - t₀| < min t₁ (1 - t₂)) : Int.fract t ∉ Icc t₁ t₂ := by
  have hk : t₀ = ⌊t₀⌋ := by
    have := Int.self_sub_floor t₀
    rw [hf] at this
    linarith
  rw [abs_lt] at h
  have h1 := min_le_left t₁ (1 - t₂)
  have h2 := min_le_right t₁ (1 - t₂)
  intro hmem
  have hlt := Int.fract_lt_one t
  have hnn := Int.fract_nonneg t
  by_cases hge : t₀ ≤ t
  · have hfl : ⌊t⌋ = ⌊t₀⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith [hmem.1, hmem.2]⟩
    have e : Int.fract t = t - t₀ := by
      rw [← Int.self_sub_floor, hfl, ← hk]
    linarith [hmem.1]
  · have hfl : ⌊t⌋ = ⌊t₀⌋ - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith [hmem.1, hmem.2], by linarith⟩
    have e : Int.fract t = t - t₀ + 1 := by
      rw [← Int.self_sub_floor, hfl]
      push_cast
      linarith
    linarith [hmem.2]

/-- A function of period `1` takes the same value at a number and at its fractional part. -/
theorem _root_.Function.Periodic.map_fract {V : Type*} {f : ℝ → V} (h : Function.Periodic f 1)
    (t : ℝ) : f (Int.fract t) = f t := by
  have := h.sub_int_mul_eq (x := t) ⌊t⌋
  rwa [mul_one, Int.self_sub_floor] at this

/-- **Continuation with the period `1`.** Let `G (x, ·)` and `g (x, ·)` be curves that depend
smoothly on a parameter `x` of an open set, the curves `g (x, ·)` of period `1`, and let the two
agree outside a window `[t₁, t₂]` inside `(0, 1)`. Then the curves `t ↦ G (x, fract t)` depend
smoothly on the parameter. -/
theorem contDiffOn_comp_fract {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Set ℝ}
    (hΩ : IsOpen Ω) {G g : ℝ × ℝ → V} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₂ < 1)
    (hG : ContDiffOn ℝ ∞ G (Ω ×ˢ univ)) (hg : ContDiffOn ℝ ∞ g (Ω ×ˢ univ))
    (hper : ∀ x ∈ Ω, Function.Periodic (fun t => g (x, t)) 1)
    (heq : ∀ x ∈ Ω, ∀ t, t ∉ Icc t₁ t₂ → G (x, t) = g (x, t)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => G (z.1, Int.fract z.2)) (Ω ×ˢ univ) := by
  have hopen : IsOpen (Ω ×ˢ (univ : Set ℝ)) := hΩ.prod isOpen_univ
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hzΩ : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.1 ∈ Ω :=
    continuous_fst.continuousAt.eventually (hΩ.mem_nhds hz.1)
  by_cases hf : Int.fract z.2 = 0
  · refine (hg.contDiffAt (hopen.mem_nhds hz)).congr_of_eventuallyEq ?_
    have hε : 0 < min t₁ (1 - t₂) := lt_min ht₁ (by linarith)
    have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 z, |y.2 - z.2| < min t₁ (1 - t₂) := by
      have hc : ContinuousAt (fun y : ℝ × ℝ => |y.2 - z.2|) z := by fun_prop
      refine hc.eventually (gt_mem_nhds ?_)
      simpa using hε
    filter_upwards [hzΩ, hnear] with y hyΩ hy
    show G (y.1, Int.fract y.2) = g y
    rw [heq y.1 hyΩ _ (fract_notMem_Icc hf hy)]
    exact (hper y.1 hyΩ).map_fract y.2
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => G (y.1, y.2 - ⌊z.2⌋)) z := by
      have hG' : ContDiffAt ℝ ∞ G (z.1, z.2 - ⌊z.2⌋) :=
        hG.contDiffAt (hopen.mem_nhds ⟨hz.1, mem_univ _⟩)
      exact hG'.comp z (by fun_prop)
    refine h1.congr_of_eventuallyEq ?_
    have hfr : 0 < Int.fract z.2 := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hf)
    have hI : Ioo (⌊z.2⌋ : ℝ) (⌊z.2⌋ + 1) ∈ 𝓝 z.2 :=
      Ioo_mem_nhds (by have := Int.self_sub_floor z.2; linarith) (Int.lt_floor_add_one _)
    have hnear : ∀ᶠ y : ℝ × ℝ in 𝓝 z, y.2 ∈ Ioo (⌊z.2⌋ : ℝ) (⌊z.2⌋ + 1) :=
      continuous_snd.continuousAt.eventually hI
    filter_upwards [hnear] with y hy
    have hfl : ⌊y.2⌋ = ⌊z.2⌋ := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
    show G (y.1, Int.fract y.2) = G (y.1, y.2 - ⌊z.2⌋)
    rw [← Int.self_sub_floor, hfl]

/-! ### The family with one ribbon replaced -/

/-- The family of curves `γ` with the curve `ρ` replaced by `G`, continued with the period `1`
when `ρ` is an annulus of the graph `Γ`. -/
def replaceStrand (Γ : RibbonGraphB) (ρ : Fin Γ.ribbons)
    (γ : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (G : ℝ × ℝ → ℝ × ℝ × ℝ) (r : Fin Γ.ribbons)
    (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if r = ρ then (if Γ.annular ρ = true then G (z.1, Int.fract z.2) else G z) else γ r z

section Replace

variable {Γ : RibbonGraphB} {ρ : Fin Γ.ribbons} {γ : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {G : ℝ × ℝ → ℝ × ℝ × ℝ} {t₁ t₂ : ℝ}

/-- The other curves are not changed. -/
theorem replaceStrand_of_ne {r : Fin Γ.ribbons} (h : r ≠ ρ) (z : ℝ × ℝ) :
    replaceStrand Γ ρ γ G r z = γ r z :=
  if_neg h

/-- On `[0, 1]` the new curve is `G`. -/
theorem replaceStrand_self {x t : ℝ} (h01 : Γ.annular ρ = true → G (x, 0) = G (x, 1))
    (ht : t ∈ Icc (0 : ℝ) 1) : replaceStrand Γ ρ γ G ρ (x, t) = G (x, t) := by
  unfold replaceStrand
  rw [if_pos rfl]
  split_ifs with h
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, Int.fract_one]
      exact h01 h
    · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
  · rfl

/-- Near a parameter of `(0, 1)` the new curve is `G`. -/
theorem replaceStrand_eventuallyEq {x t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (fun t' => replaceStrand Γ ρ γ G ρ (x, t')) =ᶠ[𝓝 t] fun t' => G (x, t') := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
  show replaceStrand Γ ρ γ G ρ (x, t') = G (x, t')
  unfold replaceStrand
  rw [if_pos rfl]
  split_ifs with h
  · rw [Int.fract_eq_self.2 ⟨ht'.1.le, ht'.2⟩]
  · rfl

/-- Near a parameter of `[0, 1]` outside the window the new curve is the old one. -/
theorem replaceStrand_eventuallyEq_of_notMem {x t : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₂ < 1)
    (hper : Γ.annular ρ = true → Function.Periodic (fun t => γ ρ (x, t)) 1)
    (hout : ∀ t, t ∉ Icc t₁ t₂ → G (x, t) = γ ρ (x, t)) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ∉ Icc t₁ t₂) :
    (fun t' => replaceStrand Γ ρ γ G ρ (x, t')) =ᶠ[𝓝 t] fun t' => γ ρ (x, t') := by
  have hopen : ∀ᶠ t' in 𝓝 t, t' ∉ Icc t₁ t₂ := isClosed_Icc.isOpen_compl.mem_nhds h
  by_cases ha : Γ.annular ρ = true
  · have key : ∀ᶠ t' in 𝓝 t, Int.fract t' ∉ Icc t₁ t₂ := by
      by_cases hf : Int.fract t = 0
      · have hε : 0 < min t₁ (1 - t₂) := lt_min ht₁ (by linarith)
        have hc : ContinuousAt (fun t' : ℝ => |t' - t|) t := by fun_prop
        have hnear := hc.eventually
          (gt_mem_nhds (by simpa using hε : |t - t| < min t₁ (1 - t₂)))
        filter_upwards [hnear] with t' ht'
        exact fract_notMem_Icc hf ht'
      · have h0 : t ≠ 0 := fun h0 => hf (by rw [h0, Int.fract_zero])
        have h1 : t ≠ 1 := fun h1 => hf (by rw [h1, Int.fract_one])
        have hI : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
        filter_upwards [hopen, Ioo_mem_nhds hI.1 hI.2] with t' h1' h2'
        rwa [Int.fract_eq_self.2 ⟨h2'.1.le, h2'.2⟩]
    filter_upwards [key] with t' ht'
    show replaceStrand Γ ρ γ G ρ (x, t') = γ ρ (x, t')
    unfold replaceStrand
    rw [if_pos rfl, if_pos ha, hout _ ht']
    exact (hper ha).map_fract t'
  · filter_upwards [hopen] with t' ht'
    show replaceStrand Γ ρ γ G ρ (x, t') = γ ρ (x, t')
    unfold replaceStrand
    rw [if_pos rfl, if_neg ha, hout _ ht']

end Replace

/-- **Replacing a window of one ribbon in a family.** Let `E` be a diagram without coupons
between centred boundaries, and let `γ r (s, ·)`, with vector fields `ν r (s, ·)`, be curves
numbered by the ribbons of `E`, jointly smooth for `s` in an open interval, of period `1` for the
annuli, that agree with the ribbons of `E` near the ends of the ribbons that are not annuli.
Let `G (s, ·)`, with the vector field `N (s, ·)`, be jointly smooth curves that agree with
`γ ρ (s, ·)` and `ν ρ (s, ·)` outside a window `[t₁, t₂]` inside `(0, 1)`. Suppose that, for
every `s` of the interval: two points of the curves `γ r (s, ·)` at parameters of `[0, 1]`, none
of them in the window of `ρ`, agree only for the same curve, at the same parameter or at the two
ends of an annulus; the arc of `G (s, ·)` over the window is injective and misses these points;
the velocities and the vector fields are linearly independent, for `γ` and `ν` off the window of
`ρ` and for `G` and `N` on the window; and the points lie in the open cube, except the ends of
the curves that are not annuli. Then for any two parameters of the interval there are diagrams
with the graph and the colours of `E` whose ribbons are the curves `γ r (s, ·)` with the window
of `ρ` replaced by the arc of `G (s, ·)`, and the tangles of the two diagrams are fixed-end
isotopic. -/
theorem exists_fixedEndIsotopic_of_windowFamily (hA : A.IsCentred) (hB : B.IsCentred)
    (E : Diagram A B) (h0 : E.graph.coupons = 0) {a b : ℝ}
    {γ ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hper : ∀ s ∈ Ioo a b, ∀ r, E.graph.annular r = true →
      Function.Periodic (fun t => γ r (s, t)) 1 ∧ Function.Periodic (fun t => ν r (s, t)) 1)
    (hend : ∀ s ∈ Ioo a b, ∀ r, E.graph.annular r = false → ∀ e : Bool,
      (fun t => γ r (s, t)) =ᶠ[𝓝 (level e)] E.strand r ∧
        (fun t => ν r (s, t)) =ᶠ[𝓝 (level e)] E.framing r)
    (ρ : Fin E.graph.ribbons) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₂ < 1)
    {G N : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ioo a b ×ˢ univ)) (hN : ContDiffOn ℝ ∞ N (Ioo a b ×ˢ univ))
    (hout : ∀ s ∈ Ioo a b, ∀ t, t ∉ Icc t₁ t₂ →
      G (s, t) = γ ρ (s, t) ∧ N (s, t) = ν ρ (s, t))
    (hinj : ∀ s ∈ Ioo a b, ∀ r r' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      ¬(r = ρ ∧ t ∈ Icc t₁ t₂) → ¬(r' = ρ ∧ t' ∈ Icc t₁ t₂) → γ r (s, t) = γ r' (s, t') →
        r = r' ∧ (t = t' ∨ E.graph.annular r = true ∧ |t - t'| = 1))
    (hGinj : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, ∀ t' ∈ Icc t₁ t₂, G (s, t) = G (s, t') → t = t')
    (hGne : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = ρ ∧ t' ∈ Icc t₁ t₂) → G (s, t) ≠ γ r' (s, t'))
    (hind : ∀ s ∈ Ioo a b, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ¬(r = ρ ∧ t ∈ Icc t₁ t₂) →
      LinearIndependent ℝ ![deriv (fun t => γ r (s, t)) t, ν r (s, t)])
    (hGind : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂,
      LinearIndependent ℝ ![deriv (fun t => G (s, t)) t, N (s, t)])
    (hcube : ∀ s ∈ Ioo a b, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ¬(r = ρ ∧ t ∈ Icc t₁ t₂) →
      (E.graph.annular r = false → t ∈ Ioo (0 : ℝ) 1) → γ r (s, t) ∈ openCube)
    (hGcube : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, G (s, t) ∈ openCube)
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    ∃ F F' : Diagram A B,
      ∃ h : F.HasStrands E.graph (fun r t => replaceStrand E.graph ρ γ G r (s, t))
        (fun r t => replaceStrand E.graph ρ ν N r (s, t)),
      ∃ h' : F'.HasStrands E.graph (fun r t => replaceStrand E.graph ρ γ G r (s', t))
        (fun r t => replaceStrand E.graph ρ ν N r (s', t)),
      (∀ r, F.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      (∀ r, F'.colouring.ribbon (h'.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, F.IsTangle T → F'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  have hw : Icc t₁ t₂ ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨lt_of_lt_of_le ht₁ ht.1, lt_of_le_of_lt ht.2 ht₂⟩
  have h0n : (0 : ℝ) ∉ Icc t₁ t₂ := fun h => lt_irrefl _ (hw h).1
  have h1n : (1 : ℝ) ∉ Icc t₁ t₂ := fun h => lt_irrefl _ (hw h).2
  have hln : ∀ e : Bool, level e ∉ Icc t₁ t₂ := by
    intro e
    cases e
    · simpa [level] using h0n
    · simpa [level] using h1n
  have hl01 : ∀ e : Bool, level e ∈ Icc (0 : ℝ) 1 := by
    intro e
    cases e <;> simp [level]
  have hG01 : ∀ x ∈ Ioo a b, E.graph.annular ρ = true → G (x, 0) = G (x, 1) := by
    intro x hx ha
    rw [(hout x hx 0 h0n).1, (hout x hx 1 h1n).1]
    simpa using ((hper x hx ρ ha).1 0).symm
  have hN01 : ∀ x ∈ Ioo a b, E.graph.annular ρ = true → N (x, 0) = N (x, 1) := by
    intro x hx ha
    rw [(hout x hx 0 h0n).2, (hout x hx 1 h1n).2]
    simpa using ((hper x hx ρ ha).2 0).symm
  have valγ : ∀ x ∈ Ioo a b, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, replaceStrand E.graph ρ γ G r (x, t) =
      if r = ρ ∧ t ∈ Icc t₁ t₂ then G (x, t) else γ r (x, t) := by
    intro x hx r t ht
    by_cases hr : r = ρ
    · subst hr
      rw [replaceStrand_self (hG01 x hx) ht]
      split_ifs with h
      · rfl
      · exact (hout x hx t fun h' => h ⟨rfl, h'⟩).1
    · rw [replaceStrand_of_ne hr, if_neg fun h => hr h.1]
  have valν : ∀ x ∈ Ioo a b, ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, replaceStrand E.graph ρ ν N r (x, t) =
      if r = ρ ∧ t ∈ Icc t₁ t₂ then N (x, t) else ν r (x, t) := by
    intro x hx r t ht
    by_cases hr : r = ρ
    · subst hr
      rw [replaceStrand_self (hN01 x hx) ht]
      split_ifs with h
      · rfl
      · exact (hout x hx t fun h' => h ⟨rfl, h'⟩).2
    · rw [replaceStrand_of_ne hr, if_neg fun h => hr h.1]
  have smooth : ∀ {γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ × ℝ},
      (∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ)) → ContDiffOn ℝ ∞ G (Ioo a b ×ˢ univ) →
      (∀ x ∈ Ioo a b, E.graph.annular ρ = true → Function.Periodic (fun t => γ ρ (x, t)) 1) →
      (∀ x ∈ Ioo a b, ∀ t, t ∉ Icc t₁ t₂ → G (x, t) = γ ρ (x, t)) →
      ∀ r, ContDiffOn ℝ ∞ (replaceStrand E.graph ρ γ G r) (Ioo a b ×ˢ univ) := by
    intro γ G hγ hG hper hout r
    by_cases hr : r = ρ
    · subst hr
      by_cases ha : E.graph.annular r = true
      · have e : replaceStrand E.graph r γ G r = fun z : ℝ × ℝ => G (z.1, Int.fract z.2) := by
          funext z
          simp [replaceStrand, ha]
        rw [e]
        exact contDiffOn_comp_fract isOpen_Ioo ht₁ ht₂ hG (hγ r) (fun x hx => hper x hx ha) hout
      · have e : replaceStrand E.graph r γ G r = G := by
          funext z
          simp [replaceStrand, ha]
        rw [e]
        exact hG
    · have e : replaceStrand E.graph ρ γ G r = γ r := funext fun z => replaceStrand_of_ne hr z
      rw [e]
      exact hγ r
  have periodic : ∀ {γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ × ℝ}
      (x : ℝ) (r : Fin E.graph.ribbons), E.graph.annular r = true →
      Function.Periodic (fun t => γ r (x, t)) 1 →
      Function.Periodic (fun t => replaceStrand E.graph ρ γ G r (x, t)) 1 := by
    intro γ G x r ha hp t
    by_cases hr : r = ρ
    · subst hr
      simp [replaceStrand, ha, Int.fract_add_one]
    · simp only [replaceStrand_of_ne hr]
      exact hp t
  have ends : ∀ {γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ × ℝ}
      {f : ℝ → ℝ × ℝ × ℝ} (x : ℝ) (r : Fin E.graph.ribbons) (e : Bool),
      E.graph.annular r = false → (∀ t, t ∉ Icc t₁ t₂ → G (x, t) = γ ρ (x, t)) →
      (fun t => γ r (x, t)) =ᶠ[𝓝 (level e)] f →
      (fun t => replaceStrand E.graph ρ γ G r (x, t)) =ᶠ[𝓝 (level e)] f := by
    intro γ G f x r e ha hout hf
    by_cases hr : r = ρ
    · subst hr
      exact (replaceStrand_eventuallyEq_of_notMem ht₁ ht₂ (fun h => by simp [ha] at h) hout
        (hl01 e) (hln e)).trans hf
    · have e' : (fun t => replaceStrand E.graph ρ γ G r (x, t)) = fun t => γ r (x, t) :=
        funext fun t => replaceStrand_of_ne hr _
      rw [e']
      exact hf
  refine exists_fixedEndIsotopic_of_strandFamily hA hB E h0
    (smooth hγ hG (fun x hx ha => (hper x hx ρ ha).1) fun x hx t ht => (hout x hx t ht).1)
    (smooth hν hN (fun x hx ha => (hper x hx ρ ha).2) fun x hx t ht => (hout x hx t ht).2)
    (fun x hx r ha => ⟨periodic x r ha (hper x hx r ha).1, periodic x r ha (hper x hx r ha).2⟩)
    (fun x hx r ha e => ⟨ends x r e ha (fun t ht => (hout x hx t ht).1) (hend x hx r ha e).1,
      ends x r e ha (fun t ht => (hout x hx t ht).2) (hend x hx r ha e).2⟩)
    ?_ ?_ ?_ hs hs'
  · intro x hx r r' t t' ht ht' heq
    rw [valγ x hx r t ht, valγ x hx r' t' ht'] at heq
    by_cases h1 : r = ρ ∧ t ∈ Icc t₁ t₂
    · by_cases h2 : r' = ρ ∧ t' ∈ Icc t₁ t₂
      · rw [if_pos h1, if_pos h2] at heq
        exact ⟨h1.1.trans h2.1.symm, Or.inl (hGinj x hx t h1.2 t' h2.2 heq)⟩
      · rw [if_pos h1, if_neg h2] at heq
        exact absurd heq (hGne x hx t h1.2 r' t' ht' h2)
    · by_cases h2 : r' = ρ ∧ t' ∈ Icc t₁ t₂
      · rw [if_neg h1, if_pos h2] at heq
        exact absurd heq.symm (hGne x hx t' h2.2 r t ht h1)
      · rw [if_neg h1, if_neg h2] at heq
        exact hinj x hx r r' t t' ht ht' h1 h2 heq
  · intro x hx r t ht
    by_cases h1 : r = ρ ∧ t ∈ Icc t₁ t₂
    · obtain ⟨rfl, htw⟩ := h1
      rw [(replaceStrand_eventuallyEq (hw htw)).deriv_eq, replaceStrand_self (hN01 x hx) ht]
      exact hGind x hx t htw
    · rw [valν x hx r t ht, if_neg h1]
      by_cases hr : r = ρ
      · subst hr
        rw [(replaceStrand_eventuallyEq_of_notMem ht₁ ht₂ (fun ha => (hper x hx r ha).1)
          (fun t ht => (hout x hx t ht).1) ht fun h => h1 ⟨rfl, h⟩).deriv_eq]
        exact hind x hx r t ht h1
      · have e' : (fun t => replaceStrand E.graph ρ γ G r (x, t)) = fun t => γ r (x, t) :=
          funext fun t => replaceStrand_of_ne hr _
        rw [e']
        exact hind x hx r t ht h1
  · intro x hx r t ht hann
    rw [valγ x hx r t ht]
    split_ifs with h1
    · exact hGcube x hx t h1.2
    · exact hcube x hx r t ht h1 hann

end Diagram

end RibbonGraphB

end
