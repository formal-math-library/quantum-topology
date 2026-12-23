/-
The arc through a turning point of a tangle with one node: one arc has its only turning point
over the node, and every other arc is a strand.
-/
import Canon.Lemmas.Tangle.MorseOneLevels
import Canon.Lemmas.Tangle.StrandArc
import Canon.Lemmas.Analysis.LevelOrder
import Canon.Lemmas.Analysis.CriticalSigns

/-!
# The arc through a turning point of a tangle with one node

Let the only node of a tangle without closed components be a cup or a cap. The velocity of an arc
is horizontal at one parameter only, that of the node, so every arc but one is a strand, and along
the arc through the node the height increases on one side of the node and decreases on the other.

* `TangleB.IsOneNode.exists_isTurnArcAt`: the arc through the turning point and the strands.
* `TangleB.IsOneNode.hasNodeArcs_cup`, `TangleB.IsOneNode.hasNodeArcs_cap`: the two cases.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The height and the abscissa along an arc -/

/-- The derivative of the abscissa along an arc is the horizontal coordinate of the velocity. -/
private theorem hasDerivAt_arc_fst (T : TangleB a c) (i : Fin a) (t : ℝ) :
    HasDerivAt (fun s => (T.arc i s).1) (deriv (T.arc i) t).1 t :=
  ((((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).fst

/-- The vertical coordinate of the velocity of an arc is a differentiable function. -/
private theorem differentiable_deriv_arc_height (T : TangleB a c) (i : Fin a) :
    Differentiable ℝ fun t => (deriv (T.arc i) t).2.2 :=
  ((contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2.snd.snd).differentiable (by simp)

/-- The second derivative of a multiple of the height along an arc. -/
private theorem deriv_deriv_mul_arc_height (T : TangleB a c) (i : Fin a) (ε τ : ℝ) :
    deriv (deriv fun t => ε * (T.arc i t).2.2) τ =
      ε * deriv (deriv fun t => (T.arc i t).2.2) τ := by
  have hV : deriv (fun t => (T.arc i t).2.2) = fun t => (deriv (T.arc i) t).2.2 :=
    funext fun t => (T.hasDerivAt_arc_snd_snd i t).deriv
  have hf : deriv (fun t => ε * (T.arc i t).2.2) = fun t => ε * (deriv (T.arc i) t).2.2 :=
    funext fun t => ((T.hasDerivAt_arc_snd_snd i t).const_mul ε).deriv
  rw [hf, hV]
  exact ((T.differentiable_deriv_arc_height i τ).hasDerivAt.const_mul ε).deriv

/-- Along an arc whose velocity is horizontal at the parameter `τ` only, where the height times
`ε` has a nondegenerate maximum, the height times `ε` increases before `τ` and decreases after
it. -/
private theorem mul_deriv_arc_pos_and_neg (T : TangleB a c) (k : Fin a) {τ ε : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hε : ε ≠ 0) (h0 : (deriv (T.arc k) τ).2.2 = 0)
    (h2 : ε * deriv (deriv fun t => (T.arc k t).2.2) τ < 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc k) t).2.2 = 0 → t = τ) :
    (∀ t ∈ Ico (0 : ℝ) τ, 0 < ε * (deriv (T.arc k) t).2.2) ∧
      ∀ t ∈ Ioc τ (1 : ℝ), ε * (deriv (T.arc k) t).2.2 < 0 := by
  have hfd : ∀ t, HasDerivAt (fun t => ε * (T.arc k t).2.2) (ε * (deriv (T.arc k) t).2.2) t :=
    fun t => (T.hasDerivAt_arc_snd_snd k t).const_mul ε
  have hf : deriv (fun t => ε * (T.arc k t).2.2) = fun t => ε * (deriv (T.arc k) t).2.2 :=
    funext fun t => (hfd t).deriv
  have hA := MorseReparam.eventually_of_deriv_deriv_neg (h := fun t => ε * (T.arc k t).2.2)
    (fun t => (hfd t).differentiableAt)
    (by rw [hf]; exact (T.differentiable_deriv_arc_height k τ).const_mul ε)
    (by rw [(hfd τ).deriv, h0, mul_zero])
    (by rw [T.deriv_deriv_mul_arc_height k ε τ]; exact h2)
  have hg : Continuous fun t => ε * (deriv (T.arc k) t).2.2 :=
    continuous_const.mul (T.continuous_deriv_arc_height k)
  have hgne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → ε * (deriv (T.arc k) t).2.2 ≠ 0 :=
    fun t ht hne' => mul_ne_zero hε fun h => hne' (hne t ht h)
  constructor
  · intro t ht
    obtain ⟨r, hr, hrt⟩ := (hA.1.and (Ioo_mem_nhdsLT ht.2)).exists
    have hr' : 0 < ε * (deriv (T.arc k) r).2.2 := by
      have := hr.1
      rw [(hfd r).deriv] at this
      exact this
    rcases forall_pos_or_forall_neg_of_ne_zero hg (p := 0) (q := r) (fun u hu =>
      hgne u ⟨hu.1, by linarith [hu.2, hrt.2, hτ.2]⟩ (by linarith [hu.2, hrt.2] : u < τ).ne)
      with hp | hn
    · exact hp t ⟨ht.1, hrt.1.le⟩
    · exact absurd hr' (not_lt.2 (hn r ⟨by linarith [ht.1, hrt.1], le_rfl⟩).le)
  · intro t ht
    obtain ⟨r, hr, hrt⟩ := (hA.2.and (Ioo_mem_nhdsGT ht.1)).exists
    have hr' : ε * (deriv (T.arc k) r).2.2 < 0 := by
      have := hr.1
      rw [(hfd r).deriv] at this
      exact this
    rcases forall_pos_or_forall_neg_of_ne_zero hg (p := r) (q := 1) (fun u hu =>
      hgne u ⟨by linarith [hu.1, hrt.1, hτ.1], hu.2⟩ (by linarith [hu.1, hrt.1] : τ < u).ne')
      with hp | hn
    · exact absurd hr' (not_lt.2 (hp r ⟨le_rfl, by linarith [hrt.2, ht.2]⟩).le)
    · exact hn t ⟨hrt.2.le, ht.2⟩

/-- Along an arc on which the height times `ε` increases before the parameter `τ` and decreases
after it, the height times `ε` at the two ends is smaller than at `τ`. -/
private theorem mul_arc_height_lt (T : TangleB a c) (k : Fin a) {τ ε : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hb : ∀ t ∈ Ico (0 : ℝ) τ, 0 < ε * (deriv (T.arc k) t).2.2)
    (ha : ∀ t ∈ Ioc τ (1 : ℝ), ε * (deriv (T.arc k) t).2.2 < 0) :
    ε * (T.arc k 0).2.2 < ε * (T.arc k τ).2.2 ∧ ε * (T.arc k 1).2.2 < ε * (T.arc k τ).2.2 := by
  have hfd : ∀ t, HasDerivAt (fun t => ε * (T.arc k t).2.2) (ε * (deriv (T.arc k) t).2.2) t :=
    fun t => (T.hasDerivAt_arc_snd_snd k t).const_mul ε
  have hc : Continuous fun t => ε * (T.arc k t).2.2 :=
    continuous_const.mul (T.continuous_arc_height k)
  have hmono : StrictMonoOn (fun t => ε * (T.arc k t).2.2) (Icc 0 τ) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 τ) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [(hfd t).deriv]
      exact hb t ⟨ht.1.le, ht.2⟩
  have hanti : StrictAntiOn (fun t => ε * (T.arc k t).2.2) (Icc τ 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc τ 1) hc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [(hfd t).deriv]
      exact ha t ⟨ht.1, ht.2.le⟩
  exact ⟨hmono ⟨le_rfl, hτ.1.le⟩ ⟨hτ.1.le, le_rfl⟩ hτ.1,
    hanti ⟨le_rfl, hτ.2.le⟩ ⟨hτ.2.le, le_rfl⟩ hτ.2⟩

/-! ### The arc through the turning point -/

/-- **The arc through a turning point.**  In a tangle without closed components whose only node
is a turning point over `(x₀, z₀)`, a maximum of the height when `top` holds and a minimum
otherwise, one arc has its only turning point over the node and every other arc is a strand. -/
theorem IsOneNode.exists_isTurnArcAt {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g) {top s : Bool}
    (hg : g = some (.cup s) ∧ top = false ∨ g = some (.cap s) ∧ top = true) :
    ∃ (k : Fin a) (τ : ℝ), T.IsTurnArcAt k top s z₀ τ ∧ (T.arc k τ).1 = x₀ ∧
      ∀ i, i ≠ k → ∃ d, T.IsStrandArc i d := by
  have hturn : T.IsTurn (x₀, z₀) top s := by
    have hnode := h.node
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnode
    · exact hnode
  have hgne : g ≠ none := by
    rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Option.some_ne_none _
  have hnobox : ∀ b, g ≠ some (.box b) := by
    intro b
    rcases hg with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hz₀ := h.mem_Ioo hgne
  obtain ⟨κ, τ, hτd, hq, hcrit, hsec, hx', hsx, huniq⟩ := hturn
  rcases κ with k | j
  swap
  · exact j.elim0
  have hτI : τ ∈ Icc (0 : ℝ) 1 := hτd
  have hq' : proj (T.arc k τ) = (x₀, z₀) := hq
  have hX : (T.arc k τ).1 = x₀ := by
    have := congrArg Prod.fst hq'
    exact this
  have hZ : (T.arc k τ).2.2 = z₀ := by
    have := congrArg Prod.snd hq'
    exact this
  have hcrit' : (deriv (T.arc k) τ).2.2 = 0 := hcrit
  have hx'' : (deriv (T.arc k) τ).1 ≠ 0 := hx'
  have hsx' : s = true ↔ 0 < (deriv (T.arc k) τ).1 := hsx
  have huniq' : ∀ j ∈ T.jets, proj j.1 = (x₀, z₀) → j.1 = T.arc k τ := huniq
  -- the parameter of the node is an interior parameter
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hτI.1 fun h0 => ?_, lt_of_le_of_ne hτI.2 fun h1 => ?_⟩
    · rw [← h0] at hZ
      rcases (T.arc_zero_mem k).2.2.2 with h' | h'
      · exact hz₀.1.ne' (hZ.symm.trans h')
      · exact hz₀.2.ne (hZ.symm.trans h')
    · rw [h1] at hZ
      rcases (T.arc_one_mem k).2.2.2 with h' | h'
      · exact hz₀.1.ne' (hZ.symm.trans h')
      · exact hz₀.2.ne (hZ.symm.trans h')
  -- the second derivative of the height
  have hsec' : if top = true then deriv (deriv fun t => (T.arc k t).2.2) τ < 0
      else 0 < deriv (deriv fun t => (T.arc k t).2.2) τ := by
    have e : iteratedDeriv 2 (fun t => (T.arc k t).2.2) τ =
        deriv (deriv fun t => (T.arc k t).2.2) τ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← e]
    exact hsec
  -- the velocity is horizontal at the node only
  have honly : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 = 0 → i = k ∧ t = τ := by
    intro i t ht h0
    have hj : (T.arc i t, deriv (T.arc i) t) ∈ T.jets := Or.inl ⟨i, t, ht, rfl⟩
    exact T.arc_injective i k t ht τ hτI
      (huniq' _ hj (h.proj_eq_of_snd_snd_eq_zero hj h0).1)
  -- the signs that turn the node into a maximum passed from left to right
  obtain ⟨ε, hε1, hε2⟩ : ∃ ε : ℝ, (top = true → ε = 1) ∧ (top = false → ε = -1) :=
    ⟨if top = true then 1 else -1, fun h => by simp [h], fun h => by simp [h]⟩
  obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ : ℝ, (s = true → δ = 1) ∧ (s = false → δ = -1) :=
    ⟨if s = true then 1 else -1, fun h => by simp [h], fun h => by simp [h]⟩
  have hε0 : ε ≠ 0 := by
    cases top
    · rw [hε2 rfl]
      norm_num
    · rw [hε1 rfl]
      norm_num
  have hδ0 : δ ≠ 0 := by
    cases s
    · rw [hδ2 rfl]
      norm_num
    · rw [hδ1 rfl]
      norm_num
  have h2 : ε * deriv (deriv fun t => (T.arc k t).2.2) τ < 0 := by
    cases top
    · rw [hε2 rfl]
      simpa using hsec'
    · rw [hε1 rfl]
      simpa using hsec'
  have hfst : if s = true then 0 < (deriv (T.arc k) τ).1 else (deriv (T.arc k) τ).1 < 0 := by
    cases s
    · have : ¬ 0 < (deriv (T.arc k) τ).1 := fun hp => Bool.false_ne_true (hsx'.2 hp)
      simpa using lt_of_le_of_ne (not_lt.1 this) hx''
    · simpa using hsx'.1 rfl
  have hδpos : 0 < δ * (deriv (T.arc k) τ).1 := by
    cases s
    · rw [hδ2 rfl]
      have : (deriv (T.arc k) τ).1 < 0 := by simpa using hfst
      linarith
    · rw [hδ1 rfl]
      have : 0 < (deriv (T.arc k) τ).1 := by simpa using hfst
      linarith
  obtain ⟨hbefore, hafter⟩ := T.mul_deriv_arc_pos_and_neg k hτ hε0 hcrit' h2
    fun t ht h0 => (honly k t ht h0).2
  obtain ⟨hzero, hone⟩ := T.mul_arc_height_lt k hτ hbefore hafter
  rw [hZ] at hzero hone
  -- the two legs
  have hfd : ∀ t, HasDerivAt (fun t => ε * (T.arc k t).2.2) (ε * (deriv (T.arc k) t).2.2) t :=
    fun t => (T.hasDerivAt_arc_snd_snd k t).const_mul ε
  have hlegs := MorseReparam.lt_of_level_eq_of_max (ζ := fun t => ε * (T.arc k t).2.2)
    (ξ := fun t => δ * (T.arc k t).1) (contDiff_const.mul (T.arc_contDiff k).snd.snd)
    (contDiff_const.mul (T.arc_contDiff k).fst) hτ (by rw [(hfd τ).deriv, hcrit', mul_zero])
    (by rw [T.deriv_deriv_mul_arc_height k ε τ]; exact h2)
    (fun t ht => by rw [(hfd t).deriv]; exact hbefore t ht)
    (fun t ht => by rw [(hfd t).deriv]; exact hafter t ht)
    (fun t ht t' ht' hne hζ hξ => by
      have hz : (T.arc k t).2.2 = (T.arc k t').2.2 := mul_left_cancel₀ hε0 hζ
      have hx : (T.arc k t).1 = (T.arc k t').1 := mul_left_cancel₀ hδ0 hξ
      have hj : (T.arc k t, deriv (T.arc k) t) ∈ T.jets := Or.inl ⟨k, t, ht, rfl⟩
      have hj' : (T.arc k t', deriv (T.arc k) t') ∈ T.jets := Or.inl ⟨k, t', ht', rfl⟩
      rcases h.eq_or_proj_eq hj hj' (Prod.ext hx hz) with he | ⟨-, b, hb⟩
      · exact hne (T.arc_injective k k t ht t' ht' he).2
      · exact hnobox b hb)
    (by rw [((T.hasDerivAt_arc_fst k τ).const_mul δ).deriv]; exact hδpos)
  refine ⟨k, τ, ⟨hτ, hZ, hcrit', hsec', fun t ht => ?_, fun t ht => ?_, ?_, ?_, hfst,
    fun t ht t' ht' hlt hz => ?_⟩, hX, fun i hi => T.exists_isStrandArc i fun t ht h0 =>
      hi (honly i t ht h0).1⟩
  · have := hbefore t ht
    cases top
    · rw [hε2 rfl] at this
      simpa using this
    · rw [hε1 rfl] at this
      simpa using this
  · have := hafter t ht
    cases top
    · rw [hε2 rfl] at this
      simpa using this
    · rw [hε1 rfl] at this
      simpa using this
  · rcases (T.arc_zero_mem k).2.2.2 with h' | h'
    · cases top
      · rw [hε2 rfl, h'] at hzero
        linarith [hz₀.1]
      · simpa using h'
    · cases top
      · simpa using h'
      · rw [hε1 rfl, h'] at hzero
        linarith [hz₀.2]
  · rcases (T.arc_one_mem k).2.2.2 with h' | h'
    · cases top
      · rw [hε2 rfl, h'] at hone
        linarith [hz₀.1]
      · simpa using h'
    · cases top
      · simpa using h'
      · rw [hε1 rfl, h'] at hone
        linarith [hz₀.2]
  · have := hlegs t ht t' ht' hlt (by simp only [hz])
    cases s
    · rw [hδ2 rfl] at this
      simpa using this
    · rw [hδ1 rfl] at this
      simpa using this

/-- The arcs of a tangle without closed components whose only node is a cup. -/
theorem IsOneNode.hasNodeArcs_cup {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool} {s : Bool}
    (h : T.IsOneNode z₀ x₀ L R (some (.cup s))) : T.HasNodeArcs z₀ x₀ (some (.cup s)) :=
  h.exists_isTurnArcAt (Or.inl ⟨rfl, rfl⟩)

/-- The arcs of a tangle without closed components whose only node is a cap. -/
theorem IsOneNode.hasNodeArcs_cap {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool} {s : Bool}
    (h : T.IsOneNode z₀ x₀ L R (some (.cap s))) : T.HasNodeArcs z₀ x₀ (some (.cap s)) :=
  h.exists_isTurnArcAt (Or.inr ⟨rfl, rfl⟩)

end TangleB
