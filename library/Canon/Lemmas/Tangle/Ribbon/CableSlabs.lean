/-
Classes of braids of graphs whose first strand moves across the others, or is framed with
turns, while the others stand still.
-/
import Canon.Lemmas.Tangle.Ribbon.MoverClass
import Canon.Lemmas.Tangle.Ribbon.MarkSlabClass
import Canon.Lemmas.Tangle.GraphBraid.Product
import Canon.Lemmas.Tangle.FramedTurnScale

/-!
# Braids of graphs with one active strand

The strands of the braids of this file are indexed by `Fin (n + 1)`: the first strand is active,
and the others are vertical lines over increasing abscissas of the line `y = 0`.

* `TangleB.FramedHom.Stacking.isClassOf_strandPass_first`: the first strand passes in front of
  all the others, from their left to their right;
* `TangleB.FramedHom.Stacking.isClassOf_blockPass_first`: the first strand passes behind all the
  others, from their right to their left;
* `TangleB.FramedHom.Stacking.isClassOf_twistSlabs_first`: all strands are vertical, and the
  framing of the first strand makes `m` full turns;
* `TangleB.FramedHom.Stacking.isClassOf_tensor_first`: the first strand is vertical, with the
  blackboard framing, on the left of a vertical plane, and the others form a braid of graphs on
  the right of this plane.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

/-- The strands of a level of a braid of graphs in the order of their indices. -/
theorem IsGraphBraid.botWord_tangle_ofFn {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}
    (h : IsGraphBraid W H P) (d : Fin n → Bool)
    (hP : ∀ i k, i < k → (P i 0).1 < (P k 0).1) : (h.tangle d).botWord = List.ofFn d := by
  rw [h.botWord_tangle d (σ := List.finRange n)
    ((List.pairwise_lt_finRange n).imp fun {i k} hik => hP i k hik) List.mem_finRange,
    List.ofFn_eq_map]

theorem IsGraphBraid.topWord_tangle_ofFn {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}
    (h : IsGraphBraid W H P) (d : Fin n → Bool)
    (hP : ∀ i k, i < k → (P i H).1 < (P k H).1) : (h.tangle d).topWord = List.ofFn d := by
  rw [h.topWord_tangle d (σ := List.finRange n)
    ((List.pairwise_lt_finRange n).imp fun {i k} hik => hP i k hik) List.mem_finRange,
    List.ofFn_eq_map]

/-- The strands after the first one, in the order of their indices, and then the first one. -/
theorem pairwise_map_succ_append {n : ℕ} {R : Fin (n + 1) → Fin (n + 1) → Prop}
    (h₁ : ∀ j k : Fin n, j < k → R j.succ k.succ) (h₂ : ∀ j : Fin n, R j.succ 0) :
    ((List.finRange n).map Fin.succ ++ [0]).Pairwise R := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2
    ((List.pairwise_lt_finRange n).imp fun {j k} hjk => h₁ j k hjk), List.pairwise_singleton _ _,
    fun a ha b hb => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_singleton.1 hb]
  exact h₂ j

theorem mem_map_succ_append {n : ℕ} (i : Fin (n + 1)) :
    i ∈ (List.finRange n).map Fin.succ ++ [0] := by
  induction i using Fin.cases with
  | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
  | succ j => exact List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

/-- **The framing number of a vertical strand of a braid of graphs.** In a braid of graphs
whose diagram has no crossings, a strand that stands over one point of the plane of `x` and `y`
and whose framing angle goes from `0` to `m` full turns has the framing number `m`. -/
theorem _root_.FramedTangleB.framingNumber_graphBraid_of_vertical {n : ℕ} {W H : ℝ}
    {P : Fin n → ℝ → ℝ × ℝ} {θ : Fin n → ℝ → ℝ} (h : IsGraphBraid W H P)
    (hθ : IsGraphFraming H θ) (d : Fin n → Bool) (hX : (h.tangle d).IsMorseWord []) (i : Fin n)
    (hv : ∀ z, deriv (P i) z = 0) {m : ℤ} (h0 : θ i 0 = 0) (h1 : θ i H = m * (2 * Real.pi)) :
    (FramedTangleB.graphBraid h hθ d).framingNumber i = m := by
  have hH := h.height_pos
  have hderiv : ∀ u, deriv ((FramedTangleB.graphBraid h hθ d).arc i) u =
      (0, 0, if d i then -H else H) := by
    intro u
    show deriv (h.arc (d i) i) u = _
    rw [h.deriv_arc, hv]
    cases d i <;> simp
  cases hd : d i
  · have key := FramedTangleB.framingNumber_eq_of_isMorseWord_nil_of_cos_sin
      (X := FramedTangleB.graphBraid h hθ d) hX i (ϑ := fun u => θ i (H * u))
      ((hθ.contDiff i).comp (contDiff_const.mul contDiff_id)) (k₀ := 0) (k₁ := m)
      (by simp [h0]) (by simp [h1]) (r := H⁻¹) (inv_pos.2 hH) fun u _ => by
        rw [hderiv, FramedTangleB.graphBraid_arcFrame, hd]
        simp only [Bool.false_eq_true, if_false, cross, Prod.smul_mk, smul_eq_mul]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        all_goals simp
        field_simp
    simpa using key
  · have key := FramedTangleB.framingNumber_eq_of_isMorseWord_nil_of_cos_sin
      (X := FramedTangleB.graphBraid h hθ d) hX i (ϑ := fun u => -θ i (H * (1 - u)))
      ((hθ.contDiff i).comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).neg
      (k₀ := -m) (k₁ := 0) (by simp [h1]) (by simp [h0]) (r := H⁻¹) (inv_pos.2 hH)
      fun u _ => by
        rw [hderiv, FramedTangleB.graphBraid_arcFrame, hd]
        simp only [if_true, cross, Prod.smul_mk, smul_eq_mul, Real.cos_neg, Real.sin_neg]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        all_goals simp
        field_simp
    simpa using key

namespace FramedHom.Stacking

open RibbonCat

variable (G : Stacking)

/-- The class of a word does not depend on the way its slabs and its ends are written. -/
theorem isClassOf_wordClass_cast {W W' : List (Slab sig)} {v w v' w' : List Bool}
    (h : IsPath v W w) (h' : IsPath v' W' w') (eW : W = W') (ev : v = v') (ew : w = w')
    {a c : ℕ} {X : FramedTangleB a c} (hX : (G.wordClass W h).IsClassOf X) :
    (G.wordClass W' h').IsClassOf X := by
  subst eW ev ew
  exact hX

variable {n : ℕ} {W H : ℝ} {q : ℝ → ℝ × ℝ} {y : Fin n → ℝ}

/-- **The first strand passes in front of the others, from left to right.** In a braid of
graphs with the blackboard framing, let the first strand start on the left of the other
strands, which are vertical lines, end on their right, and be in front of every one of them
where it passes it. Then the braid has the class of the word of the crossings of the first
strand over the others. -/
theorem isClassOf_strandPass_first
    (h : IsGraphBraid W H (Fin.cases q fun j _ => (y j, 0) : Fin (n + 1) → ℝ → ℝ × ℝ))
    (d : Fin (n + 1) → Bool) (hy : StrictMono y)
    (hfront : ∀ z ∈ Icc (0 : ℝ) H, ∀ j, (q z).1 = y j → (q z).2 < 0)
    (hbot : ∀ j, (q 0).1 < y j) (htop : ∀ j, y j < (q H).1) (hpe : (q 0).1 < (q H).1)
    (hp : IsPath (d 0 :: List.ofFn fun j => d j.succ)
      (strandPass true (d 0) [] (List.ofFn fun j => d j.succ) [])
      ((List.ofFn fun j => d j.succ) ++ [d 0])) :
    (G.wordClass _ hp).IsClassOf (FramedTangleB.graphBraid h (isGraphFraming_zero H) d) := by
  obtain ⟨c, hc⟩ : ∃ c : List (ℝ × Bool), c = List.ofFn fun j : Fin n => (y j, d j.succ) :=
    ⟨_, rfl⟩
  have hmemc : ∀ a, a ∈ c ↔ ∃ j, a = (y j, d j.succ) := by
    intro a
    rw [hc, List.mem_ofFn]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
  have hcs : c.map Prod.snd = List.ofFn fun j => d j.succ := by
    rw [hc, List.map_ofFn]
    rfl
  have hq : IsMover W H ([] ++ c ++ []) q := by
    rw [List.nil_append, List.append_nil]
    exact
      { width_pos := h.width_pos
        height_pos := h.height_pos
        sorted := by
          rw [hc, List.pairwise_ofFn]
          exact fun i j hij => hy hij
        strand_mem := fun a ha => by
          obtain ⟨j, rfl⟩ := (hmemc a).1 ha
          have := h.mem j.succ 0 ⟨le_rfl, h.height_pos.le⟩
          exact ⟨this.1, this.2.1⟩
        contDiff := h.contDiff 0
        mem := h.mem 0
        bot := h.bot 0
        top := h.top 0
        clear := fun z hz a ha hx hy0 => by
          obtain ⟨j, rfl⟩ := (hmemc a).1 ha
          exact Fin.succ_ne_zero j (h.inj j.succ 0 z hz (Prod.ext hx.symm hy0.symm)) }
  have hX := G.isClassOf_strandPass
    (X := FramedTangleB.graphBraid h (isGraphFraming_zero H) d)
    (FramedTangleB.graphBraid_isBlackboard h d) (L := []) (B := c) (R := []) (q := q) hq true
    (d 0) ?_ ?_ (fun a ha => absurd ha List.not_mem_nil) ?_ (fun a ha => absurd ha List.not_mem_nil)
    hpe ?_ ?_
  · exact G.isClassOf_wordClass_cast _ hp (by rw [hcs]; rfl) (by simp [hcs]) (by simp [hcs]) hX
  · intro P
    rw [show (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).carrier =
      (h.tangle d).carrier from rfl, h.mem_carrier_tangle, List.nil_append, List.append_nil]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      refine ⟨hz, ?_⟩
      induction i using Fin.cases with
      | zero => exact Or.inr ⟨rfl, rfl⟩
      | succ j => exact Or.inl ⟨(y j, d j.succ), (hmemc _).2 ⟨j, rfl⟩, rfl, rfl⟩
    · rintro ⟨hz, ⟨a, ha, h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨j, rfl⟩ := (hmemc a).1 ha
        exact ⟨j.succ, P.2.2, hz, Prod.ext h1 (Prod.ext h2 rfl)⟩
      · exact ⟨0, P.2.2, hz, Prod.ext h1 (Prod.ext h2 rfl)⟩
  · intro z hz a ha hx
    rw [List.nil_append, List.append_nil] at ha
    obtain ⟨j, rfl⟩ := (hmemc a).1 ha
    simpa using hfront z hz j hx
  · intro a ha
    obtain ⟨j, rfl⟩ := (hmemc a).1 ha
    exact ⟨hbot j, htop j⟩
  · rw [show (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).botWord =
      (h.tangle d).botWord from rfl, h.botWord_tangle_ofFn d, hcs]
    · simp [List.ofFn_succ]
    · intro i k hik
      induction k using Fin.cases with
      | zero => exact absurd hik (Fin.not_lt_zero i)
      | succ k =>
        induction i using Fin.cases with
        | zero => exact hbot k
        | succ i => exact hy (Fin.succ_lt_succ_iff.1 hik)
  · rw [show (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).topWord =
      (h.tangle d).topWord from rfl,
      h.topWord_tangle d (pairwise_map_succ_append (fun j k hjk => hy hjk) htop)
        mem_map_succ_append, hcs]
    simp [List.ofFn_eq_map, Function.comp_def]

/-- **The first strand passes behind the others, from right to left.** In a braid of graphs
with the blackboard framing, let the first strand start on the right of the other strands,
which are vertical lines, end on their left, and be behind every one of them where it passes
it. Then the braid has the class of the word of the crossings of the others over the first
strand. -/
theorem isClassOf_blockPass_first
    (h : IsGraphBraid W H (Fin.cases q fun j _ => (y j, 0) : Fin (n + 1) → ℝ → ℝ × ℝ))
    (d : Fin (n + 1) → Bool) (hy : StrictMono y)
    (hback : ∀ z ∈ Icc (0 : ℝ) H, ∀ j, (q z).1 = y j → 0 < (q z).2)
    (hbot : ∀ j, y j < (q 0).1) (htop : ∀ j, (q H).1 < y j) (hpe : (q H).1 < (q 0).1)
    (hp : IsPath ((List.ofFn fun j => d j.succ) ++ [d 0])
      (blockPass true (d 0) [] (List.ofFn fun j => d j.succ) [])
      (d 0 :: List.ofFn fun j => d j.succ)) :
    (G.wordClass _ hp).IsClassOf (FramedTangleB.graphBraid h (isGraphFraming_zero H) d) := by
  obtain ⟨c, hc⟩ : ∃ c : List (ℝ × Bool), c = List.ofFn fun j : Fin n => (y j, d j.succ) :=
    ⟨_, rfl⟩
  have hmemc : ∀ a, a ∈ c ↔ ∃ j, a = (y j, d j.succ) := by
    intro a
    rw [hc, List.mem_ofFn]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩
  have hcs : c.map Prod.snd = List.ofFn fun j => d j.succ := by
    rw [hc, List.map_ofFn]
    rfl
  have hq : IsMover W H ([] ++ c ++ []) q := by
    rw [List.nil_append, List.append_nil]
    exact
      { width_pos := h.width_pos
        height_pos := h.height_pos
        sorted := by
          rw [hc, List.pairwise_ofFn]
          exact fun i j hij => hy hij
        strand_mem := fun a ha => by
          obtain ⟨j, rfl⟩ := (hmemc a).1 ha
          have := h.mem j.succ 0 ⟨le_rfl, h.height_pos.le⟩
          exact ⟨this.1, this.2.1⟩
        contDiff := h.contDiff 0
        mem := h.mem 0
        bot := h.bot 0
        top := h.top 0
        clear := fun z hz a ha hx hy0 => by
          obtain ⟨j, rfl⟩ := (hmemc a).1 ha
          exact Fin.succ_ne_zero j (h.inj j.succ 0 z hz (Prod.ext hx.symm hy0.symm)) }
  have hX := G.isClassOf_blockPass
    (X := FramedTangleB.graphBraid h (isGraphFraming_zero H) d)
    (FramedTangleB.graphBraid_isBlackboard h d) (L := []) (B := c) (R := []) (q := q) hq false
    (d 0) ?_ ?_ (fun a ha => absurd ha List.not_mem_nil) ?_ (fun a ha => absurd ha List.not_mem_nil)
    hpe ?_ ?_
  · exact G.isClassOf_wordClass_cast _ hp (by rw [hcs]; rfl) (by simp [hcs]) (by simp [hcs]) hX
  · intro P
    rw [show (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).carrier =
      (h.tangle d).carrier from rfl, h.mem_carrier_tangle, List.nil_append, List.append_nil]
    constructor
    · rintro ⟨i, z, hz, rfl⟩
      refine ⟨hz, ?_⟩
      induction i using Fin.cases with
      | zero => exact Or.inr ⟨rfl, rfl⟩
      | succ j => exact Or.inl ⟨(y j, d j.succ), (hmemc _).2 ⟨j, rfl⟩, rfl, rfl⟩
    · rintro ⟨hz, ⟨a, ha, h1, h2⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨j, rfl⟩ := (hmemc a).1 ha
        exact ⟨j.succ, P.2.2, hz, Prod.ext h1 (Prod.ext h2 rfl)⟩
      · exact ⟨0, P.2.2, hz, Prod.ext h1 (Prod.ext h2 rfl)⟩
  · intro z hz a ha hx
    rw [List.nil_append, List.append_nil] at ha
    obtain ⟨j, rfl⟩ := (hmemc a).1 ha
    simpa using hback z hz j hx
  · intro a ha
    obtain ⟨j, rfl⟩ := (hmemc a).1 ha
    exact ⟨htop j, hbot j⟩
  · rw [show (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).botWord =
      (h.tangle d).botWord from rfl,
      h.botWord_tangle d (pairwise_map_succ_append (fun j k hjk => hy hjk) hbot)
        mem_map_succ_append, hcs]
    simp [List.ofFn_eq_map, Function.comp_def]
  · rw [show (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).topWord =
      (h.tangle d).topWord from rfl, h.topWord_tangle_ofFn d, hcs]
    · simp [List.ofFn_succ]
    · intro i k hik
      induction k using Fin.cases with
      | zero => exact absurd hik (Fin.not_lt_zero i)
      | succ k =>
        induction i using Fin.cases with
        | zero => exact htop k
        | succ i => exact hy (Fin.succ_lt_succ_iff.1 hik)

/-- **The first strand is framed with turns.** A braid of graphs all of whose strands are
vertical lines over increasing abscissas, in which the framing angle of the first strand goes
from `0` to `m` full turns and the other strands carry the blackboard framing, has the class of
the word of `|m|` curls on the first strand. -/
theorem isClassOf_twistSlabs_first {x : Fin (n + 1) → ℝ} {θ : Fin (n + 1) → ℝ → ℝ} {m : ℤ}
    (h : IsGraphBraid W H fun i _ => (x i, (0 : ℝ))) (hθ : IsGraphFraming H θ)
    (d : Fin (n + 1) → Bool) (hx : StrictMono x) (h0 : θ 0 0 = 0)
    (h1 : θ 0 H = m * (2 * Real.pi)) (hrest : ∀ (j : Fin n) (z : ℝ), θ j.succ z = 0)
    (hp : IsPath (d 0 :: List.ofFn fun j => d j.succ)
      (twistSlabs m (d 0) [] (List.ofFn fun j => d j.succ))
      (d 0 :: List.ofFn fun j => d j.succ)) :
    (G.wordClass _ hp).IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  have hH := h.height_pos
  have hX : (h.tangle d).IsMorseWord [] :=
    h.isMorseWord_tangle d [] List.Pairwise.nil (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      fun z _ _ i k hik => hx.injective hik
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ, z₀ = H * (if d 0 then 1 - 0 else 0) := ⟨_, rfl⟩
  have hz₀m : z₀ ∈ Icc (0 : ℝ) H := hz₀ ▸ h.height_mem (d 0) ⟨le_rfl, zero_le_one⟩
  have harc : (FramedTangleB.graphBraid h hθ d).arc 0 0 = (x 0, 0, z₀) := by
    rw [hz₀]
    exact h.arc_apply (d 0) 0 0
  have hdir : decide ((deriv ((FramedTangleB.graphBraid h hθ d).arc 0) 0).2.2 < 0) = d 0 := by
    have e : (deriv ((FramedTangleB.graphBraid h hθ d).arc 0) 0).2.2 = if d 0 then -H else H :=
      h.deriv_arc_snd_snd (d 0) 0 0
    rw [e]
    cases d 0
    · simpa using hH.le
    · simpa using hH
  have hcl := G.isClassOf_wordClass_twistSlabs_of_isMorseWord_nil
    (X := FramedTangleB.graphBraid h hθ d) hX 0 (t₀ := 0) ⟨le_rfl, zero_le_one⟩ (L := [])
    (R := List.ofFn fun j => d j.succ) m ?_ ?_ ?_
  · exact G.isClassOf_wordClass_cast _ hp (by rw [hdir]) (by rw [hdir]; rfl) (by rw [hdir]; rfl)
      hcl
  · rw [harc]
    refine h.isStrandWord_tangle d hz₀m (σ := []) List.Pairwise.nil fun i => ?_
    exact ⟨fun hi => absurd hi List.not_mem_nil,
      fun hi => absurd hi.2 (not_lt.2 (hx.monotone (Fin.zero_le i)))⟩
  · rw [harc]
    have key := h.isStrandWord_tangle d hz₀m (x₀ := x 0) (x₁ := W)
      (σ := (List.finRange n).map Fin.succ)
      (List.pairwise_map.2 ((List.pairwise_lt_finRange n).imp fun {j k} hjk =>
        hx (Fin.succ_lt_succ_iff.2 hjk))) fun i => ?_
    · rw [List.map_map] at key
      rw [List.ofFn_eq_map]
      exact key
    · induction i using Fin.cases with
      | zero =>
        exact ⟨fun hi => by
          obtain ⟨j, -, hj⟩ := List.mem_map.1 hi
          exact absurd hj (Fin.succ_ne_zero j), fun hi => absurd hi.1 (lt_irrefl _)⟩
      | succ j =>
        exact ⟨fun _ => ⟨hx (Fin.succ_pos j), (h.mem j.succ z₀ hz₀m).2.1⟩,
          fun _ => List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  · intro i
    induction i using Fin.cases with
    | zero =>
      rw [if_pos rfl]
      exact FramedTangleB.framingNumber_graphBraid_of_vertical h hθ d hX 0
        (fun z => deriv_const _ _) h0 h1
    | succ j =>
      rw [if_neg (Fin.succ_ne_zero j)]
      have := FramedTangleB.framingNumber_graphBraid_of_vertical h hθ d hX j.succ
        (fun z => deriv_const _ _) (m := 0) (hrest j 0) (by rw [hrest j H]; simp)
      simpa using this

/-- **The first strand stands beside the others.** Let the first strand of a braid of graphs be
a vertical line with the blackboard framing on the left of the vertical plane over the abscissa
`W₁`, and let the other strands be those of a braid of graphs moved to the right by `W₁`, with
the same framing angles. Then the class of the braid is the tensor product of the class of a
vertical strand and of the class of the braid of the other strands. -/
theorem isClassOf_tensor_first {P : Fin (n + 1) → ℝ → ℝ × ℝ} {θ : Fin (n + 1) → ℝ → ℝ}
    {P₂ : Fin n → ℝ → ℝ × ℝ} {θ₂ : Fin n → ℝ → ℝ} {W₁ W₂ x₀ : ℝ}
    (h : IsGraphBraid (W₁ + W₂) H P) (hθ : IsGraphFraming H θ) (h₂ : IsGraphBraid W₂ H P₂)
    (hθ₂ : IsGraphFraming H θ₂) (d : Fin (n + 1) → Bool) (hx₀ : 0 < x₀) (hW₁ : x₀ < W₁)
    (hP₀ : ∀ z ∈ Icc (0 : ℝ) H, P 0 z = (x₀, 0))
    (hP₂ : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, P₂ j z + (W₁, 0) = P j.succ z)
    (hs₀ : ∀ z ∈ Icc (0 : ℝ) H, Real.sin (θ 0 z) = 0)
    (hc₀ : ∀ z ∈ Icc (0 : ℝ) H, Real.cos (θ 0 z) = 1)
    (hs₂ : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, Real.sin (θ₂ j z) = Real.sin (θ j.succ z))
    (hc₂ : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, Real.cos (θ₂ j z) = Real.cos (θ j.succ z))
    {v w : List Bool} {g : FramedHom v w}
    (hg : g.IsClassOf (FramedTangleB.graphBraid h₂ hθ₂ fun j => d j.succ)) :
    (G.tensor (strands [d 0]) g).IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  have hH := h.height_pos
  have h₁ : IsGraphBraid W₁ H fun (_ : Fin 1) (_ : ℝ) => (x₀, (0 : ℝ)) :=
    { width_pos := hx₀.trans hW₁
      height_pos := hH
      contDiff := fun _ => contDiff_const
      mem := fun _ _ _ => ⟨hx₀, hW₁, by norm_num, by norm_num⟩
      bot := fun _ => rfl
      top := fun _ => rfl
      inj := fun i j _ _ _ => Subsingleton.elim i j }
  have hX : (h₁.tangle fun _ => d 0).IsMorseWord [] :=
    h₁.isMorseWord_tangle _ [] List.Pairwise.nil (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      (fun e he => absurd he List.not_mem_nil) (fun e he => absurd he List.not_mem_nil)
      fun z _ _ i k _ => Subsingleton.elim i k
  have hS := isClassOf_strands_of_isMorseWord_nil
    (FramedTangleB.graphBraid_isBlackboard h₁ fun _ => d 0) hX
  have hb : (FramedTangleB.graphBraid h₁ (isGraphFraming_zero H) fun _ => d 0).botWord =
      [d 0] := by
    show (h₁.tangle fun _ => d 0).botWord = [d 0]
    rw [h₁.botWord_tangle_ofFn _ fun i k hik => absurd hik (by
      rw [Subsingleton.elim i k]
      exact lt_irrefl _)]
    simp
  rw [hb] at hS
  exact G.isClassOf_tensor hS hg
    (FramedTangleB.isTensor_graphBraid h₁ h₂ h (isGraphFraming_zero H) hθ₂ hθ d
      (fun z hz => (hP₀ z hz).symm) hP₂
      (fun z hz => by rw [hs₀ z hz, Real.sin_zero]) (fun z hz => by rw [hc₀ z hz, Real.cos_zero])
      hs₂ hc₂)

end FramedHom.Stacking

end TangleB
