/-
The space of a gluing cut open at roots and the space off the roots.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.CornerCut
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff

/-!
# Off the roots

The vertices of a glued space are told apart by their classes of corners.  The height over a set
of roots is one exactly at the vertices at roots, and stretching the segments from them pushes
the space below height one onto the space below height `2/3`, keeping what lies below height
`1/2`: the space cut open at the roots is the space without the roots.

## Main results

* `TetrahedralGluing.vertex_eq_vertex_iff`
* `TetrahedralGluing.exists_homeomorph_offRoots`
-/

open Equiv Set

noncomputable section

namespace TetrahedralGluing

variable {τ : Type} (g : TetrahedralGluing τ)

/-- A point with a coordinate one is a vertex. -/
theorem eq_single_of_apply_eq_one {x : stdSimplex ℝ (Fin 4)} {a : Fin 4} (h : x a = 1) :
    (x : Fin 4 → ℝ) = Pi.single a 1 := by
  funext c
  rcases eq_or_ne c a with rfl | hc
  · simpa using h
  · rw [Pi.single_eq_of_ne hc]
    exact le_antisymm (show x c ≤ 0 by linarith [stdSimplex.le_one x a,
      (show x a + x c ≤ 1 by
        have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, c})
          fun i _ _ => x.2.1 i
        rwa [Finset.sum_pair hc.symm, x.2.2] at this)]) (x.2.1 c)

open Classical in
/-- The class of the corner at a point that is a vertex. -/
def vertexClass : g.space → Option g.EndPair :=
  Quot.lift (fun p => if h : ∃ a, p.2 a = 1 then some (g.cornerClass (p.1, h.choose)) else none)
    fun p q ⟨i, hi, hq, hc⟩ => by
      classical
      by_cases h : ∃ a, p.2 a = 1
      · have ha := h.choose_spec
        have h' : ∃ a, q.2 a = 1 := ⟨g.vertexMap (p.1, i) h.choose, (hc _).trans ha⟩
        have hne : i ≠ h.choose := fun e => by
          have : p.2 i = 1 := e ▸ ha
          rw [hi] at this
          exact zero_ne_one this
        have hch : h'.choose = g.vertexMap (p.1, i) h.choose := by
          by_contra hd
          have h1 := congrFun (eq_single_of_apply_eq_one h'.choose_spec)
            (g.vertexMap (p.1, i) h.choose)
          rw [Pi.single_eq_of_ne (Ne.symm hd)] at h1
          exact one_ne_zero (ha.symm.trans ((hc _).symm.trans h1))
        rw [dif_pos h, dif_pos h', hch, ← hq]
        exact congrArg some (g.endPair_map hne hne).symm
      · rw [dif_neg h, dif_neg fun ⟨a, ha⟩ => h ⟨(g.vertexMap (p.1, i)).symm a, by
          rw [← hc, Equiv.apply_symm_apply]
          exact ha⟩]

/-- The class of the corner at a vertex. -/
theorem vertexClass_vertex (c : τ × Fin 4) :
    g.vertexClass (g.vertex c.1 c.2) = some (g.cornerClass c) := by
  have h : ∃ a, (Pi.single c.2 (1 : ℝ) : Fin 4 → ℝ) a = 1 := ⟨c.2, Pi.single_eq_same _ _⟩
  refine (dif_pos h).trans (congrArg some ?_)
  have := h.choose_spec
  obtain ⟨t, a⟩ := c
  congr 2
  by_contra hd
  rw [Pi.single_eq_of_ne hd] at this
  exact zero_ne_one this

/-- Corners give one vertex exactly when they are of one class. -/
theorem vertex_eq_vertex_iff (c d : τ × Fin 4) :
    g.vertex c.1 c.2 = g.vertex d.1 d.2 ↔ g.cornerClass c = g.cornerClass d := by
  refine ⟨fun h => Option.some_injective _ ?_, fun h => ?_⟩
  · rw [← g.vertexClass_vertex c, ← g.vertexClass_vertex d, h]
  refine congrArg (Quot.lift (fun x : τ × Fin 4 × Fin 4 => g.vertex x.1 x.2.1) ?_) h
  rintro ⟨t, i, j⟩ _ ⟨a, hi, -, rfl⟩
  refine Quot.sound ⟨a, Pi.single_eq_of_ne hi _, rfl, fun c => ?_⟩
  change (Pi.single (g.vertexMap (t, a) i) (1 : ℝ) : Fin 4 → ℝ) (g.vertexMap (t, a) c) =
    (Pi.single i (1 : ℝ) : Fin 4 → ℝ) c
  simp [Pi.single_apply]

variable (S : Set g.EndPair)

/-- The height at a vertex at a root is one, at the other vertices zero. -/
theorem rootHeight_vertex (c : τ × Fin 4) [Decidable (g.cornerClass c ∈ S)] :
    g.rootHeight S (g.vertex c.1 c.2) = if g.cornerClass c ∈ S then 1 else 0 := by
  obtain ⟨t, a₀⟩ := c
  change g.pieceHeight S ⟨t, _⟩ = _
  split_ifs with h
  · refine (g.pieceHeight_eq S _ (a := a₀) ?_ ?_).trans ?_
    · exact h
    swap
    · exact Pi.single_eq_same _ _
    · exact (show (1 : ℝ) / 2 ≤ 1 by norm_num).trans (Pi.single_eq_same (M := fun _ => ℝ) _ _).ge
  · refine le_antisymm ((g.pieceHeight_le_iff S _ le_rfl).2 fun a ha => ?_) ?_
    · have : a ≠ a₀ := by
        rintro rfl
        exact h ha
      exact (Pi.single_eq_of_ne this _).le
    · classical
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ a₀))
      split_ifs <;> simp

/-- The height is less than one exactly off the vertices at roots. -/
theorem rootHeight_lt_one_iff (z : g.space) :
    g.rootHeight S z < 1 ↔ ∀ c, g.cornerClass c ∈ S → z ≠ g.vertex c.1 c.2 := by
  classical
  constructor
  · rintro h c hc rfl
    rw [g.rootHeight_vertex S c, if_pos hc] at h
    exact lt_irrefl _ h
  · intro h
    by_contra hlt
    obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun a => if g.AtRoot S t a then x a else 0
    change ¬g.pieceHeight S ⟨t, x⟩ < 1 at hlt
    rw [pieceHeight, ha] at hlt
    by_cases hr : g.AtRoot S t a
    · rw [if_pos hr, not_lt] at hlt
      have hx : x a = 1 := le_antisymm (stdSimplex.le_one x a) hlt
      exact h (t, a) hr
        (congrArg (fun y => Quot.mk _ (Sigma.mk t y)) (Subtype.ext (eq_single_of_apply_eq_one hx)))
    · rw [if_neg hr] at hlt
      norm_num at hlt

/-- The factor sending distance `s ≤ 1/2` from a root to `1/3 + s/3`. -/
def openFactor (_θ s : ℝ) : ℝ :=
  (1 / 3 + min s (1 / 2) / 3) / min s (1 / 2)

/-- The factor sending distance `1/3 + s/3` from a root to `s`. -/
def closeFactor (_θ s : ℝ) : ℝ :=
  max 0 (3 - 1 / min s (1 / 2))

variable {g S}

/-- The two factors keep the tetrahedron and are one beyond distance one half. -/
theorem openFactor_spec (θ s : ℝ) (_ : θ ∈ Icc (1 / 16 : ℝ) (3 / 16)) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ((0 ≤ openFactor θ s ∧ openFactor θ s * s ≤ 1) ∧ (1 / 2 ≤ s → openFactor θ s = 1)) ∧
      (0 ≤ closeFactor θ s ∧ closeFactor θ s * s ≤ 1) ∧ (1 / 2 ≤ s → closeFactor θ s = 1) := by
  rcases le_total (1 / 2) s with h | h
  · simp only [openFactor, closeFactor, min_eq_right h]
    norm_num
    exact hs1
  rcases hs.eq_or_lt with rfl | hs0
  · simp [openFactor, closeFactor]
  refine ⟨⟨⟨div_nonneg (by positivity) (by positivity), ?_⟩, fun h' => ?_⟩,
    ⟨le_max_left _ _, ?_⟩, fun h' => ?_⟩
  · simp only [openFactor, min_eq_left h]
    rw [div_mul_cancel₀ _ hs0.ne']
    linarith
  · obtain rfl := le_antisymm h h'
    norm_num [openFactor]
  · simp only [closeFactor, min_eq_left h]
    rw [max_mul_of_nonneg _ _ hs, zero_mul, sub_mul, div_mul_cancel₀ _ hs0.ne']
    exact max_le zero_le_one (by linarith)
  · obtain rfl := le_antisymm h h'
    norm_num [closeFactor]

variable (g S)

/-- **Off the roots.**  The space below height `2/3` over the roots is the space without the
vertices at roots, by a homeomorphism that keeps the points below height `1/2`. -/
theorem exists_homeomorph_offRoots [Finite τ] :
    ∃ e : {z : g.space // g.rootHeight S z < 2 / 3} ≃ₜ {z : g.space // g.rootHeight S z < 1},
      ∀ z, g.rootHeight S z.1 ≤ 1 / 2 → (e z).1 = z.1 := by
  classical
  let N : g.space → ℝ := fun _ => 0
  have hk : ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      ((0 ≤ openFactor θ s ∧ openFactor θ s * s ≤ 1) ∧ (1 / 2 ≤ s → openFactor θ s = 1)) :=
    fun θ s hθ hs hs' => (openFactor_spec θ s hθ hs hs').1
  have hk' : ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      ((0 ≤ closeFactor θ s ∧ closeFactor θ s * s ≤ 1) ∧ (1 / 2 ≤ s → closeFactor θ s = 1)) :=
    fun θ s hθ hs hs' => (openFactor_spec θ s hθ hs hs').2
  have hone : ∀ {k : ℝ → ℝ → ℝ}, (∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ k θ s ∧ k θ s * s ≤ 1) ∧ (1 / 2 ≤ s → k θ s = 1)) →
      ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 1 / 2 ≤ s → s ≤ 1 → k θ s = 1 :=
    fun hk θ s hθ hs hs' => (hk θ s hθ (by linarith) hs').2 hs
  let move : (k : ℝ → ℝ → ℝ) → (∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ k θ s ∧ k θ s * s ≤ 1) ∧ (1 / 2 ≤ s → k θ s = 1)) → g.space → g.space := fun k hk =>
    Quot.lift (fun p => Quot.mk _ ⟨p.1, radialPoint g S N k p, radialPoint_mem hk p⟩)
      fun p q h => by
        obtain ⟨i, hi, hq, hc⟩ := h
        obtain ⟨h1, h2⟩ := radialPoint_glued (g := g) (S := S) (N := N)
          (fun θ hθ => hone hk θ 1 hθ (by norm_num) le_rfl) hi hq hc
        exact Quot.sound ⟨i, h1, hq, h2⟩
  -- continuity where the distance to the roots does not vanish
  have hcoord : ∀ b : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x b := fun b =>
    (continuous_apply b).comp continuous_subtype_val
  have hopen : ∀ c : ℝ, IsOpen {z : g.space | g.rootHeight S z < c} := fun c =>
    isOpen_lt (g.continuous_rootHeight S) continuous_const
  have hmove : ∀ k hk c, c ≤ (1 : ℝ) →
      ContinuousOn (fun s : ℝ => k 0 s) (Ioi 0) → (∀ θ s, k θ s = k 0 s) →
      Continuous fun z : {z : g.space // g.rootHeight S z < c} => move k hk z.1 := by
    intro k hk c hc hkc hk0
    refine (isQuotientMap_quot_mk.restrictPreimage_isOpen (hopen c)).continuous_iff.2 ?_
    show Continuous fun p : {p : Σ _ : τ, stdSimplex ℝ (Fin 4) // g.rootHeight S (Quot.mk _ p) < c}
      => Quot.mk g.Glued ⟨p.1.1, radialPoint g S N k p.1, radialPoint_mem hk p.1⟩
    refine continuous_quot_mk.comp ((continuousOn_iff_continuous_domRestrict
      (f := fun p : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
        (⟨p.1, radialPoint g S N k p, radialPoint_mem hk p⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)))).1 ?_)
    rintro ⟨t, x⟩ hx
    refine ContinuousAt.continuousWithinAt ?_
    rw [(Topology.IsOpenEmbedding.sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).continuousAt_iff.symm]
    show ContinuousAt (Sigma.mk (β := fun _ : τ => stdSimplex ℝ (Fin 4)) t ∘ fun y =>
      (⟨radialPoint g S N k ⟨t, y⟩, radialPoint_mem hk ⟨t, y⟩⟩ : stdSimplex ℝ (Fin 4))) x
    refine ContinuousAt.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))).continuousAt ?_
    refine tendsto_subtype_rng.2 ?_
    show ContinuousAt (fun y : stdSimplex ℝ (Fin 4) => radialPoint g S N k ⟨t, y⟩) x
    refine continuous_subtype_val.continuousAt.add (tendsto_finsetSum _ fun a _ => ?_)
    by_cases ha : g.AtRoot S t a
    · simp only [if_pos ha, hk0 (cutDistance N t a _)]
      have hxa : 0 < 1 - x a := by
        have hle := (g.pieceHeight_le_iff S ⟨t, x⟩ (c := g.pieceHeight S ⟨t, x⟩) ?_).1 le_rfl a ha
        · linarith [show g.pieceHeight S ⟨t, x⟩ < c from hx]
        · exact le_trans (x.2.1 a) ((if_pos ha).symm.le.trans
            (Finset.le_sup' (fun b => if g.AtRoot S t b then x b else 0) (Finset.mem_univ a)))
      have hin : ContinuousAt (fun y : stdSimplex ℝ (Fin 4) => k 0 (1 - y a)) x :=
        ContinuousAt.comp' (g := fun s : ℝ => k 0 s) (f := fun y : stdSimplex ℝ (Fin 4) => 1 - y a)
          (hkc.continuousAt (Ioi_mem_nhds hxa)) (continuous_const.sub (hcoord a)).continuousAt
      exact (hin.sub continuousAt_const).smul
        (continuous_subtype_val.sub continuous_const).continuousAt
    · simp only [if_neg ha]
      exact tendsto_const_nhds
  have hmin : ∀ s ∈ Ioi (0 : ℝ), min s (1 / 2) ≠ 0 := fun s hs =>
    (lt_min hs (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hok : ContinuousOn (fun s : ℝ => openFactor 0 s) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hmin
  have hck : ContinuousOn (fun s : ℝ => closeFactor 0 s) (Ioi 0) :=
    (continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub
      (continuousOn_const.div (by fun_prop) hmin))))
  -- what the maps do to a point
  have hfix : ∀ k hk, ∀ z, g.rootHeight S z ≤ 1 / 2 → move k hk z = z := by
    intro k hk
    refine Quot.ind fun ⟨t, x⟩ hz => ?_
    refine congrArg (fun y => Quot.mk _ (Sigma.mk t y)) (Subtype.ext ?_)
    exact (radialPoint_eq (hone hk) ⟨t, x⟩).2 ((g.pieceHeight_le_iff S _ (by norm_num)).1 hz)
  -- near a root one map undoes the other
  have hnear : ∀ k hk, ∀ t x a, g.AtRoot S t a → 1 / 2 ≤ x a →
      1 - radialPoint g S N k ⟨t, x⟩ a =
          k (cutDistance N t a x) (1 - x a) * (1 - x a) ∧
        (k (cutDistance N t a x) (1 - x a) * (1 - x a) ≤ 1 / 2 →
          g.rootHeight S (move k hk (Quot.mk _ ⟨t, x⟩)) = radialPoint g S N k ⟨t, x⟩ a ∧
          ∀ k' hk', k' (cutDistance N t a ⟨_, radialPoint_mem (g := g) (S := S) (N := N) hk ⟨t, x⟩⟩)
              (k (cutDistance N t a x) (1 - x a) * (1 - x a)) *
              k (cutDistance N t a x) (1 - x a) = 1 →
            move k' hk' (move k hk (Quot.mk _ ⟨t, x⟩)) = Quot.mk _ ⟨t, x⟩) := by
    intro k hk t x a ha hax
    have hr := (radialPoint_eq (g := g) (S := S) (N := N) (hone hk) ⟨t, x⟩).1 a ha hax
    have he : 1 - radialPoint g S N k ⟨t, x⟩ a =
        k (cutDistance N t a x) (1 - x a) * (1 - x a) := by
      rw [hr, one_sub_coneScale]
    refine ⟨he, fun hle => ?_⟩
    have hy : 1 / 2 ≤ radialPoint g S N k ⟨t, x⟩ a := by linarith
    refine ⟨g.pieceHeight_eq S _ ha hy, fun k' hk' hkk => ?_⟩
    refine congrArg (fun y => Quot.mk _ (Sigma.mk t y)) (Subtype.ext ?_)
    refine ((radialPoint_eq (hone hk') ⟨t, _, radialPoint_mem (g := g) (S := S) (N := N) hk ⟨t, x⟩⟩).1 a ha hy).trans ?_
    show coneScale a (k' _ (1 - radialPoint g S N k ⟨t, x⟩ a)) (radialPoint g S N k ⟨t, x⟩) = _
    rw [he]
    conv_lhs => arg 3; rw [hr]
    rw [coneScale_coneScale, hkk, coneScale_one]
    rfl
  have hout : ∀ z, g.rootHeight S z < 2 / 3 →
      g.rootHeight S (move closeFactor hk' z) < 1 ∧
        move openFactor hk (move closeFactor hk' z) = z := by
    refine Quot.ind fun ⟨t, x⟩ hz => ?_
    by_cases h : ∃ a, g.AtRoot S t a ∧ 1 / 2 ≤ x a
    · obtain ⟨a, ha, hax⟩ := h
      change g.pieceHeight S ⟨t, x⟩ < 2 / 3 at hz
      rw [g.pieceHeight_eq S ⟨t, x⟩ ha hax] at hz
      change x a < 2 / 3 at hz
      have hs0 : 0 < 1 - x a := by linarith
      have hq : closeFactor (cutDistance N t a x) (1 - x a) * (1 - x a) = 3 * (1 - x a) - 1 := by
        have h3 : 0 ≤ 3 - 1 / (1 - x a) := by
          rw [sub_nonneg, div_le_iff₀ hs0]
          linarith
        rw [closeFactor, min_eq_left (by linarith), max_eq_right h3, sub_mul,
          div_mul_cancel₀ _ hs0.ne']
      obtain ⟨he, hrest⟩ := hnear closeFactor hk' t x a ha hax
      obtain ⟨hh, hinv⟩ := hrest (by rw [hq]; linarith)
      refine ⟨by rw [hh]; linarith [he.trans hq], hinv openFactor hk ?_⟩
      refine mul_right_cancel₀ hs0.ne' ?_
      rw [mul_assoc, hq, one_mul, openFactor,
        min_eq_left (by linarith : 3 * (1 - x a) - 1 ≤ 1 / 2),
        div_mul_cancel₀ _ (by linarith : 3 * (1 - x a) - 1 ≠ 0)]
      ring
    · push Not at h
      have hle : g.rootHeight S (Quot.mk _ ⟨t, x⟩) ≤ 1 / 2 :=
        (g.pieceHeight_le_iff S ⟨t, x⟩ (by norm_num)).2 fun a ha => (h a ha).le
      rw [hfix closeFactor hk' _ hle, hfix openFactor hk _ hle]
      exact ⟨hle.trans_lt (by norm_num), rfl⟩
  have hback : ∀ z, g.rootHeight S z < 1 →
      g.rootHeight S (move openFactor hk z) < 2 / 3 ∧
        move closeFactor hk' (move openFactor hk z) = z := by
    refine Quot.ind fun ⟨t, x⟩ hz => ?_
    by_cases h : ∃ a, g.AtRoot S t a ∧ 1 / 2 ≤ x a
    · obtain ⟨a, ha, hax⟩ := h
      change g.pieceHeight S ⟨t, x⟩ < 1 at hz
      rw [g.pieceHeight_eq S ⟨t, x⟩ ha hax] at hz
      change x a < 1 at hz
      have hs0 : 0 < 1 - x a := by linarith
      have hq : openFactor (cutDistance N t a x) (1 - x a) * (1 - x a) =
          1 / 3 + (1 - x a) / 3 := by
        rw [openFactor, min_eq_left (by linarith), div_mul_cancel₀ _ hs0.ne']
      obtain ⟨he, hrest⟩ := hnear openFactor hk t x a ha hax
      obtain ⟨hh, hinv⟩ := hrest (by rw [hq]; linarith)
      refine ⟨by rw [hh]; linarith [he.trans hq], hinv closeFactor hk' ?_⟩
      refine mul_right_cancel₀ hs0.ne' ?_
      have hu : 0 < 1 / 3 + (1 - x a) / 3 := by linarith
      have h3 : 0 ≤ 3 - 1 / (1 / 3 + (1 - x a) / 3) := by
        rw [sub_nonneg, div_le_iff₀ hu]
        linarith
      rw [mul_assoc, hq, one_mul, closeFactor, min_eq_left (by linarith),
        max_eq_right h3, sub_mul, div_mul_cancel₀ _ hu.ne']
      ring
    · push Not at h
      have hle : g.rootHeight S (Quot.mk _ ⟨t, x⟩) ≤ 1 / 2 :=
        (g.pieceHeight_le_iff S ⟨t, x⟩ (by norm_num)).2 fun a ha => (h a ha).le
      rw [hfix openFactor hk _ hle, hfix closeFactor hk' _ hle]
      exact ⟨hle.trans_lt (by norm_num), rfl⟩
  exact ⟨{ toFun := fun z => ⟨move closeFactor hk' z.1, (hout z.1 z.2).1⟩
           invFun := fun z => ⟨move openFactor hk z.1, (hback z.1 z.2).1⟩
           left_inv := fun z => Subtype.ext (hout z.1 z.2).2
           right_inv := fun z => Subtype.ext (hback z.1 z.2).2
           continuous_toFun := (hmove closeFactor hk' _ (by norm_num) hck fun _ _ => rfl).subtype_mk _
           continuous_invFun := (hmove openFactor hk _ le_rfl hok fun _ _ => rfl).subtype_mk _ },
    fun z hz => hfix closeFactor hk' z.1 hz⟩

end TetrahedralGluing
