import Canon.Manifold3.HandleGenerator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.LoopClass

/-!
# The standard generators of the fundamental group of a handlebody: two versions that agree

A proof in the library has its own standard handlebody of genus `g`, the interior of a thickened
disc with holes about `3, 6, …, 3g`, and its own generators of the fundamental group, one for each
hole. An embedding into the official handlebody, whose holes are about `0, 1, …, g - 1`, takes hole
to hole and induces an isomorphism of fundamental groups. It takes the generator of the proof to the
inverse of the official one: the two loops run around the hole in opposite directions. The proof
numbers the holes from the right.

## Main results

In the namespace `Published3.Links.HandleGenerator`:

* `handlebodyMap`, `isEmbedding_handlebodyMap`: the embedding.
* `exists_path_map_generator`: the isomorphism of fundamental groups and the generators.
-/

noncomputable section

open Canon Manifold3 Topology
open Path.Homotopic.Quotient (mk)
open scoped unitInterval Real

namespace Published3.Links.HandleGenerator

variable {g : ℕ}

/-- The piecewise linear map of the line that divides the positive numbers by `3` and squeezes the
negative ones. -/
def bend (g : ℕ) (x : ℝ) : ℝ :=
  max (x / 3) (x / (81 * ((g : ℝ) + 1)))

/-- The map divides the positive numbers by `3`. -/
theorem bend_of_nonneg {x : ℝ} (hx : 0 ≤ x) : bend g x = x / 3 :=
  max_eq_left (div_le_div_of_nonneg_left hx three_pos (by
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith))

/-- The map squeezes the negative numbers. -/
theorem bend_of_nonpos {x : ℝ} (hx : x ≤ 0) : bend g x = x / (81 * ((g : ℝ) + 1)) := by
  refine max_eq_right ?_
  have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_div_iff₀ three_pos (by positivity)]
  nlinarith

/-- The map of space to the product of the plane and the line that shrinks the plane to a third,
squeezes its left half and moves it by one to the left. -/
def squeeze (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (⟨bend g (p 0) - 1, p 1 / 3⟩, p 2)

/-- The map is continuous. -/
theorem continuous_squeeze (g : ℕ) : Continuous (squeeze g) := by
  have h : squeeze g = fun p : EuclideanSpace ℝ (Fin 3) =>
      (Complex.equivRealProdCLM.symm (bend g (p 0) - 1, p 1 / 3), p 2) := by
    funext p
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [squeeze]
  rw [h]
  unfold bend
  fun_prop

/-- The map is an embedding. -/
theorem isEmbedding_squeeze (g : ℕ) : IsEmbedding (squeeze g) := by
  have hg : (0 : ℝ) < 81 * ((g : ℝ) + 1) := by positivity
  refine Function.LeftInverse.isEmbedding (f := fun q : ℂ × ℝ =>
    (!₂[min (3 * (q.1.re + 1)) (81 * ((g : ℝ) + 1) * (q.1.re + 1)), 3 * q.1.im, q.2] :
      EuclideanSpace ℝ (Fin 3))) (fun p => ?_) (by fun_prop) (continuous_squeeze g)
  ext l
  fin_cases l
  · show min (3 * (bend g (p 0) - 1 + 1)) (81 * ((g : ℝ) + 1) * (bend g (p 0) - 1 + 1)) = p 0
    rw [sub_add_cancel]
    rcases le_total 0 (p 0) with h | h
    · rw [bend_of_nonneg h, min_eq_left, mul_div_cancel₀ _ three_ne_zero]
      nlinarith [mul_nonneg h (Nat.cast_nonneg (α := ℝ) g)]
    · have h' : p 0 / (81 * ((g : ℝ) + 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hg.le
      rw [bend_of_nonpos h, min_eq_right, mul_div_cancel₀ _ hg.ne']
      nlinarith [mul_nonneg (neg_nonneg.2 h') (Nat.cast_nonneg (α := ℝ) g)]
  · show 3 * (p 1 / 3) = p 1
    ring
  · rfl

/-- The map takes the open handlebody of the proof into the official closed one. -/
theorem squeeze_mem (hg : 0 < g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandlebodyUnion [g]) : squeeze g p ∈ handlebody g := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := HandlebodyGates.mem_iff.1 hp
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [mem_handlebody_iff]
  refine ⟨?_, fun k hk => ?_, h3.1.le, h3.2.le⟩
  · show (bend g (p 0) - 1) ^ 2 + (p 1 / 3) ^ 2 ≤ _
    rcases le_total 0 (p 0) with h | h
    · rw [bend_of_nonneg h]
      nlinarith
    · have hx : -(3 * (g : ℝ) + 2) < p 0 := by
        by_contra hc
        nlinarith [sq_nonneg (p 1)]
      have h' : -(1 / 27) ≤ p 0 / (81 * ((g : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h'' : p 0 / (81 * ((g : ℝ) + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h (by positivity)
      rw [bend_of_nonpos h]
      nlinarith
  · show _ ≤ (bend g (p 0) - 1 - k) ^ 2 + (p 1 / 3) ^ 2
    have := h2 ⟨k, hk⟩
    rcases le_total 0 (p 0) with h | h
    · rw [bend_of_nonneg h]
      simp only at this
      nlinarith
    · rw [bend_of_nonpos h]
      have h0 : p 0 / (81 * ((g : ℝ) + 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg (p 1)]

/-- The embedding of the open handlebody of the proof into the official closed one. -/
def handlebodyMap (hg : 0 < g) : C(standardHandlebodyUnion [g], handlebody g) where
  toFun p := ⟨squeeze g p, squeeze_mem hg p.2⟩
  continuous_toFun := ((continuous_squeeze g).comp continuous_subtype_val).subtype_mk _

/-- The map of handlebodies is an embedding. -/
theorem isEmbedding_handlebodyMap (hg : 0 < g) : IsEmbedding (handlebodyMap hg) :=
  IsEmbedding.of_comp (handlebodyMap hg).continuous continuous_subtype_val
    ((isEmbedding_squeeze g).comp IsEmbedding.subtypeVal)

/-- The part of the handlebody that is slit above its holes goes to the official handlebody cut
above its holes. -/
theorem handlebodyMap_mem_handlebodyCut (hg : 0 < g) {p : standardHandlebodyUnion [g]}
    (hp : p ∈ HandlebodyGates.piece g (-1)) :
    (handlebodyMap hg p : ℂ × ℝ) ∈ handlebodyCut g := by
  refine ⟨(handlebodyMap hg p).2, fun k hk hkp => ?_⟩
  have h1 : |bend g (p.1 0) - 1 - k| ≤ 1 / 4 := hkp.1
  have h2 : 0 ≤ p.1 1 / 3 := hkp.2
  have h3 := hp ⟨k, hk⟩
  obtain ⟨h4, h5⟩ := abs_le.1 h1
  rcases le_total 0 (p.1 0) with h | h
  · rw [bend_of_nonneg h] at h4 h5
    have := h3 (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩)
    linarith
  · rw [bend_of_nonpos h] at h4 h5
    have h0 : p.1 0 / (81 * ((g : ℝ) + 1)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

/-- The point at height one half on the circle of radius `6/5` about a hole. -/
theorem circlePoint_mem (i : Fin g) (θ : ℝ) :
    (!₂[3 * ((i : ℝ) + 1) + 6 / 5 * Real.cos θ, 6 / 5 * Real.sin θ, 1 / 2] :
      EuclideanSpace ℝ (Fin 3)) ∈ standardHandlebodyUnion [g] := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hcs := Real.sin_sq_add_cos_sq θ
  obtain ⟨hc1, hc2⟩ := abs_le.1 (Real.abs_cos_le_one θ)
  refine HandlebodyGates.mem_iff.2 ⟨⟨?_, fun l => ?_⟩, by simp; norm_num⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_nonneg hi0 (sub_nonneg.2 hc2)]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases lt_trichotomy (l : ℕ) i with h | h | h
    · have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (i : ℕ) - (l : ℕ) by linarith)
        (show (0 : ℝ) ≤ 1 + Real.cos θ by linarith)]
    · rw [h]
      nlinarith
    · have : ((i : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (l : ℕ) - (i : ℕ) by linarith)
        (show (0 : ℝ) ≤ 1 - Real.cos θ by linarith)]

/-- The point at height one half on the circle of radius `6/5` about a hole. -/
def circlePoint (i : Fin g) (θ : ℝ) : standardHandlebodyUnion [g] :=
  ⟨_, circlePoint_mem i θ⟩

/-- The half circle over a hole, from its right to its left. -/
def halfCircle (i : Fin g) : Path (circlePoint i 0) (circlePoint i π) where
  toFun t := circlePoint i (π * t)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by simp
  target' := by simp

/-- On the half circle the sine is positive except at the two ends. -/
theorem sin_nonneg_and (t : I) : 0 ≤ Real.sin (π * t) ∧
    (Real.sin (π * t) = 0 → Real.cos (π * t) = 1 ∨ Real.cos (π * t) = -1) :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.2.2), Real.sin_eq_zero_iff_cos_eq.1⟩

/-- The half circle lies in the handlebody slit below its holes. -/
theorem halfCircle_mem_piece (i : Fin g) (t : I) : halfCircle i t ∈ HandlebodyGates.piece g 1 := by
  intro l hl
  obtain ⟨h0, h1⟩ := sin_nonneg_and t
  change |3 * (((i : ℕ) : ℝ) + 1) + 6 / 5 * Real.cos (π * t) - 3 * (((l : ℕ) : ℝ) + 1)| ≤ 1 at hl
  change 0 < 1 * (6 / 5 * Real.sin (π * t))
  refine lt_of_le_of_ne (by positivity) fun h => ?_
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  rcases lt_trichotomy (l : ℕ) i with hli | hli | hli
  · have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hli
    rcases h1 (by linarith) with hc | hc <;> rw [hc] at hl1 hl2 <;> linarith
  · rw [hli] at hl1 hl2
    rcases h1 (by linarith) with hc | hc <;> rw [hc] at hl1 hl2 <;> linarith
  · have : ((i : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast hli
    rcases h1 (by linarith) with hc | hc <;> rw [hc] at hl1 hl2 <;> linarith

/-- The half circle starts in the strip after its hole. -/
theorem circlePoint_zero_mem_strip (i : Fin g) :
    circlePoint i 0 ∈ HandlebodyGates.strip g i.succ := by
  intro l
  simp only [circlePoint, Matrix.cons_val_zero, Real.cos_zero, Fin.val_succ]
  split_ifs with h
  · have : ((l : ℕ) : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 h
    linarith
  · have : ((i : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast Nat.not_lt.1 h
    linarith

/-- The half circle ends in the strip before its hole. -/
theorem circlePoint_pi_mem_strip (i : Fin g) :
    circlePoint i π ∈ HandlebodyGates.strip g i.castSucc := by
  intro l
  simp only [circlePoint, Matrix.cons_val_zero, Real.cos_pi, Fin.val_castSucc]
  split_ifs with h
  · have : ((l : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    linarith
  · have : ((i : ℕ) : ℝ) ≤ (l : ℕ) := by exact_mod_cast Nat.not_lt.1 h
    linarith

/-- The half circle goes to the official column over its hole. -/
theorem handlebodyMap_halfCircle_mem (hg : 0 < g) (i : Fin g) (t : I) :
    (handlebodyMap hg (halfCircle i t) : ℂ × ℝ) ∈ handlebodyColumn g i := by
  obtain ⟨h0, h1⟩ := sin_nonneg_and t
  obtain ⟨hc1, hc2⟩ := abs_le.1 (Real.abs_cos_le_one (π * t))
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have e : bend g (3 * (((i : ℕ) : ℝ) + 1) + 6 / 5 * Real.cos (π * t)) - 1 - (i : ℕ) =
      2 / 5 * Real.cos (π * t) := by
    rw [bend_of_nonneg (by linarith)]
    ring
  refine ⟨(handlebodyMap hg (halfCircle i t)).2, ?_, ?_⟩
  · change |bend g (3 * (((i : ℕ) : ℝ) + 1) + 6 / 5 * Real.cos (π * t)) - 1 - (i : ℕ)| < 1 / 2
    rw [e, abs_lt]
    constructor <;> linarith
  · change -2 * |bend g (3 * (((i : ℕ) : ℝ) + 1) + 6 / 5 * Real.cos (π * t)) - 1 - (i : ℕ)| <
      6 / 5 * Real.sin (π * t) / 3
    rw [e]
    rcases h0.lt_or_eq with h | h
    · have := abs_nonneg (2 / 5 * Real.cos (π * t))
      linarith
    · rw [← h]
      rcases h1 h.symm with hc | hc <;> rw [hc] <;> norm_num [abs_of_pos, abs_of_neg]

/-- The right end of the half circle goes to the right side of the official column. -/
theorem handlebodyMap_circlePoint_zero_mem (hg : 0 < g) (i : Fin g) :
    (handlebodyMap hg (circlePoint i 0) : ℂ × ℝ) ∈ handlebodySide g i 1 := by
  refine ⟨?_, handlebodyMap_mem_handlebodyCut hg
    (HandlebodyGates.strip_subset_piece _ _ (circlePoint_zero_mem_strip i)), ?_⟩
  · simpa using handlebodyMap_halfCircle_mem hg i 0
  · change 0 < 1 * (bend g (3 * (((i : ℕ) : ℝ) + 1) + 6 / 5 * Real.cos 0) - 1 - (i : ℕ))
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [Real.cos_zero, bend_of_nonneg (by linarith)]
    linarith

/-- The left end of the half circle goes to the left side of the official column. -/
theorem handlebodyMap_circlePoint_pi_mem (hg : 0 < g) (i : Fin g) :
    (handlebodyMap hg (circlePoint i π) : ℂ × ℝ) ∈ handlebodySide g i (-1) := by
  refine ⟨?_, handlebodyMap_mem_handlebodyCut hg
    (HandlebodyGates.strip_subset_piece _ _ (circlePoint_pi_mem_strip i)), ?_⟩
  · simpa using handlebodyMap_halfCircle_mem hg i 1
  · change 0 < -1 * (bend g (3 * (((i : ℕ) : ℝ) + 1) + 6 / 5 * Real.cos π) - 1 - (i : ℕ))
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [Real.cos_pi, bend_of_nonneg (by linarith)]
    linarith

/-- The reverse of a path class cancels before it. -/
theorem symm_trans_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The reverse of a path class cancels after it. -/
theorem trans_symm_cancel {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient a c) :
    p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- The standard loop of the proof beyond a hole runs below the holes to the right end of the half
circle over this hole, along the half circle, and below the holes back. -/
theorem exists_archClass_eq_halfCircle (i : Fin g) :
    ∃ (a : Path (HandlebodyGates.mark g 0) (circlePoint i 0))
      (b : Path (circlePoint i π) (HandlebodyGates.mark g 0)),
      Set.range a ⊆ HandlebodyGates.piece g (-1) ∧ Set.range b ⊆ HandlebodyGates.piece g (-1) ∧
        LoopOperator.Picture.archClass ({i.rev} : Finset (Fin g)) =
          FundamentalGroup.fromPath (mk ((a.trans (halfCircle i)).trans b)) := by
  obtain ⟨q, q', u, v, w, hq, hq', hu, hv, hw, h⟩ := LoopOperator.exists_archClass_eq i
  obtain ⟨r, hr⟩ := (HandlebodyGates.isPathConnected_strip i.succ).joinedIn _
    (circlePoint_zero_mem_strip i) _ hq
  obtain ⟨r', hr'⟩ := (HandlebodyGates.isPathConnected_strip i.castSucc).joinedIn _ hq' _
    (circlePoint_pi_mem_strip i)
  have hrs : ∀ ε, Set.range r ⊆ HandlebodyGates.piece g ε := fun ε =>
    Set.range_subset_iff.2 fun t => HandlebodyGates.strip_subset_piece _ _ (hr t)
  have hrs' : ∀ ε, Set.range r' ⊆ HandlebodyGates.piece g ε := fun ε =>
    Set.range_subset_iff.2 fun t => HandlebodyGates.strip_subset_piece _ _ (hr' t)
  have e : mk (halfCircle i) = mk ((r.trans v).trans r') :=
    IsSimplyConnected.mk_eq_mk (HandlebodyGates.isSimplyConnected_piece (.inl rfl)) _ _
      (Set.range_subset_iff.2 (halfCircle_mem_piece i)) (by
        simp only [Path.trans_range]
        exact Set.union_subset (Set.union_subset (hrs _) hv) (hrs' _))
  refine ⟨u.trans r.symm, r'.symm.trans w, ?_, ?_, ?_⟩
  · rw [Path.trans_range, Path.symm_range]
    exact Set.union_subset hu (hrs _)
  · rw [Path.trans_range, Path.symm_range]
    exact Set.union_subset (hrs' _) hw
  · rw [h]
    congr 1
    simp only [Path.Homotopic.Quotient.mk_trans, e, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [symm_trans_cancel, trans_symm_cancel]

/-- A crossing function of the official handlebody takes the official generator of a hole to the
generator of the free group. -/
theorem map_handleGenerator
    {ψ : FundamentalGroup (handlebody g) (handlebodyBasePoint g) ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    (i : Fin g) : ψ (handleGenerator g i) = FreeGroup.of i :=
  (h.map_loop (handleLoop g i)).trans (congrArg MulOpposite.unop
    (h.map_counterclockwise i.2 (by norm_num) (by norm_num) _ _ _ _ _))

/-- The map of handlebodies takes the standard loop of the proof beyond a hole to the official loop
around this hole, up to a path of the base points below the holes. -/
theorem map_archClass (hg : 0 < g)
    (τ : Path (handlebodyBasePoint g) (handlebodyMap hg (HandlebodyGates.mark g 0)))
    (hτ : ∀ t, (τ t : ℂ × ℝ) ∈ handlebodyCut g) (i : Fin g) :
    FundamentalGroup.map (handlebodyMap hg) _ (LoopOperator.Picture.archClass {i.rev}) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath τ (handleGenerator g i) := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_archClass_eq_halfCircle i
  obtain ⟨ψ, Ψ, hΨ⟩ := exists_isHandleCrossing g
  have hf := (handlebodyMap hg).continuous
  have e : handleGenerator g i = FundamentalGroup.fromPath (mk (((τ.trans (a.map hf)).trans
      ((halfCircle i).map hf)).trans ((b.map hf).trans τ.symm))) := by
    refine ψ.injective ((map_handleGenerator hΨ i).trans (hΨ.map_crossing i _ _ _ ?_
      (handlebodyMap_halfCircle_mem hg i) (handlebodyMap_circlePoint_zero_mem hg i)
      (handlebodyMap_circlePoint_pi_mem hg i) ?_).symm)
    · have : Set.range (τ.trans (a.map hf)) ⊆ Subtype.val ⁻¹' handlebodyCut g := by
        rw [Path.trans_range]
        exact Set.union_subset (Set.range_subset_iff.2 hτ) (Set.range_subset_iff.2 fun t =>
          handlebodyMap_mem_handlebodyCut hg (ha (Set.mem_range_self t)))
      exact fun t => this (Set.mem_range_self t)
    · have : Set.range ((b.map hf).trans τ.symm) ⊆ Subtype.val ⁻¹' handlebodyCut g := by
        rw [Path.trans_range, Path.symm_range]
        exact Set.union_subset (Set.range_subset_iff.2 fun t =>
          handlebodyMap_mem_handlebodyCut hg (hb (Set.mem_range_self t)))
          (Set.range_subset_iff.2 hτ)
      exact fun t => this (Set.mem_range_self t)
  rw [h, e]
  change mk ((((a.trans (halfCircle i)).trans b).map hf)) =
    (mk τ).symm.trans (Path.Homotopic.Quotient.trans (mk _) (mk τ))
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- **Standard generators.** The embedding of the handlebody of the proof into the official one
induces an isomorphism of fundamental groups. Up to one path between the base points it takes the
generator of the proof for each hole to the inverse of the official generator for this hole. -/
theorem exists_path_map_generator (hg : 0 < g) :
    Function.Bijective (FundamentalGroup.map (handlebodyMap hg) (HandlebodyGates.mark g 0)) ∧
      ∃ τ : Path (handlebodyBasePoint g) (handlebodyMap hg (HandlebodyGates.mark g 0)),
        ∀ e : Fin g, FundamentalGroup.map (handlebodyMap hg) _ (LoopOperator.generator e) =
          FundamentalGroup.fundamentalGroupMulEquivOfPath τ (handleGenerator g e.rev)⁻¹ := by
  obtain ⟨τ, hτ⟩ := (isSimplyConnected_preimage_val_of_subset (handlebodyCut_subset g)
    (isSimplyConnected_handlebodyCut g)).isPathConnected.joinedIn (handlebodyBasePoint g)
      ⟨base_mem_handlebody g, fun k _ hk => by
        have : (0 : ℝ) ≤ -(1 / 2) := hk.2
        norm_num at this⟩ _
      (handlebodyMap_mem_handlebodyCut hg
        (HandlebodyGates.strip_subset_piece _ _ (HandlebodyGates.mark_mem_strip 0)))
  set f := FundamentalGroup.map (handlebodyMap hg) (HandlebodyGates.mark g 0)
  set c := FundamentalGroup.fundamentalGroupMulEquivOfPath τ
  have hf : ∀ i : Fin g, f (LoopOperator.Picture.archClass {i.rev}) = c (handleGenerator g i) :=
    map_archClass hg τ hτ
  refine ⟨?_, τ, fun e => ?_⟩
  · obtain ⟨ψ, Ψ, hΨ⟩ := exists_isHandleCrossing g
    let φ : FreeGroup (Fin g) →* FundamentalGroup _ (HandlebodyGates.mark g 0) :=
      FreeGroup.lift fun i => LoopOperator.Picture.archClass {i.rev}
    have hφ : Function.Surjective φ := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← LoopOperator.closure_range_generator,
        Subgroup.closure_le]
      rintro _ ⟨e, rfl⟩
      exact ⟨(FreeGroup.of e.rev)⁻¹, by simp [φ, LoopOperator.generator]⟩
    have hid : ∀ x, ψ (c.symm (f (φ x))) = x := by
      refine DFunLike.congr_fun (f := (ψ.toMonoidHom.comp (c.symm.toMonoidHom.comp f)).comp φ)
        (g := MonoidHom.id _) (FreeGroup.ext_hom _ _ fun i => ?_)
      change ψ (c.symm (f (φ (FreeGroup.of i)))) = FreeGroup.of i
      rw [FreeGroup.lift_apply_of, hf, MulEquiv.symm_apply_apply]
      exact map_handleGenerator hΨ i
    refine ⟨fun x y h => ?_, fun z => ⟨φ (ψ (c.symm z)), c.symm.injective (ψ.injective (hid _))⟩⟩
    obtain ⟨a, rfl⟩ := hφ x
    obtain ⟨b, rfl⟩ := hφ y
    rw [← hid a, h, hid]
  · rw [map_inv, ← hf, Fin.rev_rev]
    exact map_inv f _

end Published3.Links.HandleGenerator
