import Canon.Models.KontsevichCarriers.LevelSets

noncomputable section

open Set
open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

variable {X₀ : TangleSkeleton}

/-- On the whole of `[0, 1]`, ends included, an arc of a tangle lies strictly inside the sides of
its box. -/
theorem arc_side_mem (K : Tangle X₀) (j : Fin X₀.arcs) :
    ∀ τ ∈ Icc (0 : ℝ) 1, (K.arc j τ) 0 ∈ Ioo 0 K.width ∧ (K.arc j τ) 1 ∈ Ioo (-1) 1 := by
  have hend : ∀ e : Bool, (K.arc j (if e then 1 else 0)) 0 ∈ Ioo 0 K.width ∧
      (K.arc j (if e then 1 else 0)) 1 ∈ Ioo (-1) 1 := by
    intro e
    rw [K.arc_end j e]
    rcases X₀.ends (j, e) with k | k
    · simpa using K.topX_mem k
    · simpa using K.bottomX_mem k
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with h0 | h0
  · simpa [← h0] using hend false
  rcases eq_or_lt_of_le hτ.2 with h1 | h1
  · simpa [h1] using hend true
  obtain ⟨m0, m1, -⟩ := K.arc_mem j τ ⟨h0, h1⟩
  exact ⟨m0, m1⟩

/-- A circle of a tangle lies strictly inside the sides of its box. -/
theorem circ_side_mem (K : Tangle X₀) (i : Fin X₀.circles) (z : Circle) :
    (K.circ i z) 0 ∈ Ioo 0 K.width ∧ (K.circ i z) 1 ∈ Ioo (-1) 1 :=
  ⟨(K.circ_mem i z).1, (K.circ_mem i z).2.1⟩

/-- An arc of a tangle is injective on `[0, 1]`. -/
theorem arc_injOn (K : Tangle X₀) (j : Fin X₀.arcs) : InjOn (K.arc j) (Icc 0 1) := by
  intro u hu v hv h
  have := K.injective (a₁ := Sum.inr (j, ⟨u, hu⟩)) (a₂ := Sum.inr (j, ⟨v, hv⟩)) h
  simpa using this

/-- A circle of a tangle is injective. -/
theorem circ_injective (K : Tangle X₀) (i : Fin X₀.circles) : Function.Injective (K.circ i) := by
  intro z w h
  have := K.injective (a₁ := Sum.inl (i, z)) (a₂ := Sum.inl (i, w)) h
  simpa using this

/-- A circle of a tangle, read through `θ ↦ exp (i θ)`, is injective on every closed interval of
length less than `2π`, wherever it lies (it may wrap the period). -/
theorem circ_injOn_Icc (K : Tangle X₀) (i : Fin X₀.circles) {s t : ℝ} (h : t - s < 2 * Real.pi) :
    InjOn (fun θ => K.circ i (Circle.exp θ)) (Icc s t) :=
  fun _ hu _ hv huv => Circle.exp_injOn_Icc h hu hv (circ_injective K i huv)

/-- Cutting a circle on `[s + 2π, t + 2π]` gives the same piece as on `[s, t]`: a piece that
wraps the period may be read on any lift of its interval. -/
theorem cutPiece_circ_add_two_pi (K : Tangle X₀) (i : Fin X₀.circles) (a s t : ℝ) :
    cutPiece (fun θ => K.circ i (Circle.exp θ)) a (s + 2 * Real.pi) (t + 2 * Real.pi) =
      cutPiece (fun θ => K.circ i (Circle.exp θ)) a s t := by
  funext u
  have h : affineOnto (s + 2 * Real.pi) (t + 2 * Real.pi) u = affineOnto s t u + 2 * Real.pi := by
    simp only [affineOnto]
    ring
  simp only [cutPiece, h, Circle.exp_add_two_pi]

/-- The piece of an arc of `K` on `[s, t] ⊆ [0, 1]`, `s < t`, at heights `a ≤ z ≤ b`, is an arc of
a slice tangle: smooth, with nonzero derivative and injective on `[0, 1]`, in the box
`sliceBox K.width (b - a)`. -/
theorem arcPiece_isSliceArc (K : Tangle X₀) (j : Fin X₀.arcs) {a b s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) (hab : ∀ τ ∈ Icc s t, (K.arc j τ) 2 ∈ Icc a b) :
    ContDiff ℝ ∞ (cutPiece (K.arc j) a s t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, deriv (cutPiece (K.arc j) a s t) u ≠ 0) ∧
      InjOn (cutPiece (K.arc j) a s t) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, cutPiece (K.arc j) a s t u ∈ sliceBox K.width (b - a) := by
  have hsub : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs ht
  have hd : Differentiable ℝ (K.arc j) := (K.arc_contDiff j).differentiable (by simp)
  refine ⟨cutPiece_contDiff (K.arc_contDiff j) a s t,
    deriv_cutPiece_ne_zero hd hst fun τ hτ => K.arc_deriv_ne_zero j τ (hsub hτ),
    cutPiece_injOn hst ((arc_injOn K j).mono hsub),
    cutPiece_mem_sliceBox hst.le fun τ hτ => ?_⟩
  obtain ⟨h0, h1⟩ := arc_side_mem K j τ (hsub hτ)
  exact ⟨h0, h1, hab τ hτ⟩

/-- The piece of a circle of `K` on `[s, t]`, `s < t < s + 2π`, at heights `a ≤ z ≤ b`, is an arc
of a slice tangle: smooth, with nonzero derivative and injective on `[0, 1]`, in the box
`sliceBox K.width (b - a)`. The interval may wrap the period. -/
theorem circPiece_isSliceArc (K : Tangle X₀) (i : Fin X₀.circles) {a b s t : ℝ} (hst : s < t)
    (h2π : t - s < 2 * Real.pi)
    (hab : ∀ τ ∈ Icc s t, (K.circ i (Circle.exp τ)) 2 ∈ Icc a b) :
    ContDiff ℝ ∞ (cutPiece (fun θ => K.circ i (Circle.exp θ)) a s t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, deriv (cutPiece (fun θ => K.circ i (Circle.exp θ)) a s t) u ≠ 0) ∧
      InjOn (cutPiece (fun θ => K.circ i (Circle.exp θ)) a s t) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        cutPiece (fun θ => K.circ i (Circle.exp θ)) a s t u ∈ sliceBox K.width (b - a) := by
  have hd : Differentiable ℝ (fun θ => K.circ i (Circle.exp θ)) :=
    (K.circ_contDiff i).differentiable (by simp)
  refine ⟨cutPiece_contDiff (K.circ_contDiff i) a s t,
    deriv_cutPiece_ne_zero hd hst fun τ _ => K.circ_deriv_ne_zero i τ,
    cutPiece_injOn hst (circ_injOn_Icc K i h2π),
    cutPiece_mem_sliceBox hst.le fun τ hτ => ?_⟩
  obtain ⟨h0, h1⟩ := circ_side_mem K i (Circle.exp τ)
  exact ⟨h0, h1, hab τ hτ⟩

/-- A whole circle of `K`, lowered by `a`. -/
def loweredCirc (K : Tangle X₀) (a : ℝ) (i : Fin X₀.circles) (z : Circle) : ℝ³ :=
  K.circ i z - !₂[0, 0, a]

/-- A whole circle of `K` lying at heights `a ≤ z ≤ b`, lowered by `a`, is a circle of a slice
tangle: smooth, with nonzero derivative, injective, in the box `sliceBox K.width (b - a)`. -/
theorem loweredCirc_isSliceCirc (K : Tangle X₀) (i : Fin X₀.circles) {a b : ℝ}
    (hab : ∀ z, (K.circ i z) 2 ∈ Icc a b) :
    ContDiff ℝ ∞ (fun t => loweredCirc K a i (Circle.exp t)) ∧
      (∀ t, deriv (fun t => loweredCirc K a i (Circle.exp t)) t ≠ 0) ∧
      Function.Injective (loweredCirc K a i) ∧
      ∀ z, loweredCirc K a i z ∈ sliceBox K.width (b - a) := by
  refine ⟨(K.circ_contDiff i).sub contDiff_const, fun t => ?_, fun z w h => ?_, fun z => ?_⟩
  · simp only [loweredCirc]
    rw [deriv_sub_const]
    exact K.circ_deriv_ne_zero i t
  · exact circ_injective K i (sub_left_inj.1 h)
  · obtain ⟨h0, h1⟩ := circ_side_mem K i z
    obtain ⟨e0, e1, e2⟩ := sub_lower_apply (K.circ i z) a
    refine ⟨?_, ?_, ?_⟩
    · simpa only [loweredCirc, e0] using h0
    · simpa only [loweredCirc, e1] using h1
    · simp only [loweredCirc, e2, mem_Icc]
      constructor <;> linarith [(hab z).1, (hab z).2]

end KontsevichCarriers

end

noncomputable section

open Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

/-- Injective pieces with pairwise disjoint images, and injective circles with pairwise disjoint
images disjoint from the pieces, lowered by `a`, make up an injective map on the disjoint union of
the circles and the unit intervals. -/
theorem pieces_injective {n m : ℕ} (f : Fin n → ℝ → ℝ³) (s t : Fin n → ℝ)
    (g : Fin m → Circle → ℝ³) (a : ℝ) (hst : ∀ j, s j < t j)
    (hf : ∀ j, InjOn (f j) (Icc (s j) (t j)))
    (hdisj : Pairwise fun j j' => Disjoint (f j '' Icc (s j) (t j)) (f j' '' Icc (s j') (t j')))
    (hg : ∀ i, Function.Injective (g i))
    (hdisjg : Pairwise fun i i' => Disjoint (range (g i)) (range (g i')))
    (hgf : ∀ i j, Disjoint (range (g i)) (f j '' Icc (s j) (t j))) :
    Function.Injective (Sum.elim (fun p : Fin m × Circle => g p.1 p.2 - !₂[0, 0, a])
      fun p : Fin n × unitInterval => cutPiece (f p.1) a (s p.1) (t p.1) p.2) := by
  have hmem : ∀ j (u : unitInterval), f j (affineOnto (s j) (t j) u) ∈ f j '' Icc (s j) (t j) :=
    fun j u => mem_image_of_mem _ (affineOnto_mem_Icc (hst j).le u.2)
  rintro (⟨i, z⟩ | ⟨j, u⟩) (⟨i', z'⟩ | ⟨j', u'⟩) h
  · simp only [Sum.elim_inl, sub_left_inj] at h
    by_cases hi : i = i'
    · subst hi
      rw [hg i h]
    · exact absurd h fun h' =>
        (hdisjg hi).ne_of_mem (mem_range_self z) (mem_range_self z') h'
  · simp only [Sum.elim_inl, Sum.elim_inr, cutPiece, sub_left_inj] at h
    exact absurd h fun h' => (hgf i j').ne_of_mem (mem_range_self z) (hmem j' u') h'
  · simp only [Sum.elim_inl, Sum.elim_inr, cutPiece, sub_left_inj] at h
    exact absurd h fun h' => (hgf i' j).ne_of_mem (mem_range_self z') (hmem j u) h'.symm
  · simp only [Sum.elim_inr] at h
    by_cases hj : j = j'
    · subst hj
      rw [cutPiece_injective_unitInterval (hst j) (hf j) h]
    · simp only [cutPiece, sub_left_inj] at h
      exact absurd h fun h' => (hdisj hj).ne_of_mem (hmem j u) (hmem j' u') h'

end KontsevichCarriers

end

noncomputable section

open Set

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace KontsevichCarriers

variable {X₀ : TangleSkeleton}

/-- The unit vector of a vector is unchanged when the vector is scaled by `c > 0`. -/
theorem inv_norm_smul_pos_smul {c : ℝ} (hc : 0 < c) (v : ℝ³) :
    ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

/-- The unit tangent of the piece at `u` is that of `f` at `s + (t - s) u`, lowered by `a`. -/
theorem unitTangent_cutPiece {f : ℝ → ℝ³} (hf : Differentiable ℝ f) {a s t : ℝ} (hst : s < t)
    (u : ℝ) : Tangle.unitTangent (cutPiece f a s t) u =
      (fun q => (q.1 - !₂[0, 0, a], q.2)) (Tangle.unitTangent f (affineOnto s t u)) := by
  simp only [Tangle.unitTangent, deriv_cutPiece hf, inv_norm_smul_pos_smul (sub_pos.2 hst)]
  rfl

/-- The oriented image of the piece on `[0, 1]` is the oriented image of `f` on `[s, t]`, lowered
by `a`. -/
theorem unitTangent_cutPiece_image {f : ℝ → ℝ³} (hf : Differentiable ℝ f) {a s t : ℝ}
    (hst : s < t) : Tangle.unitTangent (cutPiece f a s t) '' Icc 0 1 =
      (fun q => (q.1 - !₂[0, 0, a], q.2)) '' (Tangle.unitTangent f '' Icc s t) := by
  rw [← affineOnto_image_Icc hst, image_image, image_image]
  exact image_congr fun u _ => unitTangent_cutPiece hf hst u

/-- Where `f` stays at heights `a ≤ z ≤ b` on `[s, t]`, its oriented image there is its part at
those heights: the restriction to the slab cuts nothing more. -/
theorem unitTangent_image_eq_sep {f : ℝ → ℝ³} {a b s t : ℝ}
    (hab : ∀ τ ∈ Icc s t, (f τ) 2 ∈ Icc a b) :
    Tangle.unitTangent f '' Icc s t = {q ∈ Tangle.unitTangent f '' Icc s t | q.1 2 ∈ Icc a b} := by
  refine (sep_eq_self_iff_mem_true.2 ?_).symm
  rintro _ ⟨τ, hτ, rfl⟩
  exact hab τ hτ

/-- The oriented image of the piece of an arc of `K` on `[s, t]` is that of the arc on `[s, t]`,
lowered by `a`. -/
theorem arcPiece_orientedImage (K : Tangle X₀) (j : Fin X₀.arcs) {a s t : ℝ} (hst : s < t) :
    Tangle.unitTangent (cutPiece (K.arc j) a s t) '' Icc 0 1 =
      (fun q => (q.1 - !₂[0, 0, a], q.2)) '' (Tangle.unitTangent (K.arc j) '' Icc s t) :=
  unitTangent_cutPiece_image ((K.arc_contDiff j).differentiable (by simp)) hst

/-- The oriented image of the piece of a circle of `K` on `[s, t]` (possibly wrapping the period)
is that of the circle on `[s, t]`, lowered by `a`. -/
theorem circPiece_orientedImage (K : Tangle X₀) (i : Fin X₀.circles) {a s t : ℝ} (hst : s < t) :
    Tangle.unitTangent (cutPiece (fun θ => K.circ i (Circle.exp θ)) a s t) '' Icc 0 1 =
      (fun q => (q.1 - !₂[0, 0, a], q.2)) ''
        (Tangle.unitTangent (fun θ => K.circ i (Circle.exp θ)) '' Icc s t) :=
  unitTangent_cutPiece_image ((K.circ_contDiff i).differentiable (by simp)) hst

/-- The unit tangent is unchanged by a translation of the curve. -/
theorem unitTangent_sub_const (g : ℝ → ℝ³) (c : ℝ³) (t : ℝ) :
    Tangle.unitTangent (fun τ => g τ - c) t = (g t - c, (Tangle.unitTangent g t).2) := by
  simp only [Tangle.unitTangent, deriv_sub_const]

/-- The oriented image of a whole circle of `K`, lowered by `a`, is that of the circle, lowered
by `a`. -/
theorem loweredCirc_orientedImage (K : Tangle X₀) (a : ℝ) (i : Fin X₀.circles) :
    range (Tangle.unitTangent fun t => loweredCirc K a i (Circle.exp t)) =
      (fun q => (q.1 - !₂[0, 0, a], q.2)) ''
        range (Tangle.unitTangent fun t => K.circ i (Circle.exp t)) := by
  rw [← range_comp]
  exact congrArg range (funext fun t =>
    unitTangent_sub_const (fun t => K.circ i (Circle.exp t)) !₂[0, 0, a] t)

end KontsevichCarriers

end

noncomputable section

open Set

namespace KontsevichCarriers

variable {X₀ : TangleSkeleton}

/-- Two arcs of `K` on parameter sets in `[0, 1]` have disjoint images when the arcs differ or the
parameter sets are disjoint. -/
theorem arc_image_disjoint (K : Tangle X₀) {j j' : Fin X₀.arcs} {A A' : Set ℝ}
    (hA : A ⊆ Icc 0 1) (hA' : A' ⊆ Icc 0 1) (h : j ≠ j' ∨ Disjoint A A') :
    Disjoint (K.arc j '' A) (K.arc j' '' A') := by
  rw [disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  have := K.injective (a₁ := Sum.inr (j', ⟨v, hA' hv⟩)) (a₂ := Sum.inr (j, ⟨u, hA hu⟩)) hvu
  simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  rcases h with h | h
  · exact h rfl
  · exact h.ne_of_mem hu hv rfl

/-- Two circles of `K` on sets of points have disjoint images when the circles differ or the sets
are disjoint. -/
theorem circ_image_disjoint (K : Tangle X₀) {i i' : Fin X₀.circles} {B B' : Set Circle}
    (h : i ≠ i' ∨ Disjoint B B') : Disjoint (K.circ i '' B) (K.circ i' '' B') := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have := K.injective (a₁ := Sum.inl (i', w)) (a₂ := Sum.inl (i, z)) hwz
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  rcases h with h | h
  · exact h rfl
  · exact h.ne_of_mem hz hw rfl

/-- A circle of `K` never meets an arc of `K` on `[0, 1]`. -/
theorem circ_arc_image_disjoint (K : Tangle X₀) (i : Fin X₀.circles) (j : Fin X₀.arcs)
    (B : Set Circle) {A : Set ℝ} (hA : A ⊆ Icc 0 1) : Disjoint (K.circ i '' B) (K.arc j '' A) := by
  rw [disjoint_left]
  rintro _ ⟨z, -, rfl⟩ ⟨u, hu, huz⟩
  have := K.injective (a₁ := Sum.inr (j, ⟨u, hA hu⟩)) (a₂ := Sum.inl (i, z)) huz
  exact Sum.inr_ne_inl this

/-- The piece of a circle on `[s, t]` has the image of the circle on the points `exp (i θ)`,
`θ ∈ [s, t]`: two circle pieces are disjoint when those point sets are. -/
theorem circ_exp_image (K : Tangle X₀) (i : Fin X₀.circles) (s t : ℝ) :
    (fun θ => K.circ i (Circle.exp θ)) '' Icc s t = K.circ i '' (Circle.exp '' Icc s t) :=
  image_comp _ _ _

/-- Two parameter intervals `[s, t]` and `[s', t']` that follow each other inside one turn
`[s, s + 2π)` give disjoint sets of points on the circle. -/
theorem circle_exp_image_disjoint {s t s' t' : ℝ} (h : t' < s + 2 * Real.pi) (h' : t < s') :
    Disjoint (Circle.exp '' Icc s t) (Circle.exp '' Icc s' t') := by
  rw [disjoint_left]
  rintro _ ⟨θ, hθ, rfl⟩ ⟨θ', hθ', he⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hpi := Real.pi_pos
  have hlo : (0 : ℝ) < m * (2 * Real.pi) := by linarith [hθ.2, hθ'.1]
  have hhi : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ.1, hθ'.2]
  have h0 : (0 : ℝ) < m := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have h1 : (m : ℝ) < 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h1' : m < 1 := by exact_mod_cast h1
  omega

end KontsevichCarriers

end

