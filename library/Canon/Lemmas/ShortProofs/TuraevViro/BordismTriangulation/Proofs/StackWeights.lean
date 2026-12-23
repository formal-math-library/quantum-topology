/-
The staircase weights on the product of a triangulated space with the line.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights

/-!
# The staircase weights on the product with the line

Let the vertices of a triangulation be in order and `x` be the barycentric coordinates of `p`.
The intervals of length `x a` placed one after another from `t` fill `[t, t + 1]`, and the weight
of `(p, t)` at `(a, k)` is the length of the part of the interval of `a` in `[k, k + 1]`.  These
are the barycentric weights of the staircase triangulation of the product with the line, in which
the vertex `(a, k)` has height `k`.

## Main definitions

* `ShortProofs.TuraevViroExtended.stackWeights`

## Main results

* `ShortProofs.TuraevViroExtended.sum_stackWeight`: the two coordinates from the weights.
-/

open Set Filter Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The part of `[k, k + 1]` below `s`. -/
def stackClamp (k : ℤ) (s : ℝ) : ℝ := max 0 (min 1 (s - k))

theorem continuous_stackClamp (k : ℤ) : Continuous (stackClamp k) :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

theorem monotone_stackClamp (k : ℤ) : Monotone (stackClamp k) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h _))

theorem stackClamp_eq_zero {k : ℤ} {s : ℝ} (h : s ≤ k) : stackClamp k s = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 h))

theorem stackClamp_eq_one {k : ℤ} {s : ℝ} (h : (k : ℝ) + 1 ≤ s) : stackClamp k s = 1 := by
  rw [stackClamp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem stackClamp_eq_sub {k : ℤ} {s : ℝ} (h₀ : (k : ℝ) ≤ s) (h₁ : s ≤ (k : ℝ) + 1) :
    stackClamp k s = s - k := by
  rw [stackClamp, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem stackClamp_add_stackClamp {m : ℤ} {s : ℝ} (h₀ : (m : ℝ) ≤ s) (h₁ : s ≤ (m : ℝ) + 2) :
    stackClamp m s + stackClamp (m + 1) s = s - m := by
  rcases le_total s ((m : ℝ) + 1) with h | h
  · rw [stackClamp_eq_sub h₀ h, stackClamp_eq_zero (by push_cast; linarith)]
    ring
  · rw [stackClamp_eq_one h, stackClamp_eq_sub (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring

section Sums

variable {n : ℕ} {x : Fin n → ℝ}

theorem sum_Iic_eq (a : Fin n) : ∑ b ∈ Finset.Iic a, x b = (∑ b ∈ Finset.Iio a, x b) + x a := by
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]

theorem sum_le_one (hx : x ∈ stdSimplex ℝ (Fin n)) (D : Finset (Fin n)) : ∑ b ∈ D, x b ≤ 1 :=
  hx.2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun b _ _ => hx.1 b

/-- A telescope over the partial sums. -/
theorem sum_sub_partialSums (F : ℝ → ℝ) :
    ∑ a, (F (∑ b ∈ Finset.Iic a, x b) - F (∑ b ∈ Finset.Iio a, x b)) =
      F (∑ b, x b) - F 0 := by
  classical
  let S : ℕ → ℝ := fun i => ∑ b ∈ Finset.univ.filter (fun b : Fin n => (b : ℕ) < i), x b
  have hlo : ∀ a : Fin n, ∑ b ∈ Finset.Iio a, x b = S a := fun a => Finset.sum_congr
    (by ext b; simp) fun _ _ => rfl
  have hup : ∀ a : Fin n, ∑ b ∈ Finset.Iic a, x b = S (a + 1) := fun a => Finset.sum_congr
    (by ext b; simp) fun _ _ => rfl
  simp only [hlo, hup]
  rw [Fin.sum_univ_eq_sum_range fun i => F (S (i + 1)) - F (S i), Finset.sum_range_sub
    fun i => F (S i)]
  congr 2
  · exact Finset.sum_congr (by ext b; simp) fun _ _ => rfl
  · simp [S]

end Sums

variable {B : Type} [TopologicalSpace B] (T : TriangulationB B)

/-- The barycentric coordinates of a point. -/
def stackCoord (p : B) : Fin T.numVertices → ℝ := T.toHomeomorph.symm p

theorem continuous_stackCoord : Continuous (stackCoord T) :=
  continuous_subtype_val.comp T.toHomeomorph.symm.continuous

theorem stackCoord_mem (p : B) :
    ∃ r ∈ T.faces, stackCoord T p ∈ AbstractSimplicialComplex.closedFace r :=
  let ⟨r, hr, hp⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm p).2
  ⟨r, hr, hp⟩

theorem stackCoord_mem_stdSimplex (p : B) :
    stackCoord T p ∈ stdSimplex ℝ (Fin T.numVertices) :=
  let ⟨_, _, hp⟩ := stackCoord_mem T p
  hp.1

/-- The weight at `u` of a point of the product with the line. -/
def stackWeight (u : Fin T.numVertices × ℤ) (z : B × ℝ) : ℝ :=
  stackClamp u.2 ((∑ b ∈ Finset.Iic u.1, stackCoord T z.1 b) + z.2) -
    stackClamp u.2 ((∑ b ∈ Finset.Iio u.1, stackCoord T z.1 b) + z.2)

/-- The simplices of the staircase. -/
def stackFaces : Set (Finset (Fin T.numVertices × ℤ)) :=
  {s | s.image Prod.fst ∈ T.faces ∧
    ∀ u ∈ s, ∀ w ∈ s, u.2 < w.2 → w.2 = u.2 + 1 ∧ u.1 ≤ w.1}

variable {T} {u : Fin T.numVertices × ℤ} {z : B × ℝ}

theorem continuous_stackWeight : Continuous (stackWeight T u) := by
  have h : ∀ D : Finset (Fin T.numVertices),
      Continuous fun z : B × ℝ => stackClamp u.2 ((∑ b ∈ D, stackCoord T z.1 b) + z.2) := fun D =>
    (continuous_stackClamp _).comp ((continuous_finsetSum _ fun b _ =>
      (continuous_apply b).comp ((continuous_stackCoord T).comp continuous_fst)).add continuous_snd)
  exact (h _).sub (h _)

theorem stackWeight_nonneg : 0 ≤ stackWeight T u z :=
  sub_nonneg.2 (monotone_stackClamp _ (add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iio_subset_Iic_self) fun b _ _ => (stackCoord_mem_stdSimplex T z.1).1 b) _))

/-- A vertex of positive weight has a part of its interval above its level. -/
theorem bounds_of_stackWeight_ne_zero (h : stackWeight T u z ≠ 0) :
    0 < stackCoord T z.1 u.1 ∧ (u.2 : ℝ) < (∑ b ∈ Finset.Iic u.1, stackCoord T z.1 b) + z.2 ∧
      (∑ b ∈ Finset.Iio u.1, stackCoord T z.1 b) + z.2 < u.2 + 1 := by
  have hx := (stackCoord_mem_stdSimplex T z.1).1 u.1
  refine ⟨hx.lt_of_ne fun he => h ?_, not_le.1 fun hle => h ?_, not_le.1 fun hle => h ?_⟩
  · rw [stackWeight, sum_Iic_eq, ← he, add_zero, sub_self]
  · rw [sum_Iic_eq] at hle
    rw [stackWeight, sum_Iic_eq, stackClamp_eq_zero hle, stackClamp_eq_zero (by linarith), sub_self]
  · rw [stackWeight, sum_Iic_eq, stackClamp_eq_one hle, stackClamp_eq_one (by linarith), sub_self]

theorem level_of_stackWeight_ne_zero (h : stackWeight T u z ≠ 0) :
    (u.2 : ℝ) < z.2 + 1 ∧ z.2 < (u.2 : ℝ) + 1 ∧ (u.2 = ⌊z.2⌋ ∨ u.2 = ⌊z.2⌋ + 1) := by
  obtain ⟨-, h₁, h₂⟩ := bounds_of_stackWeight_ne_zero h
  have hx := stackCoord_mem_stdSimplex T z.1
  have h₃ : (u.2 : ℝ) < z.2 + 1 := by linarith [sum_le_one hx (Finset.Iic u.1)]
  have h₄ : z.2 < (u.2 : ℝ) + 1 := by
    linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.Iio u.1) => hx.1 b]
  refine ⟨h₃, h₄, ?_⟩
  have h₅ : ⌊z.2⌋ ≤ u.2 := by
    have := Int.floor_le z.2
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this.trans_lt h₄)
  have h₆ : u.2 ≤ ⌊z.2⌋ + 1 := by
    have := Int.lt_floor_add_one z.2
    have h : ((u.2 : ℤ) : ℝ) < ((⌊z.2⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 h
    omega
  omega

variable (T) in
/-- The vertices of positive weight. -/
def stackCarrier (z : B × ℝ) : Finset (Fin T.numVertices × ℤ) := by
  classical
  exact (Finset.univ ×ˢ {⌊z.2⌋, ⌊z.2⌋ + 1}).filter fun u => 0 < stackWeight T u z

theorem mem_stackCarrier : u ∈ stackCarrier T z ↔ 0 < stackWeight T u z := by
  simp only [stackCarrier, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, and_iff_right_iff_imp]
  exact fun h => (level_of_stackWeight_ne_zero h.ne').2.2

theorem sum_stackWeight_level (m : ℤ) :
    ∑ a, stackWeight T (a, m) z = stackClamp m (1 + z.2) - stackClamp m z.2 := by
  have := sum_sub_partialSums (x := stackCoord T z.1) fun s => stackClamp m (s + z.2)
  rw [(stackCoord_mem_stdSimplex T z.1).2, zero_add] at this
  exact this

theorem stackWeight_add_stackWeight (a : Fin T.numVertices) :
    stackWeight T (a, ⌊z.2⌋) z + stackWeight T (a, ⌊z.2⌋ + 1) z = stackCoord T z.1 a := by
  have hx := stackCoord_mem_stdSimplex T z.1
  have hf := Int.floor_le z.2
  have hf' := Int.lt_floor_add_one z.2
  have hD : ∀ D : Finset (Fin T.numVertices),
      stackClamp ⌊z.2⌋ ((∑ b ∈ D, stackCoord T z.1 b) + z.2) +
        stackClamp (⌊z.2⌋ + 1) ((∑ b ∈ D, stackCoord T z.1 b) + z.2) =
      (∑ b ∈ D, stackCoord T z.1 b) + z.2 - ⌊z.2⌋ := fun D =>
    stackClamp_add_stackClamp
      (by linarith [Finset.sum_nonneg fun b (_ : b ∈ D) => hx.1 b]) (by linarith [sum_le_one hx D])
  have h₁ := hD (Finset.Iic a)
  have h₂ := hD (Finset.Iio a)
  rw [sum_Iic_eq] at h₁
  simp only [stackWeight, sum_Iic_eq]
  linarith

/-- The coordinates and the height of a point from its weights. -/
theorem sum_stackWeight {s : Finset (Fin T.numVertices × ℤ)} (hs : stackCarrier T z ⊆ s) :
    (∀ a, ∑ u ∈ s, (if u.1 = a then stackWeight T u z else 0) = stackCoord T z.1 a) ∧
      ∑ u ∈ s, stackWeight T u z * u.2 = z.2 ∧ ∑ u ∈ s, stackWeight T u z = 1 := by
  classical
  set m := ⌊z.2⌋
  set S : Finset (Fin T.numVertices × ℤ) := Finset.univ ×ˢ {m, m + 1}
  have key : ∀ F : Fin T.numVertices × ℤ → ℝ, (∀ u, stackWeight T u z = 0 → F u = 0) →
      ∑ u ∈ s, F u = ∑ a, (F (a, m) + F (a, m + 1)) := fun F hF => by
    have h0 : ∀ u, u ∉ stackCarrier T z → F u = 0 := fun u hu => hF u
      (le_antisymm (not_lt.1 fun h => hu (mem_stackCarrier.2 h)) stackWeight_nonneg)
    rw [← Finset.sum_subset hs fun u _ hu => h0 u hu,
      Finset.sum_subset (show stackCarrier T z ⊆ S from Finset.filter_subset _ _)
        fun u _ hu => h0 u hu, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_pair (by omega)
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [key _ fun u hu => by simp [hu]]
    simp only [← ite_add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact stackWeight_add_stackWeight a
  · rw [key (fun u => stackWeight T u z * u.2) fun u hu => by simp [hu]]
    have hsum : ∑ a, (stackWeight T (a, m) z + stackWeight T (a, m + 1) z) = 1 := by
      simp only [m, stackWeight_add_stackWeight, (stackCoord_mem_stdSimplex T z.1).2]
    have h₁ := sum_stackWeight_level (T := T) (z := z) (m + 1)
    have hf := Int.floor_le z.2
    have hf' := Int.lt_floor_add_one z.2
    rw [stackClamp_eq_zero (s := z.2) (by push_cast; linarith),
      stackClamp_eq_sub (by push_cast; linarith) (by push_cast; linarith)] at h₁
    calc ∑ a, (stackWeight T (a, m) z * (m : ℝ) + stackWeight T (a, m + 1) z * ((m + 1 : ℤ) : ℝ))
        = m * ∑ a, (stackWeight T (a, m) z + stackWeight T (a, m + 1) z) +
            ∑ a, stackWeight T (a, m + 1) z := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by push_cast; ring
      _ = z.2 := by rw [hsum, h₁]; push_cast; ring
  · rw [key _ fun u hu => hu]
    simp only [m, stackWeight_add_stackWeight, (stackCoord_mem_stdSimplex T z.1).2]

theorem stackCarrier_mem : stackCarrier T z ∈ stackFaces T := by
  classical
  obtain ⟨r, hr, hzr⟩ := stackCoord_mem T z.1
  refine ⟨T.down_closed r hr _ (fun a ha => ?_) ?_, fun u hu w hw hlt => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
    exact by_contra fun h => (bounds_of_stackWeight_ne_zero (mem_stackCarrier.1 hu).ne').1.ne'
      (hzr.2 _ h)
  · obtain ⟨-, -, h⟩ := sum_stackWeight (Finset.Subset.refl (stackCarrier T z))
    refine (Finset.nonempty_iff_ne_empty.2 fun he => ?_).image _
    rw [he, Finset.sum_empty] at h
    exact one_ne_zero h.symm
  · obtain ⟨-, -, h₁⟩ := bounds_of_stackWeight_ne_zero (mem_stackCarrier.1 hu).ne'
    obtain ⟨-, h₂, -⟩ := bounds_of_stackWeight_ne_zero (mem_stackCarrier.1 hw).ne'
    have h₃ := (level_of_stackWeight_ne_zero (mem_stackCarrier.1 hu).ne').2.2
    have h₄ := (level_of_stackWeight_ne_zero (mem_stackCarrier.1 hw).ne').2.2
    refine ⟨by omega, not_lt.1 fun hba => ?_⟩
    have hle : ∑ b ∈ Finset.Iic w.1, stackCoord T z.1 b ≤
        ∑ b ∈ Finset.Iio u.1, stackCoord T z.1 b :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_Iio.2
        ((Finset.mem_Iic.1 hb).trans_lt hba)) fun b _ _ => (stackCoord_mem_stdSimplex T z.1).1 b
    have : (w.2 : ℝ) < (u.2 + 1 : ℤ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega

/-- The weights supported in a simplex of the staircase are those of a point. -/
theorem exists_stackPoint {s : Finset (Fin T.numVertices × ℤ)} (hs : s ∈ stackFaces T)
    {w : Fin T.numVertices × ℤ → ℝ} (hw : ∀ v ∈ s, 0 ≤ w v) (hw1 : ∑ v ∈ s, w v = 1) :
    ∃ z, ∀ v, stackWeight T v z = (↑s : Set _).indicator w v := by
  classical
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image s Prod.snd
    (Finset.image_nonempty.1 (T.nonempty_of_mem _ hs.1))
  set m := u₀.2
  have hlev : ∀ u ∈ s, u.2 = m ∨ u.2 = m + 1 := fun u hu =>
    (hmin u hu).eq_or_lt.imp Eq.symm fun h => (hs.2 u₀ hu₀ u hu h).1
  set v := (↑s : Set (Fin T.numVertices × ℤ)).indicator w
  have hv0 : ∀ u, 0 ≤ v u := fun u => indicator_nonneg (fun u hu => hw u hu) u
  have hvs : ∀ u, v u ≠ 0 → u ∈ s := fun u hu => mem_of_indicator_ne_zero hu
  set lo : Fin T.numVertices → ℝ := fun a => v (a, m)
  set hi : Fin T.numVertices → ℝ := fun a => v (a, m + 1)
  have htot : (∑ a, lo a) + ∑ a, hi a = 1 := by
    rw [← Finset.sum_add_distrib, ← hw1]
    have h : ∑ u ∈ s, w u = ∑ u ∈ s, v u := Finset.sum_congr rfl fun u hu =>
      (indicator_of_mem (Finset.mem_coe.2 hu) w).symm
    rw [h, Finset.sum_subset (s₂ := Finset.univ ×ˢ {m, m + 1}) (fun u hu => by
      simpa [Finset.mem_product] using hlev u hu) fun u _ hu =>
        indicator_of_notMem (fun h => hu (Finset.mem_coe.1 h)) w, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.sum_pair (f := fun k => v (a, k)) (by omega)).symm
  -- below a vertex with weight at the upper level is all the weight of the lower one
  have hsplit : ∀ D : Finset (Fin T.numVertices), (∀ b ∈ D, ∀ c ≤ b, c ∈ D) →
      (∑ b ∈ D, hi b) = 0 ∨ (∑ b ∈ D, lo b) = ∑ b, lo b := by
    intro D hD
    by_cases h : ∀ b ∈ D, hi b = 0
    · exact Or.inl (Finset.sum_eq_zero h)
    push Not at h
    obtain ⟨b, hb, hb'⟩ := h
    refine Or.inr (Finset.sum_subset (Finset.subset_univ D) fun c _ hc => by_contra fun hc' =>
      hc (hD b hb c ?_))
    exact (hs.2 _ (hvs _ hc') _ (hvs _ hb') (by simp)).2
  set x : Fin T.numVertices → ℝ := fun a => lo a + hi a
  have hxmem : x ∈ ⋃ r ∈ T.faces, AbstractSimplicialComplex.closedFace r := by
    refine mem_iUnion₂.2 ⟨_, hs.1, ⟨fun a => add_nonneg (hv0 _) (hv0 _), ?_⟩, fun a ha => ?_⟩
    · rw [Finset.sum_add_distrib, htot]
    · have : ∀ k, v (a, k) = 0 := fun k => by_contra fun h =>
        ha (Finset.mem_image.2 ⟨_, hvs _ h, rfl⟩)
      simp [x, lo, hi, this]
  refine ⟨(T.toHomeomorph ⟨x, hxmem⟩, m + ∑ a, hi a), ?_⟩
  have hcoord : stackCoord T (T.toHomeomorph ⟨x, hxmem⟩) = x := by simp [stackCoord]
  have hlo : ∀ D : Finset (Fin T.numVertices), 0 ≤ ∑ b ∈ D, lo b ∧ ∑ b ∈ D, lo b ≤ ∑ b, lo b :=
    fun D => ⟨Finset.sum_nonneg fun b _ => hv0 _,
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun b _ _ => hv0 _⟩
  have hhi : ∀ D : Finset (Fin T.numVertices), 0 ≤ ∑ b ∈ D, hi b ∧ ∑ b ∈ D, hi b ≤ ∑ b, hi b :=
    fun D => ⟨Finset.sum_nonneg fun b _ => hv0 _,
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun b _ _ => hv0 _⟩
  -- the clamped partial sums
  have hclamp : ∀ D : Finset (Fin T.numVertices), (∀ b ∈ D, ∀ c ≤ b, c ∈ D) → ∀ k : ℤ,
      stackClamp k ((∑ b ∈ D, x b) + (m + ∑ a, hi a)) =
        if k = m then (∑ a, hi a) + ∑ b ∈ D, lo b else if k = m + 1 then ∑ b ∈ D, hi b else
          if k < m then 1 else 0 := by
    intro D hD k
    obtain ⟨h1, h2⟩ := hlo D
    obtain ⟨h3, h4⟩ := hhi D
    have hW := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hv0 (a, m)
    simp only [x, Finset.sum_add_distrib]
    have hlow : 0 ≤ ∑ a, hi a := h3.trans h4
    split_ifs with hk hk' hk''
    · subst hk
      rcases hsplit D hD with h | h
      · rw [h, add_zero, stackClamp_eq_sub (by linarith) (by linarith)]
        ring
      · rw [h, stackClamp_eq_one (by linarith)]
        linarith
    · subst hk'
      rcases hsplit D hD with h | h
      · rw [h, add_zero, stackClamp_eq_zero (by push_cast; linarith)]
      · rw [h, stackClamp_eq_sub (by push_cast; linarith) (by push_cast; linarith)]
        push_cast
        linarith
    · have : ((k + 1 : ℤ) : ℝ) ≤ m := Int.cast_le.2 (by omega)
      push_cast at this
      exact stackClamp_eq_one (by linarith)
    · have : ((m + 2 : ℤ) : ℝ) ≤ k := Int.cast_le.2 (by omega)
      push_cast at this
      exact stackClamp_eq_zero (by linarith)
  intro u
  show stackClamp u.2 ((∑ b ∈ Finset.Iic u.1, stackCoord T (T.toHomeomorph ⟨x, hxmem⟩) b) +
    (m + ∑ a, hi a)) - stackClamp u.2 ((∑ b ∈ Finset.Iio u.1,
      stackCoord T (T.toHomeomorph ⟨x, hxmem⟩) b) + (m + ∑ a, hi a)) = v u
  rw [hcoord, hclamp _ (fun b hb c hc => Finset.mem_Iic.2 (hc.trans (Finset.mem_Iic.1 hb))),
    hclamp _ fun b hb c hc => Finset.mem_Iio.2 (hc.trans_lt (Finset.mem_Iio.1 hb))]
  split_ifs with hk hk' hk''
  · rw [sum_Iic_eq]
    simp only [lo, ← hk]
    ring
  · rw [sum_Iic_eq]
    simp only [hi, ← hk']
    ring
  all_goals
    rw [sub_self]
    by_contra h
    rcases hlev u (hvs u (Ne.symm h)) with h' | h' <;> omega

theorem finite_star_stackFaces (u : Fin T.numVertices × ℤ) :
    {s ∈ stackFaces T | u ∈ s}.Finite := by
  classical
  refine ((Finset.univ ×ˢ {u.2 - 1, u.2, u.2 + 1}).powerset.finite_toSet).subset fun s hs => ?_
  obtain ⟨⟨-, hs⟩, hu⟩ := hs
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun w hw => ?_)
  rcases lt_trichotomy w.2 u.2 with h | h | h
  · have := (hs w hw u hu h).1
    simp [show w.2 = u.2 - 1 by omega]
  · simp [h]
  · simp [(hs u hu w hw h).1]

variable (T) in
/-- The staircase weights on the product of a triangulated space with the line. -/
def stackWeights : Manifold3.Weights (B × ℝ) (Fin T.numVertices × ℤ) where
  faces := stackFaces T
  nonempty s hs := Finset.image_nonempty.1 (T.nonempty_of_mem _ hs.1)
  mono s hs t hts ht := ⟨T.down_closed _ hs.1 _ (Finset.image_subset_image hts) (ht.image _),
    fun u hu w hw => hs.2 u (hts hu) w (hts hw)⟩
  weight := stackWeight T
  continuous_weight _ := continuous_stackWeight
  weight_nonneg _ _ := stackWeight_nonneg
  carrier := stackCarrier T
  mem_carrier := mem_stackCarrier
  carrier_mem _ := stackCarrier_mem
  sum_carrier z := (sum_stackWeight (Finset.Subset.refl (stackCarrier T z))).2.2
  eq_of_weight z z' h := by
    have hc : stackCarrier T z = stackCarrier T z' := by
      ext u
      simp only [mem_stackCarrier, h u]
    obtain ⟨h₁, h₂, -⟩ := sum_stackWeight (Finset.Subset.refl (stackCarrier T z))
    obtain ⟨h₁', h₂', -⟩ := sum_stackWeight (Finset.Subset.refl (stackCarrier T z'))
    refine Prod.ext (T.toHomeomorph.symm.injective (Subtype.ext (funext fun a => ?_))) ?_
    · show stackCoord T z.1 a = stackCoord T z'.1 a
      rw [← h₁ a, ← h₁' a, hc]
      simp only [h]
    · rw [← h₂, ← h₂', hc]
      simp only [h]
  exists_point _ hs _ hw hw1 := exists_stackPoint hs hw hw1
  finite_star := finite_star_stackFaces
  isCompact_face s hs := by
    have : CompactSpace T.complex.stdRealization := inferInstance
    have : CompactSpace B := T.toHomeomorph.compactSpace
    obtain ⟨u, hu⟩ := Finset.image_nonempty.1 (T.nonempty_of_mem _ hs.1)
    have hclosed : IsClosed {z | stackCarrier T z ⊆ s} := by
      have h : {z | stackCarrier T z ⊆ s} = ⋂ v ∈ (↑s : Set _)ᶜ, {z | stackWeight T v z ≤ 0} := by
        ext z
        simp only [mem_iInter₂, mem_compl_iff, Finset.mem_coe, mem_ofPred_eq]
        exact ⟨fun h v hv => not_lt.1 fun h' => hv (h (mem_stackCarrier.2 h')),
          fun h v hv => by_contra fun hvs => (h v hvs).not_gt (mem_stackCarrier.1 hv)⟩
      exact h ▸ isClosed_biInter fun v _ => isClosed_le continuous_stackWeight continuous_const
    refine (isCompact_univ.prod (isCompact_Icc (a := (u.2 : ℝ) - 2) (b := (u.2 : ℝ) + 2))
      ).of_isClosed_subset hclosed fun z hz => ⟨mem_univ _, ?_⟩
    obtain ⟨v, hv⟩ : (stackCarrier T z).Nonempty :=
      Finset.image_nonempty.1 (T.nonempty_of_mem _ stackCarrier_mem.1)
    obtain ⟨h₁, h₂, -⟩ := level_of_stackWeight_ne_zero (mem_stackCarrier.1 hv).ne'
    have h₃ : (v.2 : ℝ) ≤ u.2 + 1 ∧ (u.2 : ℝ) ≤ v.2 + 1 := by
      rcases lt_trichotomy v.2 u.2 with h | h | h
      · have := (hs.2 v (hz hv) u hu h).1
        simp only [this, Int.cast_add, Int.cast_one]
        constructor <;> linarith
      · simp [h]
      · have := (hs.2 u hu v (hz hv) h).1
        simp only [this, Int.cast_add, Int.cast_one]
        constructor <;> linarith
    constructor <;> linarith [h₃.1, h₃.2]

end ShortProofs.TuraevViroExtended
