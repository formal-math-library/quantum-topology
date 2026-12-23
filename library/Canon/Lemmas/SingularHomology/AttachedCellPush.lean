/-
Pushing the collar of an attached cell to its boundary.
-/
import Canon.Lemmas.SingularHomology.SegmentClasses
import Canon.Lemmas.StatementNotions.PLManifold.Cube
import Canon.Lemmas.StatementNotions.PLPolytope.Cone
import Canon.StatementNotions.PLHomeoGroup

/-!
# Pushing the collar of an attached cell

Let a cube be attached to a closed subset `Q` of a space along its boundary.  The points of the cube
near its boundary are pushed away from the centre until they reach `Q`.  This homotopy is piecewise
linear in the coordinates of the cube, so it keeps every class of singular simplices that is closed
under such changes of the coordinates.

## Main results

* `SingularSubdivision.exists_chain_of_homotopy`: chains are moved along a homotopy that keeps a
  class of simplices.
* `SingularSubdivision.exists_chain_of_collar`: a chain near `Q` whose boundary lies in the class is
  homologous, relative to the class, to a chain in `Q`.
-/

open Set Finsupp Manifold.DeRhamPeriods Topology

noncomputable section

namespace SingularSubdivision

variable {Y : Type*} [TopologicalSpace Y]

/-- **Pushing chains along a homotopy**: a homotopy `g` of the set `Z` in `S` that ends in `Q` and
keeps the class `A` makes every chain in `Z` with boundary in the class homologous, relative to the
class, to a chain in `Q`. -/
theorem exists_chain_of_homotopy {A : ∀ n, Set C(Splx n, Y)} (hA : IsAffineStable A)
    {Z S Q : Set Y} (g : Y × ℝ → Y) (hg₀ : ∀ y, g (y, 0) = y)
    (hgc : ContinuousOn g (Z ×ˢ Icc 0 1)) (hgS : MapsTo g (Z ×ˢ Icc 0 1) S)
    (hgQ : ∀ y ∈ Z, g (y, 1) ∈ Q)
    (hgA : ∀ ⦃n : ℕ⦄ ⦃σ : C(Splx n, Y)⦄, σ ∈ A n → range σ ⊆ Z → ∀ τ : C(Splx (n + 1 + n), Y),
      (∀ t, τ t = g (σ (fold n t), height n t 1)) → τ ∈ A (n + 1 + n))
    {n : ℕ} {c : SChain Y (n + 1)} (hc : c ∈ chainsIn Z (n + 1))
    (hb : sbdry Y n c ∈ supported ℤ ℤ (A n)) :
    ∃ b ∈ chainsIn S (n + 2), ∃ c' ∈ chainsIn Q (n + 1),
      c - sbdry Y (n + 1) b - c' ∈ supported ℤ ℤ (A (n + 1)) := by
  classical
  let s : Y × Y × ℝ → Y := fun p => if p.2.2 = 1 then p.2.1 else g (p.1, p.2.2)
  let new : ∀ n, C(Splx n, Y) → C(Splx n, Y) := fun n σ =>
    if h : Continuous fun t => g (σ t, 1) then ⟨_, h⟩ else σ
  have hcont {n : ℕ} {σ : C(Splx n, Y)} (hσ : range σ ⊆ Z) {m : ℕ} (f : C(Splx m, Splx n))
      (k : C(Splx m, ℝ)) (hk : ∀ t, k t ∈ Icc (0 : ℝ) 1) :
      Continuous fun t => g (σ (f t), k t) :=
    hgc.comp_continuous (by fun_prop) fun t => ⟨hσ ⟨_, rfl⟩, hk t⟩
  have hnew {n : ℕ} {σ : C(Splx n, Y)} (hσ : range σ ⊆ Z) (t : Splx n) :
      new n σ t = g (σ t, 1) := by
    have h : Continuous fun t => g (σ t, 1) :=
      hcont hσ (.id _) (.const _ 1) fun _ => ⟨zero_le_one, le_rfl⟩
    simp only [new, dif_pos h]
    rfl
  have hdouble {n : ℕ} {σ : C(Splx n, Y)} (hσ : range σ ⊆ Z) (t : Splx (n + 1 + n)) :
      nearDouble s new n σ t = g (σ (fold n t), height n t 1) := by
    by_cases h : height n t 1 = 1
    · simp only [nearDouble, s, h, if_true, hnew hσ]
    · simp only [nearDouble, s, if_neg h]
  have hheight (n : ℕ) (t : Splx (n + 1 + n)) : height n t 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩
  have hnear {n : ℕ} {σ : C(Splx n, Y)} (hσ : range σ ⊆ Z) : Continuous (nearDouble s new n σ) := by
    rw [funext (hdouble hσ)]
    exact hcont hσ (fold n) ⟨fun t => height n t 1,
      (continuous_apply 1).comp (continuous_subtype_val.comp (height n).continuous)⟩ (hheight n)
  have hs₀ (x y : Y) : s (x, y, 0) = x := by simp [s, hg₀]
  have hs₁ (x y : Y) : s (x, y, 1) = y := by simp [s]
  have hP : prismChain (nearSimplex s new) (n + 1) c ∈ chainsIn S (n + 2) := by
    refine nearPrism_mem_chainsIn hs₀ fun σ hσ x t ht => ?_
    by_cases h : t = 1
    · simp only [s, if_pos h, hnew (hc hσ)]
      exact hgS ⟨hc hσ ⟨_, rfl⟩, zero_le_one, le_rfl⟩
    · simp only [s, if_neg h]
      exact hgS ⟨hc hσ ⟨_, rfl⟩, ht⟩
  have hPA : prismChain (nearSimplex s new) n (sbdry Y n c) ∈ supported ℤ ℤ (A (n + 1)) := by
    rw [prismChain, linearCombination_apply]
    refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ fun τ hτ => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    have hσZ : range σ ⊆ Z := sbdry_mem_chainsIn hc hσ
    refine hA (hgA (hb hσ) hσZ _ fun t => ?_) w
    rw [nearSimplex, dif_pos (hnear hσZ)]
    exact hdouble hσZ t
  refine ⟨-prismChain (nearSimplex s new) (n + 1) c, neg_mem hP, c.mapDomain (new (n + 1)),
    fun τ hτ => ?_, ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    rw [hnew (hc hσ)]
    exact hgQ _ (hc hσ ⟨_, rfl⟩)
  · have := sbdry_nearPrism (c := c) hs₀ hs₁ fun σ hσ => ⟨hnear (hc hσ), fun i =>
      ContinuousMap.ext fun t => by
        have hi : range (σ.comp (face n i)) ⊆ Z := range_comp_subset (hc hσ) _
        rw [hnew hi]
        exact hnew (hc hσ) _⟩
    convert neg_mem hPA using 1
    rw [map_neg, eq_sub_of_add_eq' this]
    abel

/-! ### The collar of a cube -/

open DefectTQFT (IsPiecewiseAffine)
open PLBlob (cube IsPL IsPLFamily)

variable {d : ℕ}

/-- The way that the point `x` of the cube is pushed at the time `t`: at most its distance from the
boundary. -/
def pushStep (t : ℝ) (x : Fin d → ℝ) : ℝ := max 0 (min t (1 / 2 - ‖fun i => x i - 1 / 2‖))

/-- The points of the cube are pushed away from the centre. -/
def pushPoint (t : ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  x i + max (min (x i - 1 / 2) (pushStep t x)) (-pushStep t x)

theorem norm_sub_half_le {x : Fin d → ℝ} (hx : x ∈ cube d) : ‖fun i => x i - 1 / 2‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  have h0 := hx.1 i
  have h1 := hx.2 i
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem abs_sub_half_le (x : Fin d → ℝ) (i : Fin d) : |x i - 1 / 2| ≤ ‖fun i => x i - 1 / 2‖ :=
  norm_le_pi_norm (fun i => x i - 1 / 2) i

theorem pushPoint_mem {x : Fin d → ℝ} (hx : x ∈ cube d) (t : ℝ) : pushPoint t x ∈ cube d := by
  have hn := norm_sub_half_le hx
  have hs : pushStep t x ≤ 1 / 2 - ‖fun i => x i - 1 / 2‖ :=
    max_le (by linarith) (min_le_right _ _)
  have hs0 : 0 ≤ pushStep t x := le_max_left _ _
  have key (i : Fin d) : 0 ≤ pushPoint t x i ∧ pushPoint t x i ≤ 1 := by
    have hi := abs_le.1 (abs_sub_half_le x i)
    constructor
    · have := le_max_right (min (x i - 1 / 2) (pushStep t x)) (-pushStep t x)
      rw [pushPoint]
      linarith
    · have : max (min (x i - 1 / 2) (pushStep t x)) (-pushStep t x) ≤ pushStep t x :=
        max_le (min_le_right _ _) (by linarith)
      rw [pushPoint]
      linarith
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

theorem pushPoint_of_pushStep_eq_zero {t : ℝ} {x : Fin d → ℝ} (h : pushStep t x = 0) :
    pushPoint t x = x := by
  funext i
  simp [pushPoint, h]

theorem pushPoint_zero {x : Fin d → ℝ} : pushPoint 0 x = x :=
  pushPoint_of_pushStep_eq_zero (max_eq_left (min_le_left _ _))

theorem pushPoint_of_boundary {x : Fin d → ℝ} (t : ℝ) (h : ∃ i, x i = 0 ∨ x i = 1) :
    pushPoint t x = x := by
  obtain ⟨i, hi⟩ := h
  refine pushPoint_of_pushStep_eq_zero (max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ?_)))
  refine le_trans (le_of_eq ?_) (abs_sub_half_le x i)
  rcases hi with hi | hi <;> rw [hi] <;> norm_num

/-- The points near the boundary of the cube are pushed to the boundary. -/
theorem exists_pushPoint_one {x : Fin d → ℝ} (hx : x ∈ cube d)
    (h : ∃ i, x i ≤ 1 / 4 ∨ 3 / 4 ≤ x i) : ∃ i, pushPoint 1 x i = 0 ∨ pushPoint 1 x i = 1 := by
  obtain ⟨i, hi⟩ := h
  set r := ‖fun i => x i - 1 / 2‖ with hr
  have hr2 : r ≤ 1 / 2 := norm_sub_half_le hx
  have hr4 : 1 / 4 ≤ r := by
    refine le_trans ?_ (abs_sub_half_le x i)
    rw [le_abs]
    rcases hi with hi | hi
    · right; linarith
    · left; linarith
  obtain ⟨j, hj⟩ : ∃ j, |x j - 1 / 2| = r := by
    by_contra! hne
    refine lt_irrefl r ((pi_norm_lt_iff (by linarith)).2 fun j => ?_)
    exact lt_of_le_of_ne (abs_sub_half_le x j) (hne j)
  have hs : pushStep 1 x = 1 / 2 - r := by
    rw [pushStep, ← hr, min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨j, ?_⟩
  rw [pushPoint, hs]
  rcases (abs_eq (by linarith)).1 hj with hj | hj
  · right
    rw [hj, min_eq_right (by linarith), max_eq_left (by linarith)]
    linarith
  · left
    rw [hj, min_eq_left (by linarith), max_eq_right (by linarith)]
    linarith

theorem isPiecewiseAffine_norm : IsPiecewiseAffine fun x : Fin d → ℝ => ‖x‖ := by
  classical
  refine ⟨continuous_norm, insert (AffineMap.const ℝ _ 0) (Finset.univ.image fun p : Fin d × Bool =>
    if p.2 then AffineMap.proj p.1 else -AffineMap.proj p.1), fun x => ?_⟩
  by_cases h : x = 0
  · exact ⟨_, Finset.mem_insert_self _ _, by simp [h]⟩
  obtain ⟨j, hj⟩ : ∃ j, |x j| = ‖x‖ := by
    by_contra! hne
    exact lt_irrefl ‖x‖ ((pi_norm_lt_iff (norm_pos_iff.2 h)).2 fun j =>
      lt_of_le_of_ne (norm_le_pi_norm x j) (hne j))
  rcases (abs_eq (norm_nonneg x)).1 hj with hj | hj
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (j, true))),
      by simp [hj]⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ (j, false))),
      by simp [hj]⟩

/-- The push is piecewise affine in time and point. -/
theorem isPiecewiseAffine_pushPoint :
    IsPiecewiseAffine fun p : ℝ × (Fin d → ℝ) => pushPoint p.1 p.2 := by
  have hx (i : Fin d) : IsPiecewiseAffine fun p : ℝ × (Fin d → ℝ) => p.2 i := .apply .snd i
  have hn : IsPiecewiseAffine fun p : ℝ × (Fin d → ℝ) => ‖fun i => p.2 i - 1 / 2‖ :=
    isPiecewiseAffine_norm.comp (.pi fun i => (hx i).sub (.const _))
  have hs : IsPiecewiseAffine fun p : ℝ × (Fin d → ℝ) => pushStep p.1 p.2 :=
    .max (.const 0) (.min .fst ((IsPiecewiseAffine.const (1 / 2 : ℝ)).sub hn))
  exact .pi fun i => (hx i).add (.max (.min ((hx i).sub (.const _)) hs) hs.neg)

/-- The push at the time given by the height in the doubled simplex. -/
def doubledPush (n : ℕ) (t : Splx (n + 1 + n)) (x : cube d) : cube d :=
  ⟨pushPoint (height n t 1) x, pushPoint_mem x.2 _⟩

theorem isPLFamily_doubledPush (n : ℕ) : IsPLFamily (doubledPush (d := d) n) := by
  let l : (Fin (n + 1 + n + 1) → ℝ) →L[ℝ] ℝ := ∑ i,
    (stdSimplex.vertex (S := ℝ) (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)
      ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm i)) 1) • ContinuousLinearMap.proj i
  have hl (t : Splx (n + 1 + n)) : l t = height n t 1 := by
    simp only [l, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h : IsPiecewiseAffine fun p : (Fin (n + 1 + n + 1) → ℝ) × (Fin d → ℝ) =>
      pushPoint (l p.1) p.2 :=
    isPiecewiseAffine_pushPoint.comp (((IsPiecewiseAffine.of_clm l).comp .fst).prodMk .snd)
  refine (PLBlob.isPL_iff_val fun z => ?_).1
    (PLBlob.isPL_of_isPiecewiseAffine (P := stdSimplex ℝ (Fin (n + 1 + n + 1)) ×ˢ cube d)
      (Q := cube d) h fun z hz => pushPoint_mem hz.2 _)
  show pushPoint (l z.1.1) z.1.2 = pushPoint (height n ⟨z.1.1, z.2.1⟩ 1) z.1.2
  rw [← hl]
  rfl

/-! ### The collar of an attached cell -/

open Classical in
/-- The push, on a space with an attached cell. -/
def cellPush (χ : C(cube d, Y)) (p : Y × ℝ) : Y :=
  if h : ∃ x, χ x = p.1 then χ ⟨pushPoint p.2 h.choose, pushPoint_mem h.choose.2 _⟩ else p.1

section

variable {Q : Set Y} {χ : C(cube d, Y)} (hbd : ∀ x, χ x ∈ Q ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1)
  (hinj : InjOn χ {x | χ x ∉ Q})

include hbd

theorem cellPush_of_mem {y : Y} (hy : y ∈ Q) (t : ℝ) : cellPush χ (y, t) = y := by
  by_cases h : ∃ x, χ x = y
  · rw [cellPush, dif_pos h]
    have hs : χ h.choose = y := h.choose_spec
    exact (congrArg χ (Subtype.ext (pushPoint_of_boundary t ((hbd _).1 (by rwa [hs]))))).trans hs
  · rw [cellPush, dif_neg h]

include hinj

theorem cellPush_apply (x : cube d) (t : ℝ) :
    cellPush χ (χ x, t) = χ ⟨pushPoint t x, pushPoint_mem x.2 _⟩ := by
  by_cases hx : χ x ∈ Q
  · rw [cellPush_of_mem hbd hx]
    exact congrArg χ (Subtype.ext (pushPoint_of_boundary t ((hbd x).1 hx)).symm)
  · have h : ∃ x', χ x' = χ x := ⟨x, rfl⟩
    have hs : χ h.choose = χ x := h.choose_spec
    have he : h.choose = x := hinj (show χ h.choose ∉ Q by rwa [hs]) hx hs
    rw [cellPush, dif_pos h]
    exact congrArg χ (Subtype.ext (congrArg (fun z : cube d => pushPoint t z.1) he))

theorem continuousOn_cellPush [T2Space Y] (hQ : IsClosed Q) :
    ContinuousOn (cellPush χ) ((Q ∪ range χ) ×ˢ univ) := by
  have hp : IsProperMap (Prod.map χ (id : ℝ → ℝ)) := χ.continuous.isProperMap.prodMap isProperMap_id
  have hm : Continuous fun p : cube d × ℝ => χ ⟨pushPoint p.2 p.1, pushPoint_mem p.1.2 _⟩ :=
    χ.continuous.comp (.subtype_mk (isPiecewiseAffine_pushPoint.continuous.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))) _)
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨(Q ∩ C) ×ˢ univ ∪ Prod.map χ id ''
    ((fun p : cube d × ℝ => χ ⟨pushPoint p.2 p.1, pushPoint_mem p.1.2 _⟩) ⁻¹' C),
    ((hQ.inter hC).prod isClosed_univ).union (hp.isClosedMap _ (hC.preimage hm)), ?_⟩
  ext ⟨y, t⟩
  constructor
  · rintro ⟨h, hy | ⟨x, rfl⟩, -⟩
    · exact ⟨.inl ⟨⟨hy, by rwa [mem_preimage, cellPush_of_mem hbd hy] at h⟩, mem_univ _⟩, .inl hy,
        mem_univ _⟩
    · rw [mem_preimage, cellPush_apply hbd hinj] at h
      exact ⟨.inr ⟨(x, t), h, rfl⟩, .inr ⟨x, rfl⟩, mem_univ _⟩
  · rintro ⟨⟨⟨hy, hC⟩, -⟩ | ⟨⟨x, t'⟩, h, he⟩, hy', -⟩
    · exact ⟨by rwa [mem_preimage, cellPush_of_mem hbd hy], hy', mem_univ _⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨(congrArg (· ∈ C) (cellPush_apply hbd hinj x t')).mpr h, hy', mem_univ _⟩

end

/-- **Pushing the collar of an attached cell**: a chain in the union of `Q` and the collar of the
cube `χ`, with boundary in the class, is homologous, relative to the class, to a chain in `Q`. -/
theorem exists_chain_of_collar [T2Space Y] {A : ∀ n, Set C(Splx n, Y)} (hA : IsAffineStable A)
    {Q : Set Y} (hQ : IsClosed Q) (χ : C(cube d, Y))
    (hbd : ∀ x, χ x ∈ Q ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1) (hinj : InjOn χ {x | χ x ∉ Q})
    (hχ : ∀ ⦃n : ℕ⦄ ⦃σ : C(Splx n, Y)⦄, σ ∈ A n → range σ ⊆ Q ∪ range χ →
      ∀ ⦃m : ℕ⦄ (w : Fin (m + 1) → Splx n) (r : Splx m → cube d → cube d),
        IsPLFamily r → ∀ τ : C(Splx m, Y),
        (∀ t, σ (affine w t) ∈ Q → τ t = σ (affine w t)) →
        (∀ t x, χ x ∉ Q → σ (affine w t) = χ x → τ t = χ (r t x)) → τ ∈ A m)
    {n : ℕ} {c : SChain Y (n + 1)}
    (hc : c ∈ chainsIn (Q ∪ χ '' {x | ∃ i, x.1 i ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 i}) (n + 1))
    (hb : sbdry Y n c ∈ supported ℤ ℤ (A n)) :
    ∃ b ∈ chainsIn (Q ∪ range χ) (n + 2), ∃ c' ∈ chainsIn Q (n + 1),
      c - sbdry Y (n + 1) b - c' ∈ supported ℤ ℤ (A (n + 1)) := by
  have hsub := union_subset_union_right Q (image_subset_range χ
    {x : cube d | ∃ i, x.1 i ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 i})
  refine exists_chain_of_homotopy hA (cellPush χ) (fun y => ?_)
    ((continuousOn_cellPush hbd hinj hQ).mono (prod_mono hsub (subset_univ _))) ?_ ?_ ?_ hc hb
  · by_cases h : ∃ x, χ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [cellPush_apply hbd hinj]
      exact congrArg χ (Subtype.ext pushPoint_zero)
    · rw [cellPush, dif_neg h]
  · rintro ⟨y, t⟩ ⟨hy | ⟨x, -, rfl⟩, -⟩
    · exact .inl (by rwa [cellPush_of_mem hbd hy])
    · exact .inr ⟨_, (cellPush_apply hbd hinj x t).symm⟩
  · rintro y (hy | ⟨x, hx, rfl⟩)
    · rwa [cellPush_of_mem hbd hy]
    · rw [cellPush_apply hbd hinj, hbd]
      exact exists_pushPoint_one x.2 hx
  · intro n σ hσ hr τ hτ
    refine hχ hσ (hr.trans hsub) (fun l => stdSimplex.vertex (Sum.elim id id
      ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))) (doubledPush n)
      (isPLFamily_doubledPush n) τ (fun t ht => ?_) fun t x hx hσx => ?_
    · exact (hτ t).trans (cellPush_of_mem hbd ht _)
    · rw [hτ]
      exact (congrArg (fun y => cellPush χ (y, height n t 1)) hσx).trans
        (cellPush_apply hbd hinj x _)

end SingularSubdivision

end
