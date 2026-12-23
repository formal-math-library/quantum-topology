import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Aligned boxes around configurations

Let `y s` be centres of discs of radius `R` whose coordinates along an axis are equal whenever
their intervals overlap, as in a grid, and consider the configurations of distinct points, one in
each disc. An aligned box gives for each point and axis an open interval in that of the disc, any
two intervals of one axis being equal or disjoint and any two points being separated along some
axis. The configurations in an aligned box form a convex open set, two aligned boxes around one
configuration intersect in one, and every configuration lies in a small one. So their order models
the space of configurations.

## Main definitions

* `Canon.configurationsIn`: the distinct points in the discs.
* `Canon.AlignedBox`: an aligned box, with its open set `configurations`.

## Main statements

* `Canon.AlignedBox.isWeakEquivalence_snd`, `Canon.AlignedBox.isWeakEquivalence_fst`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Filter Topology Set
open CartesianMonoidalCategory (fst snd)

namespace Canon

variable {n T : ℕ}

/-- The configurations of distinct points, the `s`-th in the open disc around `y s`. -/
def configurationsIn (y : Fin T → EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Set (Fin T → EuclideanSpace ℝ (Fin n)) :=
  {x | Function.Injective x ∧ ∀ s, dist (x s) (y s) < R}

/-- The space of configurations in the discs. -/
abbrev configurationSpaceIn (y : Fin T → EuclideanSpace ℝ (Fin n)) (R : ℝ) : TopCat.{0} :=
  TopCat.of (configurationsIn y R)

/-- Intervals in the discs for each point and axis, any two along an axis equal or disjoint and
any two points separated along some axis, which hold some configuration. -/
structure AlignedBox (y : Fin T → EuclideanSpace ℝ (Fin n)) (R : ℝ) where
  /-- The lower ends. -/
  lo : Fin T → Fin n → ℝ
  /-- The upper ends. -/
  hi : Fin T → Fin n → ℝ
  le_lo : ∀ s i, y s i - R ≤ lo s i
  hi_le : ∀ s i, hi s i ≤ y s i + R
  aligned : ∀ s s' i, lo s i = lo s' i ∧ hi s i = hi s' i ∨ hi s i ≤ lo s' i ∨ hi s' i ≤ lo s i
  separated : ∀ s s', s ≠ s' → ∃ i, hi s i ≤ lo s' i ∨ hi s' i ≤ lo s i
  nonempty : ∃ x : Fin T → EuclideanSpace ℝ (Fin n),
    ∀ s, dist (x s) (y s) < R ∧ ∀ i, x s i ∈ Ioo (lo s i) (hi s i)

namespace AlignedBox

variable {y : Fin T → EuclideanSpace ℝ (Fin n)} {R : ℝ}

/-- The tuples of points in the intervals and the discs. -/
def points (b : AlignedBox y R) : Set (Fin T → EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ s, dist (x s) (y s) < R ∧ ∀ i, x s i ∈ Ioo (b.lo s i) (b.hi s i)}

theorem injective_of_mem_points {b : AlignedBox y R} {x : Fin T → EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ b.points) : Function.Injective x := fun s s' e ↦ by
  by_contra h
  obtain ⟨i, hi⟩ := b.separated s s' h
  have h₁ := (hx s).2 i
  have h₂ := (hx s').2 i
  rw [← e, mem_Ioo] at h₂
  rw [mem_Ioo] at h₁
  rcases hi with hi | hi <;> linarith

/-- The configurations in the intervals. -/
def configurations (b : AlignedBox y R) : Set (configurationSpaceIn y R) :=
  (↑) ⁻¹' b.points

instance : PartialOrder (AlignedBox y R) where
  le b b' := ∀ s i, b'.lo s i ≤ b.lo s i ∧ b.hi s i ≤ b'.hi s i
  le_refl _ _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' s i := ⟨(h' s i).1.trans (h s i).1, (h s i).2.trans (h' s i).2⟩
  le_antisymm b b' h h' := by
    have hlo : b.lo = b'.lo := funext₂ fun s i ↦ le_antisymm (h' s i).1 (h s i).1
    have hhi : b.hi = b'.hi := funext₂ fun s i ↦ le_antisymm (h s i).2 (h' s i).2
    cases b; cases b'; cases hlo; cases hhi; rfl

theorem monotone_configurations : Monotone (configurations : AlignedBox y R → _) :=
  fun _ _ h _ hx s ↦ ⟨(hx s).1, fun i ↦
    ⟨(h s i).1.trans_lt ((hx s).2 i).1, ((hx s).2 i).2.trans_le (h s i).2⟩⟩

theorem isOpen_points (b : AlignedBox y R) : IsOpen b.points := by
  have : b.points = ⋂ s, ({x | dist (x s) (y s) < R} ∩
      ⋂ i, (fun x ↦ x s i) ⁻¹' Ioo (b.lo s i) (b.hi s i)) := by
    ext x; simp [points]
  rw [this]
  exact isOpen_iInter_of_finite fun s ↦ (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
      ((PiLp.continuous_apply 2 _ i).comp (continuous_apply s)))

theorem isOpen_configurations (b : AlignedBox y R) : IsOpen b.configurations :=
  b.isOpen_points.preimage continuous_subtype_val

theorem convex_points (b : AlignedBox y R) : Convex ℝ b.points := by
  intro u hu v hv a c ha hc hac s
  refine ⟨convex_ball (y s) R (hu s).1 (hv s).1 ha hc hac, fun i ↦ ?_⟩
  exact convex_Ioo (b.lo s i) (b.hi s i) ((hu s).2 i) ((hv s).2 i) ha hc hac

theorem points_subset (b : AlignedBox y R) : b.points ⊆ configurationsIn y R :=
  fun _ hx ↦ ⟨injective_of_mem_points hx, fun s ↦ (hx s).1⟩

instance contractibleSpace (b : AlignedBox y R) : ContractibleSpace b.configurations :=
  have := b.convex_points.contractibleSpace b.nonempty
  ({ toFun := fun x ↦ ⟨x.1.1, x.2⟩
     invFun := fun x ↦ ⟨⟨x.1, b.points_subset x.2⟩, x.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop } : b.configurations ≃ₜ b.points).contractibleSpace

/-- Two boxes around one configuration meet in a box, which holds their common configurations. -/
theorem exists_isGLB (b b' : AlignedBox y R)
    (h : (b.configurations ∩ b'.configurations).Nonempty) :
    ∃ r, IsGLB {b, b'} r ∧ b.configurations ∩ b'.configurations ⊆ r.configurations := by
  obtain ⟨x, hx, hx'⟩ := h
  let r : AlignedBox y R :=
    { lo := fun s i ↦ max (b.lo s i) (b'.lo s i)
      hi := fun s i ↦ min (b.hi s i) (b'.hi s i)
      le_lo := fun s i ↦ (b.le_lo s i).trans (le_max_left _ _)
      hi_le := fun s i ↦ (min_le_left _ _).trans (b.hi_le s i)
      aligned := fun s s' i ↦ by
        rcases b.aligned s s' i with ⟨h₁, h₂⟩ | h₁ | h₁
        · rcases b'.aligned s s' i with ⟨h₃, h₄⟩ | h₃ | h₃
          · exact .inl ⟨by rw [h₁, h₃], by rw [h₂, h₄]⟩
          · exact .inr (.inl ((min_le_right _ _).trans (h₃.trans (le_max_right _ _))))
          · exact .inr (.inr ((min_le_right _ _).trans (h₃.trans (le_max_right _ _))))
        · exact .inr (.inl ((min_le_left _ _).trans (h₁.trans (le_max_left _ _))))
        · exact .inr (.inr ((min_le_left _ _).trans (h₁.trans (le_max_left _ _))))
      separated := fun s s' hne ↦ by
        obtain ⟨i, hi | hi⟩ := b.separated s s' hne
        · exact ⟨i, .inl ((min_le_left _ _).trans (hi.trans (le_max_left _ _)))⟩
        · exact ⟨i, .inr ((min_le_left _ _).trans (hi.trans (le_max_left _ _)))⟩
      nonempty := ⟨x.1, fun s ↦ ⟨(hx s).1, fun i ↦
        ⟨max_lt ((hx s).2 i).1 ((hx' s).2 i).1, lt_min ((hx s).2 i).2 ((hx' s).2 i).2⟩⟩⟩ }
  refine ⟨r, ⟨?_, fun c hc s i ↦ ⟨max_le (hc (mem_insert _ _) s i).1
    (hc (mem_insert_of_mem _ rfl) s i).1, le_min (hc (mem_insert _ _) s i).2
    (hc (mem_insert_of_mem _ rfl) s i).2⟩⟩, fun z hz s ↦ ⟨(hz.1 s).1, fun i ↦
      ⟨max_lt ((hz.1 s).2 i).1 ((hz.2 s).2 i).1, lt_min ((hz.1 s).2 i).2 ((hz.2 s).2 i).2⟩⟩⟩
  rintro c (rfl | rfl) s i
  · exact ⟨le_max_left _ _, min_le_left _ _⟩
  · exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- Every configuration lies in a small box. -/
theorem exists_mem (x : configurationSpaceIn y R) :
    ∃ b : AlignedBox y R, x ∈ b.configurations := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ s i, y s i - R ≤ x.1 s i - ε ∧ x.1 s i + ε ≤ y s i + R) ∧
        ∀ s s' i, x.1 s i < x.1 s' i → x.1 s i + ε ≤ x.1 s' i - ε := by
    have hsmall : ∀ {a b : ℝ}, a < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε ≤ b - ε := fun {a b} hab ↦
      ((Continuous.tendsto' (f := fun ε : ℝ ↦ a + ε - (b - ε)) (by fun_prop) 0 (a - b)
        (by simp)).eventually_le_const (sub_neg.2 hab)).filter_mono nhdsWithin_le_nhds |>.mono
          fun ε hε ↦ sub_nonpos.1 hε
    have hin : ∀ s i, |x.1 s i - y s i| < R := fun s i ↦ lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x.1 s - y s) i) (x.2.2 s)
    refine (eventually_all.2 fun s ↦ eventually_all.2 fun i ↦ ?_).and
      (eventually_all.2 fun s ↦ eventually_all.2 fun s' ↦ eventually_all.2 fun i ↦ ?_)
    · have hsmall' : ∀ {a b : ℝ}, a < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε ≤ b := fun {a b} hab ↦
        ((Continuous.tendsto' (by fun_prop) 0 a (add_zero a)).eventually_le_const hab).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (hin s i)
      filter_upwards [hsmall' (show y s i - R < x.1 s i by linarith),
        hsmall' (show x.1 s i < y s i + R by linarith)] with ε h h'
      exact ⟨by linarith, h'⟩
    · by_cases h : x.1 s i < x.1 s' i
      · exact (hsmall h).mono fun ε hε _ ↦ hε
      · exact .of_forall fun _ h' ↦ absurd h' h
  obtain ⟨ε, hε, hball, hgap⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hε : 0 < ε := hε
  refine ⟨{ lo := fun s i ↦ x.1 s i - ε
            hi := fun s i ↦ x.1 s i + ε
            le_lo := fun s i ↦ (hball s i).1
            hi_le := fun s i ↦ (hball s i).2
            aligned := fun s s' i ↦ ?_
            separated := fun s s' hne ↦ ?_
            nonempty := ⟨x.1, fun s ↦ ⟨x.2.2 s, fun i ↦ ⟨by linarith, by linarith⟩⟩⟩ },
    fun s ↦ ⟨x.2.2 s, fun i ↦ ?_⟩⟩
  · rcases lt_trichotomy (x.1 s i) (x.1 s' i) with h | h | h
    · exact .inr (.inl (hgap _ _ _ h))
    · exact .inl ⟨by rw [h], by rw [h]⟩
    · exact .inr (.inr (hgap _ _ _ h))
  · obtain ⟨i, hi⟩ : ∃ i, x.1 s i ≠ x.1 s' i := by
      by_contra hc
      push Not at hc
      exact hne (x.2.1 (PiLp.ext hc))
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨i, .inl (hgap _ _ _ h)⟩
    · exact ⟨i, .inr (hgap _ _ _ h)⟩
  · exact ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩

/-- **The order of aligned boxes models the configurations**, along their singular simplices. -/
theorem isWeakEquivalence_snd :
    IsWeakEquivalence ((SSet.mappingSimplex (singularIn.family
      (configurations (y := y) (R := R)))).ι ≫ snd _ _) :=
  singularIn.isWeakEquivalence_snd _ isOpen_configurations exists_mem exists_isGLB

/-- The projection to the nerve of the order of boxes. -/
theorem isWeakEquivalence_fst :
    IsWeakEquivalence ((SSet.mappingSimplex (singularIn.family
      (configurations (y := y) (R := R)))).ι ≫ fst _ _) :=
  singularIn.isWeakEquivalence_fst _ monotone_configurations

end AlignedBox

end Canon
