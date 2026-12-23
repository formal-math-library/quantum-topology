/-
Winding of a map to the punctured plane along closed curves in a thickened space, and families of
closed curves one of which is passed over once, in the same direction, by each of the others.
-/
import Canon.Lemmas.Virtual.OverLinked

/-!
# Winding along closed curves and coherently over-linked families

A closed curve is a curve `γ : ℝ → X` of period `2π`.  A map `f` to the plane *winds `k` times
around the origin along `γ`* when `f ∘ γ` has a continuous logarithm `φ` with
`φ (2π) = φ 0 + 2πik` (`Virtual.WindsAlong`).  The number `k` is unique, it changes sign when the
curve is run backwards, and it does not change under a homotopy of closed curves along which `f`
does not vanish.

A family of closed curves in a thickened space `S × [0, 1]` is *coherently over-linked* when, for
one of them, say `L i`, some continuous map from the complement of `L i` to the punctured plane,
equal to `1` on the lower boundary `S × 0`, winds exactly once, in the positive sense, around the
origin along every other curve of the family (`Virtual.IsCoherentlyOverLinked`): each of the
other curves passes once over `L i`, counted with signs, and all of them in the same direction.
The property does not depend on the labels of the curves.  From three curves on it depends on
their directions: it compares the directions of the curves other than `L i` with each other.  It
is carried along by homeomorphisms of thickened spaces which keep the lower boundary below and by
maps `g × id` for a homeomorphism `g` between open subsets of compact Hausdorff spaces.

## Main statements

* `Virtual.WindsAlong.unique`, `Virtual.WindsAlong.comp_neg`, `Virtual.WindsAlong.of_homotopy`:
  uniqueness, reversal and homotopy invariance of the winding.
* `Virtual.windsAlong_zero_of_lowered`: a closed curve which can be lowered to the lower boundary
  without meeting `A` has winding zero for every map from the complement of `A` which is `1` on
  the lower boundary.
* `Virtual.IsCoherentlyOverLinked.image_homeomorph`,
  `Virtual.IsCoherentlyOverLinked.image_openPartialHomeomorph`: transport of the property.
-/

open Set Topology unitInterval

noncomputable section

namespace Virtual

section Winding

variable {X : Type*}

/-- A continuous function on a preconnected space whose exponential is `1` everywhere is
constant. -/
theorem eq_of_exp_eq_one [TopologicalSpace X] [PreconnectedSpace X] {g : X → ℂ}
    (hg : Continuous g) (h : ∀ x, Complex.exp (g x) = 1) (x y : X) : g x = g y :=
  Complex.isCoveringMap_exp.const_of_comp hg
    (fun a a' => Subtype.ext ((h a).trans (h a').symm)) x y

/-- The map `f` winds `k` times around the origin along the closed curve `γ`, a curve
parametrised by the real line with period `2π` and read over the period `[0, 2π]`: the map
`f ∘ γ` has a continuous logarithm `φ` with `φ (2π) = φ 0 + 2πik`.  The number `k` is unique when
it exists (`Virtual.WindsAlong.unique`). -/
def WindsAlong (f : X → ℂ) (γ : ℝ → X) (k : ℤ) : Prop :=
  ∃ φ : ℝ → ℂ, Continuous φ ∧ (∀ t, f (γ t) = Complex.exp (φ t)) ∧
    φ (2 * Real.pi) = φ 0 + k * (2 * Real.pi * Complex.I)

/-- A map which is `1` along a curve has winding zero along it. -/
theorem windsAlong_zero_of_eq_one {f : X → ℂ} {γ : ℝ → X} (h : ∀ t, f (γ t) = 1) :
    WindsAlong f γ 0 :=
  ⟨fun _ => 0, continuous_const, fun t => by rw [h t, Complex.exp_zero], by simp⟩

/-- The number of times a map winds around the origin along a closed curve is unique. -/
theorem WindsAlong.unique {f : X → ℂ} {γ : ℝ → X} {k k' : ℤ} (h : WindsAlong f γ k)
    (h' : WindsAlong f γ k') : k = k' := by
  obtain ⟨φ, hφ, hφe, hφk⟩ := h
  obtain ⟨ψ, hψ, hψe, hψk⟩ := h'
  have h1 := eq_of_exp_eq_one (g := fun t => φ t - ψ t) (hφ.sub hψ)
    (fun t => by rw [Complex.exp_sub, ← hφe, ← hψe, div_self (hψe t ▸ Complex.exp_ne_zero _)])
    (2 * Real.pi) 0
  simp only [hφk, hψk] at h1
  have h2 : ((k : ℂ) - k') * (2 * Real.pi * Complex.I) = 0 := by linear_combination h1
  have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h4 : (k : ℂ) = k' := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3)
  exact_mod_cast h4

/-- Along the closed curve run backwards a map winds the opposite number of times. -/
theorem WindsAlong.comp_neg {f : X → ℂ} {γ : ℝ → X} {k : ℤ}
    (hper : Function.Periodic γ (2 * Real.pi)) (h : WindsAlong f γ k) :
    WindsAlong f (fun t => γ (-t)) (-k) := by
  obtain ⟨φ, hφ, hφe, hφk⟩ := h
  have h1 := eq_of_exp_eq_one (g := fun t => φ (t + 2 * Real.pi) - φ t)
    ((hφ.comp (continuous_id.add continuous_const)).sub hφ)
    (fun t => by
      rw [Complex.exp_sub, ← hφe, ← hφe, hper t, div_self (hφe t ▸ Complex.exp_ne_zero _)])
    (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add, hφk] at h1
  refine ⟨fun t => φ (-t), hφ.comp continuous_neg, fun t => hφe (-t), ?_⟩
  simp only [neg_zero]
  push_cast
  linear_combination -h1

/-- Homotopy invariance of the winding.  Let `m` be a family of closed curves, indexed by the unit
interval, such that `f ∘ m` is continuous and does not vanish.  If `f` winds `k` times around the
origin along the first curve, then it does so along the last one. -/
theorem WindsAlong.of_homotopy {f : X → ℂ} {m : unitInterval × ℝ → X} {k : ℤ}
    (hm : Continuous fun q => f (m q)) (hm0 : ∀ q, f (m q) ≠ 0)
    (hper : ∀ u, f (m (u, 2 * Real.pi)) = f (m (u, 0)))
    (h : WindsAlong f (fun t => m (0, t)) k) : WindsAlong f (fun t => m (1, t)) k := by
  obtain ⟨φ, hφ, hφe, hφk⟩ := h
  obtain ⟨Θ, hΘ, hΘe, hΘ0, -⟩ := exists_log_of_homotopy (H := fun q => f (m q)) hm hm0 hφ hφe
  have h1 := eq_of_exp_eq_one (g := fun u : unitInterval => Θ (u, 2 * Real.pi) - Θ (u, 0))
    ((hΘ.comp (Continuous.prodMk_left _)).sub (hΘ.comp (Continuous.prodMk_left _)))
    (fun u => by
      rw [Complex.exp_sub, ← hΘe, ← hΘe]
      exact (div_eq_one_iff_eq (hm0 _)).2 (hper u))
    1 0
  simp only [hΘ0, hφk] at h1
  refine ⟨fun t => Θ (1, t), hΘ.comp (Continuous.prodMk_right _), fun t => hΘe (1, t), ?_⟩
  linear_combination h1

end Winding

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- A closed curve which can be lowered to the lower boundary without meeting `A` is not wound
around: every continuous map from the complement of `A` to the punctured plane which is `1` on
the lower boundary has winding zero along a closed curve `γ` such that the vertical segments from
the lower boundary up to the points of `γ` miss `A`. -/
theorem windsAlong_zero_of_lowered {A : Set (S × unitInterval)} {f : S × unitInterval → ℂ}
    (hf : ContinuousOn f Aᶜ) (hf0 : ∀ p ∉ A, f p ≠ 0) (hf1 : ∀ x, f (x, 0) = 1)
    {γ : ℝ → S × unitInterval} (hγ : Continuous γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hlow : ∀ (t : ℝ) (s : unitInterval), s ≤ (γ t).2 → ((γ t).1, s) ∉ A) :
    WindsAlong f γ 0 := by
  let m : unitInterval × ℝ → S × unitInterval := fun q =>
    ((γ q.2).1, ⟨q.1 * (γ q.2).2, unitInterval.mul_mem q.1.2 (γ q.2).2.2⟩)
  have hm : Continuous m :=
    (continuous_fst.comp (hγ.comp continuous_snd)).prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp (hγ.comp continuous_snd)))) _)
  have hmA : ∀ q, m q ∉ A := fun q =>
    hlow q.2 _ (Subtype.coe_le_coe.1 (mul_le_of_le_one_left (γ q.2).2.2.1 q.1.2.2))
  have hm0 : ∀ t, m (0, t) = ((γ t).1, 0) := fun t =>
    Prod.ext rfl (Subtype.ext (by simp [m]))
  have hm1 : ∀ t, m (1, t) = γ t := fun t => Prod.ext rfl (Subtype.ext (by simp [m]))
  have h1 : WindsAlong f (fun t => m (0, t)) 0 :=
    windsAlong_zero_of_eq_one fun t => by rw [hm0, hf1]
  have h2 := WindsAlong.of_homotopy (f := f) (m := m) (hf.comp_continuous hm hmA)
    (fun q => hf0 _ (hmA q))
    (fun u => by
      have h3 : m (u, 2 * Real.pi) = m (u, 0) := by
        have h4 : γ (2 * Real.pi) = γ 0 := by
          have := hper 0
          rwa [zero_add] at this
        simp only [m, h4]
      rw [h3]) h1
  simpa only [hm1] using h2

/-- A family of closed curves in the thickened space `S × [0, 1]` is coherently over-linked: for
some index `i`, a continuous map from the complement of the curve `L i` to the punctured plane,
equal to `1` on the lower boundary `S × 0`, winds exactly once, in the positive sense, around the
origin along every other curve of the family.  Such a map counts, with signs, how often a curve
passes over `L i`, so each of the other curves passes over `L i` once, and all of them in the same
direction.

The empty family does not have the property and a family of one curve has it.  For two curves
the property does not see their directions, since the conjugate of such a map is such a map with
the opposite windings; from three curves on it compares the directions of the curves other than
`L i` with each other. -/
def IsCoherentlyOverLinked {ι : Type*} (L : ι → ℝ → S × unitInterval) : Prop :=
  ∃ (i : ι) (f : S × unitInterval → ℂ),
    ContinuousOn f (range (L i))ᶜ ∧ (∀ p ∉ range (L i), f p ≠ 0) ∧ (∀ x, f (x, 0) = 1) ∧
      ∀ j, j ≠ i → WindsAlong f (L j) 1

/-- The property is carried along by a homeomorphism of thickened spaces which keeps the lower
boundary below; the curves may be relabelled. -/
theorem IsCoherentlyOverLinked.image_homeomorph {ι ι' : Type*} {L : ι → ℝ → S × unitInterval}
    {L' : ι' → ℝ → S' × unitInterval} (h : IsCoherentlyOverLinked L)
    (Φ : S × unitInterval ≃ₜ S' × unitInterval) (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) (e : ι' ≃ ι)
    (hL : ∀ j t, L' j t = Φ (L (e j) t)) : IsCoherentlyOverLinked L' := by
  obtain ⟨i, f, hf, hf0, hf1, hw⟩ := h
  have hmem : ∀ q, q ∉ range (L' (e.symm i)) → Φ.symm q ∉ range (L i) := by
    rintro q hq ⟨t, ht⟩
    refine hq ⟨t, ?_⟩
    rw [hL, e.apply_symm_apply, ht, Φ.apply_symm_apply]
  refine ⟨e.symm i, f ∘ Φ.symm, ?_, ?_, ?_, ?_⟩
  · exact hf.comp Φ.symm.continuous.continuousOn hmem
  · intro q hq
    exact hf0 _ (hmem q hq)
  · intro y
    have h2 : (Φ.symm (y, 0)).2 = 0 :=
      (hΦ (Φ.symm (y, 0))).1 (by rw [Φ.apply_symm_apply])
    have h3 : Φ.symm (y, 0) = ((Φ.symm (y, 0)).1, 0) := Prod.ext rfl h2
    simp only [Function.comp_apply]
    rw [h3]
    exact hf1 _
  · intro j hj
    obtain ⟨φ, hφ, hφe, hφk⟩ := hw (e j) fun h' => hj (by rw [← h', e.symm_apply_apply])
    refine ⟨φ, hφ, fun t => ?_, hφk⟩
    simp only [Function.comp_apply, hL, Φ.symm_apply_apply]
    exact hφe t

/-- The property is carried along by `g × id`, for a homeomorphism `g` from an open subset of `S`
which contains the projections of the curves onto an open subset of `S'`; the curves may be
relabelled.  This is what a destabilisation of a link in a thickened surface does to the link.
The curves have closed images, with closed union, and do not meet the lower boundary. -/
theorem IsCoherentlyOverLinked.image_openPartialHomeomorph [T2Space S] [CompactSpace S]
    [T2Space S'] {ι ι' : Type*} {L : ι → ℝ → S × unitInterval}
    {L' : ι' → ℝ → S' × unitInterval} (h : IsCoherentlyOverLinked L)
    (hcl : ∀ i, IsClosed (range (L i))) (hK : IsClosed (⋃ i, range (L i)))
    (hbot : ∀ i t, (L i t).2 ≠ 0) (g : OpenPartialHomeomorph S S')
    (hsrc : ∀ i t, (L i t).1 ∈ g.source) (e : ι' ≃ ι)
    (hL : ∀ j t, L' j t = (g (L (e j) t).1, (L (e j) t).2)) : IsCoherentlyOverLinked L' := by
  obtain ⟨i, f, hf, hf0, hf1, hw⟩ := h
  obtain ⟨f', hf', hf'0, hf'1, hf'L⟩ := exists_map_openPartialHomeomorph
    (L := ⋃ i, range (L i)) (subset_iUnion (fun i => range (L i)) i) (hcl i) hK
    (by
      rintro p hp
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact hbot j t)
    hf hf0 hf1 g
    (by
      rintro p hp
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact hsrc j t)
  have himg : (fun p : S × unitInterval => (g p.1, p.2)) '' range (L i) =
      range (L' (e.symm i)) := by
    ext q
    constructor
    · rintro ⟨p, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by rw [hL, e.apply_symm_apply]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨L i t, ⟨t, rfl⟩, by rw [hL, e.apply_symm_apply]⟩
  rw [himg] at hf' hf'0
  refine ⟨e.symm i, f', hf', hf'0, hf'1, fun j hj => ?_⟩
  obtain ⟨φ, hφ, hφe, hφk⟩ := hw (e j) fun h' => hj (by rw [← h', e.symm_apply_apply])
  refine ⟨φ, hφ, fun t => ?_, hφk⟩
  rw [hL, hf'L _ (mem_iUnion.2 ⟨e j, t, rfl⟩)]
  exact hφe t

end Virtual
