/-
A system of lifted curves of the once-punctured torus which covers the image of a connected
compact subset of the open unit square about the origin is one closed curve.
-/
import Canon.Lemmas.Skein.Punctured.CrossPeriod

/-!
# Systems of lifted curves over a connected subset of the unit square about the origin

Let `S` be a compact connected subset of the open square `|x| < 1/2`, `|y| < 1/2` of the plane
which misses the lattice, and let `γ` be a system of lifted curves of the once-punctured torus
which covers the image of `S`.  Then the system consists of one curve, and a translate of this
curve by a lattice vector is a lifted simple closed curve with range `S`.

Every point of a curve of the system has exactly one translate by a lattice vector in `S`, since
the square contains no two points which differ by a non-zero lattice vector; the lattice vector
is locally constant along the curve, because `S` is compact in the open square, hence constant.
The ranges of the translated curves are compact, pairwise disjoint and cover `S`, which is
connected.

## Main results

* `Skein.Punctured.eq_of_sub_mem_lattice_of_abs_lt`: two points of the open unit square about
  the origin which differ by a lattice vector coincide.
* `Skein.Punctured.exists_isPLoop_range_eq_of_pSet_eq`: the system is one curve, with a lattice
  translate of range `S` and the same class in the skein algebra.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- Two points of the open square `|x| < 1/2`, `|y| < 1/2` which differ by a lattice vector
coincide. -/
theorem eq_of_sub_mem_lattice_of_abs_lt {z z' : ℝ × ℝ} (hz : |z.1| < 1 / 2 ∧ |z.2| < 1 / 2)
    (hz' : |z'.1| < 1 / 2 ∧ |z'.2| < 1 / 2) (h : z - z' ∈ lattice) : z = z' := by
  have h0 : z - z' = 0 := by
    refine eq_of_mem_lattice_of_dist_lt_one h (zero_mem lattice) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have h1 := abs_sub z.1 z'.1
    have h2 := abs_sub z.2 z'.2
    constructor
    · simp only [Prod.fst_sub, Prod.fst_zero, sub_zero]
      linarith [hz.1, hz'.1]
    · simp only [Prod.snd_sub, Prod.snd_zero, sub_zero]
      linarith [hz.2, hz'.2]
  exact sub_eq_zero.1 h0

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **A system of lifted curves over a connected subset of the unit square about the origin.**
Let `S` be a compact connected subset of the open square `|x| < 1/2`, `|y| < 1/2` which misses
the lattice.  A system of lifted curves of the once-punctured torus which covers the image of `S`
has the class of one lifted simple closed curve with range `S`. -/
theorem exists_isPLoop_range_eq_of_pSet_eq {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hconn : IsConnected S)
    (hsq : ∀ z ∈ S, |z.1| < 1 / 2 ∧ |z.2| < 1 / 2) (hSl : ∀ z ∈ S, z ∉ lattice)
    (hpS : pSet γ = proj '' S) :
    ∃ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w ∧ Set.range c = S ∧
      pClass o' R A γ = pClass o' R A ![c] := by
  choose w hw using hγ.1
  have hoff : ∀ i s, γ i s ∉ lattice := fun i s => (hw i).2.2.2.1 s
  -- the set `S` keeps a distance from the sides of the square
  obtain ⟨δ, hδ, hmargin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, |z.1| ≤ 1 / 2 - δ ∧ |z.2| ≤ 1 / 2 - δ := by
    have hf : ContinuousOn (fun z : ℝ × ℝ => max |z.1| |z.2|) S :=
      (continuous_fst.abs.max continuous_snd.abs).continuousOn
    obtain ⟨z₁, hz₁, hmax⟩ := hS.exists_isMaxOn hconn.nonempty hf
    refine ⟨1 / 2 - max |z₁.1| |z₁.2|, sub_pos.2 (max_lt (hsq z₁ hz₁).1 (hsq z₁ hz₁).2),
      fun z hz => ?_⟩
    have h1 : max |z.1| |z.2| ≤ max |z₁.1| |z₁.2| := isMaxOn_iff.1 hmax z hz
    rw [sub_sub_cancel]
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  -- every point of a curve has a translate by a lattice vector in `S`
  have hex : ∀ i s, ∃ k ∈ lattice, γ i s - k ∈ S := by
    intro i s
    have h1 : proj (γ i s) ∈ proj '' S := by
      rw [← hpS]
      exact mem_iUnion.2 ⟨i, s, rfl⟩
    obtain ⟨z, hz, hzp⟩ := h1
    exact ⟨γ i s - z, (proj_eq_proj_iff (hoff i s) (hSl z hz)).1 hzp.symm,
      by rwa [sub_sub_cancel]⟩
  choose k hk hkS using hex
  -- the lattice vector is locally constant along every curve
  have hloc : ∀ i s, ∀ᶠ s' in 𝓝 s, k i s' = k i s := by
    intro i s
    have hcont : ContinuousAt (γ i) s := (hw i).1.continuous.continuousAt
    have hnear : ∀ᶠ s' in 𝓝 s, dist (γ i s') (γ i s) < δ :=
      hcont (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hnear] with s' hs'
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hs'
    have hz1 := hmargin _ (hkS i s)
    have hz' : |(γ i s' - k i s).1| < 1 / 2 ∧ |(γ i s' - k i s).2| < 1 / 2 := by
      constructor
      · have e : (γ i s' - k i s).1 = (γ i s - k i s).1 + ((γ i s').1 - (γ i s).1) := by
          simp only [Prod.fst_sub]
          ring
        rw [e]
        have h3 := abs_add_le (γ i s - k i s).1 ((γ i s').1 - (γ i s).1)
        linarith [hz1.1, hs'.1]
      · have e : (γ i s' - k i s).2 = (γ i s - k i s).2 + ((γ i s').2 - (γ i s).2) := by
          simp only [Prod.snd_sub]
          ring
        rw [e]
        have h3 := abs_add_le (γ i s - k i s).2 ((γ i s').2 - (γ i s).2)
        linarith [hz1.2, hs'.2]
    have hlat : (γ i s' - k i s) - (γ i s' - k i s') ∈ lattice := by
      have e : (γ i s' - k i s) - (γ i s' - k i s') = k i s' - k i s := by abel
      rw [e]
      exact sub_mem (hk i s') (hk i s)
    exact (sub_right_injective
      (eq_of_sub_mem_lattice_of_abs_lt hz' (hsq _ (hkS i s')) hlat)).symm
  have hconst : ∀ i s, k i s = k i 0 := fun i s =>
    ((IsLocallyConstant.iff_eventually_eq (k i)).2 (hloc i)).apply_eq_of_preconnectedSpace s 0
  -- the translated curves
  have hm : ∀ i, -(k i 0) ∈ lattice := fun i => neg_mem (hk i 0)
  have hc : ∀ i, IsPLoop (fun s => γ i s + -(k i 0)) (w i) := fun i => (hw i).add_lattice (hm i)
  have hcS : ∀ i s, γ i s + -(k i 0) ∈ S := fun i s => by
    rw [← sub_eq_add_neg, ← hconst i s]
    exact hkS i s
  -- they are closed curves of the plane, with compact ranges
  have hper : ∀ i, Function.Periodic (fun s => γ i s + -(k i 0)) 1 := by
    intro i s
    refine eq_of_sub_mem_lattice_of_abs_lt (hsq _ (hcS i (s + 1))) (hsq _ (hcS i s)) ?_
    have e : γ i (s + 1) + -(k i 0) - (γ i s + -(k i 0)) = (((w i).1 : ℝ), ((w i).2 : ℝ)) := by
      rw [(hw i).2.1 s]
      abel
    rw [e]
    exact intCast_mem_lattice (w i)
  have hclosed : ∀ i, IsClosed (range fun s => γ i s + -(k i 0)) := by
    intro i
    rw [← (hper i).image_Icc one_pos 0]
    exact ((isCompact_Icc).image (hc i).1.continuous).isClosed
  -- they cover `S`
  have hcover : ∀ z ∈ S, ∃ i s, γ i s + -(k i 0) = z := by
    intro z hz
    have h1 : proj z ∈ pSet γ := by
      rw [hpS]
      exact mem_image_of_mem _ hz
    obtain ⟨i, s, his⟩ := mem_iUnion.1 h1
    have h2 : γ i s - z ∈ lattice := (proj_eq_proj_iff (hoff i s) (hSl z hz)).1 his
    refine ⟨i, s, eq_of_sub_mem_lattice_of_abs_lt (hsq _ (hcS i s)) (hsq z hz) ?_⟩
    have e : γ i s + -(k i 0) - z = (γ i s - z) + -(k i 0) := by abel
    rw [e]
    exact add_mem h2 (hm i)
  -- they are pairwise disjoint
  have hdisj : ∀ i j s s', γ i s + -(k i 0) = γ j s' + -(k j 0) → i = j := by
    intro i j s s' h
    refine hγ.2 i j s s' ?_
    have e : γ i s - γ j s' = k i 0 - k j 0 := by
      linear_combination h
    rw [e]
    exact sub_mem (hk i 0) (hk j 0)
  -- the connected set `S` lies on one of them
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  obtain ⟨i₀, s₀, hi₀⟩ := hcover z₀ hz₀
  have hall : ∀ j, j = i₀ := by
    intro j
    by_contra hj
    have hclosed' : IsClosed (⋃ j : {j : Fin n // j ≠ i₀}, range fun s => γ j.1 s + -(k j.1 0)) :=
      isClosed_iUnion_of_finite fun j => hclosed j.1
    have hsub : S ⊆ (range fun s => γ i₀ s + -(k i₀ 0)) ∪
        ⋃ j : {j : Fin n // j ≠ i₀}, range fun s => γ j.1 s + -(k j.1 0) := by
      intro z hz
      obtain ⟨i, s, his⟩ := hcover z hz
      by_cases hi : i = i₀
      · subst hi
        exact Or.inl ⟨s, his⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, s, his⟩)
    obtain ⟨z, -, ⟨s, hs⟩, hz2⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected _ _
      (hclosed i₀) hclosed' hsub ⟨z₀, hz₀, s₀, hi₀⟩
      ⟨γ j 0 + -(k j 0), hcS j 0, mem_iUnion.2 ⟨⟨j, hj⟩, 0, rfl⟩⟩
    obtain ⟨⟨j', hj'⟩, s', hs'⟩ := mem_iUnion.1 hz2
    exact hj' (hdisj j' i₀ s' s (hs'.trans hs.symm))
  have hrange : (range fun s => γ i₀ s + -(k i₀ 0)) = S := by
    refine Subset.antisymm (range_subset_iff.2 (hcS i₀)) fun z hz => ?_
    obtain ⟨i, s, his⟩ := hcover z hz
    rw [hall i] at his
    exact ⟨s, his⟩
  refine ⟨fun s => γ i₀ s + -(k i₀ 0), w i₀, hc i₀, hrange, ?_⟩
  have hset : pSet γ = pSet ![fun s => γ i₀ s + -(k i₀ 0)] := by
    rw [hpS, pSet_single, ← hrange, ← range_comp]
    rfl
  rw [pClass, pClass, hset]

end Skein.Punctured
