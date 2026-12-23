/-
The heights along the chains of an arc system glued to a fan.
-/
import Canon.Lemmas.QuantumTrace.Unique.GluedChain
import Canon.Lemmas.QuantumTrace.Unique.ArcIsotopy

/-!
# The heights along the chains of an arc system glued to a fan

The heights of an arc system are continued along the chains of the system glued to a fan by the
heights of the ends where the arcs of the fan start (`Skein.chainHeight`).  This file shows that
the continued heights are smooth as soon as the heights are constant near these ends, that the
continuation commutes with the straight path between two systems of heights, and that the
straight path of heights is an isotopy of the stated tangles over the chains as soon as the
bands over the chains parametrise a tangle at every time of the path.

## Main statements

* `Skein.contDiff_ite_lt_and_of_flat`, `Skein.contDiff_ite_lt_and_of_flat'`: a smooth function of
  one real variable which is constant near a point stays smooth when it is replaced, on one side
  of the point, by its value at the point.
* `Skein.contDiff_chainHeight`: heights which are constant near the ends where the arcs of the
  fan start stay smooth when continued along the chains.
* `Skein.chainHeight_arcHeightPath`: the continued heights on the straight path between two
  systems of heights.
* `Skein.isotopicB_ofParam_gluedBands`: the straight path of heights is an isotopy.
-/

open scoped Manifold ContDiff
open Set Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein

/-! ### Flat ends -/

/-- A smooth function which is constant near `a` stays smooth when it is replaced by its value
at `a` on the left of `a`. -/
theorem contDiff_ite_lt_and_of_flat {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {a : ℝ} {P : Prop}
    [Decidable P] (hflat : P → ∃ δ > 0, ∀ τ, |τ - a| ≤ δ → φ τ = φ a) :
    ContDiff ℝ ∞ fun τ => if τ < a ∧ P then φ a else φ τ := by
  by_cases hP : P
  · obtain ⟨δ, hδ, hδφ⟩ := hflat hP
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_trichotomy t a with h | h | h
    · refine (contDiffAt_const (c := φ a)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with τ hτ
      exact if_pos ⟨hτ, hP⟩
    · subst h
      refine (contDiffAt_const (c := φ t)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with τ hτ
      by_cases h1 : τ < t
      · exact if_pos ⟨h1, hP⟩
      · refine (if_neg fun h => h1 h.1).trans (hδφ τ ?_)
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2]
    · refine hφ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with τ hτ
      exact if_neg fun h' => lt_asymm h'.1 hτ
  · have h : (fun τ => if τ < a ∧ P then φ a else φ τ) = φ :=
      funext fun τ => if_neg fun h => hP h.2
    rw [h]
    exact hφ

/-- A smooth function which is constant near `a` stays smooth when it is replaced by its value
at `a` on the right of `a`. -/
theorem contDiff_ite_lt_and_of_flat' {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {a : ℝ} {P : Prop}
    [Decidable P] (hflat : P → ∃ δ > 0, ∀ τ, |τ - a| ≤ δ → φ τ = φ a) :
    ContDiff ℝ ∞ fun τ => if a < τ ∧ P then φ a else φ τ := by
  by_cases hP : P
  · obtain ⟨δ, hδ, hδφ⟩ := hflat hP
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_trichotomy t a with h | h | h
    · refine hφ.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with τ hτ
      exact if_neg fun h' => lt_asymm h'.1 hτ
    · subst h
      refine (contDiffAt_const (c := φ t)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ) (lt_add_of_pos_right t hδ)] with τ hτ
      by_cases h1 : t < τ
      · exact if_pos ⟨h1, hP⟩
      · refine (if_neg fun h => h1 h.1).trans (hδφ τ ?_)
        rw [abs_le]
        constructor <;> linarith [hτ.1, hτ.2]
    · refine (contDiffAt_const (c := φ a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with τ hτ
      exact if_pos ⟨hτ, hP⟩
  · have h : (fun τ => if a < τ ∧ P then φ a else φ τ) = φ :=
      funext fun τ => if_neg fun h => hP h.2
    rw [h]
    exact hφ

/-! ### The heights along the chains -/

variable {S T Q : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Q]
  {F F₂ FQ : Type v} {E E₂ EQ : Type t} {lam : IdealTriangulation S F E}
  {lam₂ : IdealTriangulation T F₂ E₂} {lamQ : IdealTriangulation Q FQ EQ} {m n : ℕ}
  {G : Gluing lam lam₂ lamQ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g : Fin n → F₂}
  {y : Fin n → ℝ → Fin 3 → ℝ} {ends : Fin n → Fin m × Bool} {ℓ : Fin m × Bool → ℝ}

/-- Heights which are constant near the ends where the arcs of the fan start stay smooth when
continued along the chains. -/
theorem contDiff_chainHeight {η : Fin m → ℝ → ℝ} {j : Fin m} (hη : ContDiff ℝ ∞ (η j))
    (hflat : ∀ b, (j, b) ∈ range ends → ∃ δ > 0, ∀ τ, |τ - endParam b| ≤ δ →
      η j τ = η j (endParam b)) :
    ContDiff ℝ ∞ (chainHeight ends η j) := by
  classical
  have h1 : ContDiff ℝ ∞ fun τ => if 1 < τ ∧ (j, true) ∈ range ends then η j 1 else η j τ :=
    contDiff_ite_lt_and_of_flat' hη fun hB => hflat true hB
  have h2 : ContDiff ℝ ∞ fun τ => if τ < 0 ∧ (j, false) ∈ range ends then
      (if 1 < (0 : ℝ) ∧ (j, true) ∈ range ends then η j 1 else η j 0)
      else if 1 < τ ∧ (j, true) ∈ range ends then η j 1 else η j τ := by
    refine contDiff_ite_lt_and_of_flat h1 fun hA => ?_
    obtain ⟨δ, hδ, hδη⟩ := hflat false hA
    refine ⟨min δ (1 / 2), by positivity, fun τ hτ => ?_⟩
    have hτδ : |τ - endParam false| ≤ δ := hτ.trans (min_le_left _ _)
    have hτ1 : ¬1 < τ := by
      have := (abs_le.1 (hτ.trans (min_le_right _ _))).2
      linarith
    rw [if_neg fun h => hτ1 h.1, if_neg fun h => absurd h.1 (by norm_num)]
    exact hδη τ hτδ
  have h3 : chainHeight ends η j = fun τ => if τ < 0 ∧ (j, false) ∈ range ends then
      (if 1 < (0 : ℝ) ∧ (j, true) ∈ range ends then η j 1 else η j 0)
      else if 1 < τ ∧ (j, true) ∈ range ends then η j 1 else η j τ := by
    funext τ
    rw [if_neg fun h : 1 < (0 : ℝ) ∧ (j, true) ∈ range ends => absurd h.1 (by norm_num)]
    unfold chainHeight
    split_ifs <;> rfl
  rw [h3]
  exact h2

/-- The heights continued along the chains, on the straight path between two systems of
heights. -/
theorem chainHeight_arcHeightPath (η η' : Fin m → ℝ → ℝ) (u : ℝ) (j : Fin m) (τ : ℝ) :
    chainHeight ends (arcHeightPath η η' u) j τ =
      (1 - u) * chainHeight ends η j τ + u * chainHeight ends η' j τ := by
  unfold chainHeight
  split_ifs <;> rfl

variable [ChartedSpace (EuclideanHalfSpace 2) Q]

/-- **The straight path of heights is an isotopy.**  If the bands over the chains, with the
heights on the straight path between `η` and `η'`, parametrise a tangle of the glued surface at
every time of the path, then the two tangles at the ends of the path are isotopic, for any
states. -/
theorem isotopicB_ofParam_gluedBands {η η' : Fin m → ℝ → ℝ} {r : ℝ}
    (hsm : ∀ j, ContDiff ℝ ∞ (chainHeight ends η j))
    (hsm' : ∀ j, ContDiff ℝ ∞ (chainHeight ends η' j))
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Q)
      (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ (arcHeightPath η η' u) r))
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Q) (fun i : Fin 0 => i.elim0)
      (gluedBands G f x g y ends ℓ η r))
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary Q) (fun i : Fin 0 => i.elim0)
      (gluedBands G f x g y ends ℓ η' r))
    (st : Fin m → Bool → ℤˣ) :
    (StatedTangle.ofParam h₀ st).IsotopicB (StatedTangle.ofParam h₁ st) := by
  refine ⟨0, m, fun _ i => i.elim0,
    fun u => gluedBands G f x g y ends ℓ (arcHeightPath η η' u) r, st,
    ⟨fun i => i.elim0, fun j => ?_⟩, hP, ?_, ?_⟩
  · have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => (gluedBands G f x g y ends ℓ η r j p).1) bandRect :=
      contMDiff_fst.comp_contMDiffOn (h₀.1.2.1 j)
    have hsnd : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        (1 - q.1) * chainHeight ends η j (chainParam ℓ j q.2.1) +
          q.1 * chainHeight ends η' j (chainParam ℓ j q.2.1) + r * q.2.2) := by
      have c1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => chainParam ℓ j q.2.1) := by
        unfold chainParam
        exact contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
      have c2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) := contDiff_snd.comp contDiff_snd
      exact (((contDiff_const.sub contDiff_fst).mul ((hsm j).comp c1)).add
        (contDiff_fst.mul ((hsm' j).comp c1))).add (contDiff_const.mul c2)
    have heq : (fun p : ℝ × ℝ × ℝ =>
        gluedBands G f x g y ends ℓ (arcHeightPath η η' p.1) r j p.2) =
        fun p : ℝ × ℝ × ℝ => ((gluedBands G f x g y ends ℓ η r j p.2).1,
          (1 - p.1) * chainHeight ends η j (chainParam ℓ j p.2.1) +
            p.1 * chainHeight ends η' j (chainParam ℓ j p.2.1) + r * p.2.2) := by
      funext p
      refine Prod.ext rfl ?_
      change chainHeight ends (arcHeightPath η η' p.1) j (chainParam ℓ j p.2.1) + r * p.2.2 = _
      rw [chainHeight_arcHeightPath]
    rw [heq]
    exact (hfst.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2).prodMk
      hsnd.contMDiff.contMDiffOn
  · rw [StatedTangle.ofParam_val]
    beta_reduce
    rw [arcHeightPath_zero]
  · rw [StatedTangle.ofParam_val]
    beta_reduce
    rw [arcHeightPath_one]

end Skein
