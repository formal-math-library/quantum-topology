import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.Basic

/-!
# Curves of Morse links, deformations and windows

The moves that connect isotopic Morse links act on the families of curves underlying them. A
Morse deformation is a smooth family through curves of Morse links. A window on one component is
a short interval of parameters over which the horizontal projection is immersed and the component
has a column of heights to itself; inside it the height can be replaced by any function with
values in the column.

## Main definitions

* `Canon.Kontsevich.IsLinkCurves`, `Canon.Kontsevich.IsMorseCurves`: curves of links and of Morse
  links.
* `Canon.Kontsevich.MorseDeformation`: a smooth family through curves of Morse links.
* `Canon.Kontsevich.IsWindow`, `Canon.Kontsevich.replaceHeight`: windows and the change of height
  inside one.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

variable {n : ℕ}

/-- The horizontal position as a linear map. -/
def horizontalCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))

/-- The linear map is the horizontal position. -/
@[simp] lemma horizontalCLM_apply (p : EuclideanSpace ℝ (Fin 3)) : horizontalCLM p = horizontal p :=
    by
  apply Complex.ext <;> simp [horizontalCLM, horizontal]

/-- The curves of a link, without the structure. -/
structure IsLinkCurves (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (γ i)
  periodic : ∀ i, Periodic (γ i) 1
  deriv_ne_zero : ∀ i t, deriv (γ i) t ≠ 0
  eq_imp : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k

/-- The link with given curves. -/
def IsLinkCurves.toLink {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsLinkCurves γ) : Link :=
  ⟨n, γ, h.smooth, h.periodic, h.deriv_ne_zero, h.eq_imp⟩

/-- The curves of a Morse link: the height has only non-degenerate critical points. -/
structure IsMorseCurves (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop extends IsLinkCurves γ
    where
  morse : ∀ i s, deriv (height ∘ γ i) s = 0 → deriv (deriv (height ∘ γ i)) s ≠ 0

/-- The curves of a link are the curves of a link. -/
lemma isLinkCurves_curve (L : Link) : IsLinkCurves L.curve :=
  ⟨L.smooth, L.periodic, L.deriv_ne_zero, L.eq_imp⟩

/-- The curves of a Morse link are Morse. -/
lemma isMorseCurves_curve {L : Link} (hL : L.IsMorse) : IsMorseCurves L.curve :=
  ⟨isLinkCurves_curve L, hL⟩

/-- The link with the curves of a Morse link is Morse. -/
lemma IsMorseCurves.isMorse_toLink {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsMorseCurves γ)
    :
    h.toIsLinkCurves.toLink.IsMorse :=
  h.morse

/-- `γ'` is obtained from `γ` by a smooth deformation through curves of Morse links. -/
def MorseDeformation (γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3), (∀ i, ContDiff ℝ ∞ (uncurry (H i))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u) ∧
    ∀ i, H i 0 = γ i ∧ H i 1 = γ' i

namespace MorseDeformation

variable {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The start of a Morse deformation is Morse. -/
lemma left (h : MorseDeformation γ γ') : IsMorseCurves γ := by
  obtain ⟨H, -, hH, he⟩ := h
  simpa only [(he _).1] using hH 0 (left_mem_Icc.2 zero_le_one)

/-- The end of a Morse deformation is Morse. -/
lemma right (h : MorseDeformation γ γ') : IsMorseCurves γ' := by
  obtain ⟨H, -, hH, he⟩ := h
  simpa only [(he _).2] using hH 1 (right_mem_Icc.2 zero_le_one)

/-- A Morse deformation can be run backwards. -/
lemma symm (h : MorseDeformation γ γ') : MorseDeformation γ' γ := by
  obtain ⟨H, hs, hH, he⟩ := h
  refine ⟨fun i u => H i (1 - u), fun i => ?_, fun u hu => hH _ ⟨by linarith [hu.2],
    by linarith [hu.1]⟩, fun i => ?_⟩
  · exact (hs i).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · simp [he i]

/-- The straight segment between two families of curves is a Morse deformation if all its
members are Morse. -/
lemma of_segment (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hγ' : ∀ i, ContDiff ℝ ∞ (γ' i))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i t => (1 - u) • γ i t + u • γ' i t) :
    MorseDeformation γ γ' :=
  ⟨fun i u t => (1 - u) • γ i t + u • γ' i t, fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hγ i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hγ' i).comp contDiff_snd)), h,
    fun i => ⟨by simp, by simp⟩⟩

end MorseDeformation

/-- A curve with another height. -/
def withHeight (v : ℝ → EuclideanSpace ℝ (Fin 3)) (G : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 3) := fun
    t => !₂[v t 0, v t 1, G t]

/-- Only the height changes. -/
@[simp] lemma horizontal_withHeight (v : ℝ → EuclideanSpace ℝ (Fin 3)) (G : ℝ → ℝ) :
    horizontal ∘ withHeight v G = horizontal ∘ v := by
  funext t; simp [horizontal, withHeight]

/-- The new height is the one given. -/
@[simp] lemma height_withHeight (v : ℝ → EuclideanSpace ℝ (Fin 3)) (G : ℝ → ℝ) :
    height ∘ withHeight v G = G := by
  funext t; simp [height, withHeight]

/-- A curve with its own height is itself. -/
@[simp] lemma withHeight_height (v : ℝ → EuclideanSpace ℝ (Fin 3)) : withHeight v (height ∘ v) = v
    := by
  funext t; ext j; fin_cases j <;> simp [withHeight, height]

/-- Replace the height on the component `i`. -/
def replaceHeight (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (G : ℝ → ℝ) : Fin n → ℝ →
    EuclideanSpace ℝ (Fin 3) :=
  update γ i (withHeight (γ i) G)

/-- On the component itself the height is replaced. -/
@[simp] lemma replaceHeight_self (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (G : ℝ → ℝ)
    :
    replaceHeight γ i G i = withHeight (γ i) G := update_self ..

/-- The other components are unchanged. -/
lemma replaceHeight_of_ne (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) {i j : Fin n} (h : j ≠ i)
    (G : ℝ → ℝ) :
    replaceHeight γ i G j = γ j := update_of_ne h ..

/-- Replacing a height by itself changes nothing. -/
@[simp] lemma replaceHeight_height (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    replaceHeight γ i (height ∘ γ i) = γ := by
  simp [replaceHeight]

/-- A window on the component `i`: an interval `[a, b]` of parameters shorter than a period on
which the horizontal projection is immersed, with a convex set `J` of heights such that no other
point of the curves lies over the arc at a height in `J`. -/
structure IsWindow (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (a b : ℝ) (J : Set ℝ) :
    Prop where
  lt : a < b
  lt_add_one : b < a + 1
  convex : Convex ℝ J
  mem : ∀ s ∈ Icc a b, height (γ i s) ∈ J
  horizontal_deriv : ∀ s ∈ Icc a b, deriv (horizontal ∘ γ i) s ≠ 0
  room : ∀ j t, ∀ s ∈ Icc a b, horizontal (γ j t) = horizontal (γ i s) → height (γ j t) ∈ J →
    j = i ∧ ∃ k : ℤ, t = s + k

/-- The heights that may be put on the component `i` in a window: smooth periodic functions that
agree with the height outside the window and take values in the column inside it. -/
structure IsWindowHeight (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (a b : ℝ)
    (J : Set ℝ)
    (G : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  periodic : Periodic G 1
  eqOn : EqOn G (height ∘ γ i) (Icc b (a + 1))
  mapsTo : MapsTo G (Icc a b) J

/-- Every parameter has a representative in the window or in the rest of one period. -/
lemma exists_int_mem_window (a b t : ℝ) :
    ∃ k : ℤ, t + k ∈ Icc a b ∨ t + k ∈ Ioo b (a + 1) := by
  refine ⟨-⌊t - a⌋, ?_⟩
  have h₁ := Int.floor_le (t - a)
  have h₂ := Int.lt_floor_add_one (t - a)
  push_cast
  by_cases h : t + -(⌊t - a⌋ : ℝ) ≤ b
  · exact .inl ⟨by linarith, h⟩
  · exact .inr ⟨not_le.1 h, by linarith⟩

/-- Putting an allowed height into a window gives curves of a link. -/
theorem IsWindow.isLinkCurves_replaceHeight {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n}
    {a b : ℝ}
    {J : Set ℝ} (hW : IsWindow γ i a b J) (hγ : IsLinkCurves γ) {G : ℝ → ℝ}
    (hG : IsWindowHeight γ i a b J G) : IsLinkCurves (replaceHeight γ i G) := by
  have hperI : Periodic (withHeight (γ i) G) 1 := fun t => by
    simp [withHeight, hγ.periodic i t, hG.periodic t]
  have hper : ∀ j, Periodic (replaceHeight γ i G j) 1 := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hperI
    · rw [replaceHeight_of_ne γ hj]; exact hγ.periodic j
  have hshift : ∀ (j t) (k : ℤ), replaceHeight γ i G j (t + k) = replaceHeight γ i G j t :=
    fun j t k => by simpa using (hper j).int_mul k t
  have hshift' : ∀ (j t) (k : ℤ), γ j (t + k) = γ j t := fun j t k => by
    simpa using (hγ.periodic j).int_mul k t
  have hhor : ∀ j t, horizontal (replaceHeight γ i G j t) = horizontal (γ j t) := fun j t => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using congrFun (horizontal_withHeight (γ j) G) t
    · rw [replaceHeight_of_ne γ hj]
  -- either the parameter is in the window, or the point is unchanged
  have hcase : ∀ (j : Fin n) (t : ℝ), (j = i ∧ ∃ k : ℤ, t + k ∈ Icc a b) ∨ replaceHeight γ i G j t =
      γ j t := by
    intro j t
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨k, hk | hk⟩ := exists_int_mem_window a b t
      · exact .inl ⟨rfl, k, hk⟩
      · refine .inr ?_
        rw [← hshift j t k, ← hshift' j t k, replaceHeight_self]
        show !₂[γ j (t + k) 0, γ j (t + k) 1, G (t + k)] = _
        rw [hG.eqOn (Ioo_subset_Icc_self hk)]
        exact congrFun (withHeight_height (γ j)) _
    · exact .inr (congrFun (replaceHeight_of_ne γ hj G) t)
  have hroom : ∀ j t s, s ∈ Icc a b → replaceHeight γ i G i s = replaceHeight γ i G j t →
      i = j ∧ ∃ k : ℤ, t = s + k := by
    intro j t s hs he
    have hh : horizontal (γ j t) = horizontal (γ i s) := by rw [← hhor, ← hhor, he]
    rcases hcase j t with ⟨rfl, k, hk⟩ | ht
    · obtain ⟨-, m, hm⟩ := hW.room j t s hs hh (by rw [← hshift' j t k]; exact hW.mem _ hk)
      exact ⟨rfl, m, hm⟩
    · have : height (γ j t) ∈ J := by
        rw [← ht, ← he, replaceHeight_self]
        simpa [height, withHeight] using hG.mapsTo hs
      obtain ⟨rfl, m, hm⟩ := hW.room j t s hs hh this
      exact ⟨rfl, m, hm⟩
  refine ⟨fun j => ?_, hper, fun j t h0 => ?_, fun j j' s t he => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [replaceHeight_self]
      refine contDiff_euclidean.2 fun l => ?_
      fin_cases l <;>
        simp [withHeight, contDiff_euclidean.1 (hγ.smooth j) 0,
          contDiff_euclidean.1 (hγ.smooth j) 1, hG.smooth]
    · rw [replaceHeight_of_ne γ hj]; exact hγ.smooth j
  · rcases eq_or_ne j i with rfl | hj
    · rw [replaceHeight_self] at h0
      obtain ⟨k, hk | hk⟩ := exists_int_mem_window a b t
      all_goals
        have h0' : deriv (withHeight (γ j) G) (t + k) = 0 := by
          rw [← h0, ← deriv_comp_add_const]
          exact congrArg (deriv · t) (funext fun x => by simpa using hperI.int_mul k x)
      · refine hW.horizontal_deriv _ hk ?_
        rw [← horizontal_withHeight (γ j) G]
        by_cases hd : DifferentiableAt ℝ (withHeight (γ j) G) (t + k)
        · have := (horizontalCLM.hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).deriv
          rw [h0', map_zero] at this
          refine (EventuallyEq.deriv_eq ?_).trans this
          exact .of_forall fun x => (horizontalCLM_apply _).symm
        · refine absurd ?_ hd
          refine (contDiff_euclidean.2 fun l => ?_ : ContDiff ℝ ∞ _).differentiable (by simp) _
          fin_cases l <;>
            simp [withHeight, contDiff_euclidean.1 (hγ.smooth j) 0,
              contDiff_euclidean.1 (hγ.smooth j) 1, hG.smooth]
      · refine hγ.deriv_ne_zero j (t + k) ?_
        rw [← h0']
        refine EventuallyEq.deriv_eq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hk] with x hx
        simp only [withHeight, hG.eqOn (Ioo_subset_Icc_self hx)]
        exact (congrFun (withHeight_height (γ j)) x).symm
    · rw [replaceHeight_of_ne γ hj] at h0; exact hγ.deriv_ne_zero j t h0
  · rcases hcase j s with ⟨rfl, k, hk⟩ | hs
    · obtain ⟨h₁, m, hm⟩ := hroom j' t _ hk (by rw [hshift]; exact he)
      exact ⟨h₁, k + m, by push_cast; linarith⟩
    rcases hcase j' t with ⟨rfl, k, hk⟩ | ht
    · obtain ⟨h₁, m, hm⟩ := hroom j s _ hk (by rw [hshift]; exact he.symm)
      exact ⟨h₁.symm, -(k + m), by push_cast; linarith⟩
    exact hγ.eq_imp j j' s t (by rw [← hs, he, ht])

end Canon.Kontsevich
