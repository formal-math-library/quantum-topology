import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.CircleUnknot

/-!
# Descending arcs and a circle over a disc

One component of a link lies over the open disc and descends from a base point; the other
components leave descending arcs over the disc, of which the first few lie below the circle and
the rest above it.

## Main definitions

* `Link.CircledArcs`: the arcs and the circle.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Link

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- The other components of a link, numbered in increasing order. -/
abbrev without (L : Link) (i : Fin L.numComponents) : Link := L.sublink {i}ᶜ

/-- The number in the link of a component of `L.without i`. -/
def withoutIndex (L : Link) (i : Fin L.numComponents) (k : Fin (L.without i).numComponents) :
    Fin L.numComponents :=
  ({i}ᶜ : Finset (Fin L.numComponents)).orderEmbOfFin rfl k

theorem withoutIndex_ne (L : Link) (i : Fin L.numComponents)
    (k : Fin (L.without i).numComponents) : L.withoutIndex i k ≠ i := fun e => by
  have h : L.withoutIndex i k ∈ ({i}ᶜ : Finset (Fin L.numComponents)) :=
    Finset.orderEmbOfFin_mem ({i}ᶜ : Finset (Fin L.numComponents)) rfl _
  simp [e] at h

theorem withoutIndex_injective (L : Link) (i : Fin L.numComponents) :
    Function.Injective (L.withoutIndex i) :=
  (({i}ᶜ : Finset (Fin L.numComponents)).orderEmbOfFin rfl).injective

theorem exists_withoutIndex (L : Link) {i l : Fin L.numComponents} (h : l ≠ i) :
    ∃ k, L.withoutIndex i k = l := by
  have := Finset.range_orderEmbOfFin ({i}ᶜ : Finset (Fin L.numComponents)) rfl
  exact this.symm.subset (by simp [h] : l ∈ (({i}ᶜ : Finset (Fin L.numComponents)) : Set _))

/-- Descending arcs and one descending circle over a disc: the component `circle` lies over the
open disc and, read from `base` in the direction `dir`, descends; the other components leave the
arcs, the first `pos` of them below the circle and the others above. -/
structure CircledArcs (L : Link) (c : ℝ × ℝ) (r : ℝ) (m : ℕ) where
  /-- The component that is the circle. -/
  circle : Fin L.numComponents
  /-- The arcs of the other components. -/
  arcs : (L.without circle).DescendingArcs c r m
  /-- The base parameter of the circle. -/
  base : ℝ
  /-- The direction in which the circle is read. -/
  dir : ℝ
  /-- The number of arcs below the circle. -/
  pos : ℕ
  dir_eq : dir = 1 ∨ dir = -1
  mem_open : ∀ s, L.shadow circle s ∈ openRoundDisc c r
  /-- The shadow is immersed at the base. -/
  base_immersed : deriv (L.shadow circle) base ≠ 0
  /-- The later is the higher. -/
  later_higher : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, s < u →
    L.shadow circle (base + dir * s) = L.shadow circle (base + dir * u) → ¬(s = 0 ∧ u = 1) →
      L.curve circle (base + dir * s) 2 < L.curve circle (base + dir * u) 2
  /-- Where the shadow stops the height grows. -/
  steady : ∀ s ∈ Icc (0 : ℝ) 1, deriv (L.shadow circle) (base + dir * s) ≠ 0 ∨
    0 < dir * deriv (fun t => L.curve circle t 2) (base + dir * s)
  /-- The first arcs are below the circle and the others above it. -/
  below : ∀ j : Fin m, ∀ s ∈ Icc (arcs.lo j) (arcs.hi j), ∀ u,
    (L.without circle).shadow (arcs.comp j) s = L.shadow circle u →
      if (j : ℕ) < pos then (L.without circle).curve (arcs.comp j) s 2 < L.curve circle u 2
      else L.curve circle u 2 < (L.without circle).curve (arcs.comp j) s 2

namespace CircledArcs

variable (A : L.CircledArcs c r m)

include A in
theorem radius_pos : 0 < r := A.arcs.radius_pos

/-- The shadow of the circle about the centre, read from the base, as a complex number. -/
def loop (s : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (L.shadow A.circle (A.base + A.dir * s) - c)

/-- The height of the circle, read from the base. -/
def loopHeight (s : ℝ) : ℝ := L.curve A.circle (A.base + A.dir * s) 2

theorem norm_loop_sq (s : ℝ) : ‖A.loop s‖ ^ 2 = L.sqDist c A.circle (A.base + A.dir * s) := by
  rw [Complex.sq_norm, Complex.normSq_apply, sqDist]
  simp [loop]
  ring

/-- The parameter read from the base. -/
def loopParam (t : ℝ) : ℝ := A.dir * (t - A.base)

theorem base_add_loopParam (t : ℝ) : A.base + A.dir * A.loopParam t = t := by
  rcases A.dir_eq with h | h <;> rw [loopParam, h] <;> ring

theorem shadow_circle (t : ℝ) :
    L.shadow A.circle t =
      ((A.loop (A.loopParam t)).re + c.1, (A.loop (A.loopParam t)).im + c.2) := by
  simp [loop, A.base_add_loopParam]

theorem loopHeight_loopParam (t : ℝ) : A.loopHeight (A.loopParam t) = L.curve A.circle t 2 := by
  rw [loopHeight, A.base_add_loopParam]

/-- Parameters that differ by integers read from the base differ by integers. -/
theorem exists_int_of_loopParam {t t' : ℝ} {k : ℤ} (h : A.loopParam t' = A.loopParam t + k) :
    ∃ k : ℤ, t' = t + k := by
  rcases A.dir_eq with hd | hd <;> simp only [loopParam, hd] at h
  · exact ⟨k, by linarith⟩
  · exact ⟨-k, by push_cast; linarith⟩

/-- The circle read from the base is a descending loop. -/
theorem isDescendingLoop : IsDescendingLoop A.loop A.loopHeight := by
  have hlin : ContDiff ℝ ∞ fun s : ℝ => A.base + A.dir * s :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hz : ContDiff ℝ ∞ fun t => L.curve A.circle t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.smooth A.circle)
  have hper : ∀ s, A.base + A.dir * (s + 1) = A.base + A.dir * s + (if A.dir = 1 then 1 else -1 : ℤ)
      := fun s => by
    rcases A.dir_eq with h | h <;> rw [h] <;> norm_num <;> ring
  have hshd : ∀ s, HasDerivAt (fun x => L.shadow A.circle (A.base + A.dir * x))
      (A.dir • deriv (L.shadow A.circle) (A.base + A.dir * s)) s := fun s => by
    have h := ((hasDerivAt_id' s).const_mul A.dir).const_add A.base
    rw [mul_one] at h
    exact ((L.contDiff_shadow_infty A.circle).differentiable (by simp) _).hasDerivAt.scomp s h
  have hd : ∀ s, HasDerivAt A.loop
      (Complex.equivRealProdCLM.symm (A.dir • deriv (L.shadow A.circle) (A.base + A.dir * s))) s :=
    fun s => (Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s
      ((hshd s).sub_const c)
  have hne : ∀ s, deriv (L.shadow A.circle) (A.base + A.dir * s) ≠ 0 → deriv A.loop s ≠ 0 :=
    fun s h e => h (by
      rw [(hd s).deriv, map_eq_zero_iff _ (Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).injective,
        smul_eq_zero] at e
      exact e.resolve_left (by rcases A.dir_eq with h' | h' <;> simp [h']))
  have heq : ∀ {s u}, A.loop s = A.loop u →
      L.shadow A.circle (A.base + A.dir * s) = L.shadow A.circle (A.base + A.dir * u) :=
    fun h => sub_left_injective ((Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).injective h)
  refine ⟨(Complex.equivRealProdCLM.symm : (ℝ × ℝ) ≃L[ℝ] ℂ).contDiff.comp
      (((L.contDiff_shadow_infty _).comp hlin).sub contDiff_const), hz.comp hlin, fun s => ?_,
    fun s => ?_, hne 0 (by simpa using A.base_immersed),
    fun s hs u hu hsu he => A.later_higher s hs u hu hsu (heq he), fun s hs => ?_⟩
  · simp only [loop, hper, L.shadow_add_int]
  · simp only [loopHeight, hper, L.curve_add_int]
  · refine (A.steady s hs).imp (hne s) fun h => ?_
    have h' : HasDerivAt A.loopHeight
        (deriv (fun t => L.curve A.circle t 2) (A.base + A.dir * s) * A.dir) s := by
      refine (hz.differentiable (by simp) _).hasDerivAt.comp s ?_
      simpa using ((hasDerivAt_id' s).const_mul A.dir).const_add A.base
    rwa [h'.deriv, mul_comm]

end CircledArcs

end Canon.Link

end
