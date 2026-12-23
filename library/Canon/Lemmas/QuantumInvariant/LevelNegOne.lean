/-
The level `ζ = -1` of `sl₂`: every condition of a strong Kirby colour but the handle slide.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Lemmas.QuantumInvariant.Sl2KirbyNegOne
import Canon.Lemmas.QuantumInvariant.LevelOne
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Braid.ClosureInertia

/-!
# The level `ζ = -1` of `sl₂`

At `ζ = -1` the invariant of a closed braid coloured by the Kirby colour `Ω(-1)` of `sl₂` is the
product over the components of `30` for an even framing and of `-10` for an odd framing
(`WRT.Lie.kirbyValue_typeA_one_neg_one`).  So it is an invariant of framed links that does not
vanish on the unknots with framing `±1`, and the strong form of the handle slide, with modules
of highest weight in the root lattice on the other components, holds as well; but a handle
slide over a component with an odd framing changes the parity of the framing of the component
that slides, and with it the invariant.  Hence `-1` is not a strong Kirby level of `sl₂`, and
it is the invariance under handle slides that fails.

## Main results

* `WRT.Lie.kirbyValue_typeA_one_neg_one_of_isFramedClosure`: the invariant of a framed link
  coloured by `Ω(-1)` through its framings.
* `WRT.Lie.kirbyValue_typeA_one_neg_one_eq_of_isotopic`: it is an invariant of framed links.
* `WRT.Lie.colouredValue_typeA_one_neg_one_kirbyColor`: the Kirby colour on one component and
  modules of even highest weights on the others.
* `WRT.Lie.colouredValue_typeA_one_neg_one_eq_of_isHandleSlideAt`: the strong form of the
  handle slide holds at `ζ = -1`.
* `WRT.Lie.not_isStrongKirbyLevel_typeA_one_neg_one_of_isHandleSlide`: `-1` is not a strong
  Kirby level of `sl₂`, given a handle slide that changes the product of the numbers `30` and
  `-10` over the framings.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumGroup.CartanDatum QuantumInvariant QuantumInvariant.IsLinkValue

namespace WRT

namespace Lie

open IsStrongKirbyLevel

variable {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- The Kirby colour of `sl₂` at the level `ζ = -1` has Laurent polynomials as coefficients. -/
theorem kirbyColor_typeA_one_neg_one_mem_laurentRing (h : IsColourModule (typeA 1) (-1) ρ col w₀)
    (μ : Fin 1 → ℤ) : kirbyColor (typeA 1) (-1) ρ col μ ∈ laurentRing ℂ := by
  unfold kirbyColor
  split_ifs
  · exact sum_K_neg_twoRho_mem_laurentRing (IsLongestWord.isFiniteType _ h.2.1) h.1 μ
  · exact Subring.zero_mem _

/-- The Kirby colour of `sl₂` at the level `ζ = -1` on a component with the framing `f`: the
sum over the basis of a colour module of the values at `X = -1` of its coefficients, a basis
vector of a module of odd highest weight taken with the sign `(-1) ^ f`, is
`1 + 4 + 9 + 16 = 30` for an even `f` and `1 - 4 + 9 - 16 = -10` for an odd `f`. -/
theorem sum_eval_kirbyColor_typeA_one_neg_one (h : IsColourModule (typeA 1) (-1) ρ col w₀)
    (f : ℤ) :
    ∑ b, RatFunc.eval (RingHom.id ℂ) (-1) (kirbyColor (typeA 1) (-1) ρ col (col b)) *
        (if Odd (col b 0) then (-1 : ℂ) ^ f else 1) =
      if Even f then (30 : ℂ) else -10 := by
  classical
  have heval : ∀ b, RatFunc.eval (RingHom.id ℂ) (-1) (kirbyColor (typeA 1) (-1) ρ col (col b)) =
      if col b ∈ box (typeA 1) (-1) then (Fintype.card {a // col a = col b} : ℂ) else 0 := by
    intro b
    unfold kirbyColor
    split_ifs
    · exact h.1.eval_neg_one_sum_K_neg_twoRho_sl2 (col b)
    · exact RatFunc.eval_zero _ _
  rw [Finset.sum_congr rfl fun b _ => by rw [heval b],
    h.1.sum_card_mul_sign_sl2 (box (typeA 1) (-1)) mem_box_typeA_one_neg_one_iff h.2.2]
  rcases Int.even_or_odd f with hf | hf
  · rw [if_pos hf, hf.neg_one_zpow]
    norm_num
  · rw [if_neg (Int.not_even_iff_odd.2 hf), hf.neg_one_zpow]
    norm_num

/-- At the level `ζ = -1` of `sl₂` the invariant of a framed link coloured by the Kirby colour,
computed on any closed braid that presents it, is the product over the components of `30` for
an even framing and of `-10` for an odd framing. -/
theorem kirbyValue_typeA_one_neg_one_of_isFramedClosure
    (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hw : Braid.IsFramedClosure w L e) :
    kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      ∏ i, if Even (L.framing i) then (30 : ℂ) else -10 := by
  rw [kirbyValue_typeA_one_neg_one h w]
  refine (Fintype.prod_equiv (Equiv.ofBijective e hw.bijective) _ _ fun i => ?_).symm
  have h1 : L.framing i = ReshetikhinTuraev.linkingMatrix w (e i) (e i) := by
    have h2 := hw.linkingMatrix_apply i i
    rwa [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl] at h2
  rw [Equiv.ofBijective_apply, ← h1]

/-- At the level `ζ = -1` of `sl₂` the invariant of a closed braid coloured by the Kirby colour
is an invariant of the framed link without orientation: isotopic framed links have the same
framings. -/
theorem kirbyValue_typeA_one_neg_one_eq_of_isotopic
    (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    (hiso : L.IsotopicB L') :
    kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w =
      kirbyValue (typeA 1) (-1) ρ col (braiding (typeA 1) ratParam ρ ρ w₀) w' := by
  obtain ⟨g, -, -, hfr⟩ := hiso
  rw [kirbyValue_typeA_one_neg_one_of_isFramedClosure h hw,
    kirbyValue_typeA_one_neg_one_of_isFramedClosure h hw']
  exact (Fintype.prod_equiv g _ _ fun j => by rw [hfr j]).symm

/-- At the level `ζ = -1` of `sl₂`, a closed braid whose component `j` carries the Kirby colour
and whose other components `a` carry modules of even highest weights `t a` has the invariant
`g * ∏ a ≠ j, dim V_(t a)`, where `g` is `30` if the framing of the component `j` is even and
`-10` if it is odd: the modules of even highest weight do not see the framings. -/
theorem colouredValue_typeA_one_neg_one_kirbyColor (h : IsColourModule (typeA 1) (-1) ρ col w₀)
    {n m : ℕ} (w : List (Fin (n - 1) × Bool)) {e : Fin m → ReshetikhinTuraev.Component w}
    (he : Function.Bijective e) (j : Fin m) (t : Fin m → Fin 1 → ℤ)
    (ht : ∀ a, a ≠ j → Even (t a 0)) :
    colouredValue (typeA 1) (-1) ρ col w₀ w e
        (fun a => if a = j then kirbyColor (typeA 1) (-1) ρ col else Pi.single (t a) 1) =
      ∏ a, if a = j then
          (if Even (ReshetikhinTuraev.linkingMatrix w (e j) (e j)) then (30 : ℂ) else -10)
        else (Fintype.card {b // col b = t a} : ℂ) := by
  classical
  have hκ : ∀ (a : Fin m) (μ : Fin 1 → ℤ),
      (if a = j then kirbyColor (typeA 1) (-1) ρ col else Pi.single (t a) 1) μ ∈
        laurentRing ℂ := by
    intro a μ
    split_ifs
    · exact kirbyColor_typeA_one_neg_one_mem_laurentRing h μ
    · rw [Pi.single_apply]
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  rw [colouredValue_typeA_one_neg_one h w he _ hκ]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases ha : a = j
  · subst ha
    simp only [if_true]
    exact sum_eval_kirbyColor_typeA_one_neg_one h _
  · simp only [if_neg ha]
    have hterm : ∀ x, RatFunc.eval (RingHom.id ℂ) (-1)
          ((Pi.single (t a) 1 : (Fin 1 → ℤ) → RatFunc ℂ) (col x)) *
        (if Odd (col x 0) then (-1 : ℂ) ^ ReshetikhinTuraev.linkingMatrix w (e a) (e a) else 1) =
        if col x = t a then 1 else 0 := by
      intro x
      by_cases hx : col x = t a
      · rw [if_pos hx, hx, Pi.single_eq_same, RatFunc.eval_one,
          if_neg (Int.not_odd_iff_even.2 (ht a ha)), mul_one]
      · rw [if_neg hx, Pi.single_eq_of_ne hx, RatFunc.eval_zero, zero_mul]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_boole, Fintype.card_subtype]

/-- **The strong form of the handle slide holds at the level `ζ = -1` of `sl₂`.**  When the
component `i` of a framed link is slid over the component `j`, the component `j` carries the
Kirby colour and every other component a module whose highest weight is in the root lattice,
the invariants of the two links agree at `ζ = -1`: the component `j` keeps its framing, and the
modules of even highest weight do not see the framings. -/
theorem colouredValue_typeA_one_neg_one_eq_of_isHandleSlideAt
    (h : IsColourModule (typeA 1) (-1) ρ col w₀) {n n' m m' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e : Fin m → ReshetikhinTuraev.Component w} {e' : Fin m' → ReshetikhinTuraev.Component w'}
    (hw : Braid.IsFramedClosure w L e) (hw' : Braid.IsFramedClosure w' L' e')
    {f : Fin m ≃ Fin m'} {i j : Fin m} (β : Fin m → Fin 1 → ℤ)
    (hs : Kirby.IsHandleSlideAt f i j L L') :
    colouredValue (typeA 1) (-1) ρ col w₀ w e
        (fun a => if a = j then kirbyColor (typeA 1) (-1) ρ col
          else Pi.single ((typeA 1).toWeight (β a)) 1) =
      colouredValue (typeA 1) (-1) ρ col w₀ w' e'
        (fun b => if f.symm b = j then kirbyColor (typeA 1) (-1) ρ col
          else Pi.single ((typeA 1).toWeight (β (f.symm b))) 1) := by
  have hfr : ∀ {m : ℕ}
      {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {n : ℕ}
      {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w},
      Braid.IsFramedClosure w L e → ∀ a,
        ReshetikhinTuraev.linkingMatrix w (e a) (e a) = L.framing a := by
    intro m L n w e hw a
    have h2 := hw.linkingMatrix_apply a a
    rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl] at h2
    exact h2.symm
  have heven : ∀ a, Even ((typeA 1).toWeight (β a) 0) := fun a => by
    rw [toWeight_typeA_one]
    exact even_two_mul _
  have hfun : (fun b => if f.symm b = j then kirbyColor (typeA 1) (-1) ρ col
      else Pi.single ((typeA 1).toWeight (β (f.symm b))) (1 : RatFunc ℂ)) =
      fun b => if b = f j then kirbyColor (typeA 1) (-1) ρ col
        else Pi.single ((typeA 1).toWeight (β (f.symm b))) 1 :=
    funext fun b => if_congr (Equiv.symm_apply_eq f) rfl rfl
  rw [hfun, colouredValue_typeA_one_neg_one_kirbyColor h w hw.bijective j
      (fun a => (typeA 1).toWeight (β a)) fun a _ => heven a,
    colouredValue_typeA_one_neg_one_kirbyColor h w' hw'.bijective (f j)
      (fun b => (typeA 1).toWeight (β (f.symm b))) fun b _ => heven _,
    hfr hw, hfr hw', (hs.2.1 j hs.1.symm).2]
  refine Fintype.prod_equiv f _ _ fun a => ?_
  rw [f.symm_apply_apply]
  exact if_congr f.injective.eq_iff.symm rfl rfl

/-- **The level `ζ = -1` of `sl₂` is not a strong Kirby level**, as soon as some handle slide
changes the product, over the components, of the numbers `30` for an even framing and `-10`
for an odd framing: that product is the invariant of a framed link coloured by `Ω(-1)`, and a
handle slide over a component with an odd framing changes the parity of the framing of the
component that slides.  Both unknots with framing `±1` have the invariant `-10`, so it is the
invariance under handle slides that fails. -/
theorem not_isStrongKirbyLevel_typeA_one_neg_one_of_isHandleSlide
    {m m' : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    (hslide : Kirby.IsHandleSlide L L')
    (hne : (∏ i, if Even (L.framing i) then (30 : ℂ) else -10) ≠
      ∏ i, if Even (L'.framing i) then (30 : ℂ) else -10) :
    ¬ IsStrongKirbyLevel (typeA 1) (-1) := by
  intro hl
  obtain ⟨-, -, ⟨N, ρ, col, w₀, hmod⟩, hall⟩ := isStrongKirbyLevel_iff.1 hl
  obtain ⟨n, w, e, hw⟩ := L.exists_isFramedClosure
  obtain ⟨n', w', e', hw'⟩ := L'.exists_isFramedClosure
  have h := ((hall N ρ col w₀ hmod).2.2 n n' m m' w w' L L' e e' hw hw').2.1 hslide
  rw [kirbyValue_typeA_one_neg_one_of_isFramedClosure hmod hw,
    kirbyValue_typeA_one_neg_one_of_isFramedClosure hmod hw'] at h
  exact hne h

end Lie

end WRT
