import Canon.Lemmas.Checks.Proofs.SurgeryInvariant.Pair
import Canon.WRT.BHMVPair

/-!
# The invariant of pairs in two normalisations

For odd `p ≥ 3` and a primitive `2p`-th root of unity `A` the invariant of a 3-manifold with a
framed link in it is written with the even colours `0, 2, …, p - 3` or with the colours
`0, 1, …, (p - 3) / 2`. On a presentation of signature zero the two formulas give one number, for
the square root `d = η⁻¹`, so both define the same invariant.

## Main results

* `SharedLemmasB.BHMVPair.diagramValue_eq_pairDiagramValue`: the numbers of a diagram.
* `SharedLemmasB.BHMVPair.isPairValue_of_isBHMVPairValue`: the values of a closed 3-manifold.
-/

open scoped Manifold ContDiff
open Canon Canon.Skein Canon.Skein.SpaceBracket Function Polynomial WRT

noncomputable section

namespace SharedLemmasB.BHMVPair

variable {A : ℂˣ} {M : ℕ}

/-- The colours of a link in space may be reflected, `j` to `2 M - 1 - j`, on any components. -/
theorem threadValue_congr_reflect (hM : 1 ≤ M) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    {P Q : Fin L.numComponents → ℂ[X]}
    (h : ∀ c, P c = Q c ∨ ∃ j : ℤ, P c = Chebyshev.S ℂ (2 * (M : ℤ) - 1 - j) ∧
      Q c = Chebyshev.S ℂ j) :
    threadValue A L P = threadValue A L Q := by
  classical
  have key : ∀ s : Finset (Fin L.numComponents),
      threadValue A L (fun c => if c ∈ s then Q c else P c) = threadValue A L P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [← ih]
      set T : Fin L.numComponents → ℂ[X] := fun d => if d ∈ s then Q d else P d with hT
      have e₁ : (fun d => if d ∈ insert c s then Q d else P d) = update T c (Q c) :=
        funext fun d => by
          rcases eq_or_ne d c with rfl | hd
          · simp
          · simp [T, hd]
      have e₂ : update T c (P c) = T := by
        rw [update_eq_self_iff, hT]
        simp [hc]
      rw [e₁]
      rcases h c with h | ⟨j, h, h'⟩
      · rw [← h, e₂]
      · conv_rhs => rw [← e₂, h]
        rw [h', threadValue_colour_reflect hM hA]
  simpa using (key Finset.univ).symm

/-- The colour below `M` that has the values of the even colour `2 a`: `2 a` itself or its
reflection `2 M - 1 - 2 a`. -/
def half (M : ℕ) (a : Fin M) : Fin M :=
  ⟨if 2 * (a : ℕ) < M then 2 * (a : ℕ) else 2 * M - 1 - 2 * (a : ℕ), by
    have := a.isLt
    split_ifs <;> omega⟩

/-- The colour of `half` is `2 a` or its reflection. -/
theorem half_eq (a : Fin M) : ((half M a : ℕ) : ℤ) = 2 * ((a : ℕ) : ℤ) ∨
    ((half M a : ℕ) : ℤ) = 2 * (M : ℤ) - 1 - 2 * ((a : ℕ) : ℤ) := by
  have := a.isLt
  simp only [half]
  split_ifs <;> omega

/-- Each colour below `M` has the values of one even colour. -/
theorem bijective_half : Bijective (half M) := by
  refine Finite.injective_iff_bijective.1 fun a b h => ?_
  have := a.isLt
  have := b.isLt
  have := congrArg Fin.val h
  simp only [half] at this
  exact Fin.ext (by split_ifs at this <;> omega)

/-- The bracket of a trivial circle with the colour `2 a` or its reflection. -/
theorem eval_half (hM : 1 ≤ M) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) (a : Fin M) :
    (Chebyshev.S ℂ ((half M a : ℕ) : ℤ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) =
      (Chebyshev.S ℂ ((2 * (a : ℕ) : ℕ) : ℤ)).eval
        (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) := by
  have e : ∀ j : ℤ, (Chebyshev.S ℂ j).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) =
      ProductToSum.circleWeight A j := fun j => by
    simp [ProductToSum.circleWeight, zpow_neg, zpow_ofNat]
  rw [e, e, Nat.cast_mul, Nat.cast_ofNat]
  rcases half_eq a with h | h <;> rw [h]
  refine ProductToSum.circleWeight_reflect
    (sq_sub_sq_inv_regular_of_isPrimitiveRoot (by omega) hA) ?_ _
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one])

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {D : Diagram.PD} {o : D.Orientation} {f : D.Component → ℤ} {e : D.Component → Fin n}

/-- On a diagram of a framed link the lower half of the colours and the even colours have the same
bracket, whatever components they are put on. -/
theorem multiBracketAt_half_eq_even (hM : 1 ≤ M) (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
    (hD : IsFramedDiagramVia D o f e L) (c : D.Component → Bool) :
    (LinkPoly.multiBracketAt A D fun a =>
      if c a = true then twistedColor A (Finset.range M) (f a - D.linking o a a)
      else C (((twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X) =
    LinkPoly.multiBracketAt A D fun a =>
      if c a = true then twistedColor A (levelColours (2 * M + 1)) (f a - D.linking o a a)
      else C (((twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X := by
  obtain ⟨he, K, P, comp, par, -, hP, hm, hcomp, hf⟩ := hD
  obtain ⟨g, hg, hfr⟩ := SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  let e' := Equiv.ofBijective e he
  have hf' : ∀ a, (⟨K.toPeriodOne, g, hg⟩ : SpatialFramedLink).framingNumber (e' a) = f a :=
    fun a => (hfr (e a)).trans (hf a).symm
  let w : Fin M → ℂ := fun x =>
    (Chebyshev.S ℂ ((2 * (x : ℕ) : ℕ) : ℤ)).eval (-((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ))
  let v : Fin n → Option (Fin M) → ℂ := fun i x =>
    if c (e'.symm i) = true then x.elim 0 w else x.elim 1 0
  let m₁ : Option (Fin M) → ℕ := fun x => x.elim 1 fun x => half M x
  let m₂ : Option (Fin M) → ℕ := fun x => x.elim 1 fun x => 2 * (x : ℕ)
  have h1 : (fun a => if c a = true then twistedColor A (Finset.range M) (f a - D.linking o a a)
      else C (((twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X) =
      fun a => ∑ x, C (v (e' a) x * ((twistFactor A (m₁ x) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) *
        Chebyshev.S ℂ (m₁ x : ℤ) := funext fun a => by
    rw [Fintype.sum_option]
    by_cases h : c a = true
    · simp only [h, if_true, v, Equiv.symm_apply_apply, Option.elim, zero_mul, map_zero, zero_add,
        m₁, twistedColor, ← Fin.sum_univ_eq_sum_range]
      rw [← (Equiv.ofBijective _ bijective_half).sum_comp]
      exact Finset.sum_congr rfl fun x _ => by
        rw [Equiv.ofBijective_apply, eval_half hM hA]
    · simp [h, v, m₁]
  have h2 : (fun a => if c a = true then
      twistedColor A (levelColours (2 * M + 1)) (f a - D.linking o a a)
      else C (((twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X) =
      fun a => ∑ x, C (v (e' a) x * ((twistFactor A (m₂ x) ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) *
        Chebyshev.S ℂ (m₂ x : ℤ) := funext fun a => by
    rw [Fintype.sum_option]
    by_cases h : c a = true
    · simp only [h, if_true, v, Equiv.symm_apply_apply, Option.elim, zero_mul, map_zero, zero_add,
        m₂, twistedColor, w]
      rw [sum_levelColours, ← Equiv.sum_comp (finCongr (by omega : M = (2 * M + 1 - 1) / 2))]
      exact Finset.sum_congr rfl fun x _ => by simp [bhmvColour]
    · simp [h, v, m₂]
  rw [h1, h2, multiBracketAt_twisted_eq_threadValue A hm hP e' hcomp hf' v fun _ => m₁,
    multiBracketAt_twisted_eq_threadValue A hm hP e' hcomp hf' v fun _ => m₂]
  refine (threadValue_sum A _ _ _).trans (Eq.trans ?_ (threadValue_sum A _ _ _).symm)
  refine Finset.sum_congr rfl fun φ _ => congrArg _ ?_
  refine threadValue_congr_reflect hM hA _ fun i => ?_
  rcases φ i with _ | x
  · exact .inl rfl
  · rcases half_eq x with h | h
    · exact .inl (by simp only [m₁, m₂, Option.elim, h]; push_cast; rfl)
    · exact .inr ⟨2 * ((x : ℕ) : ℤ), by simp only [m₁, Option.elim, h],
        by simp only [m₂, Option.elim]; push_cast; rfl⟩

variable {p : ℕ} {c : D.Component → Bool}

/-- **One number of a diagram.** On a diagram of a framed link whose surgery components have
signature zero both normalisations of the invariant give the same number. -/
theorem diagramValue_eq_pairDiagramValue (hp : Odd p) (h3 : 3 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p)) (hD : IsFramedDiagramVia D o f e L)
    (hs : (((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature = 0) :
    IsBHMVPairValue.diagramValue p A (eta p A)⁻¹ D o f c = pairDiagramValue p A D o f c := by
  obtain ⟨M, rfl⟩ := hp
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)) := IsPrimitiveRoot.coe_units_iff.2 hA
  rw [IsBHMVPairValue.diagramValue, pairDiagramValue, hs, neg_zero, zpow_zero, mul_one, inv_inv,
    ← multiBracketAt_half_eq_even (by omega) hA' hD, show (2 * M + 1 - 1) / 2 = M by omega]

/-- **One invariant.** At `d = η⁻¹` the values of the invariant of a closed connected oriented
3-manifold with a framed link in it that are computed on presentations of signature zero are its
values on all presentations. -/
theorem isPairValue_of_isBHMVPairValue {N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace N.carrier] {Λ : Skein.FramedLink (𝓡 3) N.carrier} {z : ℂ}
    (h : IsBHMVPairValue p A (eta p A)⁻¹ N.carrier N.orientation Λ z) :
    IsPairValue p A N.carrier N.orientation Λ z := by
  obtain ⟨hp, h3, hA, -, D, o, f, c, ⟨⟨Λ₀, hΛ, hD⟩, hs⟩, rfl⟩ := h
  obtain ⟨k, l, L, T, e, g, -, hL, -⟩ := id hD
  obtain ⟨Φ, hΦ⟩ := Checks.SurgeryInvariant.exists_isPairValue_iff (M := N) h3
    (IsPrimitiveRoot.coe_units_iff.2 hA)
  have h0 : IsPairValue p A N.carrier N.orientation Λ₀ (pairDiagramValue p A D o f c) :=
    ⟨D, o, f, c, hD, rfl⟩
  rw [diagramValue_eq_pairDiagramValue hp h3 hA hL hs, hΦ, (hΦ Λ₀ _).1 h0,
    Skein.SkeinModule.mk_eq_of_isotopic _ ℂ A hΛ]

end SharedLemmasB.BHMVPair
