/-
From knots, singular knots and their unfoldings to closed curves in coordinates, and back.
-/
import Canon.Lemmas.Vassiliev.Curve
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.CurveFamily

/-!
# Knots and closed curves in coordinates

The calculus of singular closed curves and their positive unfoldings is done for plain functions
`ℝ → ℝ³` (`Canon/Lemmas/Vassiliev/Curve.lean`). This file passes between these and knots,
singular knots and unfoldings of singular knots: a function `v` of knots gives the function
`Vassiliev.curveVal v` of closed curves; it is invariant under isotopy, and of order at most `d`
in the sense of curves, when `v` is a Vassiliev invariant of order at most `d`; a singular closed
curve is a singular knot; an unfolding of a singular knot with positively oriented walls is a
positive unfolding of curves on every cube.

## Main definitions and results

* `Vassiliev.IsEmbCurve.link`, `Vassiliev.IsSingCurve.singularLink`: the knot of an embedded
  curve, the singular knot of a singular curve.
* `Vassiliev.curveVal`: the function of curves given by a function of knots.
* `Vassiliev.isIsotopyInvariant_curveVal`, `Vassiliev.hasOrderLE_curveVal`.
* `Vassiliev.isPosUnfOn_of_isUnfolding`: unfoldings of singular knots as unfoldings of curves.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot

variable {k : ℕ} {A : Type*}

/-! ### Knots and embedded closed curves -/

/-- The knot in `ℝ³` parametrized by an embedded closed curve. -/
noncomputable def IsEmbCurve.link {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbCurve γ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => γ) (fun _ => h.1) (fun _ => h.periodic) (fun _ => h.2.1)
    fun _ _ s t hst => ⟨Subsingleton.elim _ _, (h.2.2 s t).1 hst⟩

/-- The knot of an embedded closed curve is parametrized by that curve. -/
@[simp] theorem IsEmbCurve.link_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbCurve γ)
    (i : Fin 1) (t : ℝ) : h.link i t = γ t := rfl

/-- The parametrization of a knot in `ℝ³` is an embedded closed curve. -/
theorem isEmbCurve_link (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin 1) : IsEmbCurve (L i) := by
  refine ⟨L.contDiff i, L.deriv_ne_zero i, fun s t => ⟨fun h => (L.injective h).2, ?_⟩⟩
  rintro ⟨m, hm⟩
  have hs : s = t + m * (2 * Real.pi) := by linarith
  rw [hs]
  exact ((L.periodic i).int_mul m) t

/-- The knot of the parametrization of a knot is that knot. -/
theorem IsEmbCurve.link_eq (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin 1) (h : IsEmbCurve (L i)) : h.link = L := by
  ext i' t
  rw [Subsingleton.elim i' i]
  rfl

open Classical in
/-- The function of closed curves in `ℝ³` given by a function `v` of knots: on an embedded closed
curve it is the value of `v` on the knot that the curve parametrizes, and on any other function
it is `0`. -/
noncomputable def curveVal [Zero A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : A :=
  if h : IsEmbCurve γ then v h.link else 0

/-- On an embedded closed curve, `curveVal v` is the value of `v` on its knot. -/
theorem curveVal_of_isEmbCurve [Zero A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbCurve γ) : curveVal v γ = v h.link := by
  unfold curveVal
  rw [dif_pos h]

/-- On the parametrization of a knot, `curveVal v` is the value of `v` on the knot. -/
theorem curveVal_link [Zero A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (i : Fin 1) :
    curveVal v (L i) = v L := by
  rw [curveVal_of_isEmbCurve v (isEmbCurve_link L i), IsEmbCurve.link_eq]

/-- If `v` takes the same value on isotopic knots, then `curveVal v` takes the same value at the
two ends of every smooth family of embedded closed curves. -/
theorem isIsotopyInvariant_curveVal [Zero A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L') : IsIsotopyInvariant (curveVal v) := by
  intro Γ hΓ hemb
  have h0 := hemb 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hemb 1 ⟨zero_le_one, le_rfl⟩
  rw [curveVal_of_isEmbCurve v h0, curveVal_of_isEmbCurve v h1]
  refine hv _ _ (Link.isotopic_of_curveFamily _ _ (fun u _ => Γ u) (fun _ => hΓ)
    (fun u hu _ => (hemb u hu).periodic) (fun u hu _ => (hemb u hu).2.1)
    (fun u hu _ _ s t hst => ⟨Subsingleton.elim _ _, ((hemb u hu).2.2 s t).1 hst⟩)
    (fun _ _ => rfl) fun _ _ => rfl)

/-! ### Points of the circle -/

/-- On one circle, two parameter points are the same point exactly when their parameters are. -/
theorem sameParam_iff_samePt (p q : Fin 1 × ℝ) : SameParam p q ↔ SamePt p.2 q.2 :=
  ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩

/-- The two preimages of the `j`-th double point of a singular knot with the double points at the
parameters `a j` and `b j`: the first one is `a j`. -/
def chordBranch (a b : Fin k → ℝ) (j : Fin k) (c : Bool) : Fin 1 × ℝ :=
  (0, if c then a j else b j)

/-- The pairs of ends of chords, in terms of the two numbered preimages of each double point. -/
theorem exists_sameParam_chordBranch_iff (a b : Fin k → ℝ) (P : Fin k → Prop) (p q : Fin 1 × ℝ) :
    (∃ j c, P j ∧ SameParam p (chordBranch a b j c) ∧ SameParam q (chordBranch a b j !c)) ↔
      ∃ j, P j ∧ IsChordPair a b j p.2 q.2 := by
  constructor
  · rintro ⟨j, c, hj, h1, h2⟩
    refine ⟨j, hj, ?_⟩
    cases c
    · exact Or.inr ⟨h1.2, h2.2⟩
    · exact Or.inl ⟨h1.2, h2.2⟩
  · rintro ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨j, true, hj, ⟨Subsingleton.elim _ _, h1⟩, ⟨Subsingleton.elim _ _, h2⟩⟩
    · exact ⟨j, false, hj, ⟨Subsingleton.elim _ _, h1⟩, ⟨Subsingleton.elim _ _, h2⟩⟩

/-- Distinct chord parameters give distinct preimages of double points. -/
theorem IsChordParams.chordBranch_injective {a b : Fin k → ℝ} (hab : IsChordParams a b)
    (j : Fin k) (c : Bool) (j' : Fin k) (c' : Bool)
    (h : SameParam (chordBranch a b j c) (chordBranch a b j' c')) : j = j' ∧ c = c' := by
  have h' : SamePt (chordBranch a b j c).2 (chordBranch a b j' c').2 := h.2
  cases c <;> cases c'
  · exact ⟨hab.2.1 j j' h', rfl⟩
  · exact absurd (SamePt.symm h') (hab.2.2 j' j)
  · exact absurd h' (hab.2.2 j j')
  · exact ⟨hab.1 j j' h', rfl⟩

/-- The parameters of the preimages of the double points of a singular knot are distinct points
of the circle. -/
theorem isChordParams_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : MarkedSingularLink I M 1 k) :
    IsChordParams (fun j => (K.branch j true).2) fun j => (K.branch j false).2 := by
  refine ⟨fun j j' h => ?_, fun j j' h => ?_, fun j j' h => ?_⟩
  · exact (K.branch_injective _ _ _ _ ((sameParam_iff_samePt _ _).2 h)).1
  · exact (K.branch_injective _ _ _ _ ((sameParam_iff_samePt _ _).2 h)).1
  · exact Bool.noConfusion (K.branch_injective _ _ _ _ ((sameParam_iff_samePt _ _).2 h)).2

/-! ### From curves to singular knots -/

/-- The singular knot in `ℝ³` parametrized by a singular closed curve with its double points at
the parameters `a j` and `b j`. -/
noncomputable def IsSingCurve.singularLink {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ}
    (h : IsSingCurve κ a b) (hab : IsChordParams a b) :
    MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k :=
  MarkedSingularLink.ofContDiff (fun _ => κ) (chordBranch a b) (fun _ => h.1) (fun _ => h.2.1)
    (fun p q => by
      rw [h.2.2.1, sameParam_iff_samePt]
      have := exists_sameParam_chordBranch_iff a b (fun _ => True) p q
      simp only [true_and] at this
      rw [this])
    hab.chordBranch_injective fun j => h.2.2.2 j

/-- The singular knot of a singular closed curve is parametrized by that curve. -/
@[simp] theorem IsSingCurve.singularLink_apply {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (h : IsSingCurve κ a b) (hab : IsChordParams a b) (i : Fin 1) (t : ℝ) :
    h.singularLink hab i t = κ t := rfl

/-- The preimages of the double points of the singular knot of a singular closed curve are the
chord parameters. -/
@[simp] theorem IsSingCurve.singularLink_branch {κ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {a b : Fin k → ℝ} (h : IsSingCurve κ a b) (hab : IsChordParams a b) :
    (h.singularLink hab).branch = chordBranch a b := rfl

/-! ### From a cube to the whole space -/

/-- A smooth odd function of the line with values in `[-η, η]` that takes the values `± η` at
`± 1` and vanishes only at `0`. -/
noncomputable def cornerSquash (η x : ℝ) : ℝ := 2 * η * x / (1 + x ^ 2)

/-- The squashing function vanishes at `0`. -/
theorem cornerSquash_zero (η : ℝ) : cornerSquash η 0 = 0 := by simp [cornerSquash]

/-- The squashing function takes the value `η` at `1`. -/
theorem cornerSquash_one (η : ℝ) : cornerSquash η 1 = η := by
  unfold cornerSquash
  norm_num

/-- The squashing function takes the value `-η` at `-1`. -/
theorem cornerSquash_neg_one (η : ℝ) : cornerSquash η (-1) = -η := by
  unfold cornerSquash
  norm_num
  ring

/-- The function `cornerSquash η` is smooth. -/
theorem contDiff_cornerSquash (η : ℝ) : ContDiff ℝ ∞ (cornerSquash η) := by
  unfold cornerSquash
  refine ContDiff.div (contDiff_const.mul contDiff_id) (contDiff_const.add (contDiff_id.pow 2))
    fun x => ?_
  positivity

/-- The values of `cornerSquash η` have absolute value at most `η`. -/
theorem abs_cornerSquash_le {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : |cornerSquash η x| ≤ η := by
  unfold cornerSquash
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos h1, div_le_iff₀ h1, abs_mul, abs_mul, abs_of_nonneg hη]
  have h2 : 2 * |x| ≤ 1 + x ^ 2 := by
    have := sq_nonneg (|x| - 1)
    have h3 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  norm_num
  nlinarith

/-- The function `cornerSquash η` with `η ≠ 0` vanishes only at `0`. -/
theorem cornerSquash_eq_zero_iff {η : ℝ} (hη : η ≠ 0) (x : ℝ) : cornerSquash η x = 0 ↔ x = 0 := by
  unfold cornerSquash
  have h1 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (mul_ne_zero two_ne_zero hη)
      · exact h'
    · exact absurd h h1
  · rintro rfl
    left
    simp

/-- The derivative of `cornerSquash η` at `0` is `2 η`. -/
theorem hasDerivAt_cornerSquash_zero (η : ℝ) : HasDerivAt (cornerSquash η) (2 * η) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * η * x) (2 * η) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * η)
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
  have h3 := h1.div h2 (by norm_num)
  have h4 : (2 * η * (1 + (0 : ℝ) ^ 2) - 2 * η * 0 * 0) / (1 + (0 : ℝ) ^ 2) ^ 2 = 2 * η := by
    norm_num
  rw [h4] at h3
  exact h3

/-- The separation velocity of an unfolding of curves reparametrized by `cornerSquash η` in every
coordinate is `2 η` times the original one. -/
theorem sepVel_comp_cornerSquash {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hX : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => X p.1 p.2) (a b : Fin k → ℝ) (η : ℝ)
    (u : Fin k → ℝ) (j : Fin k) :
    sepVel (fun u t => X (fun l => cornerSquash η (u l)) t) a b u j =
      (2 * η) • sepVel X a b (fun l => cornerSquash η (u l)) j := by
  have key : ∀ t : ℝ, deriv (fun s => X (fun l => cornerSquash η (Function.update u j s l)) t) 0 =
      (2 * η) • deriv (fun s => X (Function.update (fun l => cornerSquash η (u l)) j s) t) 0 := by
    intro t
    have h1 : ContDiff ℝ ∞
        fun s : ℝ => X (Function.update (fun l => cornerSquash η (u l)) j s) t := by
      have h2a : ContDiff ℝ ∞ (Function.update (fun l => cornerSquash η (u l)) j) :=
        contDiff_update ∞ _ j
      have h2 : ContDiff ℝ ∞
          fun s : ℝ => (Function.update (fun l => cornerSquash η (u l)) j s, t) :=
        h2a.prodMk contDiff_const
      exact hX.comp h2
    have h3 : HasDerivAt (fun s : ℝ => X (Function.update (fun l => cornerSquash η (u l)) j s) t)
        (deriv (fun s => X (Function.update (fun l => cornerSquash η (u l)) j s) t)
          (cornerSquash η 0))
        (cornerSquash η 0) := (h1.differentiable (by simp)).differentiableAt.hasDerivAt
    have h4 := h3.scomp 0 (hasDerivAt_cornerSquash_zero η)
    have h5 : (fun s : ℝ => X (fun l => cornerSquash η (Function.update u j s l)) t) =
        (fun s : ℝ => X (Function.update (fun l => cornerSquash η (u l)) j s) t) ∘
          cornerSquash η := by
      funext s
      simp only [Function.comp_apply]
      congr 1
      funext l
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl]
    rw [h5, h4.deriv, cornerSquash_zero]
  unfold sepVel
  rw [key (a j), key (b j), smul_sub]

/-- A positive unfolding of curves on a cube, reparametrized in every coordinate by a function
that squeezes the line into a smaller cube, unfolds the singular knot at its centre in the sense
of `Knot.MarkedSingularLink.IsUnfolding`, on the whole of `ℝ ^ k`. -/
theorem IsPosUnfOn.isUnfolding_cornerSquash {δ η : ℝ}
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} (h : IsPosUnfOn δ X a b)
    (hab : IsChordParams a b) (hη : 0 < η) (hηδ : η < δ) :
    ((h.isSingCurve (hη.trans hηδ)).singularLink hab).IsUnfolding
      fun u _ t => X (fun l => cornerSquash η (u l)) t := by
  have hmem : ∀ u : Fin k → ℝ, ∀ l, |cornerSquash η (u l)| < δ := fun u l =>
    (abs_cornerSquash_le hη.le _).trans_lt hηδ
  have hsm : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => X (fun l => cornerSquash η (p.1 l)) p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ => ((fun l => cornerSquash η (p.1 l)), p.2) :=
      (contDiff_pi.2 fun l => (contDiff_cornerSquash η).comp
        ((contDiff_apply ℝ ℝ l).comp contDiff_fst)).prodMk contDiff_snd
    exact h.1.comp h1
  refine MarkedSingularLink.isUnfolding_of_contDiff _ _ (fun _ => hsm) (fun _ t => ?_)
    (fun u _ t => (h.2.2 _ (hmem u)).1 t) (fun u p q => ?_) fun u j hu => ?_
  · simp [cornerSquash_zero]
    rfl
  · rw [(h.2.2 _ (hmem u)).2.1, sameParam_iff_samePt, IsSingCurve.singularLink_branch,
      exists_sameParam_chordBranch_iff a b (fun j => u j = 0) p q]
    simp only [cornerSquash_eq_zero_iff hη.ne']
  · have hu' : cornerSquash η (u j) = 0 := by rw [hu, cornerSquash_zero]
    have hpos := (h.2.2 _ (hmem u)).2.2 j hu'
    have hsep := sepVel_comp_cornerSquash h.1 a b η u j
    unfold sepVel at hsep
    simp only [IsSingCurve.singularLink_branch, chordBranch, if_true, Bool.false_eq_true,
      if_false]
    rw [hsep]
    refine linearIndependent_of_tripleProduct_ne_zero ?_
    rw [tripleProduct_smul_right]
    exact (mul_pos (by linarith) hpos).ne'

/-- **Order in the sense of curves.** If `v` is a Vassiliev invariant of knots in `ℝ³` of order
at most `d`, then the alternating sums of `curveVal v` over the corners of every positive
unfolding of curves with more than `d` double points vanish. -/
theorem hasOrderLE_curveVal [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) : HasOrderLE d (curveVal v) := by
  intro k a b X δ η hdk hab hX hη hηδ
  have hF := hX.isUnfolding_cornerSquash hab hη hηδ
  have h0 := hv.2 k _ _ hdk hF.isUnsignedResolution
  unfold cornerSum
  rw [← h0]
  refine Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  have h1 : X (cubeCorner η ε) =
      (hF.link (fun j => if ε j then 1 else -1) (MarkedSingularLink.IsUnfolding.corner_ne_zero ε)) 0
        := by
    funext t
    rw [MarkedSingularLink.IsUnfolding.link_apply]
    congr 1
    funext j
    by_cases hε : ε j = true
    · simp [cubeCorner, hε, cornerSquash_one]
    · simp [cubeCorner, hε, cornerSquash_neg_one]
  rw [h1, curveVal_link]

/-! ### From unfoldings of singular knots to unfoldings of curves -/

/-- A curve in a normed space whose differential does not vanish at `t` has nonzero derivative
at `t`. -/
theorem deriv_ne_zero_of_mfderiv_ne_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → F} {t : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t ≠ 0) : deriv γ t ≠ 0 := by
  rw [← velocity_eq_deriv]
  exact fun h0 => h ((velocity_eq_zero_iff γ t).1 h0)

/-- **Unfoldings of singular knots as unfoldings of curves.** Let the family of curves `F` unfold
the singular knot `K` in `ℝ³`, and suppose that wherever `u j = 0` the velocities of the two
branches of `F u` through the `j`-th double point and the velocity at which the first branch
leaves the second one as `u j` grows form a positively oriented basis. Then the curves `F u` form
a positive unfolding on every cube, with the double points at the parameters of the two
preimages of each double point of `K`. -/
theorem isPosUnfOn_of_isUnfolding
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
    {F : (Fin k → ℝ) → Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : K.IsUnfolding F)
    (hpos : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j true).1) (K.branch j true).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j false).1) (K.branch j false).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
        velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0))
    (δ : ℝ) :
    IsPosUnfOn δ (fun u t => F u 0 t) (fun j => (K.branch j true).2)
      (fun j => (K.branch j false).2) := by
  refine ⟨?_, fun u t => hF.periodic u 0 t,
    fun u _ => ⟨fun t => ?_, fun s t => ?_, fun j hu => ?_⟩⟩
  · have h1 := hF.contMDiff_uncurry 0
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    exact contMDiff_iff_contDiff.1 h1
  · exact deriv_ne_zero_of_mfderiv_ne_zero (hF.mfderiv_ne_zero u 0 t)
  · have h1 := hF.eq_iff u (0, s) (0, t)
    simp only at h1
    rw [h1, sameParam_iff_samePt]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨j, c, hj, h2, h3⟩
      refine ⟨j, hj, ?_⟩
      cases c
      · exact Or.inr ⟨h2.2, h3.2⟩
      · exact Or.inl ⟨h2.2, h3.2⟩
    · rintro ⟨j, hj, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ⟨j, true, hj, ⟨Subsingleton.elim _ _, h2⟩, ⟨Subsingleton.elim _ _, h3⟩⟩
      · exact ⟨j, false, hj, ⟨Subsingleton.elim _ _, h2⟩, ⟨Subsingleton.elim _ _, h3⟩⟩
  · have h1 := hpos u j hu
    have e1 : (K.branch j true).1 = 0 := Subsingleton.elim _ _
    have e2 : (K.branch j false).1 = 0 := Subsingleton.elim _ _
    rw [e1, e2] at h1
    simp only [velocity_eq_deriv] at h1
    exact h1

/-- The alternating sum of a function `v` of knots over a positive resolution is the alternating
sum of `curveVal v` over the corners `(± 1, …, ± 1)` of a family of curves with these knots at
its corners. -/
theorem sum_eq_cornerSum_curveVal [AddCommGroup A]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {X : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} (hX : ∀ ε, X (cubeCorner 1 ε) = T ε 0) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      cornerSum (curveVal v) X 1 := by
  unfold cornerSum
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [hX ε, curveVal_link]

end Vassiliev
