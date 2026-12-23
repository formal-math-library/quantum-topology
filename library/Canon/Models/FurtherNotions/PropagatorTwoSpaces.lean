/-
A propagator on two copies of three-space.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm

/-!
# A propagator on two copies of three-space

The disjoint union of two copies of three-space is a model for the tests of propagators in which two
points need not lie in a common chart and the complement of the point at infinity is not connected.
The point at infinity lies in the first copy, at the origin of the inverted coordinates.  From a
point of the first copy the points of the second lie beyond infinity.  A constant frame on the
second copy may be positive or not, and the form may be changed at a single pair of points.

## Main results

* `Manifold.PropagatorSanity.TwoSpaces.isStandardAtInfinity_frame_iff`: a constant frame on the
  second copy is allowed exactly when it is positive.
* `Manifold.PropagatorSanity.TwoSpaces.isPropagator_form_iff`: the form is a propagator exactly when
  it is not changed at the pair.
* `Manifold.PropagatorSanity.TwoSpaces.isPropagator_framedForm`: for a constant frame on the second
  copy the directions there are measured in the frame.
-/

noncomputable section

namespace Manifold.PropagatorSanity.TwoSpaces

open Set Module
open scoped Manifold ContDiff RealInnerProductSpace

/-- The two copies of three-space in their disjoint union.  The coordinates of the first are
inverted, with the point at infinity at the origin; those of the second are the usual ones, in which
the origin is a point like any other. -/
def side : Bool → E → E ⊕ E
  | false => Sum.inl
  | true => Sum.inr

theorem hasMFDerivAt_side (s : Bool) (x : E) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (side s) x (ContinuousLinearMap.id ℝ E) := by
  cases s
  exacts [hasMFDerivAt_inl (p := Sum.inl x), hasMFDerivAt_inr (p := Sum.inl x)]

theorem extChartAt_side_symm (s : Bool) (a z : E) :
    (extChartAt (𝓡 3) (side s a)).symm z = side s z := by
  cases s
  exacts [(congrFun (extChartAt_inl_symm (M' := E) a) z).trans
      (congrArg Sum.inl (extChartAt_symm_flat a z)),
    (congrFun (extChartAt_inr_symm (M := E) a) z).trans
      (congrArg Sum.inr (extChartAt_symm_flat a z))]

theorem extChartAt_side (s : Bool) (a z : E) : extChartAt (𝓡 3) (side s a) (side s z) = z := by
  cases s
  · exact (congrFun (extChartAt_inl_comp_inl (M' := E) a) z).trans (by simp [chartAt_self_eq])
  · exact (congrFun (extChartAt_inr_comp_inr (M := E) a) z).trans (by simp [chartAt_self_eq])

/-- A form on pairs of points of the two copies, in coordinates. -/
theorem formInChartB_side (s t : Bool) (a b : E)
    (η : (p : (E ⊕ E) × (E ⊕ E)) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    formInChartB ((𝓡 3).prod (𝓡 3)) (side s a, side t b) η =
      fun z : E × E => (show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from η (side s z.1, side t z.2)) := by
  funext z
  have hz : ∀ c : E × E, (extChartAt ((𝓡 3).prod (𝓡 3)) (side s a, side t b)).symm c =
      (side s c.1, side t c.2) := fun c => by
    rw [extChartAt_prod]
    exact Prod.ext (extChartAt_side_symm s a c.1) (extChartAt_side_symm t b c.2)
  unfold formInChartB
  rw [hz]
  have hc : tangentCoordChange ((𝓡 3).prod (𝓡 3)) (side s a, side t b) (side s z.1, side t z.2)
      (side s z.1, side t z.2) = ContinuousLinearMap.id ℝ (E × E) := by
    rw [tangentCoordChange_def]
    have h : (extChartAt ((𝓡 3).prod (𝓡 3)) (side s z.1, side t z.2)) ∘
        (extChartAt ((𝓡 3).prod (𝓡 3)) (side s a, side t b)).symm = (id : E × E → E × E) := by
      funext c
      rw [Function.comp_apply, hz, extChartAt_prod]
      exact Prod.ext (extChartAt_side s z.1 c.1) (extChartAt_side t z.2 c.2)
    rw [h, show Set.range ((𝓡 3).prod (𝓡 3)) = univ by simp [modelWithCornersSelf_coe],
      fderivWithin_univ, fderiv_id]
  rw [hc]
  ext v
  rfl

/-- The direction from a point of one copy to a point of one copy: the first copy has its point at
infinity at the origin, and from its points those of the second copy lie beyond infinity. -/
def direction : Bool → Bool → E × E → E
  | false, false => gap
  | false, true => fun p => -p.1
  | true, false => fun p => p.2
  | true, true => displacement

/-- The pairs of distinct points other than the point at infinity, which is the origin of the first
copy: the second copy has none. -/
def pairs (s t : Bool) : Set (E × E) :=
  {p | side s p.1 ≠ side t p.2 ∧ side s p.1 ≠ Sum.inl 0 ∧ side t p.2 ≠ Sum.inl 0}

theorem contDiffAt_direction {s t : Bool} {p : E × E} (h : p ∈ pairs s t) :
    ContDiffAt ℝ ∞ (direction s t) p := by
  obtain ⟨-, h₁, h₂⟩ := h
  cases s <;> cases t
  · exact contDiffAt_gap (fun h => h₁ (congrArg Sum.inl h)) (fun h => h₂ (congrArg Sum.inl h))
  · exact contDiffAt_fst.neg
  · exact contDiffAt_snd
  · exact contDiff_displacement.contDiffAt

theorem direction_ne_zero {s t : Bool} {p : E × E} (h : p ∈ pairs s t) : direction s t p ≠ 0 := by
  obtain ⟨h, h₁, h₂⟩ := h
  cases s <;> cases t
  · exact gap_ne_zero fun h' => h (congrArg Sum.inl h')
  · exact neg_ne_zero.2 fun h => h₁ (congrArg Sum.inl h)
  · exact fun h => h₂ (congrArg Sum.inl h)
  · exact sub_ne_zero.2 fun h' => h (congrArg Sum.inr h'.symm)

theorem direction_swap (s t : Bool) (p : E × E) : direction t s p.swap = -direction s t p := by
  cases s <;> cases t
  · exact (neg_sub _ _).symm
  · exact (neg_neg _).symm
  · rfl
  · exact (neg_sub _ _).symm

/-- The pull-back of the solid angle by a smooth map is closed where the map does not vanish. -/
theorem extDeriv_pullSolid {G : E × E → E} {p : E × E} (hG : ContDiffAt ℝ ∞ G p) (h : G p ≠ 0) :
    _root_.extDeriv (pullSolid G) p = 0 := by
  show _root_.extDeriv (fun x => (solidAngleForm (G x)).compContinuousLinearMap
    (fderiv ℝ G x)) p = 0
  rw [_root_.extDeriv_pullback (SolidAngle.differentiableAt_solidAngleForm _ h)
    (hG.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)) (by simp), SolidAngle.extDeriv_eq_zero _ h]
  ext v
  simp

/-- The pull-back of the solid angle changes sign with the map, under the exchange of the points. -/
theorem pullSolid_swap {G G' : E × E → E} (h : ∀ p : E × E, G' p.swap = -G p) {x y : E}
    (hG : DifferentiableAt ℝ G (x, y)) (a b a' b' : E) :
    pullSolid G' (y, x) ![(b, a), (b', a')] = -pullSolid G (x, y) ![(a, b), (a', b')] := by
  let σ : E × E →L[ℝ] E × E := (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E)
  have h' : G' = fun p => -G (σ p) := funext fun p => h p.swap
  have hd : fderiv ℝ G' (y, x) = -(fderiv ℝ G (x, y)).comp σ := by
    rw [h']
    exact ((show HasFDerivAt G (fderiv ℝ G (x, y)) (σ (y, x)) from hG.hasFDerivAt).comp (y, x)
      σ.hasFDerivAt).neg.fderiv
  have e : ∀ (L : E × E →L[ℝ] E) (c d : E × E), ⇑L ∘ ![c, d] = ![L c, L d] := fun L c d => by
    ext i : 1; fin_cases i <;> rfl
  simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply, e, hd]
  rw [show G' (y, x) = -G (x, y) from h (x, y)]
  exact SolidAngle.apply_neg _ _ _

/-- A point of the first copy away from the point at infinity. -/
def far : E := (2 : ℝ) • EuclideanSpace.single 0 1

open Classical in
/-- The number `c` at one pair of points, one in each copy, and its exchange; one elsewhere. -/
def weight (c : ℝ) : Bool → Bool → E × E → ℝ
  | false, true => fun p => if p = (far, 0) then c else 1
  | true, false => fun p => if p.swap = (far, 0) then c else 1
  | _, _ => fun _ => 1

/-- The pull-back of the solid angle by the direction, multiplied by `c` at one pair of points and
its exchange. -/
def form (c : ℝ) (p : (E ⊕ E) × (E ⊕ E)) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  let q : E × E := (p.1.elim id id, p.2.elim id id)
  show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from
    weight c p.1.isRight p.2.isRight q • pullSolid (direction p.1.isRight p.2.isRight) q

theorem form_side (c : ℝ) (s t : Bool) (x y : E) :
    (form c (side s x, side t y) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ) =
      weight c s t (x, y) • pullSolid (direction s t) (x, y) := by
  cases s <;> cases t <;> rfl

theorem weight_swap (c : ℝ) (s t : Bool) (p : E × E) : weight c t s p.swap = weight c s t p := by
  cases s <;> cases t <;> simp [weight]

theorem weight_eq_one_or (c : ℝ) (s t : Bool) (p : E × E) :
    weight c s t p = 1 ∨ weight c s t p = c ∧ (s = false ∧ t = true ∧ p = (far, 0) ∨
      s = true ∧ t = false ∧ p = (0, far)) := by
  cases s <;> cases t
  · exact Or.inl rfl
  · by_cases h : p = (far, 0)
    · exact Or.inr ⟨if_pos h, Or.inl ⟨rfl, rfl, h⟩⟩
    · exact Or.inl (if_neg h)
  · by_cases h : p.swap = (far, 0)
    · exact Or.inr ⟨if_pos h, Or.inr ⟨rfl, rfl, by rw [← p.swap_swap, h]; rfl⟩⟩
    · exact Or.inl (if_neg h)
  · exact Or.inl rfl

/-- The factor is one near every pair, but perhaps at the pair. -/
theorem eventually_weight_eq_one (c : ℝ) (s t : Bool) (p : E × E) :
    ∀ᶠ q in nhdsWithin p {p}ᶜ, weight c s t q = 1 := by
  have h : ∀ a : E × E, ∀ᶠ q in nhdsWithin p {p}ᶜ, q ≠ a := fun a => by
    rcases eq_or_ne p a with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  filter_upwards [h (far, 0), h (0, far)] with q h₁ h₂
  rcases weight_eq_one_or c s t q with h | ⟨-, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
  exacts [h, absurd h h₁, absurd h h₂]

/-- The direction has a nonzero pull-back of the solid angle at the exceptional pair. -/
theorem pullSolid_far_ne_zero : pullSolid (direction false true) (far, 0) ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun h ![(EuclideanSpace.single 1 1, 0), (EuclideanSpace.single 2 1, 0)]
  have hd : fderiv ℝ (direction false true) (far, 0) = -ContinuousLinearMap.fst ℝ E E :=
    (-ContinuousLinearMap.fst ℝ E E).fderiv
  have e : ∀ (L : E × E →L[ℝ] E) (c d : E × E), ⇑L ∘ ![c, d] = ![L c, L d] := fun L c d => by
    ext i : 1; fin_cases i <;> rfl
  rw [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply, e, hd] at h'
  replace h' : solidAngleForm (-far)
    ![-EuclideanSpace.single 1 1, -EuclideanSpace.single 2 1] = 0 := h'
  rw [SolidAngle.apply_neg, neg_eq_zero, SolidAngle.apply_eq_det] at h'
  simp [far, Matrix.det_fin_three, norm_smul, Real.pi_ne_zero] at h'

/-- The same at the exchanged pair. -/
theorem pullSolid_far_swap_ne_zero : pullSolid (direction true false) (0, far) ≠ 0 := by
  refine fun h => pullSolid_far_ne_zero ?_
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i : 1; fin_cases i <;> rfl⟩
  have h' := pullSolid_swap (direction_swap false true) (x := far) (y := 0)
    differentiableAt_fst.neg a.1 a.2 b.1 b.2
  rw [h] at h'
  exact neg_eq_zero.1 h'.symm

/-- The form is discontinuous at a pair whose factor is not one. -/
theorem weight_eq_one_of_continuousAt {c : ℝ} {s t : Bool} {p : E × E} (hp : p ∈ pairs s t)
    (h : ContinuousAt (fun q => weight c s t q • pullSolid (direction s t) q) p) :
    weight c s t p = 1 := by
  have h₁ := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
  have h₂ : Filter.Tendsto (fun q => weight c s t q • pullSolid (direction s t) q)
      (nhdsWithin p {p}ᶜ) (nhds (pullSolid (direction s t) p)) := by
    refine ((contDiffAt_pullSolid (contDiffAt_direction hp)
      (direction_ne_zero hp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [eventually_weight_eq_one c s t p] with q hq
    rw [hq, one_smul]
  have h₃ := (tendsto_nhds_unique h₁ h₂).trans (one_smul ℝ _).symm
  rcases weight_eq_one_or c s t p with h | ⟨-, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  exacts [h, smul_left_injective ℝ pullSolid_far_ne_zero h₃,
    smul_left_injective ℝ pullSolid_far_swap_ne_zero h₃]

theorem exists_side (p : (E ⊕ E) × (E ⊕ E)) : ∃ s t x y, p = (side s x, side t y) := by
  obtain ⟨x | x, y | y⟩ := p
  exacts [⟨false, false, x, y, rfl⟩, ⟨false, true, x, y, rfl⟩, ⟨true, false, x, y, rfl⟩,
    ⟨true, true, x, y, rfl⟩]

/-- The form is closed where it is smooth, and its derivative is zero by convention elsewhere. -/
theorem closed_form (c : ℝ) {p : (E ⊕ E) × (E ⊕ E)} (h : p.1 ≠ p.2) (h₁ : p.1 ≠ Sum.inl 0)
    (h₂ : p.2 ≠ Sum.inl 0) : extDeriv ((𝓡 3).prod (𝓡 3)) (form c) p = 0 := by
  obtain ⟨s, t, x, y, rfl⟩ := exists_side p
  have hp : (x, y) ∈ pairs s t := ⟨h, h₁, h₂⟩
  unfold extDeriv
  rw [formInChartB_side]
  simp only [form_side]
  have hr : Set.range ((𝓡 3).prod (𝓡 3)) = univ := by simp [modelWithCornersSelf_coe]
  have he : extChartAt ((𝓡 3).prod (𝓡 3)) (side s x, side t y) (side s x, side t y) = (x, y) := by
    rw [extChartAt_prod]
    exact Prod.ext (extChartAt_side s x x) (extChartAt_side t y y)
  rw [hr, he, extDerivWithin_univ]
  show _root_.extDeriv (fun q => weight c s t q • pullSolid (direction s t) q) (x, y) = 0
  by_cases hw : weight c s t (x, y) = 1
  · have hev : (fun q => weight c s t q • pullSolid (direction s t) q) =ᶠ[nhds (x, y)]
        pullSolid (direction s t) := by
      filter_upwards [eventually_nhdsWithin_iff.1 (eventually_weight_eq_one c s t (x, y))] with q hq
      rcases eq_or_ne q (x, y) with rfl | hq'
      exacts [by rw [hw, one_smul], by rw [hq hq', one_smul]]
    rw [_root_.extDeriv, hev.fderiv_eq]
    exact extDeriv_pullSolid (contDiffAt_direction hp) (direction_ne_zero hp)
  · rw [_root_.extDeriv, fderiv_zero_of_not_differentiableAt fun hd =>
      hw (weight_eq_one_of_continuousAt hp hd.continuousAt)]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem antisymm_form (c : ℝ) {x y : E ⊕ E} (h : x ≠ y) (h₁ : x ≠ Sum.inl 0) (h₂ : y ≠ Sum.inl 0)
    (a b a' b' : E) :
    form c (y, x) ![(b, a), (b', a')] = -form c (x, y) ![(a, b), (a', b')] := by
  obtain ⟨s, t, u, v, hp⟩ := exists_side (x, y)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hG := (contDiffAt_direction (s := s) (t := t) (p := (u, v)) ⟨h, h₁, h₂⟩).differentiableAt
    (by simp)
  have h' := pullSolid_swap (direction_swap s t) hG a b a' b'
  have hw : weight c t s (v, u) = weight c s t (u, v) := weight_swap c s t (u, v)
  refine (DFunLike.congr_fun (form_side c t s v u) ![(b, a), (b', a')]).trans
    (Eq.trans ?_ (congrArg Neg.neg (DFunLike.congr_fun (form_side c s t u v)
      ![(a, b), (a', b')])).symm)
  show weight c t s (v, u) * pullSolid (direction t s) (v, u) ![(b, a), (b', a')] =
    -(weight c s t (u, v) * pullSolid (direction s t) (u, v) ![(a, b), (a', b')])
  rw [h', hw, mul_neg]

/-- The boundary conditions look at a form on pairs of points of the two copies in coordinates. -/
theorem hasBoundaryValue_side {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {η : (p : (E ⊕ E) × (E ⊕ E)) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (p : E × E) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {s t : Bool} {Q' : P → (E ⊕ E) × (E ⊕ E)} {Q : P → E × E} {dom dom' : Set P}
    {depth : Fin k → P →L[ℝ] ℝ} {G G' : P → E} (h : HasBoundaryValue η₀ Q dom depth G)
    (hsub : dom' ⊆ dom) (hQ : Differentiable ℝ Q)
    (hQ' : ∀ q, Q' q = (side s (Q q).1, side t (Q q).2))
    (hη : ∀ q ∈ dom', (∀ i, 0 < depth i q) →
      (η (side s (Q q).1, side t (Q q).2) : (E × E) [⋀^Fin 2]→L[ℝ] ℝ) = η₀ (Q q))
    (hG : ∀ i, ∀ q ∈ dom', depth i q = 0 → G' =ᶠ[nhds q] G) :
    HasBoundaryValue η Q' dom' depth G' := by
  obtain ⟨F, hF, hFη, hFb⟩ := h
  refine ⟨F, hF.mono hsub, fun q hq hpos => ?_, fun i q hq h0 a b ha hb => ?_⟩
  · have h₁ := (hasMFDerivAt_side s (Q q).1).comp q (hQ q).hasFDerivAt.fst.hasMFDerivAt
    have h₂ := (hasMFDerivAt_side t (Q q).2).comp q (hQ q).hasFDerivAt.snd.hasMFDerivAt
    obtain rfl : Q' = fun q => (side s (Q q).1, side t (Q q).2) := funext hQ'
    have h₄ : (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q : P →L[ℝ] E × E) =
        mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) (fun q => (side s (Q q).1, side t (Q q).2)) q := by
      refine (mfderiv_pair (hQ q)).trans (Eq.trans ?_ (h₁.prodMk h₂).mfderiv.symm)
      rfl
    exact (hFη q (hsub hq) hpos).trans (congrArg₂ (fun (f : (E × E) [⋀^Fin 2]→L[ℝ] ℝ)
      (L : P →L[ℝ] E × E) => f.compContinuousLinearMap L) (hη q hq hpos).symm h₄)
  · rw [hFb i q (hsub hq) h0 a b ha hb, (hG i q hq h0).fderiv_eq, (hG i q hq h0).self_of_nhds]

/-- A boundary value of the pull-back of the solid angle by the direction is one of the form. -/
theorem hasBoundaryValue_form {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {c : ℝ} {s t : Bool} {Q' : P → (E ⊕ E) × (E ⊕ E)} {Q : P → E × E} {dom dom' : Set P}
    {depth : Fin k → P →L[ℝ] ℝ} {G G' : P → E}
    (h : HasBoundaryValue (pullSolid (direction s t)) Q dom depth G) (hsub : dom' ⊆ dom)
    (hQ : Differentiable ℝ Q) (hQ' : ∀ q, Q' q = (side s (Q q).1, side t (Q q).2))
    (hw : ∀ q ∈ dom', (∀ i, 0 < depth i q) → weight c s t (Q q) = 1)
    (hG : ∀ i, ∀ q ∈ dom', depth i q = 0 → G' =ᶠ[nhds q] G) :
    HasBoundaryValue (form c) Q' dom' depth G' :=
  hasBoundaryValue_side h hsub hQ hQ' (fun q hq hpos => (form_side c s t (Q q).1 (Q q).2).trans
    ((congrArg (· • _) (hw q hq hpos)).trans (one_smul ℝ _))) hG

/-- Two copies of three-space, the first oriented so that the inversion preserves orientation. -/
def orientation : Orientation (𝓡 3) (E ⊕ E) := invertedOrientation.sum (Orientation.euclidean 3)

/-- The frame of translations on the first copy of three-space, a constant frame on the second. -/
def frame (g : E ≃ₗ[ℝ] E) : (p : E ⊕ E) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p
  | .inl x => translations x
  | .inr _ => g

/-- A boundary value from a smooth map to the directions, of which the direction is a multiple. -/
theorem hasBoundaryValue_pullSolid {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
    {Q : P → E × E} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G₀ : E × E → E} {D : P → E}
    {c : P → ℝ} (hQ : Differentiable ℝ Q) (hG₀ : Differentiable ℝ G₀) (hD : ContDiff ℝ ∞ D)
    (hD0 : ∀ q ∈ dom, D q ≠ 0) (hc : Differentiable ℝ c)
    (hin : ∀ q ∈ dom, (∀ i, 0 < depth i q) → 0 < c q) (h : ∀ q, G₀ (Q q) = c q • D q) :
    HasBoundaryValue (pullSolid G₀) Q dom depth D := by
  refine ⟨pullSolid D, fun q hq => (contDiffAt_pullSolid hD.contDiffAt (hD0 q hq)).contDiffWithinAt,
    fun q hq hpos => ?_, fun i q _ _ a b _ _ => ?_⟩
  · rw [mfderiv_pair (hQ q), ← pullSolid_smul (hD.differentiable (by simp) q) (hc q)
      (hin q hq hpos), ← funext h]
    unfold pullSolid
    rw [show fderiv ℝ (fun q => G₀ (Q q)) q = _ from
      ((hG₀ (Q q)).hasFDerivAt.comp q (hQ q).hasFDerivAt).fderiv]
    rfl
  · simp only [pullSolid, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext j : 1
    fin_cases j <;> rfl

theorem hasInfinityValue_form (c : ℝ) : HasInfinityValue (form c) (Sum.inl : E → E ⊕ E) 1 :=
  hasBoundaryValue_form (s := false) (t := false) hasInfinityValue_gaussForm Subset.rfl
    (by simp only [id]; fun_prop) (fun _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ _ => Filter.EventuallyEq.rfl

theorem hasFasterInfinityValue_form (c : ℝ) :
    HasFasterInfinityValue (form c) (Sum.inl : E → E ⊕ E) 1 :=
  hasBoundaryValue_form (s := false) (t := false) hasFasterInfinityValue_gaussForm Subset.rfl
    (by simp only [id]; fun_prop) (fun _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ _ => Filter.EventuallyEq.rfl

theorem hasFirstInfinityValue_form (c : ℝ) (x₀ : E ⊕ E) :
    HasFirstInfinityValue (form c) (Sum.inl : E → E ⊕ E) 1 x₀ := by
  rcases x₀ with a | a
  · refine hasBoundaryValue_form (s := false) (t := false) (hasFirstInfinityValue_gaussForm a) ?_
      (by simp only [id, extChartAt_symm_flat]; fun_prop) (fun q => ?_) (fun _ _ _ => rfl)
      fun _ _ _ _ => Filter.EventuallyEq.rfl
    · rintro q ⟨hs, hα, hr, -, hz, hne⟩
      rw [show (extChartAt (𝓡 3) (Sum.inl a : E ⊕ E)).symm q.2.2 = Sum.inl q.2.2 from
        extChartAt_side_symm false a q.2.2] at hz hne
      refine ⟨hs, hα, hr, by simp [chartAt_self_eq], ?_, ?_⟩
      · rw [extChartAt_symm_flat]
        exact fun h => hz (congrArg Sum.inl h)
      · rw [extChartAt_symm_flat]
        exact fun h => hne (congrArg Sum.inl h)
    · rw [extChartAt_symm_flat]
      exact Prod.ext rfl (extChartAt_side_symm false a q.2.2)
  · have h : HasBoundaryValue (pullSolid (direction false true))
        (fun q : ℝ × E × E => (q.1 • q.2.1, q.2.2)) {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0}
        (firstDepth _) fun q => -q.2.1 :=
      hasBoundaryValue_pullSolid (c := fun q => q.1) (by fun_prop) differentiable_fst.neg
        (contDiff_fst.comp contDiff_snd).neg (fun q hq => neg_ne_zero.2 hq.2) differentiable_fst
        (fun q _ hpos => hpos 0) fun q => (smul_neg q.1 q.2.1).symm
    refine hasBoundaryValue_form (s := false) (t := true) h (fun q hq => ⟨hq.1, hq.2.1⟩)
      (by fun_prop) (fun q => Prod.ext rfl (extChartAt_side_symm true a q.2.2)) (fun q hq _ => ?_)
      fun _ _ _ _ => Filter.EventuallyEq.rfl
    refine if_neg fun h => ?_
    have h' := hq.2.2.1
    rw [(Prod.mk.inj h).1] at h'
    norm_num [far, norm_smul] at h'

theorem hasDiagonalValue_form (c : ℝ) (x₀ : E ⊕ E) :
    HasDiagonalValue (form c) (Sum.inl : E → E ⊕ E) (frame (LinearEquiv.refl ℝ E)) x₀ := by
  rcases x₀ with a | a
  · have hs : ∀ z : E, (extChartAt (𝓡 3) (Sum.inl a : E ⊕ E)).symm z = Sum.inl z :=
      extChartAt_side_symm false a
    refine hasBoundaryValue_form (s := false) (t := false) (hasDiagonalValue_gaussForm a) ?_
      (by simp only [extChartAt_symm_flat, polarMap]; fun_prop) (fun q => ?_) (fun _ _ _ => rfl)
      fun _ q _ _ => Filter.Eventually.of_forall fun x => ?_
    · rintro q ⟨⟨-, -, ht, hu⟩, hz, hzu⟩
      rw [hs] at hz hzu
      refine ⟨⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq], ht, hu⟩, ?_, ?_⟩
      · rw [extChartAt_symm_flat]
        exact fun h => hz (congrArg Sum.inl h)
      · rw [extChartAt_symm_flat]
        exact fun h => hzu (congrArg Sum.inl h)
    · rw [extChartAt_symm_flat, extChartAt_symm_flat]
      exact Prod.ext (hs _) (hs _)
    · simp only [framedDirection]
      rw [hs, extChartAt_symm_flat]
      exact congrArg _ (DFunLike.congr_fun (tangentCoordChange_inl (M' := E) a x.1 x.1) _)
  · have hs : ∀ z : E, (extChartAt (𝓡 3) (Sum.inr a : E ⊕ E)).symm z = Sum.inr z :=
      extChartAt_side_symm true a
    have h : HasBoundaryValue (pullSolid (direction true true)) polarMap
        {q : E × ℝ × E | 0 ≤ q.2.1 ∧ q.2.2 ≠ 0}
        (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ E).comp
          (ContinuousLinearMap.snd ℝ E (ℝ × E))) fun q => q.2.2 :=
      hasBoundaryValue_pullSolid (c := fun q => q.2.1) (by unfold polarMap; fun_prop)
        (contDiff_displacement.differentiable (by simp)) (contDiff_snd.comp contDiff_snd)
        (fun q hq => hq.2) (by fun_prop) (fun q _ hpos => hpos 0)
        fun q => by simp [direction, displacement, polarMap]
    refine hasBoundaryValue_form (s := true) (t := true) h (fun q hq => ⟨hq.1.2.2.1, hq.1.2.2.2⟩)
      (by unfold polarMap; fun_prop) (fun q => Prod.ext (hs _) (hs _)) (fun _ _ _ => rfl)
      fun _ q _ _ => Filter.Eventually.of_forall fun x => ?_
    simp only [framedDirection]
    rw [hs]
    refine (DFunLike.congr_fun (tangentCoordChange_inr (M := E) a x.1 x.1) x.2.2).trans ?_
    rw [tangentCoordChange_modelSpace_eq_id]
    rfl

theorem isEndParametrisation_inl : IsEndParametrisation orientation (Sum.inl : E → E ⊕ E) :=
  ⟨fun w => isLocalDiffeomorphAt_inl _, Sum.inl_injective.injOn, fun w _ => by
    refine ⟨LinearEquiv.refl ℝ E, fun v => by rw [mfderiv_sumInl (p := Sum.inl w)]; rfl, ?_⟩
    exact (Orientation.reindex_finCongr_map_refl (E := E) _ _).trans
      (neg_neg ((Orientation.euclidean 3).toFun w)).symm⟩

theorem isLocalFrameOn_frame (g : E ≃ₗ[ℝ] E) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => frame g p (EuclideanSpace.single i 1)) {(Sum.inl 0 : E ⊕ E)}ᶜ := by
  have hb : ∀ p : E ⊕ E, (fun i => frame g p (EuclideanSpace.single i 1)) =
      ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (frame g p)) := fun p => by
    funext i
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i p hp => ?_⟩
  · show LinearIndependent ℝ fun i => frame g p (EuclideanSpace.single i 1)
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (frame g p)).linearIndependent
  · show ⊤ ≤ Submodule.span ℝ (Set.range fun i => frame g p (EuclideanSpace.single i 1))
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (frame g p)).span_eq.ge
  · refine ContMDiffAt.contMDiffWithinAt ?_
    rw [Bundle.contMDiffAt_section]
    rcases p with x | x
    · have hx : x ≠ 0 := fun h => hp (by rw [h]; rfl)
      have h := contMDiffAt_translations hx (EuclideanSpace.single i 1)
      rw [Bundle.contMDiffAt_section] at h
      refine contMDiffAt_sum_inl_iff.2 (h.congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun y => ?_))
      simp only [Function.comp_apply, TangentBundle.trivializationAt_apply]
      exact DFunLike.congr_fun (tangentCoordChange_inl (M' := E) y x y) _
    · refine contMDiffAt_sum_inr_iff.2 ((contMDiffAt_const (c := g (EuclideanSpace.single i 1)))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_))
      simp only [Function.comp_apply, TangentBundle.trivializationAt_apply]
      refine (DFunLike.congr_fun (tangentCoordChange_inr (M := E) y x y) _).trans ?_
      rw [tangentCoordChange_modelSpace_eq_id]
      rfl

/-- The frame is standard exactly if it is positive on the second copy. -/
theorem isStandardAtInfinity_frame_iff (g : E ≃ₗ[ℝ] E) :
    IsStandardAtInfinity orientation (Sum.inl : E → E ⊕ E) 1 (frame g) ↔
      0 < LinearMap.det (g : E →ₗ[ℝ] E) := by
  have hdet : _root_.Orientation.map (Fin (finrank ℝ E)) g ((Orientation.euclidean 3).toFun 0) =
      (Orientation.euclidean 3).toFun 0 ↔ 0 < LinearMap.det (g : E →ₗ[ℝ] E) :=
    _root_.Orientation.map_eq_iff_det_pos _ g (by simp)
  refine ⟨fun h => hdet.1 (h.2.2.2.2.1 (Sum.inr 0) Sum.inr_ne_inl), fun h =>
    ⟨isEndParametrisation_inl, one_pos, le_rfl, isLocalFrameOn_frame g, fun p hp => ?_,
      fun w hw _ v => ?_⟩⟩
  · rcases p with x | x
    exacts [map_translations fun h => hp (congrArg Sum.inl h), hdet.2 h]
  · rw [mfderiv_sumInl (p := Sum.inl w)]
    exact (fderiv_invert_invert hw v).symm

theorem extChartAt_side_target (s : Bool) (a : E) :
    (extChartAt (𝓡 3) (side s a)).target = univ := by
  cases s
  · simp [side, extChartAt, ChartedSpace.sum_chartAt_inl, chartAt_self_eq]
  · simp [side, extChartAt, ChartedSpace.sum_chartAt_inr, chartAt_self_eq]

/-- The form is smooth at pairs of distinct points exactly if it is continuous at the exceptional
pair. -/
theorem smooth_form_iff (c : ℝ) : (∀ p₀ : (E ⊕ E) × (E ⊕ E),
    ContDiffOn ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p₀ (form c))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {p | p.1 ≠ p.2 ∧ p.1 ≠ Sum.inl 0 ∧ p.2 ≠ Sum.inl 0})) ↔ c = 1 := by
  have hset : ∀ (s t : Bool) (a b : E),
      (extChartAt ((𝓡 3).prod (𝓡 3)) (side s a, side t b)).target ∩
      (extChartAt ((𝓡 3).prod (𝓡 3)) (side s a, side t b)).symm ⁻¹'
        {p | p.1 ≠ p.2 ∧ p.1 ≠ Sum.inl 0 ∧ p.2 ≠ Sum.inl 0} = pairs s t := fun s t a b => by
    rw [extChartAt_prod, PartialEquiv.prod_target, extChartAt_side_target, extChartAt_side_target,
      univ_prod_univ, univ_inter]
    ext z
    simp only [mem_preimage, PartialEquiv.prod_symm, PartialEquiv.prod_coe, extChartAt_side_symm]
    rfl
  constructor
  · intro h
    have h₁ := h (side false far, side true 0)
    rw [formInChartB_side, hset] at h₁
    simp only [form_side] at h₁
    have hfar : far ≠ 0 := by simp [far]
    have hopen : pairs false true ∈ nhds ((far, 0) : E × E) := by
      filter_upwards [continuousAt_fst.eventually_ne hfar] with q hq
      exact ⟨Sum.inl_ne_inr, fun h => hq (Sum.inl_injective h), Sum.inr_ne_inl⟩
    have h₂ := weight_eq_one_of_continuousAt (mem_of_mem_nhds hopen)
      (h₁.continuousOn.continuousAt hopen)
    simpa [weight] using h₂
  · rintro rfl p₀
    obtain ⟨s, t, a, b, rfl⟩ := exists_side p₀
    rw [formInChartB_side, hset]
    simp only [form_side]
    intro z hz
    have hw : ∀ p, weight 1 s t p = 1 := fun p => (weight_eq_one_or 1 s t p).elim id fun h => h.1
    simp only [hw, one_smul]
    exact (contDiffAt_pullSolid (contDiffAt_direction hz) (direction_ne_zero hz)).contDiffWithinAt

/-- The form is a propagator exactly if it is smooth at the exceptional pair. -/
theorem isPropagator_form_iff (c : ℝ) :
    IsPropagator orientation (Sum.inl : E → E ⊕ E) 1 (frame (LinearEquiv.refl ℝ E))
      (form c) ↔ c = 1 :=
  ⟨fun h => (smooth_form_iff c).1 h.2.1, fun h =>
    ⟨(isStandardAtInfinity_frame_iff _).2 (by simp), (smooth_form_iff c).2 h,
      fun _ h h₁ h₂ => closed_form c h h₁ h₂, fun _ _ h h₁ h₂ => antisymm_form c h h₁ h₂,
      fun x₀ => ⟨hasDiagonalValue_form c x₀, hasFirstInfinityValue_form c x₀⟩,
      hasInfinityValue_form c, hasFasterInfinityValue_form c⟩⟩

/-- The pull-back of the solid angle by the direction, which between points of the second copy is
measured in the frame `g`. -/
def framedForm (g : E ≃ₗ[ℝ] E) (p : (E ⊕ E) × (E ⊕ E)) :
    TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  show (E × E) [⋀^Fin 2]→L[ℝ] ℝ from
    bif p.1.isRight && p.2.isRight then
      pullSolid (fun q => g.symm (displacement q)) (p.1.elim id id, p.2.elim id id)
    else form 1 p

theorem framedForm_eq (g : E ≃ₗ[ℝ] E) {p : (E ⊕ E) × (E ⊕ E)}
    (h : (p.1.isRight && p.2.isRight) = false) : framedForm g p = form 1 p := by
  unfold framedForm
  rw [h]
  rfl

theorem contDiff_framed (g : E ≃ₗ[ℝ] E) : ContDiff ℝ ∞ fun q : E × E => g.symm (displacement q) :=
  g.symm.toContinuousLinearEquiv.contDiff.comp contDiff_displacement

theorem formInChartB_framedForm (g : E ≃ₗ[ℝ] E) {s t : Bool} (h : (s && t) = false) (a b : E) :
    formInChartB ((𝓡 3).prod (𝓡 3)) (side s a, side t b) (framedForm g) =
      formInChartB ((𝓡 3).prod (𝓡 3)) (side s a, side t b) (form 1) := by
  rw [formInChartB_side, formInChartB_side]
  funext z
  exact framedForm_eq g (by cases s <;> cases t <;> simp_all [side])

theorem framed_ne_zero (g : E ≃ₗ[ℝ] E) {q : E × E} (h : q.1 ≠ q.2) :
    g.symm (displacement q) ≠ 0 := by
  simpa [displacement, sub_eq_zero] using h.symm

theorem hasDiagonalValue_framedForm (g : E ≃ₗ[ℝ] E) (x₀ : E ⊕ E) :
    HasDiagonalValue (framedForm g) (Sum.inl : E → E ⊕ E) (frame g) x₀ := by
  rcases x₀ with a | a
  · have hs : ∀ z : E, (extChartAt (𝓡 3) (Sum.inl a : E ⊕ E)).symm z = Sum.inl z :=
      extChartAt_side_symm false a
    obtain ⟨F, h₁, h₂, h₃⟩ := hasDiagonalValue_form 1 (Sum.inl a)
    have hG : framedDirection (Sum.inl a) (frame g) =
        framedDirection (Sum.inl a) (frame (LinearEquiv.refl ℝ E)) := by
      funext w
      simp only [framedDirection]
      rw [hs]
      rfl
    refine ⟨F, h₁, fun q hq hp => (h₂ q hq hp).trans ?_, by rwa [hG]⟩
    rw [framedForm_eq g (by simp only [hs]; rfl)]
  · have hs : ∀ z : E, (extChartAt (𝓡 3) (Sum.inr a : E ⊕ E)).symm z = Sum.inr z :=
      extChartAt_side_symm true a
    have h : HasBoundaryValue (pullSolid fun q => g.symm (displacement q)) polarMap
        {q : E × ℝ × E | 0 ≤ q.2.1 ∧ q.2.2 ≠ 0}
        (fun _ : Fin 1 => (ContinuousLinearMap.fst ℝ ℝ E).comp
          (ContinuousLinearMap.snd ℝ E (ℝ × E))) fun q => g.symm q.2.2 :=
      hasBoundaryValue_pullSolid (c := fun q => q.2.1) (by unfold polarMap; fun_prop)
        ((contDiff_framed g).differentiable (by simp))
        (g.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_snd.comp contDiff_snd))
        (fun q hq => by simpa using hq.2) (by fun_prop) (fun q _ hpos => hpos 0)
        fun q => by simp [displacement, polarMap]
    refine hasBoundaryValue_side (s := true) (t := true) h (fun q hq => ⟨hq.1.2.2.1, hq.1.2.2.2⟩)
      (by unfold polarMap; fun_prop) (fun q => Prod.ext (hs _) (hs _)) (fun _ _ _ => rfl)
      fun _ q _ _ => Filter.Eventually.of_forall fun x => ?_
    simp only [framedDirection]
    rw [hs]
    refine congrArg g.symm
      ((DFunLike.congr_fun (tangentCoordChange_inr (M := E) a x.1 x.1) x.2.2).trans ?_)
    rw [tangentCoordChange_modelSpace_eq_id]
    rfl

/-- For a positive constant frame on the second copy the form is a propagator. -/
theorem isPropagator_framedForm {g : E ≃ₗ[ℝ] E} (hg : 0 < LinearMap.det (g : E →ₗ[ℝ] E)) :
    IsPropagator orientation (Sum.inl : E → E ⊕ E) 1 (frame g) (framedForm g) := by
  obtain ⟨-, hs, hc, ha, hx, hi, hf⟩ := (isPropagator_form_iff 1).2 rfl
  refine ⟨(isStandardAtInfinity_frame_iff g).2 hg, fun p₀ => ?_, fun p h h₁ h₂ => ?_,
    fun x y h h₁ h₂ a b a' b' => ?_, fun x₀ => ⟨hasDiagonalValue_framedForm g x₀, ?_⟩, ?_, ?_⟩
  · obtain ⟨s, t, a, b, rfl⟩ := exists_side p₀
    cases h : s && t
    · rw [formInChartB_framedForm g h]
      exact hs _
    · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 h
      rw [formInChartB_side]
      intro z hz
      have hz' : z.1 ≠ z.2 := fun h' => by
        refine hz.2.1 ?_
        rw [extChartAt_prod]
        exact (extChartAt_side_symm true a z.1).trans
          ((congrArg (side true) h').trans (extChartAt_side_symm true b z.2).symm)
      exact (contDiffAt_pullSolid (contDiff_framed g).contDiffAt
        (framed_ne_zero g hz')).contDiffWithinAt
  · obtain ⟨s, t, x, y, rfl⟩ := exists_side p
    cases h' : s && t
    · have h₃ := hc _ h h₁ h₂
      unfold extDeriv at h₃ ⊢
      rwa [formInChartB_framedForm g h']
    · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 h'
      unfold extDeriv
      rw [formInChartB_side]
      have hr : Set.range ((𝓡 3).prod (𝓡 3)) = univ := by simp [modelWithCornersSelf_coe]
      have he : extChartAt ((𝓡 3).prod (𝓡 3)) (side true x, side true y)
          (side true x, side true y) = (x, y) := by
        rw [extChartAt_prod]
        exact Prod.ext (extChartAt_side true x x) (extChartAt_side true y y)
      rw [hr, he, extDerivWithin_univ]
      exact extDeriv_pullSolid (contDiff_framed g).contDiffAt
        (framed_ne_zero g fun h' => h (congrArg (side true) h'))
  · cases h' : x.isRight && y.isRight
    · rw [framedForm_eq g ((Bool.and_comm _ _).trans h'), framedForm_eq g h']
      exact ha x y h h₁ h₂ a b a' b'
    · obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.1 h'
      obtain ⟨x, rfl⟩ := Sum.isRight_iff.1 hx
      obtain ⟨y, rfl⟩ := Sum.isRight_iff.1 hy
      exact pullSolid_swap (G := fun q => g.symm (displacement q))
        (G' := fun q => g.symm (displacement q)) (fun q => by simp [displacement])
        ((contDiff_framed g).differentiable (by simp) (x, y)) a b a' b'
  · obtain ⟨F, h₁, h₂, h₃⟩ := (hx x₀).2
    exact ⟨F, h₁, fun q hq hp => (h₂ q hq hp).trans (by rw [framedForm_eq g rfl]), h₃⟩
  · obtain ⟨F, h₁, h₂, h₃⟩ := hi
    exact ⟨F, h₁, fun q hq hp => (h₂ q hq hp).trans (by rw [framedForm_eq g rfl]), h₃⟩
  · obtain ⟨F, h₁, h₂, h₃⟩ := hf
    exact ⟨F, h₁, fun q hq hp => (h₂ q hq hp).trans (by rw [framedForm_eq g rfl]), h₃⟩

end Manifold.PropagatorSanity.TwoSpaces

end
