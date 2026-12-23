/-
Tests of standard Heegaard splittings of the three-sphere.
-/
import Canon.Manifold3.WaldhausenSphere
import Canon.Lemmas.Manifold.KinkedBody
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.Comb
import Canon.Lemmas.Manifold3.HemisphereTube.Straighten
import Canon.Lemmas.Manifold3.PlanarWedgeDerived
import Canon.Lemmas.Manifold3.PlanarWedgeFunction
import Canon.Lemmas.Manifold3.PlanarWedgeTame
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Lemmas.Manifold3.StabilisationWindings
import Canon.Lemmas.RegularNeighbourhood.SmoothNeighbourhood
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Topology.CircleLog
import Canon.Manifold3.Stabilisation.Sanity

/-!
# Tests of standard Heegaard splittings, circle wedges and regular neighbourhoods
-/

noncomputable section

namespace Manifold3.WaldhausenSphereSanity

open scoped Manifold ContDiff
open Set Metric StabilisationSanity ComparisonTheorems.RegularNeighbourhood

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional Euclidean space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-dimensional Euclidean space. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The closed upper hemisphere. -/
abbrev upper : Set S3 := {x | 0 ≤ (x : E4) 3}

/-- The closed lower hemisphere. -/
abbrev lower : Set S3 := {x | (x : E4) 3 ≤ 0}

/-- The two hemispheres, in this order, are standard of genus zero. -/
theorem isStandard_zero_hemispheres : IsStandardHeegaardSplitting 0 upper lower :=
  ⟨Diffeomorph.refl (𝓡 3) _ ∞, image_id _, image_id _⟩

/-- The literal construction gives standard splittings: a sequence which begins with the
hemispheres themselves, each step adding its tube to the first piece, ends in a standard one. -/
theorem isStandard_of_sequence (g : ℕ) (A B : ℕ → Set S3) (hA : A 0 = upper) (hB : B 0 = lower)
    (hstep : ∀ i < g, IsStabilisation (A i) (B i) (A (i + 1)) (B (i + 1))) :
    IsStandardHeegaardSplitting g (A g) (B g) := by
  induction g with
  | zero =>
    rw [hA, hB]
    exact isStandard_zero_hemispheres
  | succ g ih =>
    exact ⟨_, _, ih fun i hi => hstep i (hi.trans g.lt_succ_self),
      Or.inl (hstep g g.lt_succ_self)⟩

/-- Handles of the literal construction go to the first piece only: it contains the upper
hemisphere, and the second piece stays in the lower one. -/
theorem upper_subset_of_sequence (g : ℕ) (A B : ℕ → Set S3) (hA : A 0 = upper) (hB : B 0 = lower)
    (hstep : ∀ i < g, IsStabilisation (A i) (B i) (A (i + 1)) (B (i + 1))) :
    upper ⊆ A g ∧ B g ⊆ lower := by
  induction g with
  | zero => exact ⟨hA.ge, hB.le⟩
  | succ g ih =>
    obtain ⟨hu, -⟩ := ih fun i hi => hstep i (hi.trans g.lt_succ_self)
    obtain ⟨φ, χ, -, -, -, -, -, -, -, -, h1, h2⟩ := hstep g g.lt_succ_self
    rw [h2, h1]
    refine ⟨hu.trans subset_union_left, closure_minimal (fun x hx => ?_)
      (isClosed_le (by fun_prop) continuous_const)⟩
    show (x : E4) 3 ≤ 0
    by_contra hn
    exact hx (Or.inl (hu (le_of_lt (not_le.1 hn))))

/-- A diffeomorphism of the sphere carries standard splittings to standard splittings of the same
genus. -/
theorem isStandard_image (e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (g : ℕ) (H₁ H₂ : Set S3)
    (h : IsStandardHeegaardSplitting g H₁ H₂) :
    IsStandardHeegaardSplitting g (e '' H₁) (e '' H₂) := by
  induction g generalizing H₁ H₂ with
  | zero =>
    obtain ⟨d, rfl, rfl⟩ := h
    exact ⟨d.trans e, image_comp e d _, image_comp e d _⟩
  | succ g ih =>
    obtain ⟨K₁, K₂, hK, hs | hs⟩ := h
    · exact ⟨_, _, ih K₁ K₂ hK, Or.inl (hs.image e)⟩
    · exact ⟨_, _, ih K₁ K₂ hK, Or.inr (hs.image e)⟩

/-- A reflection of the sphere exchanges the hemispheres. -/
theorem exists_exchange : ∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, e '' upper = lower ∧ e '' lower = upper := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let d := Manifold.sphereDiffeomorph (n := 3) (LinearIsometryEquiv.neg ℝ : E4 ≃ₗᵢ[ℝ] E4)
  let e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := d.toEquiv
      contMDiff_toFun := d.contMDiff_toFun.of_le (by simp)
      contMDiff_invFun := d.contMDiff_invFun.of_le (by simp) }
  have hv : ∀ x : S3, (e x : E4) 3 = -(x : E4) 3 := fun x => by
    show (LinearIsometryEquiv.neg ℝ (x : E4)) 3 = _
    simp
  have hs : ∀ x : S3, (e.symm x : E4) 3 = -(x : E4) 3 := fun x => by
    have := hv (e.symm x)
    rw [e.apply_symm_apply] at this
    linarith
  refine ⟨e, ?_, ?_⟩ <;> ext x <;> constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [hv] using hy
  · intro hx
    exact ⟨e.symm x, by simpa [hs] using hx, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [hv] using hy
  · intro hx
    exact ⟨e.symm x, by simpa [hs] using hx, e.apply_symm_apply x⟩

/-- The notion does not depend on the order of the two pieces. -/
theorem isStandard_symm (g : ℕ) (H₁ H₂ : Set S3) (h : IsStandardHeegaardSplitting g H₁ H₂) :
    IsStandardHeegaardSplitting g H₂ H₁ := by
  induction g generalizing H₁ H₂ with
  | zero =>
    obtain ⟨e, h1, h2⟩ := exists_exchange
    obtain ⟨d, rfl, rfl⟩ := h
    refine ⟨e.trans d, ?_, ?_⟩
    · exact (image_comp d e upper).trans (congrArg (fun S => ⇑d '' S) h1)
    · exact (image_comp d e lower).trans (congrArg (fun S => ⇑d '' S) h2)
  | succ g ih =>
    obtain ⟨K₁, K₂, hK, hs | hs⟩ := h
    · exact ⟨K₂, K₁, ih K₁ K₂ hK, Or.inr hs⟩
    · exact ⟨K₂, K₁, ih K₁ K₂ hK, Or.inl hs⟩

/-- How much wider the notion is than the construction of the source: standard means exactly the
image, under one diffeomorphism of the sphere, of the end of a sequence of stabilisations that
begins with the hemispheres themselves, each tube on either piece. -/
theorem isStandard_iff_sequence (g : ℕ) (H₁ H₂ : Set S3) :
    IsStandardHeegaardSplitting g H₁ H₂ ↔
      ∃ (e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (A B : ℕ → Set S3), A 0 = upper ∧ B 0 = lower ∧
        (∀ i < g, IsStabilisation (A i) (B i) (A (i + 1)) (B (i + 1)) ∨
          IsStabilisation (B i) (A i) (B (i + 1)) (A (i + 1))) ∧
          e '' A g = H₁ ∧ e '' B g = H₂ := by
  constructor
  · intro h
    induction g generalizing H₁ H₂ with
    | zero =>
      obtain ⟨e, h1, h2⟩ := h
      exact ⟨e, fun _ => upper, fun _ => lower, rfl, rfl, fun i hi => absurd hi i.not_lt_zero,
        h1, h2⟩
    | succ g ih =>
      obtain ⟨K₁, K₂, hK, hs⟩ := h
      obtain ⟨e, A, B, hA, hB, hstep, rfl, rfl⟩ := ih K₁ K₂ hK
      have back : ∀ S : Set S3, e.symm '' (e '' S) = S := fun S => by
        rw [← image_comp, show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, image_id]
      have forth : ∀ S : Set S3, e '' (e.symm '' S) = S := fun S => by
        rw [← image_comp, show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, image_id]
      refine ⟨e, Function.update A (g + 1) (e.symm '' H₁), Function.update B (g + 1) (e.symm '' H₂),
        by simp [hA], by simp [hB], fun i hi => ?_, by simp [forth], by simp [forth]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · simpa [Function.update_of_ne (show i ≠ g + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ g + 1 by omega)] using hstep i h
      · rcases hs with hs | hs
        · refine Or.inl ?_
          simpa [Function.update_of_ne (show i ≠ i + 1 by omega), back] using hs.image e.symm
        · refine Or.inr ?_
          simpa [Function.update_of_ne (show i ≠ i + 1 by omega), back] using hs.image e.symm
  · rintro ⟨e, A, B, hA, hB, hstep, rfl, rfl⟩
    refine isStandard_image e g _ _ ?_
    clear e
    induction g with
    | zero =>
      rw [hA, hB]
      exact isStandard_zero_hemispheres
    | succ g ih =>
      exact ⟨_, _, ih fun i hi => hstep i (hi.trans g.lt_succ_self), hstep g g.lt_succ_self⟩

/-- In genus zero the two pieces are images of the hemispheres: they cover the sphere and meet in
the image of the equator. -/
theorem isStandard_zero_inter (H₁ H₂ : Set S3) (h : IsStandardHeegaardSplitting 0 H₁ H₂) :
    (∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, H₁ ∩ H₂ = e '' {x : S3 | (x : E4) 3 = 0}) ∧ H₁ ∪ H₂ = univ := by
  obtain ⟨e, rfl, rfl⟩ := h
  refine ⟨⟨e, ?_⟩, ?_⟩
  · refine (image_inter e.injective).symm.trans (congrArg _ ?_)
    ext x
    simp [le_antisymm_iff, and_comm]
  · rw [← image_union, eq_univ_of_forall (s := upper ∪ lower) fun x : S3 =>
      le_total (0 : ℝ) ((x : E4) 3), image_univ]
    exact e.surjective.range_eq

/-- The two pieces of a standard splitting cover the sphere. -/
theorem union_eq_univ (g : ℕ) (H₁ H₂ : Set S3) (h : IsStandardHeegaardSplitting g H₁ H₂) :
    H₁ ∪ H₂ = univ := by
  cases g with
  | zero => exact (isStandard_zero_inter H₁ H₂ h).2
  | succ g =>
    obtain ⟨K₁, K₂, -, hs | hs⟩ := h
    · exact (StabilisationSanity.isClosed_snd_and_union hs).2
    · exact union_comm H₁ H₂ ▸ (StabilisationSanity.isClosed_snd_and_union hs).2

/-- Non-example.  The whole sphere with the empty set is standard of no genus. -/
theorem not_isStandard_univ_empty (g : ℕ) : ¬ IsStandardHeegaardSplitting g univ (∅ : Set S3) := by
  intro h
  cases g with
  | zero =>
    obtain ⟨e, -, h2⟩ := h
    exact eq_empty_iff_forall_notMem.1 (image_eq_empty.1 h2)
      ⟨-EuclideanSpace.single 3 1, by simp⟩ (by simp)
  | succ g =>
    obtain ⟨K₁, K₂, -, hs | hs⟩ := h
    · exact (StabilisationSanity.ne_fst_and_ne_univ hs).2 rfl
    · obtain ⟨φ, χ, -, -, -, -, -, -, -, -, h1, -⟩ := hs
      exact eq_empty_iff_forall_notMem.1 h1.symm _ (Or.inr ⟨0, Or.inl le_rfl, rfl⟩)

/-- In genus zero a standard splitting is a smooth Heegaard splitting of genus zero. -/
theorem isSmoothHeegaardSplitting_of_isStandard_zero (H₁ H₂ : Set S3)
    (h : IsStandardHeegaardSplitting 0 H₁ H₂) : IsSmoothHeegaardSplitting 0 H₁ H₂ := by
  obtain ⟨e, rfl, rfl⟩ := h
  refine IsSmoothHeegaardSplitting.image ?_ e
  simpa [EuclideanSpace.inner_single_right] using
    isSmoothHeegaardSplitting_hemispheres ⟨EuclideanSpace.single 3 1, by simp⟩

/-- A nowhere zero complex function on the lower hemisphere has a continuous logarithm: the
hemisphere is contractible. -/
theorem exists_log_on_lower {f : S3 → ℂ} (hf : Continuous f) (h0 : ∀ x ∈ lower, f x ≠ 0) :
    ∃ l : S3 → ℂ, ContinuousOn l lower ∧ ∀ x ∈ lower, Complex.exp (l x) = f x := by
  let r : E3 → E3 := fun v => (max 1 ‖v‖)⁻¹ • v
  have hm : ∀ v : E3, (0 : ℝ) < max 1 ‖v‖ := fun v => lt_max_of_lt_left one_pos
  have hr : ∀ v, r v 0 ^ 2 + r v 1 ^ 2 + r v 2 ^ 2 ≤ 1 := fun v => by
    rw [← Knot.norm_sq_eq_sum_three, sq_le_one_iff₀ (norm_nonneg _), norm_smul, norm_inv,
      Real.norm_of_nonneg (hm v).le, inv_mul_le_iff₀ (hm v), mul_one]
    exact le_max_right _ _
  let a : E3 → E4 := fun v =>
    !₂[r v 0, r v 1, r v 2, -√(1 - (r v 0 ^ 2 + r v 1 ^ 2 + r v 2 ^ 2))]
  have ha : ∀ v, a v ∈ sphere (0 : E4) 1 := fun v => by
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Knot.norm_sq_eq_sum_four]
    simp [a, Real.sq_sqrt (sub_nonneg.2 (hr v))]
  let ψ : E3 → S3 := fun v => ⟨a v, ha v⟩
  have hψc : Continuous ψ := by
    have hrc : Continuous r :=
      ((continuous_const.max continuous_norm).inv₀ fun v => (hm v).ne').smul continuous_id
    refine Continuous.subtype_mk ?_ _
    simp only [a]
    fun_prop
  have hlow : ∀ v, ψ v ∈ lower := fun v => by simp [ψ, a]
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log (fun v => f (ψ v))
    (hf.comp hψc) fun v => h0 _ (hlow v)
  refine ⟨fun x => l !₂[(x : E4) 0, (x : E4) 1, (x : E4) 2],
    (hl.comp (by fun_prop)).continuousOn, fun y hy => ?_⟩
  rw [hexp]
  congr 1
  have hs : (y : E4) 0 ^ 2 + (y : E4) 1 ^ 2 + (y : E4) 2 ^ 2 + (y : E4) 3 ^ 2 = 1 := by
    have h4 := Knot.norm_sq_eq_sum_four (y : E4)
    rw [norm_eq_of_mem_sphere y] at h4
    linarith
  have hid : r !₂[(y : E4) 0, (y : E4) 1, (y : E4) 2] =
      !₂[(y : E4) 0, (y : E4) 1, (y : E4) 2] := by
    have h1 : ‖(!₂[(y : E4) 0, (y : E4) 1, (y : E4) 2] : E3)‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), Knot.norm_sq_eq_sum_three]
      simp
      nlinarith [sq_nonneg ((y : E4) 3)]
    simp [r, max_eq_left h1]
  refine Subtype.ext ?_
  show a _ = _
  simp only [a, hid]
  ext k
  fin_cases k <;> simp
  rw [show 1 - ((y : E4) 0 ^ 2 + (y : E4) 1 ^ 2 + (y : E4) 2 ^ 2) = (y : E4) 3 ^ 2 by linarith,
    Real.sqrt_sq_eq_abs, abs_of_nonpos hy, neg_neg]

/-- In genus one the handle is no bump: on the common surface of some standard splitting a
continuous function of the sphere, without zero on the second piece, has no continuous logarithm,
so that surface is no sphere and the second piece is no ball. -/
theorem exists_isStandard_one_no_log :
    ∃ H₁ H₂, IsStandardHeegaardSplitting 1 H₁ H₂ ∧
      ∃ f : S3 → ℂ, Continuous f ∧ (∀ x ∈ H₂, f x ≠ 0) ∧
        ¬ ∃ g : S3 → ℂ, ContinuousOn g (H₁ ∩ H₂) ∧ ∀ x ∈ H₁ ∩ H₂, Complex.exp (g x) = f x := by
  obtain ⟨K₁, K₂, hs, hf⟩ := exists_isStabilisation_no_log
  exact ⟨K₁, K₂, ⟨_, _, isStandard_zero_hemispheres, Or.inl hs⟩, hf⟩

/-- The hemispheres can be stabilised, so there is a standard splitting of genus one. -/
theorem exists_isStandard_one : ∃ H₁ H₂, IsStandardHeegaardSplitting 1 H₁ H₂ :=
  ⟨_, _, _, _, isStandard_zero_hemispheres, Or.inl ⟨chart quarterBack, profile, profile_spec.1,
    profile_spec.2.1, profile_spec.2.2.1, profile_spec.2.2.2, isLocalDiffeomorph_chart _,
    chart_injective _, preimage_chart_quarter_inv.1, preimage_chart_quarter_inv.2, rfl, rfl⟩⟩

/-- Genus one is not genus zero: some standard splitting of genus one is none of genus zero. -/
theorem exists_isStandard_one_not_zero :
    ∃ H₁ H₂, IsStandardHeegaardSplitting 1 H₁ H₂ ∧ ¬ IsStandardHeegaardSplitting 0 H₁ H₂ := by
  obtain ⟨H₁, H₂, hst, f, hf, h0, hno⟩ := exists_isStandard_one_no_log
  refine ⟨H₁, H₂, hst, ?_⟩
  rintro ⟨e, -, rfl⟩
  obtain ⟨l, hl, he⟩ := exists_log_on_lower (hf.comp e.continuous)
    fun x hx => h0 _ (mem_image_of_mem e hx)
  refine hno ⟨fun x => l (e.symm x), hl.comp e.symm.continuous.continuousOn fun x hx => ?_,
    fun x hx => ?_⟩ <;> obtain ⟨y, hy, hyx⟩ := hx.2 <;> subst hyx
  · rwa [e.symm_apply_apply]
  · simp only [e.symm_apply_apply]
    exact he y hy

/-- A copy of space inside the unit ball about `(3 i, 0, 0)`, respecting the sign of the last
coordinate. -/
def shrink (i : ℕ) : OpenPartialHomeomorph E3 E3 :=
  OpenPartialHomeomorph.univBall !₂[3 * (i : ℝ), 0, 0] 1

/-- The last coordinate keeps its sign. -/
theorem shrink_two (i : ℕ) (q : E3) :
    shrink i q 2 = (√(1 + ‖q‖ ^ 2))⁻¹ * q 2 := by
  simp [shrink, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall_apply]

/-- Inclusion of space in the ball is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrink (i : ℕ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (shrink i) := fun v => by
  have hs : (shrink i).source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : (shrink i).target = ball !₂[3 * (i : ℝ), 0, 0] 1 :=
    OpenPartialHomeomorph.univBall_target _ one_pos
  exact ⟨{ toPartialEquiv := (shrink i).toPartialEquiv
           open_source := (shrink i).open_source
           open_target := (shrink i).open_target
           contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
           contMDiffOn_invFun := ht ▸
             OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
    hs ▸ mem_univ v, fun _ _ => rfl⟩

/-- The chart at the `i`-th place on the equator. -/
def place (i : ℕ) (q : E3) : S3 :=
  chart quarterBack (shrink i q)

/-- The charts at the places are local diffeomorphisms. -/
theorem isLocalDiffeomorph_place (i : ℕ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (place i) := fun q =>
  IsLocalDiffeomorphAt.comp (𝓡 3) S3 (isLocalDiffeomorph_shrink i q)
    (isLocalDiffeomorph_chart _ _)

/-- The charts at the places are injective. -/
theorem place_injective (i : ℕ) : Function.Injective (place i) := by
  intro a b h
  have hm : ∀ q, q ∈ (shrink i).source := fun q => by
    simp [shrink]
  exact (shrink i).injOn (hm a) (hm b) (chart_injective _ h)

/-- Different places have disjoint charts. -/
theorem disjoint_range_place {i j : ℕ} (hij : i ≠ j) :
    Disjoint (range (place i)) (range (place j)) := by
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have e : shrink j b = shrink i a := chart_injective _ hb
  have hm : ∀ (k : ℕ) (q : E3), shrink k q ∈ ball (!₂[3 * (k : ℝ), 0, 0] : E3) 1 := fun k q => by
    rw [← OpenPartialHomeomorph.univBall_target _ one_pos]
    exact (shrink k).map_source (by simp [shrink])
  have h1 := mem_ball.1 (hm i a)
  have h2 := mem_ball.1 (hm j b)
  rw [e] at h2
  have h3 := dist_triangle_left (!₂[3 * (i : ℝ), 0, 0] : E3) !₂[3 * (j : ℝ), 0, 0] (shrink i a)
  have h4 : dist (!₂[3 * (i : ℝ), 0, 0] : E3) !₂[3 * (j : ℝ), 0, 0] = 3 * |(i : ℝ) - j| := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq]
    rw [Real.sqrt_sq_eq_abs, ← mul_sub, abs_mul, abs_of_pos (three_pos (α := ℝ))]
  have h5 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases Nat.lt_or_gt_of_ne hij with hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      rw [abs_of_nonpos] <;> linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      rw [abs_of_nonneg] <;> linarith
  linarith

/-- At each place the hemispheres are the two half-spaces. -/
theorem preimage_place (i : ℕ) :
    place i ⁻¹' {x : S3 | 0 ≤ (x : E4) 3} = {q : E3 | q 2 ≤ 0} ∧
      place i ⁻¹' {x : S3 | (x : E4) 3 ≤ 0} = {q : E3 | 0 ≤ q 2} := by
  have hp : ∀ q : E3, 0 < (√(1 + ‖q‖ ^ 2))⁻¹ := fun q => by positivity
  constructor <;> ext q
  · show shrink i q ∈ chart quarterBack ⁻¹' {x : S3 | 0 ≤ (x : E4) 3} ↔ _
    rw [preimage_chart_quarter_inv.1, mem_ofPred_eq, shrink_two, mem_ofPred_eq]
    constructor <;> intro h <;> nlinarith [hp q]
  · show shrink i q ∈ chart quarterBack ⁻¹' {x : S3 | (x : E4) 3 ≤ 0} ↔ _
    rw [preimage_chart_quarter_inv.2, mem_ofPred_eq, shrink_two, mem_ofPred_eq]
    exact mul_nonneg_iff_of_pos_left (hp q)

/-- In each genus `g` there is a standard splitting, with `g` tubes at the first `g` places: away
from the upper hemisphere the first piece is in the charts there, and reaches each of them, and
at the other places the pieces are those of the hemispheres. -/
theorem exists_isStandard (g : ℕ) :
    ∃ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂ ∧
      H₁ ∩ {x : S3 | (x : E4) 3 < 0} ⊆ (⋃ i < g, range (place i)) ∧
      (∀ i < g, place i !₂[0, 0, 1] ∈ H₁) ∧
      ∀ i, g ≤ i →
        place i ⁻¹' H₁ = {q | q 2 ≤ 0} ∧ place i ⁻¹' H₂ = {q | 0 ≤ q 2} := by
  induction g with
  | zero =>
    refine ⟨_, _, isStandard_zero_hemispheres, ?_, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i _ => preimage_place i⟩
    rintro x ⟨h1, h2⟩
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  | succ g ih =>
    obtain ⟨H₁, H₂, hst, hsub, hmem, hfree⟩ := ih
    set K₁ := H₁ ∪ place g '' stabilisationModel profile
    refine ⟨K₁, closure K₁ᶜ, ⟨H₁, H₂, hst, Or.inl ⟨place g, profile, profile_spec.1, profile_spec.2.1,
      profile_spec.2.2.1, profile_spec.2.2.2, isLocalDiffeomorph_place g, place_injective g,
      (hfree g le_rfl).1, (hfree g le_rfl).2, rfl, rfl⟩⟩, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rintro x ⟨h | ⟨q, -, rfl⟩, hx⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub ⟨h, hx⟩)
        exact mem_iUnion₂.2 ⟨i, hi.trans g.lt_succ_self, hxi⟩
      · exact mem_iUnion₂.2 ⟨g, g.lt_succ_self, q, rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Or.inl (hmem i h)
      · exact Or.inr ⟨_, Or.inr (Or.inl (by simp [stabilisationTube])), rfl⟩
    · have h1 : place i ⁻¹' K₁ = {q | q 2 ≤ 0} := by
        rw [← (hfree i (by omega)).1]
        ext q
        refine ⟨?_, Or.inl⟩
        rintro (h | ⟨r, -, hr⟩)
        · exact h
        · exact absurd ⟨q, hr.symm⟩
            (Set.disjoint_left.1 (disjoint_range_place (i := g) (j := i) (by omega)) ⟨r, rfl⟩)
      refine ⟨h1, ?_⟩
      rw [(isLocalDiffeomorph_place i).isOpenMap.preimage_closure_eq_closure_preimage
        (isLocalDiffeomorph_place i).contMDiff.continuous, preimage_compl, h1]
      have ho : IsOpenMap fun q : E3 => q 2 :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).isOpenMap fun z =>
          ⟨EuclideanSpace.single 2 z, by simp⟩
      have hc : {q : E3 | q 2 ≤ 0}ᶜ = (fun q : E3 => q 2) ⁻¹' Ioi 0 := by
        ext q
        simp
      rw [hc, ← ho.preimage_closure_eq_closure_preimage (by fun_prop), closure_Ioi]
      rfl

/-- There is a standard splitting of genus two whose first piece has, in the open lower
hemisphere, two separate handles. -/
theorem exists_isStandard_two_not_isPreconnected :
    ∃ H₁ H₂, IsStandardHeegaardSplitting 2 H₁ H₂ ∧
      ¬ IsPreconnected (H₁ ∩ {x : S3 | (x : E4) 3 < 0}) := by
  obtain ⟨H₁, H₂, hst, hsub, hmem, -⟩ := exists_isStandard 2
  refine ⟨H₁, H₂, hst, fun hc => ?_⟩
  have hop : ∀ i, IsOpen (range (place i)) := fun i =>
    (isLocalDiffeomorph_place i).isOpenMap.isOpen_range
  have hlow : ∀ i, place i !₂[0, 0, 1] ∈ {x : S3 | (x : E4) 3 < 0} := fun i => by
    have h : (!₂[0, 0, 1] : E3) ∉ place i ⁻¹' {x : S3 | 0 ≤ (x : E4) 3} := by
      rw [(preimage_place i).1]
      simp
    rw [mem_preimage, mem_ofPred_eq, not_le] at h
    exact h
  have hcov : H₁ ∩ {x : S3 | (x : E4) 3 < 0} ⊆ range (place 0) ∪ range (place 1) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hsub hx)
    interval_cases i
    · exact Or.inl hxi
    · exact Or.inr hxi
  obtain ⟨x, -, hx0, hx1⟩ := hc _ _ (hop 0) (hop 1) hcov
    ⟨_, ⟨hmem 0 (by norm_num), hlow 0⟩, _, rfl⟩ ⟨_, ⟨hmem 1 (by norm_num), hlow 1⟩, _, rfl⟩
  exact Set.disjoint_left.1 (disjoint_range_place zero_ne_one) hx0 hx1

/-- Each stabilisation adds a handle: in every genus `g` some standard splitting has, on its
common surface, `g` independent classes that come from the second piece, namely functions without
zero on the second piece no non-trivial monomial in which has a continuous logarithm. -/
theorem exists_isStandard_windings (g : ℕ) :
    ∃ H₁ H₂, IsStandardHeegaardSplitting g H₁ H₂ ∧ ∃ f : Fin g → S3 → ℂ,
      (∀ i, Continuous (f i)) ∧ (∀ i, ∀ x ∈ H₂, f i x ≠ 0) ∧
        ∀ n : Fin g → ℤ, (∃ l : S3 → ℂ, ContinuousOn l (H₁ ∩ H₂) ∧
          ∀ x ∈ H₁ ∩ H₂, Complex.exp (l x) = ∏ i, f i x ^ n i) → n = 0 := by
  obtain ⟨K₁, K₂, f, h1, h2, hstep, hf, hg⟩ := exists_stabilisations_windings
  exact ⟨_, _, isStandard_of_sequence g K₁ K₂ h1 h2 (fun i _ => hstep i),
    fun i => f i, fun i => hf i, fun i x hx => (hg g).1 i i.2 x hx, (hg g).2⟩

/-- The value in genus one: some standard splitting is carried by a diffeomorphism of the sphere
onto the two solid tori on the sides of the Clifford torus. -/
theorem exists_isStandard_one_clifford :
    ∃ H₁ H₂, IsStandardHeegaardSplitting 1 H₁ H₂ ∧ ∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3,
      e '' H₁ = {x : S3 | (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2} ∧
      e '' H₂ = {x : S3 | (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2} := by
  obtain ⟨H₁, H₂, e, hs, h1, h2⟩ := exists_stabilisation_hemispheres_clifford
  exact ⟨H₁, H₂, ⟨_, _, isStandard_zero_hemispheres, Or.inl hs⟩, e, h1, h2⟩

/-- So some standard splitting of genus one is a smooth Heegaard splitting of genus one. -/
theorem exists_isStandard_one_isSmoothHeegaardSplitting :
    ∃ H₁ H₂, IsStandardHeegaardSplitting 1 H₁ H₂ ∧ IsSmoothHeegaardSplitting 1 H₁ H₂ := by
  obtain ⟨H₁, H₂, hst, e, h1, h2⟩ := exists_isStandard_one_clifford
  refine ⟨H₁, H₂, hst, ?_⟩
  have h := (h1 ▸ h2 ▸ isSmoothHeegaardSplitting_clifford :
    IsSmoothHeegaardSplitting 1 (e '' H₁) (e '' H₂)).image e.symm
  rwa [← image_comp, ← image_comp, show ⇑e.symm ∘ ⇑e = id from
    funext e.symm_apply_apply, image_id, image_id] at h

/-- The hemispheres, in this order, and no other pair are stabilised hemispheres of genus zero. -/
theorem stabilised_zero_iff (H₁ H₂ : Set S3) :
    FurtherTheory.IsStabilisedHemispheres 0 H₁ H₂ ↔ H₁ = upper ∧ H₂ = lower :=
  Iff.rfl

/-- A sequence of stabilisations from the hemispheres, each with its tube on the first piece, is
what the narrow notion records. -/
theorem stabilised_iff_sequence (g : ℕ) (H₁ H₂ : Set S3) :
    FurtherTheory.IsStabilisedHemispheres g H₁ H₂ ↔
      ∃ A B : ℕ → Set S3, A 0 = upper ∧ B 0 = lower ∧
        (∀ i < g, IsStabilisation (A i) (B i) (A (i + 1)) (B (i + 1))) ∧
          A g = H₁ ∧ B g = H₂ := by
  induction g generalizing H₁ H₂ with
  | zero =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun _ => upper, fun _ => lower, rfl, rfl, fun i hi => absurd hi i.not_lt_zero, rfl, rfl⟩
    · rintro ⟨A, B, hA, hB, -, rfl, rfl⟩
      exact ⟨hA, hB⟩
  | succ g ih =>
    constructor
    · rintro ⟨K₁, K₂, hK, hs⟩
      obtain ⟨A, B, hA, hB, hstep, rfl, rfl⟩ := (ih K₁ K₂).1 hK
      refine ⟨Function.update A (g + 1) H₁, Function.update B (g + 1) H₂, by simp [hA],
        by simp [hB], fun i hi => ?_, by simp, by simp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · simpa [Function.update_of_ne (show i ≠ g + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ g + 1 by omega)] using hstep i h
      · simpa [Function.update_of_ne (show i ≠ i + 1 by omega)] using hs
    · rintro ⟨A, B, hA, hB, hstep, rfl, rfl⟩
      exact ⟨A g, B g, (ih _ _).2 ⟨A, B, hA, hB, fun i hi => hstep i (hi.trans g.lt_succ_self),
        rfl, rfl⟩, hstep g g.lt_succ_self⟩

/-- The two notions agree this far: the stabilised hemispheres are standard in the wider sense. -/
theorem stabilised_isStandard (g : ℕ) (H₁ H₂ : Set S3)
    (h : FurtherTheory.IsStabilisedHemispheres g H₁ H₂) :
    IsStandardHeegaardSplitting g H₁ H₂ := by
  obtain ⟨A, B, hA, hB, hstep, rfl, rfl⟩ := (stabilised_iff_sequence g H₁ H₂).1 h
  exact isStandard_of_sequence g A B hA hB hstep

/-- The handles all lie on the first piece: it contains the upper hemisphere and the second piece
stays in the lower one. -/
theorem stabilised_subset (g : ℕ) (H₁ H₂ : Set S3)
    (h : FurtherTheory.IsStabilisedHemispheres g H₁ H₂) : upper ⊆ H₁ ∧ H₂ ⊆ lower := by
  obtain ⟨A, B, hA, hB, hstep, rfl, rfl⟩ := (stabilised_iff_sequence g H₁ H₂).1 h
  exact upper_subset_of_sequence g A B hA hB hstep

/-- The wider notion is strictly wider: the hemispheres in the other order are standard and are
no stabilised hemispheres. -/
theorem isStandard_lower_upper_not_stabilised :
    IsStandardHeegaardSplitting 0 lower upper ∧
      ∀ g, ¬ FurtherTheory.IsStabilisedHemispheres g lower upper := by
  refine ⟨isStandard_symm 0 _ _ isStandard_zero_hemispheres, fun g h => ?_⟩
  have h1 := (stabilised_subset g _ _ h).1 (show (⟨EuclideanSpace.single 3 1, by simp⟩ : S3) ∈ upper
    by simp [upper])
  simp [lower] at h1
  linarith

/-- One stabilisation of the hemispheres gives, up to a diffeomorphism, the two solid tori on the
sides of the Clifford torus, and so a smooth splitting of genus one. -/
theorem exists_stabilised_one_clifford :
    ∃ H₁ H₂, FurtherTheory.IsStabilisedHemispheres 1 H₁ H₂ ∧ IsSmoothHeegaardSplitting 1 H₁ H₂ ∧
      ∃ e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3,
        e '' H₁ = {x : S3 | (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2} ∧
        e '' H₂ =
          {x : S3 | (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 ≤ (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2} := by
  obtain ⟨H₁, H₂, e, hs, h1, h2⟩ := exists_stabilisation_hemispheres_clifford
  refine ⟨H₁, H₂, ⟨_, _, ⟨rfl, rfl⟩, hs⟩, ?_, e, h1, h2⟩
  have h := (h1 ▸ h2 ▸ isSmoothHeegaardSplitting_clifford :
    IsSmoothHeegaardSplitting 1 (e '' H₁) (e '' H₂)).image e.symm
  rwa [← image_comp, ← image_comp, show ⇑e.symm ∘ ⇑e = id from
    funext e.symm_apply_apply, image_id, image_id] at h

/-- Genus one of the narrow notion is not genus zero. -/
theorem exists_stabilised_one_not_zero :
    ∃ H₁ H₂ : Set S3, FurtherTheory.IsStabilisedHemispheres 1 H₁ H₂ ∧
      ¬ FurtherTheory.IsStabilisedHemispheres 0 H₁ H₂ := by
  obtain ⟨K₁, K₂, hs, -⟩ := exists_isStabilisation_no_log
  exact ⟨K₁, K₂, ⟨_, _, ⟨rfl, rfl⟩, hs⟩,
    fun h => (StabilisationSanity.ne_fst_and_ne_univ hs).1 h.1⟩

/-- In each genus `g` some stabilised hemispheres have `g` independent classes on their common
surface that come from the second piece. -/
theorem exists_stabilised_windings (g : ℕ) :
    ∃ H₁ H₂, FurtherTheory.IsStabilisedHemispheres g H₁ H₂ ∧ ∃ f : Fin g → S3 → ℂ,
      (∀ i, Continuous (f i)) ∧ (∀ i, ∀ x ∈ H₂, f i x ≠ 0) ∧
        ∀ n : Fin g → ℤ, (∃ l : S3 → ℂ, ContinuousOn l (H₁ ∩ H₂) ∧
          ∀ x ∈ H₁ ∩ H₂, Complex.exp (l x) = ∏ i, f i x ^ n i) → n = 0 := by
  obtain ⟨K₁, K₂, f, h1, h2, hstep, hf, hg⟩ := exists_stabilisations_windings
  exact ⟨_, _, (stabilised_iff_sequence g _ _).2
      ⟨K₁, K₂, h1, h2, fun i _ => hstep i, rfl, rfl⟩,
    fun i => f i, fun i => hf i, fun i x hx => (hg g).1 i i.2 x hx, (hg g).2⟩

/-- The unit circle of the plane `z = 0`. -/
def unitCircle : Set E3 := {x | x 2 = 0 ∧ dist x 0 = 1}

/-- A wedge of no circles is one point of the plane. -/
theorem isPlanarCircleWedge_zero_iff (Γ : Set E3) :
    IsPlanarCircleWedge 0 Γ ↔ ∃ p : E3, p 2 = 0 ∧ Γ = {p} := by
  constructor
  · rintro ⟨p, c, hp, -, -, rfl⟩
    exact ⟨p, hp, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, Fin.elim0, hp, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- The unit circle is a wedge of one circle. -/
theorem isPlanarCircleWedge_unitCircle : IsPlanarCircleWedge 1 unitCircle := by
  refine ⟨EuclideanSpace.single 0 1, fun _ => 0, by simp, fun i => ⟨by simp, ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  · intro h
    have := congrArg (fun v : E3 => v 0) h
    simp at this
  · ext x
    simp [unitCircle]

/-- A wedge lies in the plane `z = 0`. -/
theorem wedge_subset_plane (g : ℕ) (Γ : Set E3) (h : IsPlanarCircleWedge g Γ) :
    Γ ⊆ {x | x 2 = 0} := by
  obtain ⟨p, c, hp, -, -, rfl⟩ := h
  rintro x (rfl | hx)
  · exact hp
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hi.1

/-- The circles of centres `(0, 1)` and `(0, 2)` through the origin are a wedge of two circles. -/
theorem exists_wedge_two : ∃ Γ, IsPlanarCircleWedge 2 Γ := by
  refine ⟨_, 0, ![!₂[0, 1, 0], !₂[0, 2, 0]], by simp, ?_, ?_, rfl⟩
  · intro i
    fin_cases i <;> refine ⟨by simp, fun h => ?_⟩ <;>
      simpa using congrArg (fun v : E3 => v 1) h
  · intro i j hij
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h2, hi⟩, -, hj⟩
      have hi' := congrArg (· ^ 2) hi
      have hj' := congrArg (· ^ 2) hj
      simp only [dist_eq_norm, Knot.norm_sq_eq_sum_three] at hi' hj'
      ext k
      fin_cases i <;> fin_cases j <;> simp at hij hi' hj' <;>
        fin_cases k <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · rintro rfl
      simp

/-- A point is no wedge of one circle. -/
theorem not_isPlanarCircleWedge_one_singleton (q : E3) : ¬ IsPlanarCircleWedge 1 {q} := by
  rintro ⟨p, c, hp, hc, -, h⟩
  have hpq : p = q := by
    have : p ∈ ({q} : Set E3) := h ▸ mem_insert _ _
    exact this
  have hm : (2 : ℝ) • c 0 - p ∈ ({q} : Set E3) := by
    rw [h]
    refine Or.inr (mem_iUnion.2 ⟨0, ?_, ?_⟩)
    · simp [hp, (hc 0).1]
    · rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
      congr 1
      module
  rw [mem_singleton_iff, ← hpq, sub_eq_iff_eq_add, ← two_smul ℝ p] at hm
  exact (hc 0).2 (smul_right_injective E3 two_ne_zero hm)

/-- The unit circle is no wedge of two circles: two circles of a wedge are different. -/
theorem not_isPlanarCircleWedge_two_unitCircle : ¬ IsPlanarCircleWedge 2 unitCircle := by
  rintro ⟨p, c, hp, hc, hint, h⟩
  have hsub : ∀ i x, x 2 = 0 → dist x (c i) = dist p (c i) → dist x 0 = 1 := by
    intro i x h2 hx
    have : x ∈ unitCircle := h ▸ Or.inr (mem_iUnion.2 ⟨i, h2, hx⟩)
    exact this.2
  have hc0 : ∀ i, c i = 0 ∧ dist p (c i) = 1 := by
    intro i
    have hr : 0 < dist p (c i) := dist_pos.2 (fun e => (hc i).2 e.symm)
    set r := dist p (c i)
    have key : ∀ v : E3, v 2 = 0 → ‖v‖ = 1 → ‖c i + r • v‖ ^ 2 = 1 := by
      intro v hv hn
      have := hsub i (c i + r • v) (by simp [hv, (hc i).1])
        (by simp [dist_eq_norm, norm_smul, hn, r])
      rw [dist_zero_right] at this
      rw [this, one_pow]
    have a := key (EuclideanSpace.single 0 1) (by simp) (by simp)
    have b := key (-EuclideanSpace.single 0 1) (by simp) (by simp)
    have c' := key (EuclideanSpace.single 1 1) (by simp) (by simp)
    have d := key (-EuclideanSpace.single 1 1) (by simp) (by simp)
    simp only [Knot.norm_sq_eq_sum_three] at a b c' d
    simp [(hc i).1] at a b c' d
    have h0 : c i 0 = 0 := by nlinarith
    have h1 : c i 1 = 0 := by nlinarith
    refine ⟨?_, ?_⟩
    · ext k
      fin_cases k <;> simp [h0, h1, (hc i).1]
    · rw [h0, h1] at a
      nlinarith
  have hne := hint 0 1 (by decide)
  rw [(hc0 0).1, (hc0 1).1] at hne
  have hr : dist p 0 = 1 := (hc0 0).1 ▸ (hc0 0).2
  simp only [inter_self, hr] at hne
  have h1 : (EuclideanSpace.single 0 1 : E3) ∈ ({p} : Set E3) := hne ▸ ⟨by simp, by simp⟩
  have h2 : (EuclideanSpace.single 1 1 : E3) ∈ ({p} : Set E3) := hne ▸ ⟨by simp, by simp⟩
  rw [mem_singleton_iff] at h1 h2
  have := congrArg (fun v : E3 => v 0) (h1.trans h2.symm)
  simp at this

/-- Two circles of the plane which cross, here those of centres `(1, 0)` and `(0, 1)` through the
origin and `(1, 1)`, are no wedge of two circles. -/
theorem not_isPlanarCircleWedge_two_crossing :
    ¬ IsPlanarCircleWedge 2 {x : E3 | x 2 = 0 ∧
      (x 0 ^ 2 + x 1 ^ 2 = 2 * x 0 ∨ x 0 ^ 2 + x 1 ^ 2 = 2 * x 1)} := by
  rintro ⟨p, c, hp, hc, hint, h⟩
  have hcirc : ∀ i, (c i 0 = 1 ∧ c i 1 = 0 ∧ dist p (c i) = 1) ∨
      (c i 0 = 0 ∧ c i 1 = 1 ∧ dist p (c i) = 1) := by
    intro i
    set r := dist p (c i)
    have hr : 0 < r := dist_pos.2 (fun e => (hc i).2 e.symm)
    have key : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
        (c i 0 + r * u) ^ 2 + (c i 1 + r * v) ^ 2 = 2 * (c i 0 + r * u) ∨
          (c i 0 + r * u) ^ 2 + (c i 1 + r * v) ^ 2 = 2 * (c i 1 + r * v) := by
      intro u v huv
      have hn : ‖(!₂[u, v, 0] : E3)‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [Knot.norm_sq_eq_sum_three]
        simpa using huv
      have hm : c i + r • (!₂[u, v, 0] : E3) ∈
          insert p (⋃ j, {x : E3 | x 2 = 0 ∧ dist x (c j) = dist p (c j)}) :=
        Or.inr (mem_iUnion.2 ⟨i, by simp [(hc i).1],
          by simp [dist_eq_norm, norm_smul, hn, r]⟩)
      rw [← h] at hm
      simpa using hm.2
    have three : ∀ α β γ α' β' γ' : ℝ,
        (∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 → γ + α * u + β * v = 0 ∨ γ' + α' * u + β' * v = 0) →
        (α = 0 ∧ β = 0 ∧ γ = 0) ∨ (α' = 0 ∧ β' = 0 ∧ γ' = 0) := by
      intro α β γ α' β' γ' hl
      rcases hl 1 0 (by norm_num) with a | a <;> rcases hl (-1) 0 (by norm_num) with b | b <;>
        rcases hl 0 1 (by norm_num) with d | d <;> rcases hl 0 (-1) (by norm_num) with e | e <;>
        rcases hl (3 / 5) (4 / 5) (by norm_num) with f | f <;>
        first
        | (left; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        | (right; refine ⟨?_, ?_, ?_⟩ <;> linarith)
    rcases three (2 * r * (c i 0 - 1)) (2 * r * c i 1)
        (r ^ 2 + c i 0 ^ 2 + c i 1 ^ 2 - 2 * c i 0) (2 * r * c i 0) (2 * r * (c i 1 - 1))
        (r ^ 2 + c i 0 ^ 2 + c i 1 ^ 2 - 2 * c i 1)
        (fun u v huv => (key u v huv).imp (fun e => by linear_combination e - r ^ 2 * huv)
          (fun e => by linear_combination e - r ^ 2 * huv)) with ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ⟩
    · have h0 : c i 0 = 1 := by
        simp [hr.ne'] at hα
        linarith
      have h1 : c i 1 = 0 := by simpa [hr.ne'] using hβ
      rw [h0, h1] at hγ
      exact Or.inl ⟨h0, h1, by nlinarith⟩
    · have h0 : c i 0 = 0 := by simpa [hr.ne'] using hα
      have h1 : c i 1 = 1 := by
        simp [hr.ne'] at hβ
        linarith
      rw [h0, h1] at hγ
      exact Or.inr ⟨h0, h1, by nlinarith⟩
  have hne := hint 0 1 (by decide)
  have hdist : ∀ (i : Fin 2) (x : E3), x 2 = 0 →
      (dist x (c i) = dist p (c i) ↔
        (x 0 - c i 0) ^ 2 + (x 1 - c i 1) ^ 2 = dist p (c i) ^ 2) := by
    intro i x h2
    have := Knot.norm_sq_eq_sum_three (x - c i)
    simp [h2, (hc i).1] at this
    rw [← this, dist_eq_norm x, sq_eq_sq₀ (norm_nonneg _) dist_nonneg]
  rcases hcirc 0 with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
    rcases hcirc 1 with ⟨b0, b1, b2⟩ | ⟨b0, b1, b2⟩
  case inl.inl | inr.inr =>
    have e : c 0 = c 1 := by
      ext k
      fin_cases k <;> simp [a0, a1, b0, b1, (hc 0).1, (hc 1).1]
    rw [e, inter_self] at hne
    have hm : ∀ u v : ℝ, (u - c 1 0) ^ 2 + (v - c 1 1) ^ 2 = 1 → (!₂[u, v, 0] : E3) = p := by
      intro u v huv
      have : (!₂[u, v, 0] : E3) ∈ ({p} : Set E3) := by
        rw [← hne]
        exact ⟨by simp, (hdist 1 _ (by simp)).2 (by rw [b2]; simpa using huv)⟩
      exact this
    have := congrArg (fun v : E3 => v 0)
      ((hm (c 1 0 + 1) (c 1 1) (by ring)).trans (hm (c 1 0 - 1) (c 1 1) (by ring)).symm)
    simp at this
    linarith
  case inl.inr | inr.inl =>
    have hm : ∀ u : ℝ, u = 0 ∨ u = 1 → (!₂[u, u, 0] : E3) = p := by
      intro u hu
      have : (!₂[u, u, 0] : E3) ∈ ({p} : Set E3) := by
        rw [← hne]
        refine ⟨⟨by simp, (hdist 0 _ (by simp)).2 ?_⟩, by simp, (hdist 1 _ (by simp)).2 ?_⟩
        · rcases hu with rfl | rfl <;> simp [a0, a1, a2]
        · rcases hu with rfl | rfl <;> simp [b0, b1, b2]
      exact this
    have := congrArg (fun v : E3 => v 0) ((hm 0 (Or.inl rfl)).trans (hm 1 (Or.inr rfl)).symm)
    simp at this

/-- A point is a planar wedge of no circles. -/
theorem isPlanarCircleWedge_zero_singleton : IsPlanarCircleWedge 0 ({0} : Set E3) :=
  ⟨0, Fin.elim0, by simp, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A homeomorphism of space carries a planar wedge of circles onto a finite polyhedron. -/
theorem exists_polyhedron_wedge {g : ℕ} {Γ : Set E3} (hΓ : IsPlanarCircleWedge g Γ) :
    ∃ (h : E3 ≃ₜ E3) (K : Geometry.SimplicialComplex ℝ E3), K.faces.Finite ∧ h '' Γ = K.space := by
  obtain ⟨p, c, hp, hc, hcc, rfl⟩ := hΓ
  exact PlanarWedge.exists_polyhedron hp hc hcc

/-- **Every planar wedge of circles has regular neighbourhoods**: a homeomorphism of space carries
it onto a finite polyhedron, and a smooth function without other critical points near it cuts it
out. -/
theorem exists_isRegularNeighbourhood_wedge {g : ℕ} {Γ : Set E3} (hΓ : IsPlanarCircleWedge g Γ) :
    ∃ N, IsSmoothRegularNeighbourhood Γ N := by
  have ht := exists_polyhedron_wedge hΓ
  obtain ⟨p, c, hp, hc, hcc, rfl⟩ := hΓ
  obtain ⟨ρ, ε, hε, hρ, hnn, hzero, hN, hreg, -⟩ := PlanarWedge.exists_function hp hc hcc
  exact ⟨{x | ρ x ≤ ε}, ht, hN, ρ, ε, hε, hρ, hnn, hzero, rfl, hreg⟩

/-- The closed unit ball is a regular neighbourhood of its centre. -/
theorem isRegularNeighbourhood_ball :
    IsSmoothRegularNeighbourhood ({0} : Set E3) (closedBall 0 1) := by
  refine ⟨exists_polyhedron_wedge isPlanarCircleWedge_zero_singleton, isCompact_closedBall _ _,
    fun x => ‖x‖ ^ 2, 1, one_pos, contDiff_norm_sq ℝ,
    fun x => sq_nonneg _, fun x => by simp, ?_, fun x _ hx => ?_⟩
  · ext x
    simp [sq_le_one_iff_abs_le_one]
  · rw [fderiv_norm_sq_apply]
    intro h
    have h2 := congrArg (fun L : E3 →L[ℝ] ℝ => L x) h
    simp at h2
    exact hx h2

/-- The solid torus `z² + (x² + y² - 1)² ≤ 1/2` is a regular neighbourhood of the unit circle. -/
theorem isRegularNeighbourhood_solidTorus :
    IsSmoothRegularNeighbourhood unitCircle
      {q : E3 | q 2 ^ 2 + (q 0 ^ 2 + q 1 ^ 2 - 1) ^ 2 ≤ 1 / 2} := by
  refine ⟨exists_polyhedron_wedge isPlanarCircleWedge_unitCircle,
    ?_, fun q => q 2 ^ 2 + (q 0 ^ 2 + q 1 ^ 2 - 1) ^ 2, 1 / 2, by norm_num, by fun_prop,
    fun x => by positivity, fun x => ?_, rfl, fun x hx hΓ h => ?_⟩
  · refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun q hq => ?_
    have := Knot.norm_sq_eq_sum_three q
    simp only [mem_ofPred_eq] at hq
    rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg q, sq_nonneg (q 0 ^ 2 + q 1 ^ 2 - 2), sq_nonneg (q 2)]
  · simp only [unitCircle, mem_ofPred_eq, dist_zero_right]
    constructor
    · intro h
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 + x 1 ^ 2 - 1), sq_nonneg (x 2)]
      refine ⟨h2, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_⟩
      rw [Knot.norm_sq_eq_sum_three]
      nlinarith
    · rintro ⟨h2, hn⟩
      have := Knot.norm_sq_eq_sum_three x
      rw [hn, h2] at this
      nlinarith
  · have key : ∀ v : E3, (fderiv ℝ (fun q : E3 =>
        q 2 ^ 2 + (q 0 ^ 2 + q 1 ^ 2 - 1) ^ 2) x) v =
        2 * x 2 * v 2 + 2 * (x 0 ^ 2 + x 1 ^ 2 - 1) * (2 * x 0 * v 0 + 2 * x 1 * v 1) := by
      intro v
      rw [← (DifferentiableAt.lineDeriv_eq_fderiv (by fun_prop))]
      refine HasLineDerivAt.lineDeriv ?_
      simp only [HasLineDerivAt]
      have hl : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := fun i => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
      refine ((hl 2).pow 2 |>.add ((((hl 0).pow 2).add ((hl 1).pow 2)).sub_const 1 |>.pow 2)
        ).congr_deriv ?_
      simp
    have a := key (EuclideanSpace.single 2 1)
    have b := key (!₂[x 0, x 1, 0])
    rw [h] at a b
    simp at a b
    apply hΓ
    simp only [mem_ofPred_eq] at hx
    rw [a] at hx
    refine ⟨a, (sq_eq_sq₀ dist_nonneg zero_le_one).1 ?_⟩
    rw [dist_zero_right, Knot.norm_sq_eq_sum_three, a]
    rcases b with b | b
    · nlinarith
    · nlinarith

/-- The function `(4 z² + (‖q‖² - 1)²) / (‖q‖² + 1)²`, cutting out the unit circle. -/
def cliffordQuotient (q : E3) : ℝ :=
  (4 * q 2 ^ 2 + (‖q‖ ^ 2 - 1) ^ 2) / (‖q‖ ^ 2 + 1) ^ 2

/-- The solid torus `cliffordQuotient ≤ 1/2` of space, which inverse stereographic projection
takes onto one side of the Clifford torus, is a regular neighbourhood of the unit circle. -/
theorem isRegularNeighbourhood_cliffordTorus :
    IsSmoothRegularNeighbourhood unitCircle {q : E3 | cliffordQuotient q ≤ 1 / 2} := by
  have hd : ∀ q : E3, (0 : ℝ) < (‖q‖ ^ 2 + 1) ^ 2 := fun q => by positivity
  have hsm : ContDiff ℝ ∞ cliffordQuotient := by
    have hn : ContDiff ℝ ∞ fun q : E3 => ‖q‖ ^ 2 := contDiff_norm_sq ℝ
    unfold cliffordQuotient
    exact ((contDiff_const.mul ((contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).pow 2)).add
      ((hn.sub contDiff_const).pow 2)).div ((hn.add contDiff_const).pow 2) fun q => (hd q).ne'
  refine ⟨exists_polyhedron_wedge isPlanarCircleWedge_unitCircle,
    ?_, cliffordQuotient, 1 / 2, by norm_num, hsm,
    fun q => div_nonneg (by positivity) (hd q).le, fun q => ?_, rfl, fun q hq hΓ h => ?_⟩
  · refine (isCompact_closedBall (0 : E3) 3).of_isClosed_subset
      (isClosed_le hsm.continuous continuous_const) fun q hq => ?_
    rw [mem_ofPred_eq, cliffordQuotient, div_le_iff₀ (hd q)] at hq
    rw [mem_closedBall, dist_zero_right]
    by_contra hn
    have h9 : (3 : ℝ) ^ 2 < ‖q‖ ^ 2 := pow_lt_pow_left₀ (not_le.1 hn) (by norm_num) two_ne_zero
    have h8 : 9 * ‖q‖ ^ 2 ≤ (‖q‖ ^ 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (q 2)]
  · rw [cliffordQuotient, div_eq_zero_iff]
    simp only [unitCircle, mem_ofPred_eq, dist_zero_right, (hd q).ne', or_false]
    constructor
    · intro h
      refine ⟨by nlinarith [sq_nonneg (q 2), sq_nonneg (‖q‖ ^ 2 - 1)],
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [sq_nonneg (q 2)])⟩
    · rintro ⟨h2, hn⟩
      rw [h2, hn]
      norm_num
  have key : ∀ v : E3, fderiv ℝ cliffordQuotient q v * ((‖q‖ ^ 2 + 1) ^ 2) ^ 2 =
      (8 * q 2 * v 2 + 2 * (‖q‖ ^ 2 - 1) * (2 * (q 0 * v 0 + q 1 * v 1 + q 2 * v 2))) *
          (‖q‖ ^ 2 + 1) ^ 2 -
        (4 * q 2 ^ 2 + (‖q‖ ^ 2 - 1) ^ 2) *
          (2 * (‖q‖ ^ 2 + 1) * (2 * (q 0 * v 0 + q 1 * v 1 + q 2 * v 2))) := by
    intro v
    rw [← (((hsm.differentiable (by simp)) q)).lineDeriv_eq_fderiv,
      ← eq_div_iff (pow_ne_zero 2 (hd q).ne')]
    refine HasLineDerivAt.lineDeriv ?_
    simp only [HasLineDerivAt]
    have hl : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (q + t • v) i) (v i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q i)
    have hn : HasDerivAt (fun t : ℝ => ‖q + t • v‖ ^ 2)
        (2 * (q 0 * v 0 + q 1 * v 1 + q 2 * v 2)) 0 := by
      simp only [Knot.norm_sq_eq_sum_three]
      refine ((((hl 0).pow 2).add ((hl 1).pow 2)).add ((hl 2).pow 2)).congr_deriv ?_
      simp
      ring
    have h := ((((hl 2).pow 2).const_mul 4).add ((hn.sub_const 1).pow 2)).div
      ((hn.add_const 1).pow 2) (by simp; positivity)
    refine h.congr_deriv ?_
    simp
    ring
  simp only [mem_ofPred_eq, cliffordQuotient, div_le_iff₀ (hd q)] at hq
  have hn := Knot.norm_sq_eq_sum_three q
  have hxy : 0 < q 0 ^ 2 + q 1 ^ 2 := by nlinarith [hd q]
  have a := key (EuclideanSpace.single 2 1)
  have b := key !₂[q 0, q 1, 0]
  rw [h] at a b
  simp at a b
  have hz : q 2 = 0 := by
    have e : q 2 * ((‖q‖ ^ 2 + 1) * (16 * (q 0 ^ 2 + q 1 ^ 2))) = 0 := by
      linear_combination -a + (-16 * q 2 * (‖q‖ ^ 2 + 1)) * hn
    simpa [hxy.ne', (by positivity : ‖q‖ ^ 2 + 1 ≠ 0)] using e
  rw [hz] at b hn
  have hb : (q 0 ^ 2 + q 1 ^ 2) * (‖q‖ ^ 2 + 1) * (‖q‖ ^ 2 - 1) = 0 := by
    linear_combination (-1 / 8 : ℝ) * b
  simp [hxy.ne', (by positivity : ‖q‖ ^ 2 + 1 ≠ 0), sub_eq_zero] at hb
  refine hΓ ⟨hz, ?_⟩
  rw [dist_zero_right]
  exact hb.resolve_right (by linarith [norm_nonneg q])

/-- The link with the picture in space: some standard splitting of genus one is carried by a
diffeomorphism of the sphere onto a regular neighbourhood of a wedge of one circle and the closure
of its complement. -/
theorem exists_isStandard_one_regularNeighbourhood :
    ∃ H₁ H₂, IsStandardHeegaardSplitting 1 H₁ H₂ ∧ ∃ (e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (Γ N : Set E3),
      IsPlanarCircleWedge 1 Γ ∧ IsSmoothRegularNeighbourhood Γ N ∧
        e '' H₁ = Knot.stereoInv '' N ∧ e '' H₂ = closure (Knot.stereoInv '' N)ᶜ := by
  obtain ⟨H₁, H₂, e, hs, h1, h2⟩ := exists_stabilisation_hemispheres_clifford
  have hd : ∀ q : E3, (0 : ℝ) < ‖q‖ ^ 2 + 1 := fun q => by positivity
  have hmem : ∀ q : E3, Knot.stereoInv q ∈
      {x : S3 | (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 ≤ (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2} ↔
        cliffordQuotient q ≤ 1 / 2 := fun q => by
    have hn := Knot.norm_sq_eq_sum_three q
    have hd' := hd q
    simp only [mem_ofPred_eq, Knot.stereoInv_apply, cliffordQuotient]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, ← add_div]
    rw [div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  have himg : e '' H₁ = Knot.stereoInv '' {q | cliffordQuotient q ≤ 1 / 2} := by
    rw [h1]
    ext x
    constructor
    · intro hx
      obtain ⟨q, rfl⟩ : x ∈ range Knot.stereoInv := by
        rw [Knot.range_stereoInv]
        intro e3
        have hs : ‖(x : E4)‖ = 1 := norm_eq_of_mem_sphere x
        have h4 := Knot.norm_sq_eq_sum_four (x : E4)
        simp at e3
        simp only [mem_ofPred_eq] at hx
        nlinarith
      exact ⟨q, (hmem q).1 hx, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hmem q).2 hq
  refine ⟨H₁, H₂, ⟨_, _, isStandard_zero_hemispheres, Or.inl hs⟩, e, _, _,
    isPlanarCircleWedge_unitCircle, isRegularNeighbourhood_cliffordTorus, himg, ?_⟩
  obtain ⟨φ, χ, -, -, -, -, -, -, -, -, hH₁, hH₂⟩ := hs
  rw [← himg, hH₂, show ⇑e = ⇑e.toHomeomorph from rfl, Homeomorph.image_closure,
    image_compl_eq e.toHomeomorph.bijective]

/-- The set lies in the interior of each of its regular neighbourhoods. -/
theorem subset_interior {Γ N : Set E3} (h : IsSmoothRegularNeighbourhood Γ N) :
    Γ ⊆ interior N := by
  obtain ⟨-, -, ρ, ε, hε, hρ, -, hz, rfl, -⟩ := h
  intro x hx
  refine interior_maximal (fun y hy => le_of_lt hy)
    (isOpen_lt hρ.continuous continuous_const) ?_
  show ρ x < ε
  rw [(hz x).2 hx]
  exact hε

/-- A regular neighbourhood contains smaller ones inside every open set around the set. -/
theorem exists_subset_open {Γ N U : Set E3} (h : IsSmoothRegularNeighbourhood Γ N)
    (hU : IsOpen U) (hΓ : Γ ⊆ U) : ∃ N' ⊆ U, IsSmoothRegularNeighbourhood Γ N' := by
  obtain ⟨hΓt, hN, ρ, ε, hε, hρ, hnn, hz, rfl, hc⟩ := h
  obtain ⟨δ, hδ, hδε, hδU⟩ : ∃ δ > 0, δ ≤ ε ∧ {x | ρ x ≤ δ} ⊆ U := by
    rcases ({x | ρ x ≤ ε} \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨ε, hε, le_rfl, sdiff_eq_empty.1 he⟩
    obtain ⟨m, hm, hmin⟩ := (IsCompact.diff hN hU).exists_isMinOn hne hρ.continuous.continuousOn
    have hpos : 0 < ρ m :=
      lt_of_le_of_ne (hnn m) fun e => hm.2 (hΓ ((hz m).1 e.symm))
    have hle : ρ m ≤ ε := hm.1
    refine ⟨ρ m / 2, half_pos hpos, by linarith, fun x (hx : ρ x ≤ ρ m / 2) => ?_⟩
    by_contra hxU
    have : ρ m ≤ ρ x := hmin ⟨show ρ x ≤ ε by linarith, hxU⟩
    linarith
  refine ⟨_, hδU, hΓt, hN.of_isClosed_subset (isClosed_le hρ.continuous continuous_const)
    fun x hx => le_trans hx hδε, ρ, δ, hδ, hρ, hnn, hz, rfl,
    fun x hx => hc x (le_trans hx hδε)⟩

/-- The whole space is no regular neighbourhood. -/
theorem not_isRegularNeighbourhood_univ (Γ : Set E3) :
    ¬ IsSmoothRegularNeighbourhood Γ univ :=
  fun h => noncompact_univ E3 h.2.1

/-- Every component of a regular neighbourhood meets the set. -/
theorem component_meets {Γ N : Set E3} (h : IsSmoothRegularNeighbourhood Γ N) {x : E3}
    (hx : x ∈ N) : (connectedComponentIn N x ∩ Γ).Nonempty := by
  obtain ⟨-, hN, ρ, ε, hε, hρ, hnn, hz, rfl, hc⟩ := h
  have hcl : IsClosed {y | ρ y ≤ ε} := isClosed_le hρ.continuous continuous_const
  have hC : IsClosed (connectedComponentIn {y | ρ y ≤ ε} x) := by
    refine isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx))
        ((closure_mono (connectedComponentIn_subset _ _)).trans_eq hcl.closure_eq))
  obtain ⟨m, hm, hmin⟩ := (hN.of_isClosed_subset hC (connectedComponentIn_subset _ _)
    ).exists_isMinOn ⟨x, mem_connectedComponentIn hx⟩ hρ.continuous.continuousOn
  refine ⟨m, hm, ?_⟩
  by_contra hmΓ
  have hmN : ρ m ≤ ε := connectedComponentIn_subset {y | ρ y ≤ ε} x hm
  obtain ⟨v, hv⟩ : ∃ v : E3, fderiv ℝ ρ m v < 0 := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ ρ m v ≠ 0 := by
      by_contra hc'
      push Not at hc'
      exact hc m hmN hmΓ (ContinuousLinearMap.ext fun v => hc' v)
    rcases lt_or_gt_of_ne hv with h' | h'
    · exact ⟨v, h'⟩
    · exact ⟨-v, by simpa using h'⟩
  have hl : HasDerivAt (fun t : ℝ => m + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add m
  have hd : HasDerivAt (fun t : ℝ => ρ (m + t • v)) (fderiv ℝ ρ m v) 0 := by
    have hf : HasFDerivAt ρ (fderiv ℝ ρ m) m :=
      ((hρ.differentiable (by simp)) m).hasFDerivAt
    exact (by simpa using hf : HasFDerivAt ρ (fderiv ℝ ρ m) (m + (0 : ℝ) • v)).comp_hasDerivAt 0 hl
  obtain ⟨r, hr, hrt⟩ : ∃ r > 0, ∀ t ∈ Ioc (0 : ℝ) r, ρ (m + t • v) < ρ m := by
    have := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (eventually_lt_nhds hv)
    rw [eventually_nhdsWithin_iff] at this
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
    have ht' := hb (show dist t 0 < δ by
      rw [dist_zero_right, Real.norm_of_nonneg ht.1.le]
      linarith [ht.2]) ht.1.ne'
    rw [slope_def_field, div_lt_iff₀ (by simpa using ht.1)] at ht'
    simpa [sub_lt_iff_lt_add] using ht'
  have hseg : (fun t : ℝ => m + t • v) '' Icc 0 r ⊆ {y | ρ y ≤ ε} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | htpos
    · simpa using hmN
    · exact (hrt t ⟨htpos, ht.2⟩).le.trans hmN
  have hsub := (isPreconnected_Icc.image _ (by fun_prop)).subset_connectedComponentIn
    (show m ∈ (fun t : ℝ => m + t • v) '' Icc 0 r from ⟨0, left_mem_Icc.2 hr.le, by simp⟩) hseg
  rw [← connectedComponentIn_eq hm] at hsub
  have h1 : ρ m ≤ ρ (m + r • v) := hmin (hsub ⟨r, right_mem_Icc.2 hr.le, rfl⟩)
  linarith [hrt r ⟨hr, le_rfl⟩]

/-- A double well with wells at the origin and at `(5, 0, 0)`. -/
def doubleWell (x : E3) : ℝ := ‖x‖ ^ 2 * (‖x - !₂[5, 0, 0]‖ ^ 2 + 1 / 100)

/-- Two balls are no regular neighbourhood of the centre of one: every component of a regular
neighbourhood meets the set. -/
theorem not_isRegularNeighbourhood_two_balls :
    ¬ IsSmoothRegularNeighbourhood ({0} : Set E3) {x | doubleWell x ≤ 1} := by
  rintro ⟨-, hN, ρ, ε, hε, hρ, hnn, hz, hNeq, hc⟩
  have sep : ∀ x : E3, x 0 = 5 / 2 → ¬ doubleWell x ≤ 1 := by
    intro x hx
    simp only [doubleWell, Knot.norm_sq_eq_sum_three]
    simp [hx]
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 1 * x 2), sq_nonneg (x 1 ^ 2),
      sq_nonneg (x 2 ^ 2)]
  have hS : IsCompact ({x | doubleWell x ≤ 1} ∩ {x : E3 | 5 / 2 ≤ x 0}) :=
    hN.inter_right (isClosed_le continuous_const (by fun_prop))
  have ha : (!₂[5, 0, 0] : E3) ∈ {x | doubleWell x ≤ 1} ∩ {x : E3 | 5 / 2 ≤ x 0} := by
    refine ⟨?_, by norm_num⟩
    simp only [mem_ofPred_eq, doubleWell, Knot.norm_sq_eq_sum_three]
    simp
    norm_num
  obtain ⟨m, hm, hmin⟩ := hS.exists_isMinOn ⟨_, ha⟩ hρ.continuous.continuousOn
  have hm0 : m ∉ ({0} : Set E3) := by
    rintro rfl
    have : (5 : ℝ) / 2 ≤ (0 : E3) 0 := hm.2
    simp at this
    linarith
  have hmε : ρ m ≤ ε := by
    have := hm.1
    rwa [hNeq] at this
  have hmgt : 5 / 2 < m 0 := lt_of_le_of_ne hm.2 fun e => sep m e.symm hm.1
  refine hc m hm.1 hm0 (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [(isOpen_lt continuous_const
    (show Continuous fun y : E3 => y 0 by fun_prop)).mem_nhds hmgt] with y hy
  by_cases hyN : doubleWell y ≤ 1
  · exact hmin ⟨hyN, hy.le⟩
  · have : ε < ρ y := by
      by_contra hle
      exact hyN (show y ∈ {x | doubleWell x ≤ 1} by rw [hNeq]; exact not_lt.1 hle)
    linarith

/-- A ball is no regular neighbourhood of its boundary sphere. -/
theorem not_isRegularNeighbourhood_sphere (R : ℝ) (hR : 1 ≤ R) :
    ¬ IsSmoothRegularNeighbourhood (sphere (0 : E3) 1) (closedBall 0 R) := by
  rintro ⟨-, -, ρ, ε, -, hρ, hnn, hz, -, hc⟩
  obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall (0 : E3) 1).exists_isMaxOn
    ⟨0, by simp⟩ hρ.continuous.continuousOn
  have h0 : 0 < ρ 0 := lt_of_le_of_ne (hnn 0) fun e => by
    have := (hz 0).1 e.symm
    simp at this
  have hm1 : m ∉ sphere (0 : E3) 1 := fun h1 => by
    have h2 : ρ 0 ≤ ρ m := hmax (show (0 : E3) ∈ closedBall (0 : E3) 1 by simp)
    rw [(hz m).2 h1] at h2
    linarith
  have hball : m ∈ ball (0 : E3) 1 := by
    rw [mem_ball]
    exact lt_of_le_of_ne hm fun h => hm1 h
  refine hc m (closedBall_subset_closedBall hR hm) hm1 (IsLocalMax.fderiv_eq_zero ?_)
  exact hmax.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)

/-- Half a ball and half a spheroid, glued along a disc with a boundary that is once and not twice
differentiable, are no regular neighbourhood of the centre. -/
theorem not_isRegularNeighbourhood_kinkedBody :
    ¬ IsSmoothRegularNeighbourhood ({0} : Set (EuclideanSpace ℝ (Fin 3))) kinkedBody := by
  rintro ⟨-, -, ρ, ε, -, hρ, -, -, hN, hc⟩
  obtain ⟨hm, h0⟩ := exists_fderiv_eq_zero_of_kinkedBody hρ hN
  exact hc _ hm (by simp) h0

/-- **A set without a triangulation has no regular neighbourhood.**  The comb, a segment with
infinitely many teeth that approach a limit tooth, is cut out by a smooth function with no other
critical points and with compact sublevel sets, but it is not locally connected. -/
theorem not_isRegularNeighbourhood_comb (N : Set E3) :
    ¬ IsSmoothRegularNeighbourhood Comb.comb N :=
  fun h => Comb.not_exists_polyhedron h.1

/-- **Agreement with piecewise linear topology.**  Every derived neighbourhood of a compact
polyhedron, the union of the simplices that meet it in a first derived subdivision of a complex
around it, is the image of a regular neighbourhood under an isotopy with compact support. -/
theorem exists_isotopic_derivedNeighbourhood {X R : Set E3} (h : IsDerivedNeighbourhood X R) :
    ∃ N, IsSmoothRegularNeighbourhood X N ∧ Surface.IsotopicWithCompactSupport N R :=
  h.exists_smooth

/-- **Agreement for wedges of circles.**  A homeomorphism `f` of space carries a wedge of round
circles in a plane onto a compact polyhedron, and every derived neighbourhood of this polyhedron is
isotopic to the image of a regular neighbourhood of the wedge. -/
theorem exists_isotopic_derivedNeighbourhood_wedge {g : ℕ} {Γ : Set E3}
    (hΓ : IsPlanarCircleWedge g Γ) : ∃ f : E3 ≃ₜ E3, (∃ R, IsDerivedNeighbourhood (f '' Γ) R) ∧
      ∀ R, IsDerivedNeighbourhood (f '' Γ) R → ∃ N, IsSmoothRegularNeighbourhood Γ N ∧
        Surface.IsotopicWithCompactSupport (f '' N) R :=
  hΓ.exists_isSmoothRegularNeighbourhood

end Manifold3.WaldhausenSphereSanity

end
