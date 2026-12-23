/-
The loops x₁, x₂ and y among the simple closed curves of the twice-punctured disc.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Skein.CurveClassIsotopy
import Canon.Lemmas.Skein.ThreadedIndependent
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurveDegree
import Canon.Lemmas.Surface.SimpleLoopDegree

/-!
# The loops of the twice-punctured disc up to isotopy

The pictures of Lê's loops `x₁`, `x₂` and `y` show simple closed curves of the twice-punctured disc
around the first hole alone, around the second hole alone and around both holes.  This file proves
that each of these descriptions determines one isotopy class, the class of the circle under
`firstLoop`, `secondLoop` or `outerLoop`, and that a simple closed curve around neither of the holes
bounds a disc.

## Main definitions and results

* `Skein.TwicePuncturedDisc.IsInside`: a point of the plane inside a closed curve.
* `Skein.TwicePuncturedDisc.exists_isotopy_iff_and_exists_disc_iff`: the isotopy classes of the
  simple closed curves of the twice-punctured disc.
-/

open Set Function TopologicalSpace SqrtSection ContinuousLog Jordan
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The inside of a simple closed curve of the plane -/

/-- The origin lies inside a simple closed curve of the plane exactly when the curve winds around
it. -/
theorem isBounded_connectedComponentIn_iff (g : C(Circle, ℂ)) (hg : Injective g)
    (h0 : ∀ z, g z ≠ 0) : Bornology.IsBounded (connectedComponentIn (range g)ᶜ 0) ↔
      ¬ Even (Circle.degree (Surface.Disc.directionFrom 0 g h0)) := by
  constructor
  · intro hb he
    have h1 := Surface.SimpleLoop.natAbs_degree_directionFrom_zero_le_one g hg h0
    have hd : Circle.degree (Surface.Disc.directionFrom 0 g h0) = 0 := by
      obtain ⟨m, hm⟩ := he
      omega
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hd
    -- a logarithm of the identity along the curve
    have hlog : HasLogOn (fun w : ℂ => w) (range g) := by
      have h2 : HasLogOn (fun z : Circle => g z) univ := by
        refine ⟨fun z => (Real.log ‖g z‖ : ℝ) + φ z * Complex.I, ?_, fun z _ => ?_⟩
        · have : Continuous fun z => Real.log ‖g z‖ :=
            (g.continuous.norm).log fun z => norm_ne_zero_iff.2 (h0 z)
          exact Continuous.continuousOn (by fun_prop)
        · have h3 := congrArg (fun u : Circle => (u : ℂ)) (hφ z)
          rw [Surface.Disc.coe_directionFrom, sub_zero, Circle.coe_exp] at h3
          rw [Complex.exp_add, ← h3, ← Complex.ofReal_exp,
            Real.exp_log (norm_pos_iff.2 (h0 z)), mul_div_cancel₀ _
              (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z)))]
      have h4 : ContinuousOn (invFunOn g univ) (g '' univ) :=
        continuousOn_invFunOn isCompact_univ g.continuous.continuousOn hg.injOn
      have h5 := h2.comp h4 (mapsTo_univ _ _)
      rw [image_univ] at h5
      refine h5.congr fun w hw => ?_
      rw [← image_univ] at hw
      exact (invFunOn_eq hw).symm
    have h6 := eq_zero_of_hasLogOn_zpow_mul (isCompact_range g.continuous)
      (fun ⟨z, hz⟩ => h0 z hz) hb (h := fun _ => 1) (d := 1) continuousOn_const
      (fun _ _ => one_ne_zero) (hlog.congr fun w _ => by simp)
    exact one_ne_zero h6
  · intro he
    by_contra hb
    have h1 := Surface.SimpleLoop.nullhomotopic_directionFrom_of_not_isBounded g h0 hb
    rw [← Circle.degree_eq_zero_iff_nullhomotopic] at h1
    exact he (h1 ▸ Even.zero)

/-- The point `p` of the plane lies *inside* the closed curve `γ` of the twice-punctured disc: it
lies in a bounded component of the complement of the curve. -/
def IsInside (γ : ℝ → Opens.interior twicePuncturedDisc) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  Bornology.IsBounded (connectedComponentIn (range fun t => (γ t : EuclideanSpace ℝ (Fin 2)))ᶜ p)

/-- The plane, read from the centre `(a, 0)` of a hole. -/
def planeFrom (a : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ᵢ ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toIsometryEquiv.trans (IsometryEquiv.subRight (a : ℂ))

/-- On the disc it is the coordinate centred at `(a, 0)`. -/
theorem planeFrom_coe (a : ℝ) (p : Opens.interior twicePuncturedDisc) :
    planeFrom a p = holeCoord a p := by
  apply Complex.ext <;>
    simp [planeFrom, holeCoord, Complex.orthonormalBasisOneI]

theorem planeFrom_self (a : ℝ) : planeFrom a !₂[a, 0] = 0 := by
  apply Complex.ext <;> simp [planeFrom]

/-- Inside a curve, read from the centre of a hole. -/
theorem isInside_iff (γ : ℝ → Opens.interior twicePuncturedDisc) {a : ℝ} (ha : a = 2 ∨ a = -2) :
    IsInside γ !₂[a, 0] ↔
      Bornology.IsBounded (connectedComponentIn (range fun t => holeCoord a (γ t))ᶜ 0) := by
  have hr : (range fun t => holeCoord a (γ t))ᶜ =
      planeFrom a '' (range fun t => (γ t : EuclideanSpace ℝ (Fin 2)))ᶜ := by
    rw [image_compl_eq (planeFrom a).bijective, ← range_comp]
    exact congrArg (fun f => (range f)ᶜ) (funext fun t => (planeFrom_coe a (γ t)).symm)
  have hm : !₂[a, 0] ∈ (range fun t => (γ t : EuclideanSpace ℝ (Fin 2)))ᶜ := by
    rintro ⟨t, ht⟩
    refine holeCoord_ne_zero ha (γ t) ?_
    rw [← planeFrom_coe]
    exact (congrArg (planeFrom a) ht).trans (planeFrom_self a)
  have h := (planeFrom a).toHomeomorph.image_connectedComponentIn hm
  rw [IsometryEquiv.coe_toHomeomorph, ← hr, planeFrom_self] at h
  rw [← h, IsInside]
  refine ⟨fun hb => (planeFrom a).isometry.lipschitz.isBounded_image hb, fun hb => ?_⟩
  have h1 := (planeFrom a).symm.isometry.lipschitz.isBounded_image hb
  rwa [← image_comp, (planeFrom a).symm_comp_self, image_id] at h1

/-- The coordinate centred at a hole has a square root along a simple closed curve exactly when the
hole is not inside the curve. -/
theorem hasSqrtOn_holeCoord_iff {γ : ℝ → Opens.interior twicePuncturedDisc}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) {a : ℝ} (ha : a = 2 ∨ a = -2) :
    HasSqrtOn (holeCoord a) (range γ) ↔ ¬ IsInside γ !₂[a, 0] := by
  obtain ⟨c, hc, -, -, hr⟩ := exists_circle_of_periodic hγ hγp himm hinj
  let u : C(Opens.interior twicePuncturedDisc, ℂ) := ⟨holeCoord a, continuous_holeCoord a⟩
  have hu : ∀ p, u p ≠ 0 := holeCoord_ne_zero ha
  have hui : Injective u := fun p q h => Subtype.ext ((planeFrom a).injective (by
    rw [planeFrom_coe, planeFrom_coe]
    exact h))
  have hg : range (u.comp c) = range fun t => holeCoord a (γ t) := by
    rw [ContinuousMap.coe_comp, range_comp, hr, ← range_comp]
    rfl
  have h1 := isBounded_connectedComponentIn_iff (u.comp c) (hui.comp hc) fun z => hu _
  have h2 := hasSqrtOn_range_iff_even_degree (Surface.Disc.directionFrom 0 u hu) c hc
  rw [isInside_iff γ ha, ← hg, h1, not_not, ← hr]
  refine Iff.trans ?_ h2
  -- a function and its direction have square roots together
  let r : Opens.interior twicePuncturedDisc → ℂ := fun x => (√‖u x‖ : ℝ)
  have hrc : Continuous r := by fun_prop
  have hr0 (x) : r x ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (norm_pos_iff.2 (hu x)))
  have hr2 (x) : u x = Surface.Disc.directionFrom 0 u hu x * r x ^ 2 := by
    rw [Surface.Disc.coe_directionFrom, sub_zero, ← Complex.ofReal_pow,
      Real.sq_sqrt (norm_nonneg _),
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hu x)))]
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨fun x => σ x / r x, hσ.div hrc.continuousOn fun x _ => hr0 x, fun x hx => ?_⟩
    rw [div_pow, h x hx, show holeCoord a x = u x from rfl, hr2 x,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (hr0 x))]
  · rintro ⟨σ, hσ, h⟩
    exact ⟨fun x => σ x * r x, hσ.mul hrc.continuousOn, fun x hx => by
      rw [mul_pow, h x hx, show holeCoord a x = u x from rfl, hr2 x]⟩

section Curves

variable {γ : ℝ → Opens.interior twicePuncturedDisc}

/-- The winding character of a hole on the class of a simple closed curve: `-1` if the hole is
inside the curve, and `1` otherwise. -/
theorem windingChar_curveClass (R : Type*) [CommRing R] (A : Rˣ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) {a : ℝ} (ha : a = 2 ∨ a = -2)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    (IsInside γ !₂[a, 0] →
      windingChar R A ha hA (curveClass orientation R A (range γ)) = -1) ∧
    (¬ IsInside γ !₂[a, 0] →
      windingChar R A ha hA (curveClass orientation R A (range γ)) = 1) := by
  obtain ⟨c, hc, -, -, hr⟩ := exists_circle_of_periodic hγ hγp himm hinj
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := 𝓡 2) (γ := fun _ : Fin 1 => γ)
    (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
    (fun i j t t' e => ⟨Subsingleton.elim i j, hinj t t' e⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num : (-1 : ℝ) < 1)
  rw [iUnion_const] at hL
  rw [curveClass_eq_mk_of_coe_eq orientation R A hL, windingChar_mk,
    L.sqrtSign_eq_prod_range (holeCoord a) (γ := fun _ : Fin 1 => c)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (by rw [hL, iUnion_const, hr]),
    Fin.prod_univ_one, hr]
  have h := hasSqrtOn_holeCoord_iff hγ hγp himm hinj ha
  exact ⟨fun hi => by rw [pieceSign_of_not_hasSqrtOn (fun hs => h.1 hs hi)]; simp,
    fun hi => by rw [pieceSign_of_hasSqrtOn (h.2 hi)]; simp⟩

end Curves

/-! ### Isotopies -/

section Transport

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace (EuclideanHalfSpace 2) F₀]
  [IsManifold (𝓡∂ 2) ∞ F₀] [T2Space F₀]

/-- A diffeomorphism with a surface over the half-plane carries isotopies to isotopies. -/
theorem exists_isotopy_iff_smoothIsotopic (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ F₀) (C D : Set F) :
    (∃ Ψ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × F),
      (∀ x, (Ψ x).1 = x.1) ∧ (∀ p, Ψ (0, p) = (0, p)) ∧ (fun p => (Ψ (1, p)).2) '' C = D) ↔
      Surface.SmoothIsotopic (Φ '' C) (Φ '' D) := by
  let E := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr Φ
  have hE : ∀ x, E x = (x.1, Φ x.2) := fun _ => rfl
  have hE' : ∀ x, E.symm x = (x.1, Φ.symm x.2) := fun _ => rfl
  constructor
  · rintro ⟨Ψ, h1, h0, rfl⟩
    refine ⟨E.symm.trans (Ψ.trans E), fun x => ?_, fun p => ?_, ?_⟩
    · simp [hE, hE', h1]
    · simp [hE, hE', h0]
    · rw [← image_comp, ← image_comp]
      exact image_congr fun p _ => by simp [hE, hE']
  · rintro ⟨Ψ, h1, h0, h⟩
    refine ⟨E.trans (Ψ.trans E.symm), fun x => ?_, fun p => ?_, ?_⟩
    · simp [hE, hE', h1]
    · simp [hE, hE', h0]
    · refine image_injective.2 Φ.injective ?_
      change Φ '' _ = Φ '' D
      rw [← h, ← image_comp, ← image_comp]
      exact image_congr fun p _ => by simp [hE, hE']

/-- A diffeomorphism with a surface over the half-plane carries boundaries of discs to boundaries
of discs. -/
theorem exists_disc_iff_boundsSmoothDisk (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ F₀) (C : Set F) :
    (∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        Metric.closedBall 0 1 ⊆ e.target ∧ C = e.symm '' Metric.sphere 0 1) ↔
      Surface.BoundsSmoothDisk (Φ '' C) := by
  constructor
  · rintro ⟨e, h1, h2, h3, rfl⟩
    exact ⟨Φ.toHomeomorph.symm.transOpenPartialHomeomorph e,
      h1.comp Φ.symm.contMDiff.contMDiffOn fun _ hx => hx,
      Φ.contMDiff.comp_contMDiffOn h2, h3, (image_comp Φ e.symm _).symm⟩
  · rintro ⟨e, h1, h2, h3, h4⟩
    refine ⟨Φ.toHomeomorph.transOpenPartialHomeomorph e,
      h1.comp Φ.contMDiff.contMDiffOn fun _ hx => hx,
      Φ.symm.contMDiff.comp_contMDiffOn h2, h3, image_injective.2 Φ.injective ?_⟩
    refine Eq.trans h4 ?_
    rw [← image_comp]
    exact image_congr fun p _ => (Φ.apply_symm_apply _).symm

/-- A diffeomorphism with a surface over the half-plane carries the simple closed curves to simple
closed curves. -/
theorem isSmoothSimpleClosedCurve_image [IsManifold (𝓡 2) ∞ F] [BoundarylessManifold (𝓡∂ 2) F₀]
    (Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ F₀) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    (hγp : Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) :
    Surface.IsSmoothSimpleClosedCurve (Φ '' range γ) := by
  refine ⟨Φ ∘ γ, Φ.contMDiff.comp hγ, fun t => congrArg Φ (hγp t), fun t => ?_,
    fun t t' h => hinj t t' (Φ.injective h), fun _ => BoundarylessManifold.isInteriorPoint,
    range_comp _ _⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [mfderiv_comp t ((Φ.contMDiff _).mdifferentiableAt hn) ((hγ t).mdifferentiableAt hn),
    ContinuousLinearMap.coe_comp]
  exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv hn).injective.comp
    (Manifold.clm_real_injective_of_ne_zero (E := EuclideanSpace ℝ (Fin 2)) (himm t))

end Transport

open Surface Checks.TwicePuncturedDisc in
/-- **The loops `x₁`, `x₂` and `y`.**  An isotopy of the twice-punctured disc carries a smooth
simple closed curve to the circle under `firstLoop` exactly when the first hole is inside the curve
and the second is not, to the circle under `secondLoop` exactly when the second hole is inside and
the first is not, and to the circle under `outerLoop` exactly when both holes are inside.  The curve
bounds a disc exactly when neither of the holes is inside. -/
theorem exists_isotopy_iff_and_exists_disc_iff {γ : ℝ → Opens.interior twicePuncturedDisc}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) :
    (∀ i, (∃ Ψ : (ℝ × Opens.interior twicePuncturedDisc)
          ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × Opens.interior twicePuncturedDisc),
        (∀ x, (Ψ x).1 = x.1) ∧ (∀ p, Ψ (0, p) = (0, p)) ∧ (fun p => (Ψ (1, p)).2) '' range γ =
          range fun t => (![firstLoop, secondLoop, outerLoop] i (t, 0)).1) ↔
      (IsInside γ !₂[-2, 0] ↔ i ≠ 1) ∧ (IsInside γ !₂[2, 0] ↔ i ≠ 0)) ∧
    ((∃ e : OpenPartialHomeomorph (Opens.interior twicePuncturedDisc) (EuclideanSpace ℝ (Fin 2)),
        ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          Metric.closedBall 0 1 ⊆ e.target ∧ range γ = e.symm '' Metric.sphere 0 1) ↔
      ¬ IsInside γ !₂[-2, 0] ∧ ¬ IsInside γ !₂[2, 0]) := by
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ :=
    exists_halfSpace_model orientation isOfType_interior_twicePuncturedDisc
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have hC := isSmoothSimpleClosedCurve_image Φ hγ hγp himm hinj
  have hCi := isSmoothSimpleClosedCurve_image_loopCircle Φ
  -- the characters of the two holes over `ℤ / 3`
  have hA : (((-1 : (ZMod 3)ˣ) : ZMod 3)) + (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by
    decide
  have hv : ∀ j, windingChar (ZMod 3) (-1) (a := -2) (Or.inr rfl) hA (generator (ZMod 3) (-1) j) =
      ![-1, 1, -1] j ∧ windingChar (ZMod 3) (-1) (a := 2) (Or.inl rfl) hA
        (generator (ZMod 3) (-1) j) = ![1, -1, -1] j := fun j => by
    fin_cases j
    exacts [windingChar_firstLoop _ _ hA rfl, windingChar_secondLoop _ _ hA rfl,
      windingChar_outerLoop _ _ hA rfl]
  have h1 := windingChar_curveClass (ZMod 3) (-1) hγ hγp himm hinj (a := -2) (Or.inr rfl) hA
  have h2 := windingChar_curveClass (ZMod 3) (-1) hγ hγp himm hinj (a := 2) (Or.inl rfl) hA
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := 𝓡 2) (γ := fun _ : Fin 1 => γ)
    (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
    (fun i j t t' e => ⟨Subsingleton.elim i j, hinj t t' e⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num : (-1 : ℝ) < 1)
  rw [iUnion_const] at hL
  have hmap : SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ
      (curveClass orientation (ZMod 3) (-1) (range γ)) =
        curveClass o₀ (ZMod 3) (-1) (Φ '' range γ) :=
    SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL
  -- a curve of the class of the circle `j` has the holes of this circle inside
  have hcase : ∀ j, curveClass o₀ (ZMod 3) (-1) (Φ '' range γ) =
      curveClass o₀ (ZMod 3) (-1) (Φ '' range (loopCircle j)) →
        (IsInside γ !₂[-2, 0] ↔ j ≠ 1) ∧ (IsInside γ !₂[2, 0] ↔ j ≠ 0) := by
    intro j hj
    rw [← hmap, ← mapAlgEquiv_generator _ _ Φ hΦ] at hj
    rw [(SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ).injective hj, (hv j).1] at h1
    rw [(SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ).injective hj, (hv j).2] at h2
    clear hj
    by_cases a1 : IsInside γ !₂[-2, 0] <;> by_cases a2 : IsInside γ !₂[2, 0] <;>
      simp only [a1, a2, not_true, not_false_iff, true_imp_iff, false_imp_iff, true_and, and_true]
        at h1 h2 ⊢ <;> revert j <;> decide
  -- a curve of the class of a boundary of a disc has no hole inside
  have hdisc : ∀ D, BoundsSmoothDisk D → curveClass o₀ (ZMod 3) (-1) (Φ '' range γ) =
      curveClass o₀ (ZMod 3) (-1) D → ¬ IsInside γ !₂[-2, 0] ∧ ¬ IsInside γ !₂[2, 0] := by
    intro D hD h
    rw [curveClass_of_boundsSmoothDisk o₀ (ZMod 3) (-1) hD, ← hmap,
      show (1 : SkeinModule (thickenedOrientation o₀) (ZMod 3) (-1)) =
        SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ 1 from (map_one _).symm, ← map_smul,
      ← map_neg] at h
    rw [(SkeinAlgebra.mapAlgEquiv (R := ZMod 3) (A := -1) Φ hΦ).injective h, map_neg, map_smul,
      map_one] at h1 h2
    exact ⟨fun hi => absurd (h1.1 hi) (by decide), fun hi => absurd (h2.1 hi) (by decide)⟩
  -- the simple closed curves of a sphere with three punctures
  have hall : BoundsSmoothDisk (Φ '' range γ) ∨ ∃ j, SmoothIsotopic (Φ '' range γ)
      (Φ '' range (loopCircle j)) := by
    by_cases hd : BoundsSmoothDisk (Φ '' range γ)
    · exact Or.inl hd
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    obtain ⟨ι, hι⟩ := exists_isPuncturedSurface_sphere hF₀
    obtain ⟨κ, hκ⟩ := exists_puncture_equiv Φ hΦ (Manifold.sphereOrientation 2) hι
    obtain ⟨v, hv, hCv⟩ := exists_isPeripheralLoopAround o₀ (Manifold.sphereOrientation 2) hι hC hd
    obtain ⟨j, hj⟩ := κ.surjective ⟨v, hv⟩
    have hj' : IsPeripheralLoopAround (range ι)ᶜ v (ι '' (Φ '' range (loopCircle j))) := by
      have h := hκ j
      rwa [hj] at h
    have he := KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o₀ (ZMod 3)
      (-1) hι hC (hCi j) hCv hj'
    refine Or.inr ⟨j, (ThreadedDiagram.curveClass_eq_iff_smoothIsotopic o₀ (ZMod 3) (-1) hC hd
      (hCi j) fun hd' => ?_).1 he⟩
    have h3 := hcase j he
    have h4 := hdisc _ hd' he
    simp only [h4.1, h4.2, false_iff, not_not] at h3
    exact absurd (h3.1.symm.trans h3.2) (by decide)
  have hiso : ∀ j, SmoothIsotopic (Φ '' range γ) (Φ '' range (loopCircle j)) →
      (IsInside γ !₂[-2, 0] ↔ j ≠ 1) ∧ (IsInside γ !₂[2, 0] ↔ j ≠ 0) := by
    intro j h
    have h3 := curveClass_eq_of_smoothIsotopic o₀ (ZMod 3) (-1)
      (c := fun _ : Fin 1 => Φ '' range γ) (fun _ => hC)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (by rwa [iUnion_const])
    rw [iUnion_const] at h3
    exact hcase j h3
  refine ⟨fun i => ?_, ?_⟩
  · have hcirc : (range fun t => (![firstLoop, secondLoop, outerLoop] i (t, 0)).1) =
        range (loopCircle i) := by
      rw [loop_eq_verticalBand]
      rfl
    rw [hcirc, exists_isotopy_iff_smoothIsotopic Φ]
    refine ⟨hiso i, fun h => ?_⟩
    obtain hd | ⟨j, hj⟩ := hall
    · have h4 := hdisc _ hd rfl
      simp only [h4.1, h4.2, false_iff, not_not] at h
      exact absurd (h.1.symm.trans h.2) (by decide)
    · obtain rfl : j = i := by
        have h3 := hiso j hj
        rw [h.1, h.2] at h3
        clear hj h hcirc
        revert i j
        decide
      exact hj
  · rw [exists_disc_iff_boundsSmoothDisk Φ]
    refine ⟨fun hd => hdisc _ hd rfl, fun h => hall.resolve_right ?_⟩
    rintro ⟨j, hj⟩
    have h3 := hiso j hj
    simp only [h.1, h.2, false_iff, not_not] at h3
    exact absurd (h3.1.symm.trans h3.2) (by decide)

end Skein.TwicePuncturedDisc
