/-
Bands of a loop of configurations which turn about their cores.
-/
import Canon.Lemmas.Homfly.FramedSkein.LoopBands
import Canon.Lemmas.Homfly.FramedSkein.UnknotTube
import Canon.Lemmas.SkeinStructure.Meridian.FramingTurns

/-!
# Spun bands of a loop

Around every component of a loop of configurations lies a tube of small width.  A band of the tube
which makes a number of turns on every component represents a power of the framing value times the
level band, and so does any band whose field points in the same directions.

## Main definitions

* `SkeinStructure.Meridian.IsTubeWidth r z ε`: tubes of width `ε` around the strands are disjoint.
* `SkeinStructure.Meridian.loopTube π r z ε a`: the tube around the component through `a`.
* `SkeinStructure.Meridian.spunBand π r z ε f K`: the bands with `K c` turns on component `c`.

## Main results

* `SkeinStructure.Meridian.mk_spunBand`: the value of spun bands.
* `SkeinStructure.Meridian.mk_eq_spunBand`: bands with turning fields are spun bands.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Homfly Homfly.LoopBands Skein Set Braid
open scoped Manifold ContDiff Real

variable {n m : ℕ} {π₀ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ}

/-- Points of two strands at one angle are further apart than four times the width. -/
def IsTubeWidth (r z : Fin n → ℝ → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ θ a b, |r a θ - r b θ| < 4 * ε → |z a θ - z b θ| < 4 * ε → a = b

/-- A loop of configurations has a width for tubes. -/
theorem exists_isTubeWidth (h : IsConfLoop π₀ r z) : ∃ ε, IsTubeWidth r z ε := by
  obtain ⟨δ, hδ, hsep⟩ := h.exists_separation
  refine ⟨δ / 4, by positivity, fun θ a b hr hz => ?_⟩
  by_contra hab
  rcases hsep θ a b hab with h' | h' <;> linarith

/-- The point next to the point of parameter `x` of the component through `a`, displaced by `w`
across the annulus and in height. -/
def nearPoint (π₀ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (a : Fin n) (x : ℝ) (w : ℝ × ℝ) :
    (Circle × ℝ) × ℝ :=
  ((Circle.exp (angle π₀ a x), -r a (angle π₀ a x) + w.1), z a (angle π₀ a x) + w.2)

/-- The coordinates over the solid torus of the points near a component. -/
def nearChart (π₀ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (a : Fin n) (x : ℝ) (w : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(Function.minimalPeriod π₀ a : ℝ) * x, -r a (angle π₀ a x) + w.1, z a (angle π₀ a x) + w.2]

/-- The coordinates lie over the points. -/
theorem solidCover_nearChart (a : Fin n) (x : ℝ) (w : ℝ × ℝ) :
    Lens.solidCover (2 * π) (nearChart π₀ r z a x w) = nearPoint π₀ r z a x w := by
  simp [Lens.solidCover_apply, nearChart, nearPoint, angle, mul_assoc]

/-- Near points of two components with small displacements are equal only when the components,
the displacements and the parameters up to whole periods are. -/
theorem eq_of_nearPoint_eq (h : IsConfLoop π₀ r z) (hε : IsTubeWidth r z ε) {f : Fin m → Fin n}
    (hf : IsBase π₀ f) {c c' : Fin m} {x x' : ℝ} {w w' : ℝ × ℝ}
    (hw₁ : |w.1| < 2 * ε) (hw₂ : |w.2| < 2 * ε) (hw₁' : |w'.1| < 2 * ε) (hw₂' : |w'.2| < 2 * ε)
    (he : nearPoint π₀ r z (f c) x w = nearPoint π₀ r z (f c') x' w') :
    c = c' ∧ w = w' ∧ ∃ k : ℤ, x' = x + k := by
  simp only [nearPoint, Prod.mk.injEq, Circle.exp_eq_exp] at he
  obtain ⟨⟨⟨q, hq⟩, hy⟩, hh⟩ := he
  obtain ⟨hr, hz⟩ := add_turns h (f c) (angle π₀ (f c') x') q
  rw [hq, hr] at hy
  rw [hq, hz] at hh
  obtain ⟨a₁, b₁⟩ := abs_lt.1 hw₁
  obtain ⟨a₂, b₂⟩ := abs_lt.1 hw₂
  obtain ⟨a₁', b₁'⟩ := abs_lt.1 hw₁'
  obtain ⟨a₂', b₂'⟩ := abs_lt.1 hw₂'
  have hk : (π₀ ^ q) (f c) = f c' :=
    hε.2 (angle π₀ (f c') x') _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain rfl : c = c' := (hf (f c')).unique ⟨q, hk⟩ (Equiv.Perm.SameCycle.refl _ _)
  rw [hk] at hy hh
  refine ⟨rfl, Prod.ext (by linarith) (by linarith), ?_⟩
  obtain ⟨l, hl⟩ : (Function.minimalPeriod π₀ (f c) : ℤ) ∣ q :=
    (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := π₀) (b := f c)).1 hk
  refine ⟨-l, ?_⟩
  have hp : (0 : ℝ) < Function.minimalPeriod π₀ (f c) := by exact_mod_cast period_pos π₀ (f c)
  simp only [angle, hl] at hq
  push_cast at hq ⊢
  have hne : 2 * π * (Function.minimalPeriod π₀ (f c) : ℝ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hne ?_
  linarith

/-- A smooth field of displacements gives a smooth map of near points. -/
theorem contMDiff_nearPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsConfLoop π₀ r z) (a : Fin n) {x : F → ℝ} {w : F → ℝ × ℝ} (hx : ContDiff ℝ ∞ x)
    (hw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, F) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun p => nearPoint π₀ r z a (x p) (w p) := by
  have hθ : ContDiff ℝ ∞ fun p => angle π₀ a (x p) := contDiff_const.mul hx
  exact ((contMDiff_circleExp.comp hθ.contMDiff).prodMk
    ((((h.contDiff_r a).comp hθ).neg.add (contDiff_fst.comp hw)).contMDiff)).prodMk
    (((h.contDiff_z a).comp hθ).add (contDiff_snd.comp hw)).contMDiff

/-- The covering of the solid torus has injective differential. -/
theorem injective_mfderiv_solidCover (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective
      (mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Lens.solidCover (2 * π)) q) := by
  obtain ⟨A, hA, -⟩ := Lens.preserves_solidCover Real.two_pi_pos q
  rw [show ⇑(mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Lens.solidCover (2 * π)) q) = ⇑A
    from funext fun v => (hA v).symm]
  exact A.injective

/-- Displacements vanishing on the core and transverse to it give an immersion along the core. -/
theorem injective_mfderiv_nearPoint (h : IsConfLoop π₀ r z) (a : Fin n) {w : ℝ × ℝ → ℝ × ℝ}
    (hw : ContDiff ℝ ∞ w) {s : ℝ} {d : ℝ × ℝ} (hd : HasDerivAt (fun t => w (s, t)) d 0)
    (hne : d ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × ℝ => nearPoint π₀ r z a p.1 (w p)) (s, 0)) := by
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => nearChart π₀ r z a p.1 (w p) with hGdef
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => angle π₀ a p.1 := contDiff_const.mul contDiff_fst
  have hG : ContDiff ℝ ∞ G := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · simpa [G, nearChart] using contDiff_const.mul contDiff_fst
    · simpa [G, nearChart] using ((h.contDiff_r a).comp hθ).neg.add (contDiff_fst.comp hw)
    · simpa [G, nearChart] using ((h.contDiff_z a).comp hθ).add (contDiff_snd.comp hw)
  have hfun : (fun p : ℝ × ℝ => nearPoint π₀ r z a p.1 (w p)) = Lens.solidCover (2 * π) ∘ G :=
    funext fun p => (solidCover_nearChart _ _ _).symm
  have hinj : Function.Injective (fderiv ℝ G (s, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hGd := (hG.differentiable (by simp) (s, 0)).hasFDerivAt
    have hcoord : ∀ i : Fin 3, HasFDerivAt (fun p => G p i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ G (s, 0)))
        (s, 0) := fun i => (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp (s, (0 : ℝ)) hGd
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => (Function.minimalPeriod π₀ a : ℝ) * p.1)
        ((Function.minimalPeriod π₀ a : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
      hasFDerivAt_fst.const_mul _
    have h0 := DFunLike.congr_fun
      ((hcoord 0).unique (h2.congr_of_eventuallyEq (.of_forall fun p => by simp [G, nearChart]))) v
    simp [hv] at h0
    have hp : (Function.minimalPeriod π₀ a : ℝ) ≠ 0 := by exact_mod_cast (period_pos π₀ a).ne'
    have hv1 : v.1 = 0 := h0.resolve_left (by exact_mod_cast hp)
    have hsl := (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ))
    have h12 : fderiv ℝ G (s, 0) ((0 : ℝ), (1 : ℝ)) 1 = d.1 ∧
        fderiv ℝ G (s, 0) ((0 : ℝ), (1 : ℝ)) 2 = d.2 := by
      constructor
      · refine ((hcoord 1).comp_hasDerivAt (0 : ℝ) hsl).unique ?_
        exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).const_add
          (-r a (angle π₀ a s))).congr_of_eventuallyEq (.of_forall fun t => by simp [G, nearChart])
      · refine ((hcoord 2).comp_hasDerivAt (0 : ℝ) hsl).unique ?_
        exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).const_add
          (z a (angle π₀ a s))).congr_of_eventuallyEq (.of_forall fun t => by simp [G, nearChart])
    have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [hv1]
    rw [hv', map_smul] at hv
    refine hv'.trans ?_
    rcases smul_eq_zero.1 hv with h' | h'
    · rw [h', zero_smul]
    · exact absurd (Prod.ext (by simpa [h'] using h12.1.symm) (by simpa [h'] using h12.2.symm)) hne
  rw [hfun, mfderiv_comp _ ((Lens.contMDiff_solidCover _).mdifferentiableAt (by simp))
    (hG.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact (injective_mfderiv_solidCover _).comp hinj

/-- The tube of width `ε` around the component through `a`. -/
def loopTube (π₀ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (ε : ℝ) (a : Fin n)
    (x : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  nearPoint π₀ r z a (x 0) (ε * Real.arctan (x 1), ε * Real.arctan (x 2))

/-- The coordinates of the tube over the solid torus have positive Jacobian. -/
theorem det_fderiv_loopTube_pos (h : IsConfLoop π₀ r z) (hε : 0 < ε) (a : Fin n)
    (q : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) =>
      nearChart π₀ r z a (x 0) (ε * Real.arctan (x 1), ε * Real.arctan (x 2))) q).det := by
  have hp : (0 : ℝ) < Function.minimalPeriod π₀ a := by exact_mod_cast period_pos π₀ a
  have hc : ∀ i : Fin 3, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hang := (hc 0).const_mul (2 * π * Function.minimalPeriod π₀ a)
  have hr := (((h.contDiff_r a).differentiable (by simp)
      (angle π₀ a (q 0))).hasDerivAt.comp_hasFDerivAt
    (h₂ := r a) (f := fun x : EuclideanSpace ℝ (Fin 3) => angle π₀ a (x 0)) q hang).neg.add
    (((hc 1).arctan).const_mul ε)
  have hz := (((h.contDiff_z a).differentiable (by simp)
      (angle π₀ a (q 0))).hasDerivAt.comp_hasFDerivAt
    (h₂ := z a) (f := fun x : EuclideanSpace ℝ (Fin 3) => angle π₀ a (x 0)) q hang).add
    (((hc 2).arctan).const_mul ε)
  have h0 := (hc 0).const_mul (Function.minimalPeriod π₀ a : ℝ)
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![(Function.minimalPeriod π₀ a : ℝ) •
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
        -(deriv (r a) (angle π₀ a (q 0)) • (2 * π * Function.minimalPeriod π₀ a) •
            (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) +
          ε • (1 / (1 + q 1 ^ 2)) •
            (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
        deriv (z a) (angle π₀ a (q 0)) • (2 * π * Function.minimalPeriod π₀ a) •
            (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          ε • (1 / (1 + q 2 ^ 2)) •
            (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)]) with hD
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) =>
      nearChart π₀ r z a (x 0) (ε * Real.arctan (x 1), ε * Real.arctan (x 2))) D q := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact h0.congr_fderiv (by ext w; simp [hD])
    · exact hr.congr_fderiv (by ext w; simp [hD])
    · exact hz.congr_fderiv (by ext w; simp [hD])
  rw [hd.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hD]
  positivity

/-- The tube preserves the orientations. -/
theorem preserves_loopTube (h : IsConfLoop π₀ r z) (hε : 0 < ε) (a : Fin n) :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation annulusOrientation)
      (loopTube π₀ r z ε a) := fun q => by
  have hG : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      nearChart π₀ r z a (x 0) (ε * Real.arctan (x 1), ε * Real.arctan (x 2)) := by
    have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
      (contDiff_piLp 2).1 contDiff_id i
    have hθ : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => angle π₀ a (x 0) :=
      contDiff_const.mul (hx 0)
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · simpa [nearChart] using contDiff_const.mul (hx 0)
    · simpa [nearChart] using ((h.contDiff_r a).comp hθ).neg.add
        (contDiff_const.mul (Real.contDiff_arctan.comp (hx 1)))
    · simpa [nearChart] using ((h.contDiff_z a).comp hθ).add
        (contDiff_const.mul (Real.contDiff_arctan.comp (hx 2)))
  rw [show loopTube π₀ r z ε a = Lens.solidCover (2 * π) ∘ fun x =>
      nearChart π₀ r z a (x 0) (ε * Real.arctan (x 1), ε * Real.arctan (x 2)) from
    funext fun x => (solidCover_nearChart _ _ _).symm]
  exact Manifold.Orientation.PreservesAt.comp (Lens.preserves_solidCover Real.two_pi_pos _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_loopTube_pos h hε a q))
    ((Lens.contMDiff_solidCover _).mdifferentiableAt (by simp))
    (hG.contMDiff.mdifferentiableAt (n := ∞) (by simp))

variable {f : Fin m → Fin n}

/-- The tube is a covering of its image, periodic in the first coordinate. -/
theorem isLatticeCover_loopTube (h : IsConfLoop π₀ r z) (hε : IsTubeWidth r z ε)
    (hf : IsBase π₀ f) (c : Fin m) :
    IsLatticeCover (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (loopTube π₀ r z ε (f c))
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (contDiff_piLp 2).1 contDiff_id i
  refine ⟨contMDiff_nearPoint h _ (hx 0)
    ((contDiff_const.mul (Real.contDiff_arctan.comp (hx 1))).prodMk
      (contDiff_const.mul (Real.contDiff_arctan.comp (hx 2)))), fun x => ?_,
    fun x => BoundarylessManifold.isInteriorPoint, fun x y => ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨A, hA, -⟩ := preserves_loopTube h hε.1 (f c) x
    rw [show ⇑(mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (loopTube π₀ r z ε (f c)) x) =
      ⇑A from funext fun v => (hA v).symm]
    exact A.injective
  · obtain ⟨-, hw, k, hk⟩ := eq_of_nearPoint_eq h hε hf
      (CoreTube.abs_mul_arctan_lt hε.1 _) (CoreTube.abs_mul_arctan_lt hε.1 _)
          (CoreTube.abs_mul_arctan_lt hε.1 _)
      (CoreTube.abs_mul_arctan_lt hε.1 _) he
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-k, ?_⟩
    ext i
    fin_cases i
    · simp [hk]
    · have := Real.arctan_injective (mul_left_cancel₀ hε.1.ne' h1)
      simp
      linarith
    · have := Real.arctan_injective (mul_left_cancel₀ hε.1.ne' h2)
      simp
      linarith
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 he
    obtain rfl : x = y + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      rw [hk]; abel
    obtain ⟨hr, hz⟩ := add_turns h (f c) (angle π₀ (f c) (y 0))
      ((Function.minimalPeriod π₀ (f c) : ℤ) * k)
    have hq : (π₀ ^ ((Function.minimalPeriod π₀ (f c) : ℤ) * k)) (f c) = f c :=
      (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := π₀) (b := f c)).2 ⟨k, rfl⟩
    rw [hq] at hr hz
    have hang : angle π₀ (f c) (y 0 + k) = angle π₀ (f c) (y 0) +
        (((Function.minimalPeriod π₀ (f c) : ℤ) * k : ℤ) : ℝ) * (2 * π) := by
      simp only [angle]; push_cast; ring
    have e0 : (y + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 = y 0 + k := by
      simp
    simp only [loopTube, nearPoint, e0, hang, hr, hz]
    exact Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨_, rfl⟩) (by simp)) (by simp)

/-- The bands of the tubes with `K c` turns on the component `c`. -/
def spunBand (π₀ : Equiv.Perm (Fin n)) (r z : Fin n → ℝ → ℝ) (ε : ℝ) (f : Fin m → Fin n)
    (K : Fin m → ℤ) (c : Fin m) (p : ℝ × ℝ) : (Circle × ℝ) × ℝ :=
  loopTube π₀ r z ε (f c) (StripSurgery.angleStrip (fun s => K c * (2 * π) * s) p)

/-- Spun bands form a family of bands. -/
theorem isBandFamily_spunBand (h : IsConfLoop π₀ r z) (hε : IsTubeWidth r z ε)
    (hf : IsBase π₀ f) (K : Fin m → ℤ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (spunBand π₀ r z ε f K) := by
  have hone : ∀ c, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => spunBand π₀ r z ε f K c := fun c =>
    (isLatticeCover_loopTube h hε hf c).isBandFamily
      (isBandFamilyMod_angleStrip (k := K c) (contDiff_const.mul contDiff_id) fun s => by ring)
  refine ⟨fun c => (hone c).1 0, fun c => (hone c).2.1 0, fun c => (hone c).2.2.1 0,
    fun c c' s t s' t' ht ht' he => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  obtain rfl : c = c' := (eq_of_nearPoint_eq h hε hf (CoreTube.abs_mul_arctan_lt hε.1 _)
    (CoreTube.abs_mul_arctan_lt hε.1 _) (CoreTube.abs_mul_arctan_lt hε.1 _)
        (CoreTube.abs_mul_arctan_lt hε.1 _) he).1
  exact ⟨rfl, ((hone c).2.2.2.1 0 0 s t s' t' ht ht' he).2⟩

variable {R : Type*} [CommRing R] {a : Rˣ} {y δ : R}

/-- **The value of spun bands.** -/
theorem mk_spunBand (h : IsConfLoop π₀ r z) (hε : IsTubeWidth r z ε) (hf : IsBase π₀ f)
    (K : Fin m → ℤ) :
    FramedSkein.mk (thickenedOrientation annulusOrientation) (a : R) y δ _
        (isBandFamily_spunBand h hε hf K) =
      ((a ^ ∑ c, K c : Rˣ) : R) • FramedSkein.mk _ (a : R) y δ _
        (isBandFamily_spunBand h hε hf 0) := by
  suffices ∀ (s : Finset (Fin m)) (K : Fin m → ℤ), (∀ c ∉ s, K c = 0) →
      FramedSkein.mk (thickenedOrientation annulusOrientation) (a : R) y δ _
          (isBandFamily_spunBand h hε hf K) =
        ((a ^ ∑ c, K c : Rˣ) : R) • FramedSkein.mk _ (a : R) y δ _
          (isBandFamily_spunBand h hε hf 0) from
    this Finset.univ K fun c hc => absurd (Finset.mem_univ c) hc
  intro s
  induction s using Finset.induction with
  | empty =>
    intro K hK
    obtain rfl : K = 0 := funext fun c => hK c (Finset.notMem_empty c)
    simp
  | insert c s hc ih =>
    intro K hK
    have hK' : ∀ d ∉ s, Function.update K c 0 d = 0 := fun d hd => by
      rcases eq_or_ne d c with rfl | hdc
      · simp
      · rw [Function.update_of_ne hdc]
        exact hK d (by simp [hdc, hd])
    have hb := isBandFamily_spunBand h hε hf K
    have hdisj : ∀ d, d ≠ c → ∀ s t, |t| ≤ 1 →
        spunBand π₀ r z ε f K d (s, t) ∉ range (loopTube π₀ r z ε (f c)) := by
      rintro d hd s t - ⟨q, hq⟩
      exact hd (eq_of_nearPoint_eq h hε hf (CoreTube.abs_mul_arctan_lt hε.1 _)
          (CoreTube.abs_mul_arctan_lt hε.1 _)
        (CoreTube.abs_mul_arctan_lt hε.1 _) (CoreTube.abs_mul_arctan_lt hε.1 _) hq).1.symm
    have key := mk_update_angleStrip (o := thickenedOrientation annulusOrientation) (a := a)
      (z := y) (δ := δ) hb (isLatticeCover_loopTube h hε hf c) (preserves_loopTube h hε.1 (f c))
      hdisj (θ := fun s => K c * (2 * π) * s) (contDiff_const.mul contDiff_id) (k := K c)
      fun s => by ring
    have e1 : Function.update (spunBand π₀ r z ε f K) c (fun p => loopTube π₀ r z ε (f c)
        (StripSurgery.angleStrip (fun s => K c * (2 * π) * s) p)) = spunBand π₀ r z ε f K :=
      Function.update_eq_self c _
    have e2 : Function.update (spunBand π₀ r z ε f K) c (fun p => loopTube π₀ r z ε (f c)
        (StripSurgery.angleStrip (fun _ => 0) p)) =
        spunBand π₀ r z ε f (Function.update K c 0) := by
      funext d p
      rcases eq_or_ne d c with rfl | hd
      · simp [spunBand]
      · simp [spunBand, hd]
    simp only [e1, e2] at key
    rw [key, ih _ hK', smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    rw [Finset.sum_update_of_mem (Finset.mem_univ c), zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c), Finset.sdiff_singleton_eq_erase]

/-- **Bands with turning fields are spun bands.**  A band family over the cores of the loop whose
field points at the angle `2π K c s` represents the spun bands. -/
theorem mk_eq_spunBand (h : IsConfLoop π₀ r z) (hε : IsTubeWidth r z ε) (hf : IsBase π₀ f)
    (K : Fin m → ℤ) {w : ℝ} (hw : 0 < w) {b : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hbp : ∀ c (p : ℝ × ℝ), b c p = nearPoint π₀ r z (f c) p.1
      (w * p.2 * Real.cos (K c * (2 * π) * p.1), w * p.2 * Real.sin (K c * (2 * π) * p.1))) :
    OrientedLinkClass.mk b hb = OrientedLinkClass.mk _ (isBandFamily_spunBand h hε hf K) := by
  set A : Fin m → ℝ → ℝ := fun c s => K c * (2 * π) * s with hA
  set g : ℝ → Fin m → ℝ × ℝ → ℝ × ℝ := fun u c p =>
    ((1 - u) * (w * p.2 * Real.cos (A c p.1)) + u * (ε * Real.arctan
        (p.2 / 4 * Real.cos (A c p.1))),
      (1 - u) * (w * p.2 * Real.sin (A c p.1)) + u * (ε * Real.arctan
          (p.2 / 4 * Real.sin (A c p.1))))
    with hg
  set Φ : ℝ → Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ := fun u c p =>
    nearPoint π₀ r z (f c) p.1 (g u c p) with hΦdef
  have h0 : Φ 0 = b := by
    funext c p
    simp [hΦdef, hg, hA, hbp]
  have h1 : Φ 1 = spunBand π₀ r z ε f K := by
    funext c p
    simp [hΦdef, hg, hA, spunBand, loopTube, StripSurgery.angleStrip]
  have hgs : ∀ c, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => g q.1 c q.2 := fun c => by
    simp only [hg, hA]
    have := Real.contDiff_arctan (n := ∞)
    fun_prop
  have hΦ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => Φ q.1 c q.2 := fun c =>
    contMDiff_nearPoint h _ (contDiff_fst.comp contDiff_snd) (hgs c)
  have hcore : ∀ u c s, Φ u c (s, 0) = b c (s, 0) := fun u c s => by
    simp [hΦdef, hg, hbp]
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Φ u) := by
    intro u hu
    obtain ⟨g1, g2, -, g4, g5⟩ := hb.isBandGerm
    refine ⟨fun c => (hΦ c).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun c s t => ?_, fun c s => ?_, fun c d s s' he => g4 c d s s' (by rwa [hcore, hcore] at he),
      fun c s => BoundarylessManifold.isInteriorPoint⟩
    · have e : g u c (s + 1, t) = g u c (s, t) := by
        simp [hg, hA, mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      have hc := g2 c s 0
      simp only [hbp] at hc
      simp only [hΦdef, e]
      simp only [nearPoint, mul_zero, zero_mul, add_zero, Prod.mk.injEq] at hc ⊢
      exact ⟨⟨hc.1.1, by rw [hc.1.2]⟩, by rw [hc.2]⟩
    · set l : ℝ := (1 - u) * w + u * (ε / 4) with hl
      have hlpos : 0 < l := by
        rcases hu.2.lt_or_eq with h' | h'
        · have := mul_pos (sub_pos.2 h') hw
          have := mul_nonneg hu.1 (div_nonneg hε.1.le (by norm_num : (0 : ℝ) ≤ 4))
          linarith
        · simp [hl, h', hε.1]
      have hd : ∀ C : ℝ, HasDerivAt
          (fun t : ℝ => (1 - u) * (w * t * C) + u * (ε * Real.arctan (t / 4 * C))) (l * C) 0 := by
        intro C
        have a1 := (((hasDerivAt_id (0 : ℝ)).const_mul w).mul_const C).const_mul (1 - u)
        have a2 := (((((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const C).arctan).const_mul
            ε).const_mul u
        refine (a1.add a2).congr_deriv ?_
        simp [hl]
        ring
      refine injective_mfderiv_nearPoint h _
        ((hgs c).comp (contDiff_const.prodMk contDiff_id))
        (d := (l * Real.cos (A c s), l * Real.sin (A c s)))
        (((hd (Real.cos (A c s))).prodMk (hd (Real.sin (A c s)))).congr_of_eventuallyEq
          (.of_forall fun t => by simp [hg])) fun hz0 => ?_
      have hh := Prod.ext_iff.1 hz0
      have := Real.sin_sq_add_cos_sq (A c s)
      rw [(mul_eq_zero.1 hh.1).resolve_left hlpos.ne', (mul_eq_zero.1 hh.2).resolve_left hlpos.ne']
        at this
      norm_num at this
  have h0' : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Φ 0) := h0 ▸ hb
  have h1' : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (Φ 1) :=
    h1 ▸ isBandFamily_spunBand h hε hf K
  have key : OrientedLinkClass.mk (Φ 0) h0' = OrientedLinkClass.mk (Φ 1) h1' :=
    Quotient.sound (OrientedFramedLink.isotopic_of_isBandGerm_family hΦ hgerm h0' h1')
  simpa only [h0, h1] using key

/-- The bands of a loop represent its level spun bands. -/
theorem mk_band_eq_spunBand (h : IsConfLoop π₀ r z) (hε : IsTubeWidth r z ε) (hf : IsBase π₀ f) :
    loopClass h = OrientedLinkClass.mk _ (isBandFamily_spunBand h hε hf 0) := by
  obtain ⟨w, hw⟩ := exists_width h
  rw [← mk_eq_loopClass h hw hf]
  refine mk_eq_spunBand h hε hf 0 hw.1 _ fun c p => ?_
  simp [LoopBands.band, nearPoint]

end SkeinStructure.Meridian
