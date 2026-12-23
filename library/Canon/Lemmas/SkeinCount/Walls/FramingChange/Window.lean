/-
Lemmas only: the window of a tangency on a Lagrangian read upstairs.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SkeinCount.Adapted.Family
import Canon.Lemmas.SkeinCount.Bands.WindowTurns
import Canon.Lemmas.SkeinCount.Walls.FramingChangeModel

/-!
# The window of a tangency

In an adapted chart read in the cover of the solid torus, where a core runs along the boundary of
the tangency model, its vector field is changed inside a window to a field without a tangency
(`SkeinsOnBranes.tangencyField`).  For a small parameter `g ≠ 0` the vector field gives a germ
of bands with the class of the changed one times `a` to the power `0` or `e`
(`SkeinsOnBranes.exists_ofClass_tangencyWindow`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The coordinates of the Lagrangian at one time read in the cover. -/
def coverCoord (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (s : ℝ)
    (Φ : X → Fin 3 → ℂ) (p : ℝ × ℂ) : Fin 3 → ℝ :=
  B.lagrangianCoord s Φ (SolidTorus.cover p)

/-- The vector field `w` at the point `p` flattened by the cut-off `χ` of the parameter of the
tangency: where `χ` is one it is the vector of the second axis in the place of that of the
third. -/
def tangencyField (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (s : ℝ)
    (Φ : X → Fin 3 → ℂ) (e : ℝ) (χ : ℝ → ℝ) (p w : ℝ × ℂ) : ℝ × ℂ :=
  w + χ (e * coverCoord B s Φ p 2) • ((fderiv ℝ (coverCoord B s Φ) p).inverse
    ![0, -(e * fderiv ℝ (coverCoord B s Φ) p w 2), 0] - w)

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {s : ℝ} {U : Set X}
  {Φ : X → Fin 3 → ℂ}

/-- The coordinates upstairs are invariant under deck translations. -/
theorem coverCoord_eq_of_sub_mem {p q : ℝ × ℂ} (h : p - q ∈ SolidTorus.deck) :
    coverCoord B s Φ p = coverCoord B s Φ q :=
  congrArg (B.lagrangianCoord s Φ) ((SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 h)

/-- So are their differentials. -/
theorem fderiv_coverCoord_eq_of_sub_mem {p q : ℝ × ℂ} (h : p - q ∈ SolidTorus.deck) :
    fderiv ℝ (coverCoord B s Φ) p = fderiv ℝ (coverCoord B s Φ) q := by
  have e : (fun x => coverCoord B s Φ (x + (p - q))) = coverCoord B s Φ :=
    funext fun x => coverCoord_eq_of_sub_mem (by simpa using h)
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := coverCoord B s Φ) (x := q) (p - q)
  rw [e, add_sub_cancel] at h1
  exact h1.symm

/-- The flattened field is invariant under deck translations. -/
theorem tangencyField_eq_of_sub_mem {e : ℝ} {χ : ℝ → ℝ} {p q w : ℝ × ℂ}
    (h : p - q ∈ SolidTorus.deck) :
    tangencyField B s Φ e χ p w = tangencyField B s Φ e χ q w := by
  rw [tangencyField, tangencyField, coverCoord_eq_of_sub_mem h,
    fderiv_coverCoord_eq_of_sub_mem h]

section Chart

variable (hch : B.IsAdaptedChart s U Φ) {p : ℝ × ℂ}
  (hp : B.map s (SolidTorus.cover p) ∈ U)
include hch hp

/-- The coordinates upstairs are smooth. -/
theorem contDiffAt_coverCoord : ContDiffAt ℝ ∞ (coverCoord B s Φ) p :=
  contMDiffAt_iff_contDiffAt.1
    ((hch.contMDiffAt_lagrangianCoord hp).comp p SolidTorus.contMDiff_cover.contMDiffAt)

/-- Their differential is that of the coordinates after that of the cover. -/
theorem fderiv_coverCoord_apply (w : ℝ × ℂ) :
    fderiv ℝ (coverCoord B s Φ) p w =
      (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] (Fin 3 → ℝ) from
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ)
          (SolidTorus.cover p))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover p w) := by
  have h := mfderiv_comp p ((hch.contMDiffAt_lagrangianCoord hp).mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp) (x := p))
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h w

/-- Their differential is invertible. -/
theorem isInvertible_fderiv_coverCoord :
    (fderiv ℝ (coverCoord B s Φ) p).IsInvertible := by
  have hb : Function.Bijective (fderiv ℝ (coverCoord B s Φ) p) := by
    rw [show ⇑(fderiv ℝ (coverCoord B s Φ) p) = _ from funext (fderiv_coverCoord_apply hch hp)]
    exact (hch.bijective_mfderiv_lagrangianCoord hp).comp (SolidTorus.bijective_mfderiv_cover p)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- The vector field upstairs goes to a nonzero multiple of the third axis. -/
theorem exists_fderiv_coverCoord_field {w : ℝ × ℂ}
    (hw : (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover p) w =
        B.vectorField s (SolidTorus.cover p)) :
    ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ (coverCoord B s Φ) p w = ![0, 0, r] := by
  obtain ⟨r, hr, hξ⟩ := hch.2.2.2.2.2.1 _ hp
  refine ⟨r, hr, (fderiv_coverCoord_apply hch hp w).trans ?_⟩
  have hc := mfderiv_comp (SolidTorus.cover p) realCoord.differentiableAt.mdifferentiableAt
    (((hch.isPointChart.contMDiffAt hp).comp (SolidTorus.cover p)
      (B.contMDiff_map_time s).contMDiffAt).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, realCoord.fderiv] at hc
  refine (congrArg (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] (Fin 3 → ℝ) from
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 3 → ℝ) (B.lagrangianCoord s Φ)
      (SolidTorus.cover p)) hw).trans ?_
  refine ((DFunLike.congr_fun hc _).trans (congrArg realCoord hξ)).trans ?_
  funext i
  fin_cases i <;> simp [realCoord]

/-- The coordinates straightened along the tangency, with their differential. -/
theorem fderiv_straightenInv_coverCoord {e g ρ : ℝ} (he : e * e = 1) (hρ : ρ * ρ = 1) {a : ℝ}
    (ha : coverCoord B s Φ p = tangencyArc e g a) (w : ℝ × ℂ) :
    ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (straighten e g ρ) !₂[a, 0, 0] v = fderiv ℝ (coverCoord B s Φ) p w →
      fderiv ℝ (fun q => straightenInv e g ρ (coverCoord B s Φ q)) p w = v := by
  intro v hv
  have hS := ((contDiff_straighten e g ρ).differentiable (by simp) !₂[a, 0, 0]).hasFDerivAt
  have hI := ((contDiff_straightenInv e g ρ).differentiable (by simp)
    (tangencyArc e g a)).hasFDerivAt
  have hIS := (straighten_axis e g ρ a ▸ hI :
    HasFDerivAt (straightenInv e g ρ) _ (straighten e g ρ !₂[a, 0, 0])).comp _ hS
  rw [show straightenInv e g ρ ∘ straighten e g ρ = id from
    funext (straightenInv_straighten he hρ g)] at hIS
  have hid := DFunLike.congr_fun (hIS.unique (hasFDerivAt_id _)) v
  have h1 := (ha ▸ hI : HasFDerivAt (straightenInv e g ρ) _ (coverCoord B s Φ p)).comp p
    ((contDiffAt_coverCoord hch hp).differentiableAt (by simp)).hasFDerivAt
  rw [show (fun q => straightenInv e g ρ (coverCoord B s Φ q)) =
    straightenInv e g ρ ∘ coverCoord B s Φ from rfl, h1.fderiv]
  rw [ContinuousLinearMap.comp_apply, ← hv]
  simpa [ha, straighten_axis] using hid

/-- At a point of the tangency the normal part of the vector field is that of the tangency, and
that of the flattened field is the flattened one, up to one factor. -/
theorem normalPart_tangencyField {e g ρ : ℝ} (he : e * e = 1) (hρ : ρ * ρ = 1) {a : ℝ}
    (ha : coverCoord B s Φ p = tangencyArc e g a) (χ : ℝ → ℝ) {w : ℝ × ℂ} {r : ℝ}
    (hw : fderiv ℝ (coverCoord B s Φ) p w = ![0, 0, r]) :
    SolidTorus.normalPart
        (fderiv ℝ (fun q => straightenInv e g ρ (coverCoord B s Φ q)) p w) =
      (ρ * r) • tangencyNormal e g a ∧
    SolidTorus.normalPart (fderiv ℝ (fun q => straightenInv e g ρ (coverCoord B s Φ q)) p
        (tangencyField B s Φ e χ p w)) =
      (ρ * r) • flattenedNormal χ e g a := by
  obtain ⟨hv, hn⟩ := fderiv_straighten_axis (ρ := ρ) he g a
  have hv' : fderiv ℝ (straighten e g ρ) !₂[a, 0, 0]
      ((ρ * r) • !₂[ρ * e, 3 * a ^ 2 + g, -(2 * e * a)]) = ![0, 0, r] := by
    rw [map_smul, hv]
    funext i
    fin_cases i <;> simp
    linear_combination r * hρ
  have hn' : fderiv ℝ (straighten e g ρ) !₂[a, 0, 0] ((ρ * r) • !₂[0, 1, 0]) =
      ![0, -(e * r), 0] := by
    rw [map_smul, hn]
    funext i
    fin_cases i <;> simp
    linear_combination (e * r) * hρ
  have h1 := fderiv_straightenInv_coverCoord hch hp he hρ ha w _ (hv'.trans hw.symm)
  refine ⟨?_, ?_⟩
  · rw [h1, SolidTorus.normalPart_smul]
    simp [SolidTorus.normalPart, tangencyNormal]
  set w' := (fderiv ℝ (coverCoord B s Φ) p).inverse ![0, -(e * r), 0]
  have hw' : fderiv ℝ (coverCoord B s Φ) p w' = ![0, -(e * r), 0] :=
    (isInvertible_fderiv_coverCoord hch hp).self_apply_inverse _
  have h2 := fderiv_straightenInv_coverCoord hch hp he hρ ha w' _ (hn'.trans hw'.symm)
  have hκ : e * coverCoord B s Φ p 2 = a := by
    rw [ha, show tangencyArc e g a 2 = e * a from rfl, ← mul_assoc, he, one_mul]
  have h3 : tangencyField B s Φ e χ p w = w + χ a • (w' - w) := by
    rw [tangencyField, hκ, show fderiv ℝ (coverCoord B s Φ) p w 2 = r by rw [hw]; rfl]
  rw [h3, map_add, map_smul, map_sub, h1, h2]
  refine Prod.ext ?_ ?_ <;> simp [SolidTorus.normalPart, flattenedNormal] <;> ring

/-- The flattened field is smooth in its point and vector. -/
theorem contDiffAt_tangencyField {e : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (w : ℝ × ℂ) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℂ) => tangencyField B s Φ e χ q.1 q.2) (p, w) := by
  have hy : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℂ) => coverCoord B s Φ q.1) (p, w) :=
    ContDiffAt.comp (g := coverCoord B s Φ) (f := Prod.fst) (p, w) (contDiffAt_coverCoord hch hp)
      contDiffAt_fst
  have hP : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℂ) => fderiv ℝ (coverCoord B s Φ) q.1)
      (p, w) :=
    ContDiffAt.comp (g := fderiv ℝ (coverCoord B s Φ)) (f := Prod.fst) (p, w)
      ((contDiffAt_coverCoord hch hp).fderiv_right (m := ∞) (by simp)) contDiffAt_fst
  have hPi : ContDiffAt ℝ ∞
      (fun q : (ℝ × ℂ) × (ℝ × ℂ) => (fderiv ℝ (coverCoord B s Φ) q.1).inverse) (p, w) :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun q : (ℝ × ℂ) × (ℝ × ℂ) => fderiv ℝ (coverCoord B s Φ) q.1) (p, w)
      ((isInvertible_fderiv_coverCoord hch hp).contDiffAt_map_inverse (n := ∞)) hP
  have hv : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × (ℝ × ℂ) =>
      (![0, -(e * fderiv ℝ (coverCoord B s Φ) q.1 q.2 2), 0] : Fin 3 → ℝ)) (p, w) := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_const
    · exact (contDiffAt_const.mul (contDiffAt_pi.1 (hP.clm_apply contDiffAt_snd) 2)).neg
    · exact contDiffAt_const
  exact contDiffAt_snd.add
    ((hχ.contDiffAt.comp _ (contDiffAt_const.mul (contDiffAt_pi.1 hy 2))).smul
    ((hPi.clm_apply hv).sub contDiffAt_snd))

end Chart

/-- The chart of the Lagrangian straightened along the tangency is injective, smooth and
orientation preserving, and inverts the coordinates. -/
theorem straightenedChart (hch : B.IsAdaptedChart s U Φ) {e g ρ : ℝ} (he : e * e = 1)
    (hρ : ρ * ρ = 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => B.lagrangianCoordInv s U Φ (straighten e g ρ q)) ∧
      Function.Injective (fun q => B.lagrangianCoordInv s U Φ (straighten e g ρ q)) ∧
      (Manifold.Orientation.euclidean 3).Preserves B.orientation
        (fun q => B.lagrangianCoordInv s U Φ (straighten e g ρ q)) ∧
      ∀ p, B.map s (SolidTorus.cover p) ∈ U →
        B.lagrangianCoordInv s U Φ
          (straighten e g ρ (straightenInv e g ρ (coverCoord B s Φ p))) = SolidTorus.cover p := by
  have hS := (contDiff_straighten e g ρ).contMDiff
  refine ⟨hch.contMDiff_lagrangianCoordInv.comp hS, fun q q' h => ?_, fun q => ?_, fun p hp => ?_⟩
  · have h' := congrArg (B.lagrangianCoord s Φ) h
    simp only [(hch.lagrangianCoordInv_spec _).2] at h'
    have h'' := congrArg (straightenInv e g ρ) h'
    rwa [straightenInv_straighten he hρ, straightenInv_straighten he hρ] at h''
  · set v := straighten e g ρ q
    obtain ⟨hm, hmv⟩ := hch.lagrangianCoordInv_spec v
    set m := B.lagrangianCoordInv s U Φ v
    have hev : B.lagrangianCoordInv s U Φ ∘ B.lagrangianCoord s Φ =ᶠ[𝓝 m] id := by
      filter_upwards [(hch.1.preimage (B.contMDiff_map_time s).continuous).mem_nhds hm] with x hx
      exact hch.lagrangianCoordInv_apply hx
    have hinv := Manifold.Orientation.PreservesAt.of_comp_right
      (o := B.orientation) (j := B.lagrangianCoord s Φ) (ψ := B.lagrangianCoordInv s U Φ)
      (w := m) (hch.preservesAt_map hm)
      ((Manifold.Orientation.preservesAt_id B.orientation m).congr_of_eventuallyEq hev.symm)
      (hch.contMDiff_lagrangianCoordInv.mdifferentiableAt (by simp))
      ((hch.contMDiffAt_lagrangianCoord hm).mdifferentiableAt (by simp))
    rw [hmv] at hinv
    exact Manifold.Orientation.PreservesAt.comp (g := B.lagrangianCoordInv s U Φ)
      (f := straighten e g ρ) hinv (preservesAt_straighten he hρ g q)
      (hch.contMDiff_lagrangianCoordInv.mdifferentiableAt (by simp))
      (hS.mdifferentiableAt (by simp))
  · rw [straighten_straightenInv he hρ]
    exact hch.lagrangianCoordInv_apply hp

variable {n : ℕ}

/-- The field flattened in the window `|x| < l` about the parameter `m` of the core `i₀`. -/
def windowField (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (s : ℝ)
    (Φ : X → Fin 3 → ℂ) (e : ℝ) (χ : ℝ → ℝ) (i₀ : Fin n) (m l : ℝ)
    (A v : Fin n → ℝ → ℝ × ℂ) (k : Fin n) (τ : ℝ) : ℝ × ℂ :=
  if k = i₀ ∧ |StripSurgery.coord m 1 τ| < l then tangencyField B s Φ e χ (A k τ) (v k τ)
  else v k τ

section WindowField

variable {e : ℝ} {χ : ℝ → ℝ} {i₀ : Fin n} {m r l : ℝ} {A v : Fin n → ℝ → ℝ × ℂ}
  (hper : ∀ k τ, A k (τ + 1) - A k τ ∈ SolidTorus.deck)

/-- The parameter at a point of the window is that at the middle, moved by an integer. -/
theorem apply_coord_sub_mem (hper : ∀ k τ, A k (τ + 1) - A k τ ∈ SolidTorus.deck) (k : Fin n)
    (τ : ℝ) : A k (m + StripSurgery.coord m 1 τ) - A k τ ∈ SolidTorus.deck := by
  have hp : Function.Periodic (fun x => SolidTorus.cover (A k x)) 1 := fun x =>
    (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (hper k x)
  refine (SolidTorus.isLatticeCover_cover.2.2.2 _ _).1 ?_
  rw [AxisWindow.coord_one, show m + (τ - m - (round (τ - m) : ℝ)) =
    τ + ((-round (τ - m) : ℤ) : ℝ) by push_cast; ring]
  simpa using hp.int_mul (-round (τ - m)) τ

include hper

/-- The field flattened in a window is periodic. -/
theorem windowField_add_one (hvp : ∀ k τ, v k (τ + 1) = v k τ) (k : Fin n) (τ : ℝ) :
    windowField B s Φ e χ i₀ m l A v k (τ + 1) = windowField B s Φ e χ i₀ m l A v k τ := by
  simp only [windowField, StripSurgery.coord_add_one, hvp, tangencyField_eq_of_sub_mem (hper k τ)]

/-- Outside the window `|x| < r` the field is not changed. -/
theorem windowField_eq_self
    (hχ0 : ∀ x, r ≤ |x| → |x| < l → χ (e * coverCoord B s Φ (A i₀ (m + x)) 2) = 0) {k : Fin n}
    {τ : ℝ} (h : k ≠ i₀ ∨ r ≤ |StripSurgery.coord m 1 τ|) :
    windowField B s Φ e χ i₀ m l A v k τ = v k τ := by
  unfold windowField
  split_ifs with hc
  · obtain ⟨rfl, hlt⟩ := hc
    have h0 := hχ0 _ (h.resolve_left fun hne => hne rfl) hlt
    rw [coverCoord_eq_of_sub_mem (apply_coord_sub_mem hper k τ)] at h0
    rw [tangencyField, h0, zero_smul, add_zero]
  · rfl

/-- The field flattened in a window is smooth. -/
theorem contDiff_windowField (hch : B.IsAdaptedChart s U Φ) (hrl : r < l) (hχ : ContDiff ℝ ∞ χ)
    (hA : ∀ k, ContDiff ℝ ∞ (A k)) (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hwin : ∀ x, |x| < l → B.map s (SolidTorus.cover (A i₀ (m + x))) ∈ U)
    (hχ0 : ∀ x, r ≤ |x| → |x| < l → χ (e * coverCoord B s Φ (A i₀ (m + x)) 2) = 0) (k : Fin n) :
    ContDiff ℝ ∞ (windowField B s Φ e χ i₀ m l A v k) := by
  by_cases hk : k = i₀
  swap
  · rw [show windowField B s Φ e χ i₀ m l A v k = v k from
      funext fun τ => if_neg fun hc => hk hc.1]
    exact hv k
  subst hk
  refine contDiff_iff_contDiffAt.2 fun τ => ?_
  by_cases hτ : |StripSurgery.coord m 1 τ| < l
  · have hmem : B.map s (SolidTorus.cover (A k τ)) ∈ U := by
      rw [← (SolidTorus.isLatticeCover_cover.2.2.2 _ _).2 (apply_coord_sub_mem hper k τ)]
      exact hwin _ hτ
    refine ((contDiffAt_tangencyField (e := e) hch hmem hχ (v k τ)).comp τ
      ((hA k).contDiffAt.prodMk (hv k).contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [(StripSurgery.continuous_abs_coord m).continuousAt.eventually
      (gt_mem_nhds hτ)] with τ' hτ'
    exact if_pos ⟨rfl, hτ'⟩
  · refine (hv k).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(StripSurgery.continuous_abs_coord m).continuousAt.eventually
      (lt_mem_nhds (hrl.trans_le (not_lt.1 hτ)))] with τ' hτ'
    exact windowField_eq_self hper hχ0 (Or.inr hτ'.le)

end WindowField

/-- **The twist at a tangency.**  Let the core `i₀` run in a window along the boundary of the
tangency model of small parameter `g ≠ 0`, reaching the parameters `|a| ≥ δ'` at its ends, with
the vector field going to multiples of the sign `ρ` of the third axis.  If the flattened field
gives a germ of bands, so does the vector field, with `a` to the power `0` for `g > 0` and `e`
for `g < 0` times the class. -/
theorem exists_ofClass_tangencyWindow {R : Type*} [CommRing R] (u : Rˣ) (z δ₀ : R)
    (hch : B.IsAdaptedChart s U Φ) {e : ℝ} (he : e = 1 ∨ e = -1) {ι : ℤ} (hι : (ι : ℝ) = e)
    {g ρ : ℝ} (hρ : ρ * ρ = 1) {χ : ℝ → ℝ} {δ δ' : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h01 : ∀ a, χ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a, |a| ≤ δ → χ a = 1)
    (h0 : ∀ a, δ' ≤ |a| → χ a = 0) (hδ : 0 < δ) (hδ' : 0 < δ') (hg0 : g ≠ 0)
    (hg : -(3 * δ ^ 2) < g) (hg' : -(1 / 3) < g) {A v : Fin n → ℝ → ℝ × ℂ}
    (hA : ∀ k, ContDiff ℝ ∞ (A k)) (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hper : ∀ k τ, A k (τ + 1) - A k τ ∈ SolidTorus.deck)
    (hvp : ∀ k τ, v k (τ + 1) = v k τ)
    (hξ : ∀ k τ, (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (A k τ)) (v k τ) =
        B.vectorField s (SolidTorus.cover (A k τ)))
    {i₀ : Fin n} {m r l : ℝ} (hr : 0 < r) (hrl : r < l) (hl : l ≤ 1 / 2)
    (hwin : ∀ x, |x| ≤ 3 * l → B.map s (SolidTorus.cover (A i₀ (m + x))) ∈ U)
    (htan : ∀ x, |x| < l → ∃ a, coverCoord B s Φ (A i₀ (m + x)) = tangencyArc e g a)
    (hmono : ∀ x, |x| < l →
      0 < deriv (fun y => e * coverCoord B s Φ (A i₀ (m + y)) 2) x)
    (hleft : ∀ x, x ≤ -r → -l < x → e * coverCoord B s Φ (A i₀ (m + x)) 2 ≤ -δ')
    (hright : ∀ x, r ≤ x → x < l → δ' ≤ e * coverCoord B s Φ (A i₀ (m + x)) 2)
    (hsign : ∀ x, |x| < l →
      0 < ρ * fderiv ℝ (coverCoord B s Φ) (A i₀ (m + x)) (v i₀ (m + x)) 2)
    (hgerm : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => SolidTorus.cover
      (SolidTorus.fieldLift (A k) (windowField B s Φ e χ i₀ m l A v k) p)) :
    ∃ hgerm' : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p =>
        SolidTorus.cover (SolidTorus.fieldLift (A k) (v k) p),
      Homfly.FramedSkein.ofClass B.orientation (u : R) z δ₀ hgerm'.linkClass =
        ((u ^ (if g < 0 then ι else 0) : Rˣ) : R) •
          Homfly.FramedSkein.ofClass B.orientation (u : R) z δ₀ hgerm.linkClass := by
  have hl0 : 0 < l := hr.trans hrl
  have he' : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  set k : ℤ := if g < 0 then ι else 0
  set κ₁ : ℝ → ℝ := fun y => e * coverCoord B s Φ (A i₀ (m + y)) 2
  have hlt : ∀ {x : ℝ}, |x| < l → |x| ≤ 3 * l := fun {x} hx => by linarith
  -- the parameter, extended
  set cl : ℝ → ℝ := fun x => l * Kink.clamp (x / l)
  have hcl : ∀ x, |cl x| ≤ 3 * l := fun x => by
    rw [abs_mul, abs_of_pos hl0, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Kink.abs_clamp_le _) hl0.le
  have hclid : ∀ x, |x| < l → cl x = x := fun x hx => by
    show l * Kink.clamp (x / l) = x
    rw [Kink.clamp_of_abs_le (by rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]; linarith),
      mul_div_cancel₀ x hl0.ne']
  set κ : ℝ → ℝ := fun x => κ₁ (cl x)
  have hκs : ContDiff ℝ ∞ κ := contDiff_iff_contDiffAt.2 fun x => by
    have hline : ContDiff ℝ ∞ fun x => A i₀ (m + cl x) :=
      (hA i₀).comp (contDiff_const.add
        (contDiff_const.mul (Kink.contDiff_clamp.comp (contDiff_id.div_const l))))
    exact contDiffAt_const.mul (contDiffAt_pi.1
      (ContDiffAt.comp (g := coverCoord B s Φ) (f := fun x => A i₀ (m + cl x)) x
        (contDiffAt_coverCoord hch (hwin _ (hcl x))) hline.contDiffAt) 2)
  have hκeq : ∀ x, |x| < l → κ x = κ₁ x := fun x hx => by simp only [κ, hclid x hx]
  have hκ' : ∀ x, |x| < l → 0 < deriv κ x := fun x hx => by
    rw [(show κ =ᶠ[𝓝 x] κ₁ by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
      exact hκeq y hy).deriv_eq]
    exact hmono x hx
  -- the tangency in the window
  have harc : ∀ x, |x| < l → coverCoord B s Φ (A i₀ (m + x)) = tangencyArc e g (κ x) := by
    intro x hx
    obtain ⟨a, ha⟩ := htan x hx
    rw [hκeq x hx]
    show _ = tangencyArc e g (e * coverCoord B s Φ (A i₀ (m + x)) 2)
    rw [ha, show tangencyArc e g a 2 = e * a from rfl, ← mul_assoc, he', one_mul]
  have hχ0 : ∀ x, r ≤ |x| → |x| < l → χ (e * coverCoord B s Φ (A i₀ (m + x)) 2) = 0 := by
    intro x hx hx'
    refine h0 _ ?_
    rcases le_abs'.1 hx with h | h
    · exact (le_neg.1 (hleft x h (neg_lt.1 (lt_of_le_of_lt (neg_le_abs x) hx')))).trans
        (neg_le_abs _)
    · exact (hright x h ((le_abs_self x).trans_lt hx')).trans (le_abs_self _)
  -- the angle
  obtain ⟨θ₁, hθ₁, hθl, hθr, hθturn⟩ := exists_tangencyTurn he hι hχ h01 h1 h0 hδ hδ' hg0 hg hg'
  set θ : ℝ → ℝ := fun x =>
    if |x| < l then θ₁ (κ x) else if x < 0 then 0 else (k : ℝ) * (2 * Real.pi)
  have hθ0 : ∀ x, x ≤ -r → θ x = 0 := fun x hx => by
    simp only [θ]
    split_ifs with h h'
    · exact hθl _ (by rw [hκeq x h]; exact hleft x hx (abs_lt.1 h).1)
    · rfl
    · linarith
  have hθ2 : ∀ x, r ≤ x → θ x = k * (2 * Real.pi) := fun x hx => by
    simp only [θ]
    split_ifs with h h'
    · exact hθr _ (by rw [hκeq x h]; exact hright x hx (abs_lt.1 h).2)
    · linarith
    · rfl
  have hθs : ContDiff ℝ ∞ θ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : |x| < l
    · refine (hθ₁.comp hκs).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
      exact if_pos hy
    · rcases le_abs'.1 (not_lt.1 hx) with h | h
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds (h.trans_lt (neg_lt_neg hrl))] with y hy
        exact hθ0 y hy.le
      · refine (contDiffAt_const (c := (k : ℝ) * (2 * Real.pi))).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (hrl.trans_le h)] with y hy
        exact hθ2 y hy.le
  -- the normal parts
  have hnp : ∀ x, |x| < l → ∃ c : ℝ, 0 < c ∧
      SolidTorus.normalPart (fderiv ℝ (fun q => straightenInv e g ρ (coverCoord B s Φ q))
        (A i₀ (m + x)) (v i₀ (m + x))) = c • tangencyNormal e g (κ x) ∧
      SolidTorus.normalPart (fderiv ℝ (fun q => straightenInv e g ρ (coverCoord B s Φ q))
        (A i₀ (m + x)) (windowField B s Φ e χ i₀ m l A v i₀ (m + x))) =
          c • flattenedNormal χ e g (κ x) := by
    intro x hx
    obtain ⟨c, -, hc⟩ := exists_fderiv_coverCoord_field hch (hwin x (hlt hx)) (hξ i₀ (m + x))
    have hco : StripSurgery.coord m 1 (m + x) = x := by
      simpa using StripSurgery.coord_apply one_ne_zero m (t := x)
        (by rw [one_mul]; exact hx.trans_le hl) 0
    refine ⟨ρ * c, ?_, ?_⟩
    · simpa [hc] using hsign x hx
    rw [show windowField B s Φ e χ i₀ m l A v i₀ (m + x) =
      tangencyField B s Φ e χ (A i₀ (m + x)) (v i₀ (m + x)) from if_pos ⟨rfl, by rwa [hco]⟩]
    exact normalPart_tangencyField hch (hwin x (hlt hx)) he' hρ (harc x hx) χ hc
  obtain ⟨hψ, hψi, hψo, hψY⟩ := straightenedChart hch (g := g) he' hρ
  set D : Set (ℝ × ℂ) := {p | B.map s (SolidTorus.cover p) ∈ U}
  have hD : IsOpen D :=
    hch.1.preimage ((B.contMDiff_map_time s).continuous.comp SolidTorus.contMDiff_cover.continuous)
  have hY : ContDiffOn ℝ ∞ (fun q => straightenInv e g ρ (coverCoord B s Φ q)) D := fun p hp =>
    ((contDiff_straightenInv e g ρ).contDiffAt.comp p
      (contDiffAt_coverCoord hch hp)).contDiffWithinAt
  refine SolidTorus.ofClass_fieldLift_eq_zpow u z δ₀ hA
    (fun j => contDiff_windowField hper hch hrl hχ hA hv (fun x hx => hwin x (hlt hx)) hχ0 j)
    hv hper hvp hgerm hψ hψi hψo hD hY hψY hr hrl hl hwin hκs hκ' (fun x hx => ?_)
    (fun j τ h => (windowField_eq_self hper hχ0 h).symm) (fun x hx => ?_) hθs hθ0 hθ2
    fun x hx => ?_
  · show straightenInv e g ρ (coverCoord B s Φ _) = _
    rw [harc x hx, ← straighten_axis e g ρ, straightenInv_straighten he' hρ]
  · obtain ⟨c, hc, -, hflat⟩ := hnp x hx
    rw [hflat]
    exact smul_ne_zero hc.ne' fun h =>
      (flattenedNormal_fst_pos (e := e) h01 h1 hδ.le hg (κ x)).ne' (congrArg Prod.fst h)
  · obtain ⟨c, -, hv1, hv2⟩ := hnp x (hx.trans_lt hrl)
    obtain ⟨μ, hμ, hμe⟩ := hθturn (κ x)
    refine ⟨μ, hμ, ?_⟩
    rw [hv1, hv2, show θ x = θ₁ (κ x) from if_pos (hx.trans_lt hrl), SolidTorus.turnVec_smul, hμe,
      smul_comm]

end SkeinsOnBranes

end
