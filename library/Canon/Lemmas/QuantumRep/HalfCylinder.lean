/-
The thickened half-cylinder inside three-space, its level circles and the collar of its boundary.
-/
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.Thickened
import Canon.Lemmas.Skein.HalfCylinder
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# The thickened half-cylinder in three-space

Tests of the operator space on a surface with boundary need such a surface whose thickening
maps into `ℝ³` by a smooth injective orientation-preserving map, a collar of a boundary
component and the framed link over the inner circle of the collar.  This file provides them for
the half-cylinder `[0, ∞) × S¹`, the surface `EuclideanHalfSpace 1 × Circle`, whose boundary is
the circle of the points with coordinate `0` in the half line.  Nothing here refers to the
operator space.

## Main definitions and results

* `QuantumRep.halfCylinderTorusMap`: the map `(s, z) ↦ (exp (i arctan s), z)` of the
  half-cylinder onto a closed annulus in the torus, without one of its boundary circles; it is
  smooth and injective and has bijective differentials.
* `QuantumRep.nonempty_orientation_halfCylinder`: the half-cylinder has an orientation, the
  one that this map carries to the orientation of the torus.
* `QuantumRep.exists_embedding_thickened_halfCylinder`,
  `QuantumRep.exists_embedding_thickened_halfCylinder_opens`: the thickening of the
  half-cylinder, and of each of its open subsets, has a smooth injective orientation-preserving
  map into `ℝ³`.
* `QuantumRep.exists_framedLink_halfCylinder`: an open subset of the half-cylinder containing
  the level circle of height `1` carries the framed link `S¹ × [-1, 1]` over it in its
  thickening.
* `QuantumRep.halfCylinderCollar`: the collar `(z, t) ↦ (t, z)` of the boundary circle, with its
  continuity, its injectivity and its circles at the levels `0` and `1`.
* `QuantumRep.val_image_boundaryComponent_halfCylinder`: the boundary of the half-cylinder has
  one connected component, the level circle of height `0`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (halfLineCoord halfLineMk)

/-! ### The half-cylinder in the torus -/

/-- The map `(s, z) ↦ (exp (i arctan s), z)` of the half-cylinder `[0, ∞) × S¹` into the torus:
the half line is wound onto a quarter of the first circle. -/
def halfCylinderTorusMap (p : EuclideanHalfSpace 1 × Circle) : Circle × Circle :=
  (Circle.exp (Real.arctan (halfLineCoord p.1)), p.2)

/-- The map of the half-cylinder into the torus is smooth. -/
theorem contMDiff_halfCylinderTorusMap {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) n halfCylinderTorusMap := by
  have h1 : ContMDiff (𝓡∂ 1) (𝓡 1) n
      (fun x : EuclideanHalfSpace 1 => Circle.exp (Real.arctan (halfLineCoord x))) :=
    contMDiff_circleExp.comp
      ((Real.contDiff_arctan.of_le le_top).contMDiff.comp Manifold.contMDiff_halfLineCoord)
  exact (h1.comp contMDiff_fst).prodMk contMDiff_snd

/-- The map of the half-cylinder into the torus is injective: the values of `arctan` lie in an
interval shorter than a full turn. -/
theorem injective_halfCylinderTorusMap : Injective halfCylinderTorusMap := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ h
  have h1 : Circle.exp (Real.arctan (halfLineCoord x)) =
      Circle.exp (Real.arctan (halfLineCoord x')) := congrArg Prod.fst h
  have h2 : z = z' := congrArg Prod.snd h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have ha := Real.neg_pi_div_two_lt_arctan (halfLineCoord x)
  have ha' := Real.arctan_lt_pi_div_two (halfLineCoord x)
  have hb := Real.neg_pi_div_two_lt_arctan (halfLineCoord x')
  have hb' := Real.arctan_lt_pi_div_two (halfLineCoord x')
  have hpi := Real.pi_pos
  have hm0 : m = 0 := by
    have hlt : (m : ℝ) < 1 := by
      by_contra hge
      have : (1 : ℝ) ≤ m := not_lt.1 hge
      nlinarith
    have hgt : (-1 : ℝ) < m := by
      by_contra hle
      have : (m : ℝ) ≤ -1 := not_lt.1 hle
      nlinarith
    have h3 : m < 1 := by exact_mod_cast hlt
    have h4 : -1 < m := by exact_mod_cast hgt
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  exact Prod.ext (Manifold.halfLine_ext (Real.arctan_injective hm)) h2

/-- The differential of the map of the half-cylinder into the torus is bijective at every point,
at boundary points too. -/
theorem bijective_mfderiv_halfCylinderTorusMap (p : EuclideanHalfSpace 1 × Circle) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) halfCylinderTorusMap p) := by
  -- the map is the coordinate map to the cylinder followed by `(s, z) ↦ (exp (i arctan s), z)`
  have hcomp : halfCylinderTorusMap =
      Prod.map (fun s : ℝ => Circle.exp (Real.arctan s)) (id : Circle → Circle) ∘
        Prod.map halfLineCoord (id : Circle → Circle) := rfl
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.arctan s))
      (halfLineCoord p.1) :=
    ((contMDiff_circleExp (m := 1)).comp
      (Real.contDiff_arctan.of_le le_top).contMDiff).mdifferentiableAt one_ne_zero
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (id : Circle → Circle) p.2 := mdifferentiableAt_id
  have hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (Prod.map halfLineCoord (id : Circle → Circle)) p :=
    ((Manifold.contMDiff_halfLineCoord (n := 1)).prodMap contMDiff_id).mdifferentiableAt
      one_ne_zero
  have hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Prod.map (fun s : ℝ => Circle.exp (Real.arctan s)) (id : Circle → Circle))
      (Prod.map halfLineCoord (id : Circle → Circle) p) := hw.prodMap hid
  -- the differential of `s ↦ exp (i arctan s)` is bijective
  have hwind : Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.arctan s))
      (halfLineCoord p.1)) := by
    have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.arctan (halfLineCoord p.1)) :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have harc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.arctan (halfLineCoord p.1) :=
      (Real.contDiff_arctan (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
    have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.arctan s))
        (halfLineCoord p.1) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.arctan (halfLineCoord p.1))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.arctan (halfLineCoord p.1)) :=
      mfderiv_comp (halfLineCoord p.1) hexp harc
    have hE : Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp
        (Real.arctan (halfLineCoord p.1))) :=
      (Manifold.isLocalDiffeomorph_circleExp (n := ∞) _).bijective_mfderiv (by simp)
    have hA' : Bijective (fderiv ℝ Real.arctan (halfLineCoord p.1) : ℝ →L[ℝ] ℝ) := by
      rw [(Real.hasDerivAt_arctan (halfLineCoord p.1)).hasFDerivAt.fderiv]
      have hne : (1 / (1 + halfLineCoord p.1 ^ 2) : ℝ) ≠ 0 := by positivity
      refine ⟨fun a b hab => ?_, fun y => ⟨y / (1 / (1 + halfLineCoord p.1 ^ 2)), ?_⟩⟩
      · have hab' : a * (1 / (1 + halfLineCoord p.1 ^ 2)) =
            b * (1 / (1 + halfLineCoord p.1 ^ 2)) := by simpa using hab
        exact mul_right_cancel₀ hne hab'
      · simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        exact div_mul_cancel₀ y hne
    have hA : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.arctan (halfLineCoord p.1)) := by
      rw [mfderiv_eq_fderiv]
      exact hA'
    rw [e1]
    exact hE.comp hA
  have e2 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Prod.map (fun s : ℝ => Circle.exp (Real.arctan s)) (id : Circle → Circle))
      (Prod.map halfLineCoord (id : Circle → Circle) p) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.arctan s))
        (halfLineCoord p.1)).prodMap (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) p.2) :=
    mfderiv_prodMap hw hid
  rw [hcomp, mfderiv_comp p hW hc, e2, mfderiv_id]
  exact (Bijective.prodMap hwind bijective_id).comp
    (Skein.bijective_mfderiv_halfCylinder_coord p)

/-- The half-cylinder has an orientation: the one that the map
`(s, z) ↦ (exp (i arctan s), z)` carries to the orientation of the torus. -/
theorem nonempty_orientation_halfCylinder :
    Nonempty (Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) :=
  ⟨Surface.torusOrientation.comap halfCylinderTorusMap contMDiff_halfCylinderTorusMap
    bijective_mfderiv_halfCylinderTorusMap⟩

/-- The map of the thickened half-cylinder through the thickened torus into `ℝ³` is smooth. -/
theorem contMDiff_thickTorusEmbedding_comp_halfCylinder :
    ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (Skein.TorusChart.thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) :=
  Skein.TorusChart.contMDiff_thickTorusEmbedding.comp
    (contMDiff_halfCylinderTorusMap.prodMap contMDiff_id)

/-- The map of the thickened half-cylinder through the thickened torus into `ℝ³` has bijective
differentials. -/
theorem bijective_mfderiv_thickTorusEmbedding_comp_halfCylinder
    (q : (EuclideanHalfSpace 1 × Circle) × ℝ) :
    Bijective (mfderiv (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (Skein.TorusChart.thickTorusEmbedding ∘ Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) q) := by
  have hι : ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map halfCylinderTorusMap (id : ℝ → ℝ)) :=
    contMDiff_halfCylinderTorusMap.prodMap contMDiff_id
  have h1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) halfCylinderTorusMap q.1 :=
    (contMDiff_halfCylinderTorusMap (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) q.2 := mdifferentiableAt_id
  have hT : Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      Skein.TorusChart.thickTorusEmbedding (Prod.map halfCylinderTorusMap (id : ℝ → ℝ) q)) := by
    obtain ⟨e, he, -⟩ := Skein.TorusChart.preserves_thickTorusEmbedding
      (Prod.map halfCylinderTorusMap (id : ℝ → ℝ) q)
    have h3 : ⇑(mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        Skein.TorusChart.thickTorusEmbedding (Prod.map halfCylinderTorusMap (id : ℝ → ℝ) q)) =
        e := funext fun v => (he v).symm
    rw [h3]
    exact e.bijective
  rw [mfderiv_comp q
    ((Skein.TorusChart.contMDiff_thickTorusEmbedding _).mdifferentiableAt (by simp))
    ((hι q).mdifferentiableAt (by simp)), mfderiv_prodMap h1 h2, mfderiv_id]
  exact hT.comp (Bijective.prodMap (bijective_mfderiv_halfCylinderTorusMap q.1) bijective_id)

/-- The thickening of the half-cylinder, with any orientation of the half-cylinder and the
standard orientation of the line, has a smooth injective orientation-preserving map into `ℝ³`:
the map through the thickened torus, or its composite with the point reflection of `ℝ³`. -/
theorem exists_embedding_thickened_halfCylinder
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) :
    ∃ j : (EuclideanHalfSpace 1 × Circle) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j := by
  have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact exists_preserves_euclidean (o.prod Manifold3.realLine)
    contMDiff_thickTorusEmbedding_comp_halfCylinder
    (Skein.TorusChart.injective_thickTorusEmbedding.comp
      (injective_halfCylinderTorusMap.prodMap injective_id))
    bijective_mfderiv_thickTorusEmbedding_comp_halfCylinder

/-- The thickening of an open subset of the half-cylinder, with the restriction of any
orientation of the half-cylinder, has a smooth injective orientation-preserving map into
`ℝ³`. -/
theorem exists_embedding_thickened_halfCylinder_opens
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle))
    (U : TopologicalSpace.Opens (EuclideanHalfSpace 1 × Circle)) :
    ∃ j : U × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        ((o.restrictOpens U).prod Manifold3.realLine).Preserves
          (Manifold.Orientation.euclidean 3) j := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_halfCylinder o
  have hι : ContMDiff (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : ((o.restrictOpens U).prod Manifold3.realLine).Preserves
      (o.prod Manifold3.realLine)
      (Prod.map (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves U)
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  refine ⟨j ∘ Prod.map (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (id : ℝ → ℝ),
    hj.comp hι, hinj.comp (Subtype.val_injective.prodMap injective_id), fun q => ?_⟩
  exact (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
    ((hι q).mdifferentiableAt (by simp))

/-! ### The framed link over the level circle of height one -/

/-- The level circle of height `1` of the half-cylinder, as a curve of period `1`. -/
def halfCylinderLevelCurve (t : ℝ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk 1, Circle.exp (2 * Real.pi * t))

/-- The curve stays at height `1`. -/
theorem halfLineCoord_halfCylinderLevelCurve (t : ℝ) :
    halfLineCoord (halfCylinderLevelCurve t).1 = 1 :=
  Manifold.halfLineCoord_mk_of_nonneg zero_le_one

/-- The curve runs through all points of height `1`. -/
theorem range_halfCylinderLevelCurve :
    range halfCylinderLevelCurve = {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact halfLineCoord_halfCylinderLevelCurve t
  · intro hp
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.2
    refine ⟨θ / (2 * Real.pi), Prod.ext (Manifold.halfLine_ext ?_) ?_⟩
    · exact (halfLineCoord_halfCylinderLevelCurve _).trans (show halfLineCoord p.1 = 1 from hp).symm
    · change Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = p.2
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]

/-- An open subset of the half-cylinder which contains the level circle of height `1` carries,
in its thickening, the framed link over that circle at height `0` with its vertical framing:
the cylinder `S¹ × [-1, 1]`. -/
theorem exists_framedLink_halfCylinder
    (U : TopologicalSpace.Opens (EuclideanHalfSpace 1 × Circle))
    (hU : {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} ⊆ U) :
    ∃ K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      Prod.map Subtype.val id '' (K : Set (U × ℝ)) =
        {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} ×ˢ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ t : ℝ, halfCylinderLevelCurve t ∈ U := fun t =>
    hU (halfLineCoord_halfCylinderLevelCurve t)
  let γ : ℝ → U := fun t => ⟨halfCylinderLevelCurve t, hmem t⟩
  have hturn : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => Circle.exp (2 * Real.pi * t)) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hγ₀ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ halfCylinderLevelCurve :=
    contMDiff_const.prodMk hturn
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff U γ).1 hγ₀
  have hb : Skein.IsBandFamily (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1 := by
    refine Skein.isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ)
      (fun _ t => Subtype.ext (Prod.ext rfl ?_)) (fun _ t h0 => ?_)
      (fun _ t t' h => ?_)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => ?_)
    · change Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t)
      rw [mul_add, mul_one]
      exact Circle.periodic_exp _
    · -- the circle coordinate of the curve has a non-zero velocity
      have h1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
          (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (γ t) :=
        (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) γ t :=
        hγ.mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) halfCylinderLevelCurve t :=
        hγ₀.mdifferentiableAt (by simp)
      have e1 : mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) halfCylinderLevelCurve t =
          (mfderiv ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1))
            (Subtype.val : U → EuclideanHalfSpace 1 × Circle) (γ t)).comp
            (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) γ t) := mfderiv_comp t h1 h2
      have e2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t =
          (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) Prod.snd (halfCylinderLevelCurve t)).comp
            (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) halfCylinderLevelCurve t) :=
        mfderiv_comp t mdifferentiableAt_snd h3
      have hzero : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t = 0 := by
        rw [e2, e1, h0, ContinuousLinearMap.comp_zero]
        exact ContinuousLinearMap.comp_zero _
      have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
          (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t) :=
        (Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne' t).bijective_mfderiv
          (by simp)
      have hinj := hbij.1
      rw [hzero] at hinj
      have h10 : (1 : ℝ) = 0 := @hinj (1 : ℝ) (0 : ℝ) rfl
      exact one_ne_zero h10
    · have h' : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') :=
        congrArg (fun x : U => (x : EuclideanHalfSpace 1 × Circle).2) h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
      refine ⟨-m, ?_⟩
      have h0 : 2 * Real.pi * (t' + m - t) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 Real.two_pi_pos.ne'
      · push_cast
        linarith
    · refine (Skein.isInteriorPoint_opens_iff (γ t)).2 ?_
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
        Skein.isBoundaryPoint_halfCylinder_iff]
      change ¬ halfLineCoord (halfCylinderLevelCurve t).1 = 0
      rw [halfLineCoord_halfCylinderLevelCurve]
      exact one_ne_zero
  refine ⟨⟨Skein.bandSet fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1, 1, _, hb, rfl⟩, ?_⟩
  change Prod.map Subtype.val id ''
    Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand γ (fun _ => 0) 1) = _
  rw [Skein.bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
    prodMap_image_prod, image_id]
  have hr : Subtype.val '' range γ =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 1} := by
    rw [← range_comp]
    exact range_halfCylinderLevelCurve
  rw [hr]
  norm_num

/-! ### The collar of the boundary circle -/

/-- The collar of the boundary circle of the half-cylinder: the point `(z, t)` of the cylinder,
`t ≥ 0`, goes to the point `(t, z)`; for `t < 0` it goes to the boundary point `(0, z)`. -/
def halfCylinderCollar (p : Circle × ℝ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk p.2, p.1)

/-- The collar is continuous. -/
theorem continuous_halfCylinderCollar : Continuous halfCylinderCollar :=
  (Manifold.continuous_halfLineMk.comp continuous_snd).prodMk continuous_fst

/-- The collar is injective on the cylinder `Circle × [0, 1]`. -/
theorem injOn_halfCylinderCollar : InjOn halfCylinderCollar (univ ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨z, t⟩ ⟨-, ht⟩ ⟨z', t'⟩ ⟨-, ht'⟩ h
  have ht : t ∈ Icc (0 : ℝ) 1 := ht
  have ht' : t' ∈ Icc (0 : ℝ) 1 := ht'
  have h1 : halfLineCoord (halfLineMk t) = halfLineCoord (halfLineMk t') :=
    congrArg (fun p : EuclideanHalfSpace 1 × Circle => halfLineCoord p.1) h
  rw [Manifold.halfLineCoord_mk_of_nonneg ht.1, Manifold.halfLineCoord_mk_of_nonneg ht'.1] at h1
  exact Prod.ext (congrArg Prod.snd h) h1

/-- The circle at the level `t ≥ 0` of the collar is the level circle of height `t`. -/
theorem image_halfCylinderCollar_level {t : ℝ} (ht : 0 ≤ t) :
    halfCylinderCollar '' (univ ×ˢ {t}) =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = t} := by
  ext p
  constructor
  · rintro ⟨⟨z, s⟩, ⟨-, rfl⟩, rfl⟩
    exact Manifold.halfLineCoord_mk_of_nonneg ht
  · intro hp
    refine ⟨(p.2, t), ⟨mem_univ _, rfl⟩, Prod.ext (Manifold.halfLine_ext ?_) rfl⟩
    exact (Manifold.halfLineCoord_mk_of_nonneg ht).trans (show halfLineCoord p.1 = t from hp).symm

/-! ### The boundary of the half-cylinder -/

/-- The boundary of the half-cylinder is the level circle of height `0`. -/
theorem boundary_halfCylinder :
    ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle) =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} := by
  ext p
  exact Skein.isBoundaryPoint_halfCylinder_iff p

/-- The boundary of the half-cylinder is connected: each of its connected components is the
whole level circle of height `0`. -/
theorem val_image_boundaryComponent_halfCylinder
    (b : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle))) :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) =
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 = 0} := by
  have hconn : IsPreconnected
      (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) := by
    have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have himg : range (fun z : Circle => halfCylinderCollar (z, 0)) =
        ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle) := by
      rw [boundary_halfCylinder, ← image_halfCylinderCollar_level le_rfl]
      ext p
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨⟨z, s⟩, ⟨-, rfl⟩, rfl⟩
        exact ⟨z, rfl⟩
    rw [← himg]
    exact isPreconnected_range
      (continuous_halfCylinderCollar.comp (continuous_id.prodMk continuous_const))
  have : PreconnectedSpace (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) :=
    isPreconnected_iff_preconnectedSpace.1 hconn
  have hall : ConnectedComponents.mk ⁻¹' {b} =
      (univ : Set (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle))) := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    refine eq_univ_of_forall fun x => ?_
    change ConnectedComponents.mk x = ConnectedComponents.mk y
    rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ y]
    exact mem_univ x
  rw [hall, image_univ, Subtype.range_coe, boundary_halfCylinder]

end QuantumRep
