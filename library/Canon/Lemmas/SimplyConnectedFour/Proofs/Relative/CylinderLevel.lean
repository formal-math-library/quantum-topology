/-
The surgery of a cylinder cut along the surgered middle, a three-sphere.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.SphereLevel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.LevelFunction

/-!
# The middle of a cylinder after surgery on a link

If the middle of a cylinder is surgery on a link in the three-sphere and the cylinder is surgered
on tubes over the new solid tori, the middle becomes a three-sphere, which cuts the result into two
connected bordisms.

## Main results

* `SimplyConnectedFour.exists_middleSphere`: the three-sphere is the zero set of the height.
* `SimplyConnectedFour.exists_split`: the two bordisms.
-/

open Set Function Filter Topology Metric Module
open BordismB (cylinder cylinderDiffeomorph glue)
open Canon (Link SphereThree tubeCores toSphereThree unitPoint exists_exp_two_pi_eq)
open HandleCalculus.Wall
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : R3) 1

variable {N : BordismB.ClosedOrientedManifold 3} {P : BordismB N N}

/-- A radial map keeps each ray of the plane. -/
private theorem exists_squash_ray {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℂ, ‖u‖ = 1 → squash ρ ((s : ℂ) * u) = (c : ℂ) * u := by
  refine ⟨ρ / √(1 + s ^ 2) * s, by positivity, fun u hu => ?_⟩
  rw [squash, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le,
    Complex.real_smul]
  push_cast
  ring

/-- An equatorial point of the sphere is a point of the unit circle of the plane. -/
private theorem exists_equator {s : S2} (hs : (s : R3) 2 = 0) :
    ∃ v : ℝ, Schoenflies.sphereRetraction 2 (planeIncl (unitPoint v)) = s := by
  let u : ℂ := ((s : R3) 0 : ℂ) + ((s : R3) 1 : ℂ) * Complex.I
  have hp : planeIncl u = (s : R3) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [planeIncl, u, hs]
  have hu : ‖u‖ = 1 := by rw [← norm_planeIncl, hp, norm_eq_of_mem_sphere]
  obtain ⟨v, hv⟩ := exists_exp_two_pi_eq (⟨u, mem_sphere_zero_iff_norm.2 hu⟩ : Circle)
  refine ⟨v, ?_⟩
  rw [show unitPoint v = u from congrArg Subtype.val hv, hp, retraction_coe]

/-- **The middle after the surgeries is a three-sphere.** -/
theorem exists_middleSphere {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → R3}
    {ψ : SphereThree → N.carrier} {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    (gl : L.IsSurgeryGluing N.toOther.orientation τ ψ σ) {ρ : ℝ} (hρ : 0 < ρ)
    {η : Fin L.numComponents → ℝ} {U : Fin L.numComponents → CircleModel → (cylinder N).carrier}
    (hU : ∀ j (a : R3) (t : ℝ), U j (a, Circle.exp (2 * π * t)) = cylinderPoint N
      (η j * squash ρ a 2, σ j (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I)))
    {G : Fin L.numComponents → SphereModel → P.carrier} {K : (cylinder N).carrier → P.carrier}
    (h : IsSurgerySystem (cylinder N) P U G K) {f : P.carrier → ℝ}
    (hf : ∀ x ∉ circleCores U, ∃ c : ℝ, 0 < c ∧ f (K x) = c * cylinderHeight N x)
    (hη : ∀ j, η j * ρ ≠ 0)
    (hfG : ∀ j (s : S2), f (G j (s, 0)) = η j * ρ * (s : R3) 2) :
    ∃ J : SphereThree → P.carrier, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ J ∧ Injective J ∧
      (∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) J x)) ∧ range J = {y | f y = 0} := by
  set τS : Fin L.numComponents → ℝ × ℂ → SphereThree := fun j p => toSphereThree (τ j p)
  have : Nonempty SphereThree := ⟨Canon.SphereThree.northPole⟩
  have hEx := gl.isSurgeryExchange
  have hcore : ∀ j (t : ℝ), U j (0, Circle.exp (2 * π * t)) = cylinderPoint N (0, σ j (t, 0)) :=
    fun j t => by rw [hU, squash_zero]; simp
  have hoff : ∀ y, y ∉ tubeCores σ → cylinderPoint N (0, y) ∉ circleCores U := fun y hy hc => by
    obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hc
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
    have h0 : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
    exact hy (mem_iUnion.2 ⟨j, t, congrArg Prod.snd
      (injOn_cylinderPoint (show |((0 : ℝ), σ j (t, 0)).1| ≤ 1 / 2 from h0)
        (show |((0 : ℝ), y).1| ≤ 1 / 2 from h0) ((hcore j t).symm.trans hθ))⟩)
  let κ : N.carrier → P.carrier := fun y => K (cylinderPoint N (0, y))
  have h0 : ∀ y : N.carrier, |((0 : ℝ), y).1| < 1 / 2 := fun y => by norm_num
  have hmap : ∀ j (v t s : ℝ), 0 < s → κ (σ j (t, squash ρ ((s : ℂ) * unitPoint v))) =
      G j (equatorModel (v, (s : ℂ) * unitPoint t)) := by
    intro j v t s hs
    have hnv : ‖unitPoint v‖ = 1 := Circle.norm_coe _
    have hnz : ‖planeIncl ((s : ℂ) * unitPoint v)‖ = s := by
      rw [norm_planeIncl, norm_mul, hnv, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hne : planeIncl ((s : ℂ) * unitPoint v) ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hnz
      exact hs.ne hnz
    have hUj : U j (planeIncl ((s : ℂ) * unitPoint v), Circle.exp (2 * π * t)) =
        cylinderPoint N (0, σ j (t, squash ρ ((s : ℂ) * unitPoint v))) := by
      rw [hU, squash_planeIncl, (planeIncl_coords _).1, (planeIncl_coords _).2, mul_zero]
    show K (cylinderPoint N _) = _
    rw [← hUj]
    refine (h.map_tube j _ hne _).trans (congrArg (G j) (Prod.ext ?_ ?_))
    · show Schoenflies.sphereRetraction 2 (planeIncl ((s : ℂ) * unitPoint v)) =
        Schoenflies.sphereRetraction 2 (planeIncl (unitPoint v))
      rw [← Complex.real_smul, map_smul, retraction_smul hs (planeIncl_unitPoint_ne_zero v)]
    · show ‖planeIncl ((s : ℂ) * unitPoint v)‖ • circleVector (Circle.exp (2 * π * t)) =
        Complex.orthonormalBasisOneI.repr ((s : ℂ) * unitPoint t)
      rw [hnz, ← Complex.real_smul, map_smul]
      rfl
  obtain ⟨J, hJ, hJc, hJd, hJi⟩ := exists_sphereLevel gl (S := univ) (κ := κ) (G := G)
    (φ := fun _ => squash ρ)
    (fun y _ hy => by
      have hs : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ (fun y => cylinderPoint N (0, y)) y :=
        (isLocalDiffeomorphAt_cylinderPoint (h0 y)).contMDiffAt.comp
          (f := fun y : N.carrier => ((0 : ℝ), y)) y (contMDiffAt_const.prodMk contMDiffAt_id)
      have hK := h.isLocalDiffeomorphAt _ (hoff y hy)
      refine ⟨hK.contMDiffAt.comp (f := fun y => cylinderPoint N (0, y)) y hs, ?_⟩
      rw [show κ = K ∘ fun y => cylinderPoint N (0, y) from rfl,
        mfderiv_comp (f := fun y => cylinderPoint N (0, y)) (g := K) y
          (hK.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
      exact (hK.mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (injective_mfderiv_slice (f := cylinderPoint N)
          (isLocalDiffeomorphAt_cylinderPoint (h0 y))))
    (fun y hy z hz e => congrArg Prod.snd (injOn_cylinderPoint (le_of_lt (h0 y))
      (le_of_lt (h0 z)) (h.injOn (hoff y hy.2) (hoff z hz.2) e)))
    (fun j => (h.sphereTube j).isLocalDiffeomorph) (fun j => (h.sphereTube j).injective)
    (fun i j hij => (h.disjoint_spheres hij).mono (image_subset_range _ _) (image_subset_range _ _))
    (fun y _ hy j ⟨q, hq, hqe⟩ => h.apply_notMem (hoff y hy) (mem_iUnion.2 ⟨j, q.1, by
      show G j (q.1, 0) = K _
      rw [← (show q.2 = 0 from hq)]
      exact hqe⟩))
    (fun _ => squash_zero ρ) (fun _ => isLocalDiffeomorphAt_squash_snd hρ)
    (fun _ => exists_squash_ray hρ) hmap
  have hJd' := fun x => hJd x fun _ => mem_univ _
  refine ⟨J, fun x => (hJd' x).1, fun x y e => hJi (fun _ => mem_univ _) (fun _ => mem_univ _) e,
    fun x => (hJd' x).2, ?_⟩
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    show f (J x) = 0
    by_cases hx : x ∈ tubeCores τS
    · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
      show f (J (toSphereThree (τ j (v, 0)))) = 0
      rw [hJc]
      show f (G j (Schoenflies.sphereRetraction 2 (planeIncl (unitPoint v)),
        Complex.orthonormalBasisOneI.repr 0)) = 0
      rw [map_zero, hfG, Schoenflies.coe_sphereRetraction (planeIncl_unitPoint_ne_zero v)]
      simp [(planeIncl_coords (unitPoint v)).2]
    · obtain ⟨c, -, hc⟩ := hf _ (hoff _ (hEx.notMem_tubeCores hx))
      rw [hJ x hx]
      show f (K _) = 0
      rw [hc, (cylinderHeight_point (le_of_lt (h0 _))).1, mul_zero]
  · by_cases hyG : y ∈ sphereCores G
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hyG
      have hs : (s : R3) 2 = 0 := by
        change f (G j (s, 0)) = 0 at hy
        rw [hfG] at hy
        exact (mul_eq_zero.1 hy).resolve_left (hη j)
      obtain ⟨v, hv⟩ := exists_equator hs
      refine ⟨toSphereThree (τ j (v, 0)), ?_⟩
      rw [hJc, equatorModel, hv, map_zero]
    · obtain ⟨x, hx, rfl⟩ := h.image_eq.symm.subset hyG
      obtain ⟨c, hc0, hc⟩ := hf x hx
      have hx0 : cylinderHeight N x = 0 := by
        change f (K x) = 0 at hy
        rw [hc] at hy
        exact (mul_eq_zero.1 hy).resolve_left hc0.ne'
      set z := (cylinderDiffeomorph N x).2
      have hp : cylinderPoint N (0, z) = x := by
        have := cylinderPoint_height x
        rwa [hx0] at this
      have hz : z ∉ tubeCores σ := fun hz => by
        obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hz
        refine hx (mem_iUnion.2 ⟨j, Circle.exp (2 * π * t), ?_⟩)
        show U j (0, Circle.exp (2 * π * t)) = x
        rw [hcore, show σ j (t, 0) = z from hjt, hp]
      obtain ⟨h1, h2⟩ := hEx.invFunOn_spec hz
      refine ⟨_, (hJ _ h1).trans ?_⟩
      show K (cylinderPoint N (0, ψ _)) = K x
      rw [h2, hp]

/-- **The cut at a sphere**: a regular level of a function which is a three-sphere and lies between
the ends cuts the bordism in two. -/
theorem exists_split {f : P.carrier → ℝ} (hfs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f)
    (hend : ∀ a : N.carrier, f (P.inEnd a) = -(1 / 2) ∧ f (P.outEnd a) = 1 / 2)
    (hreg : ∀ y, f y = 0 → Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) f y)) {J : SphereThree → P.carrier}
    (hJ : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ J) (hJi : Injective J)
    (hJd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) J x)) (hJr : range J = {y | f y = 0}) :
    ∃ (P₁ : BordismB N (BordismB.ClosedOrientedManifold.sphere 3))
      (P₂ : BordismB (BordismB.ClosedOrientedManifold.sphere 3) N) (j₁ : P₁.carrier → P.carrier)
      (j₂ : P₂.carrier → P.carrier),
      BordismB.IsGluing P₁ P₂ P j₁ j₂ ∧ Continuous j₁ ∧ Continuous j₂ ∧
      range j₁ = {y | f y ≤ 0} ∧ range j₂ = {y | 0 ≤ f y} ∧
      {y | f y = 0} ⊆ closure {y | f y < 0} ∧ {y | f y = 0} ⊆ closure {y | 0 < f y} := by
  let g : Fin 1 → P.carrier → ℝ := fun _ => f
  have hint : ∀ y, |f y| ≤ 1 / 4 → (𝓡∂ 4).IsInteriorPoint y := fun y hy => by
    rw [(𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint]
    show y ∉ (𝓡∂ 4).boundary _
    rw [P.boundary_eq]
    rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [Manifold.eq_halfLineMk_zero_prod hp] at hy
      change |f (P.inEnd p.2)| ≤ _ at hy
      rw [(hend _).1] at hy
      norm_num at hy
    · rw [Manifold.eq_halfLineMk_zero_prod hp] at hy
      change |f (P.outEnd p.2)| ≤ _ at hy
      rw [(hend _).2] at hy
      norm_num at hy
  have hreg' : Manifold.IsRegularZeroSet (𝓡∂ 4) 3 g := by
    refine ⟨fun _ => hfs, fun x hx => hint x (by rw [show f x = 0 from hx 0]; norm_num),
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hreg x (hx 0) (w 0)
    exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
  have hK : IsCompact {x | ∀ l, |g l x| ≤ (1 / 4 : ℝ)} := by
    refine IsClosed.isCompact ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le hfs.continuous.abs continuous_const
  let _ := hreg'.chartedSpace
  have := hreg'.isManifold
  obtain ⟨δ, T, hδ, hδ4, -, hT0, hTd, hTi, hTim, hTg⟩ :=
    hreg'.exists_tube (by norm_num : (0 : ℝ) < 1 / 4) hK fun x hx => hint x (hx 0)
  -- the sphere is the level
  have hJ0 : ∀ x, f (J x) = 0 := fun x => hJr.subset (mem_range_self x)
  let j : SphereThree → Manifold.zeroSet g := fun x => ⟨J x, fun _ => hJ0 x⟩
  have hjs : ContMDiff (𝓡 3) (𝓡 3) ∞ j :=
    contMDiffOn_univ.1 (hreg'.contMDiffOn_of_comp_val (g := j) hJ.contMDiffOn)
  have hjb : Bijective j := ⟨fun x y e => hJi (congrArg Subtype.val e), fun y => by
    obtain ⟨x, hx⟩ := hJr.symm.subset (show f y.1 = 0 from y.2 0)
    exact ⟨x, Subtype.ext hx⟩⟩
  have hjd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hjs y) ?_
    have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) j x) := by
      have hc := mfderiv_comp x (hreg'.contMDiff_val.mdifferentiableAt (by simp) (x := j x))
        (hjs.mdifferentiableAt (by simp))
      exact Injective.of_comp (f := mfderiv (𝓡 3) (𝓡∂ 4) Subtype.val (j x))
        (fun u u' e => hJd x ((DFunLike.congr_fun hc u).trans
          (e.trans (DFunLike.congr_fun hc u').symm)))
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) j x
    have hsurj : Surjective D.toLinearMap := LinearMap.injective_iff_surjective.1
      (show Injective D.toLinearMap from hinj)
    exact ⟨hinj, hsurj⟩
  -- its orientation and the bicollar
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  have : IsManifold (𝓡∂ 4) 1 P.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace SphereThree :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  let Ψ : (Fin 1 → ℝ) × SphereThree → P.carrier := fun q => T (q.1, j q.2)
  have hΨd : ∀ q, (∀ l, |q.1 l| < δ) →
      IsLocalDiffeomorphAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ Ψ q := fun q hq =>
    IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map id j) _ _
      (((Diffeomorph.refl 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ) ∞).isLocalDiffeomorph q.1).prodMap
        (hjd q.2)) (hTd _ hq)
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod P.orientation w₁ hδ hΨd
  obtain ⟨r, hr⟩ : ∃ r : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      (Manifold.sphereOrientation 3).Preserves R r := by
    have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
      (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) 0 1)
    rcases Manifold.Orientation.eq_or_eq_neg R (Manifold.sphereOrientation 3) with h | h
    · exact ⟨Diffeomorph.refl _ _ _, fun x => h ▸ R.preservesAt_id x⟩
    · let A := (Submodule.span ℝ {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.reflection
      have hdet : LinearMap.det (A.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
        have h1 := (Submodule.span ℝ
          {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))})ᗮ.det_reflection
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
        exact h1.trans_lt (by norm_num)
      have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
      have hc : ∀ B : EuclideanSpace ℝ (Fin (3 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 + 1)),
          ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv B) := fun B =>
        (Manifold.contMDiff_sphereEquiv (n := 3) B).of_le le_top
      refine ⟨⟨Manifold.sphereEquiv A, hc A, hc A.symm⟩, ?_⟩
      rw [h]
      exact (Manifold.reverses_sphereEquiv_iff 3 A).2 hdet
  let L := BordismB.ClosedOrientedManifold.sphere 3
  let Γ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)⟯
      ((Fin 1 → ℝ) × SphereThree) := e.toDiffeomorph.prodCongr r
  let β : ℝ × L.carrier → P.carrier := Ψ ∘ Γ
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < δ → ∀ l, |(Γ p).1 l| < δ := fun p hp l => hp
  have hfβ : ∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = p.1 := fun p hp =>
    hTg ((Γ p).1, j (Γ p).2) (hcube p hp) 0
  have hΓo : ∀ p : ℝ × L.carrier,
      (Manifold.lineOrientation.prod L.orientation).PreservesAt (w₁.prod R) Γ p := fun p =>
    (hw₁ p.1).prodMap (hr p.2) ((e.toDiffeomorph.mdifferentiable (by simp)) p.1)
      (r.mdifferentiable (by simp) p.2)
  have hcover : ∀ x, |f x| < δ → x ∈ β '' {p | |p.1| < δ} := fun x hx => by
    obtain ⟨⟨w, z⟩, hq, hqx⟩ := hTim.symm.subset (show x ∈ {x | ∀ l, |g l x| < δ} from fun _ => hx)
    obtain ⟨y, rfl⟩ := hjb.2 z
    exact ⟨Γ.symm (w, y), hq 0, (congrArg Ψ (Γ.apply_symm_apply (w, y))).trans hqx⟩
  have hnear : ∀ (c : BordismB.ClosedOrientedManifold 3) (k : EuclideanHalfSpace 1 × c.carrier → P.carrier)
      (m : ℝ), Continuous k → (∀ a, f (k (Manifold.halfLineMk 0, a)) = m) →
      ∀ {S : Set ℝ}, IsOpen S → m ∈ S →
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × c.carrier, p.1.1 0 < ε → f (k p) ∈ S := by
    intro c k m hk hm S hS hmS
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := Manifold.halfLineMk 0)) (isCompact_univ (X := c.carrier))
      (hS.preimage (hfs.continuous.comp hk))
      (by rintro ⟨t, a⟩ ⟨rfl, -⟩; show f (k _) ∈ S; rw [hm]; exact hmS)
    have hpre : IsOpen (Manifold.halfLineMk ⁻¹' u) := hu.preimage Manifold.continuous_halfLineMk
    obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hpre 0 (hu0 rfl)
    refine ⟨ε, hε, fun p hp => huv ⟨?_, hv trivial⟩⟩
    have hc0 : (0 : ℝ) ≤ Manifold.halfLineCoord p.1 := Manifold.halfLineCoord_nonneg p.1
    have := hεu (show Manifold.halfLineCoord p.1 ∈ ball (0 : ℝ) ε by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hc0]; exact hp)
    rwa [mem_preimage, Manifold.halfLineMk_coord] at this
  obtain ⟨εi, hεi, hin⟩ := hnear N P.inCollar _ P.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (fun a => (hend a).1) (isOpen_Iio (a := -δ)) (show -(1 / 2) < -δ by linarith)
  obtain ⟨εo, hεo, hout⟩ := hnear N P.outCollar _
    P.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (fun a => (hend a).2) (isOpen_Ioi (a := δ)) (show δ < 1 / 2 by linarith)
  obtain ⟨P₁, P₂, j₁, j₂, hgl, hj₁, hj₂, hr₁, hr₂, -, -⟩ :=
    BordismB.exists_isGluing_both_of_bicollar P β f hδ hfs.continuous
      (fun p hp => IsLocalDiffeomorphAt.comp _ _ (Γ.isLocalDiffeomorph p) (hΨd _ (hcube p hp)))
      (fun p hp q hq e => Γ.injective <| by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hTi (x₁ := ((Γ p).1, j (Γ p).2))
          (x₂ := ((Γ q).1, j (Γ q).2)) (hcube p hp) (hcube q hq) e)
        exact Prod.ext h1 (hjb.1 h2))
      (fun p hp => Manifold.Orientation.PreservesAt.comp (g := Ψ) (f := Γ) (hR _ (hcube p hp))
        (hΓo p) ((hΨd _ (hcube p hp)).mdifferentiableAt (by simp)) (Γ.mdifferentiable (by simp) p))
      hfβ hcover ⟨εi, hεi, fun p hp => (hin p hp).le⟩ ⟨εo, hεo, fun p hp => (hout p hp).le⟩
  refine ⟨P₁, P₂, j₁, j₂, hgl, hj₁.continuous, hj₂.continuous, hr₁, hr₂, ?_⟩
  have hlim : ∀ y, f y = 0 → ∀ {S : Set P.carrier} (ε : ℝ), ε ≠ 0 → |ε| = 1 →
      (∀ x, 0 < ε * f x → x ∈ S) → y ∈ closure S := by
    intro y hy S ε hε0 hε hS
    obtain ⟨⟨s, z⟩, hsd, rfl⟩ := hcover y (by rw [hy, abs_zero]; exact hδ)
    have hs : s = 0 := (hfβ (s, z) hsd).symm.trans hy
    subst hs
    have hc : ContinuousAt (fun t : ℝ => β (ε * t, z)) 0 := by
      have h1 : ContinuousAt β (ε * 0, z) := by
        rw [mul_zero]
        exact (IsLocalDiffeomorphAt.comp _ _ (Γ.isLocalDiffeomorph ((0 : ℝ), z))
          (hΨd _ (hcube (0, z) (by simpa using hδ)))).contMDiffAt.continuousAt
      exact h1.comp (f := fun t : ℝ => (ε * t, z)) (by fun_prop)
    refine mem_closure_of_tendsto (f := fun t : ℝ => β (ε * t, z)) (b := 𝓝[>] 0) ?_ ?_
    · have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      refine hS _ ?_
      rw [hfβ (ε * t, z) (by show |ε * t| < δ; rw [abs_mul, hε, one_mul, abs_of_pos ht.1];
                             exact ht.2)]
      have : 0 < ε * ε * t := mul_pos (mul_self_pos.2 hε0) ht.1
      linarith [mul_assoc ε ε t]
  exact ⟨fun y hy => hlim y hy (-1) (by norm_num) (by norm_num) fun x hx => by
      show f x < 0
      linarith,
    fun y hy => hlim y hy 1 one_ne_zero abs_one fun x hx => by
      show 0 < f x
      linarith⟩

end SimplyConnectedFour
