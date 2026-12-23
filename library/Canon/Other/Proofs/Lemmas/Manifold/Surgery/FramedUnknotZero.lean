import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ZeroSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.SeifertTube
import Canon.Other.Proofs.Lemmas.Skein.UnknotPeripheralTube

/-!
# Zero surgery on the unknot as surgery on a framed link

The round tube about the unit circle of the sphere is the tube of the untwisted coordinates. Surgery
on it in the sense of framed links is integral surgery with framing zero, so it gives the product of
the circle and the two-sphere and does not give a simply connected manifold.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology Real Canon.SphereThree

namespace Canon.CircleSurgery

open UnknotTube (tube)

/-- The untwisted coordinates off the axis are the round tube, read on the universal cover. -/
lemma circleTube_zero_eq_tube (p : ℝ × ℂ) : circleTube 0 p = tube (Link.tubeCover p) := by
  simp [circleTube, pairChart, twistCoord, tube, UnknotTube.tubeMap, UnknotTube.den,
    UnknotTube.point, Link.tubeCover, Complex.normSq_eq_norm_sq, Complex.norm_exp]

/-- The untwisted coordinates are a local diffeomorphism. -/
lemma isLocalDiffeomorphAt_circleTube_zero (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (circleTube 0) p := by
  refine isLocalDiffeomorphAt_of_injOn
    (U := {q : ℝ × ℂ | |q.1 - p.1| < 1 / 2}) (isOpen_lt (by fun_prop) continuous_const)
    (contDiff_circleTube 0).contMDiff.contMDiffOn (fun q hq q' hq' h => ?_) (fun q _ => ?_)
    (by simp)
  · obtain ⟨h2, k, hk⟩ := (circleTube_eq_iff _ _ _).1 h
    have hq := abs_lt.1 (mem_ofPred.1 hq)
    have hq' := abs_lt.1 (mem_ofPred.1 hq')
    have : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    exact Prod.ext (by simp [hk, this]) h2
  · rw [mfderiv_eq_fderiv]
    exact fderiv_circleTube_bijective 0 q

/-- Stereographic coordinates are a local diffeomorphism into the sphere. -/
lemma isLocalDiffeomorphAt_toSphereThree (x : EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn (fun y _ => (preservesOrientationAt_toSphereThree y).bijective)
    (mem_univ x)

/-- The covering of the open solid torus by `ℝ × ℂ` is a local diffeomorphism. -/
lemma isLocalDiffeomorph_tubeCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ Link.tubeCover := fun p => by
  have e : tube ∘ Link.tubeCover = circleTube 0 :=
    funext fun q => (circleTube_zero_eq_tube q).symm
  refine (UnknotTube.isLocalDiffeomorph_tube _).of_comp
    (by unfold Link.tubeCover; fun_prop : Continuous Link.tubeCover).continuousAt ?_
  rw [e]
  exact isLocalDiffeomorphAt_circleTube_zero p

/-- The round tube is the closed-up tube of the untwisted coordinates. -/
lemma sphereUnknotTube_tubeCover (p : ℝ × ℂ) :
    sphereUnknotTube (Link.tubeCover p) = toSphereThree (circleTube 0 p) := by
  rw [circleTube_zero_eq_tube]; rfl

/-- The new solid torus of zero surgery on the unknot: the product of the circle and the sphere
less a pole. -/
def flatSolid (p : Circle × ℂ) : CircleTimesSphere := (p.1, spherePt 1 p.2)

lemma flatSolid_tubeCover : flatSolid ∘ Link.tubeCover = stereoProd 1 :=
  funext fun p => (stereoProd_eq 1 p).symm

lemma isLocalDiffeomorph_flatSolid :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ flatSolid := fun q => by
  obtain ⟨p, rfl⟩ := Link.surjective_tubeCover q
  refine (isLocalDiffeomorph_tubeCover p).of_comp_right ?_
  rw [flatSolid_tubeCover]
  exact isLocalDiffeomorphAt_stereoProd 1 p

lemma isOpenEmbedding_flatSolid : IsOpenEmbedding flatSolid := by
  refine .of_continuous_injective_isOpenMap
    isLocalDiffeomorph_flatSolid.contMDiff.continuous (fun p q h => ?_)
    isLocalDiffeomorph_flatSolid.isLocalHomeomorph.isOpenMap
  exact Prod.ext (congrArg Prod.fst h :) (spherePt_injective 1 (congrArg Prod.snd h :))

/-- The core of the round tube is the circle `w = 0` of the sphere. -/
lemma coreCircle_sphereUnknotTube_eq :
    coreCircle sphereUnknotTube = (Link.unlink 1).sphereImage :=
  range_core_sphereUnknotTube

/-- The round tube in the sphere is an oriented tube about its core. -/
lemma isOrientedTube_sphereUnknotTube :
    IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle sphereUnknotTube)
      sphereUnknotTube where
  isOpenEmbedding := isOpenEmbedding_sphereUnknotTube
  isLocalDiffeomorph p := by
    obtain ⟨q, rfl⟩ := Link.surjective_tubeCover p
    refine (isLocalDiffeomorph_tubeCover q).of_comp_right ?_
    rw [show sphereUnknotTube ∘ Link.tubeCover = toSphereThree ∘ circleTube 0 from
      funext sphereUnknotTube_tubeCover]
    refine IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_circleTube_zero q) ?_
    exact isLocalDiffeomorphAt_toSphereThree _
  range_core := rfl
  orientation v := by
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    have h := (preservesOrientationAt_toSphereThree (UnknotTube.lift v)).comp
      (UnknotTube.preserves_lift v) ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
      ((UnknotTube.contDiff_lift.differentiable (by simp) v).mdifferentiableAt)
    have e : sphereUnknotTube ∘ solidTorusCoord = toSphereThree ∘ UnknotTube.lift := by
      rw [UnknotTube.lift_eq]; rfl
    rw [e, show sphereUnknotTube (solidTorusCoord v) = (toSphereThree ∘ UnknotTube.lift) v from
      congrFun e v]
    exact isPositiveFrame_differential_single h

/-- The round tube in the sphere is a framed link of one component. -/
lemma isFramedLinkTubes_sphereUnknotTube :
    IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun _ : Unit => sphereUnknotTube :=
  ⟨fun _ => isOrientedTube_sphereUnknotTube, fun i j hij => absurd (Subsingleton.elim i j) hij,
    inferInstance⟩

/-- Surgery with framing zero on the round unknot in the sphere gives the product of the circle
and the two-sphere. -/
theorem isFramedSurgeryGluing_flat :
    IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) flatOrientation
      (fun _ : Unit => sphereUnknotTube) (fun _ => flatSolid) flatExterior := by
  have hK : (⋃ _ : Unit, coreCircle sphereUnknotTube) = {q : SphereThree | q.wCoord = 0} := by
    rw [iUnion_const, coreCircle_sphereUnknotTube_eq, sphereImage_unlink_one]
  refine
    { link := isFramedLinkTubes_sphereUnknotTube
      newTube_isOpenEmbedding := fun _ => isOpenEmbedding_flatSolid
      newTube_isLocalDiffeomorph := fun _ => isLocalDiffeomorph_flatSolid
      newTube_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      contMDiffOn := ?_
      injOn := ?_
      image_compl := ?_
      orientation := fun p hp => ?_
      gluing := fun _ z x hx => ?_ }
  · rw [hK]
    exact fun q hq => (isLocalDiffeomorphAt_flatExterior hq).contMDiffAt.contMDiffWithinAt
  · rw [hK]; exact flatExterior_injOn
  · rw [hK]
    obtain ⟨-, -, -, -, -, -, -, -, hnot, hcov⟩ := isSurgeryGluing_flat
    have hS : (Link.unlink 1).sphereImage = {q : SphereThree | q.wCoord = 0} := by
      rw [sphereImage_unlink_one]
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨q, hq, rfl⟩ h
      obtain ⟨_, z, hz⟩ := mem_iUnion.1 h
      obtain ⟨p, hp⟩ := Link.surjective_tubeCover (z, 0)
      have hp2 : p.2 = 0 := congrArg Prod.snd hp
      refine hnot ⟨0, Nat.zero_lt_one⟩ p.1 ⟨q, hS ▸ hq, ?_⟩
      rw [show (p.1, (0 : ℂ)) = p from Prod.ext rfl hp2.symm, ← flatSolid_tubeCover,
        Function.comp_apply, hp]
      exact hz.symm
    · rcases hcov x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
      · exact ⟨q, hS ▸ hq, rfl⟩
      · refine absurd ?_ hx
        rw [mem_iUnion]
        exact ⟨(), (Link.tubeCover (t, 0)).1, congrFun flatSolid_tubeCover (t, 0)⟩
  · exact preservesOrientationAt_flatExterior (q := p) fun h0 => hp () <| by
      rw [coreCircle_sphereUnknotTube_eq, sphereImage_unlink_one]; exact h0
  · obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp (2 * π * s) = z :=
      ⟨_, congrArg Prod.fst (Link.tubeCover_arg z 0)⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = Circle.exp x.arg :=
      ⟨x.arg / (2 * π), by rw [mul_div_cancel₀ _ two_pi_pos.ne']⟩
    have hx' : x = ‖x‖ * unitPoint t := by
      rw [unitPoint, ht, Circle.coe_exp]
      exact (Complex.norm_mul_exp_arg_mul_I x).symm
    have h := isSurgeryGluing_flat.gluing ⟨0, Nat.zero_lt_one⟩ t s ‖x‖ (norm_pos_iff.2 hx)
    rw [← hx', ← sphereUnknotTube_tubeCover] at h
    refine h.symm.trans ?_
    rw [← flatSolid_tubeCover]
    show flatSolid _ = flatSolid (exchangeCircles _)
    rw [exchangeCircles, Link.tubeCover, ht]
    rfl

/-- A manifold got by surgery with framing zero on the round unknot as a framed link is got by
integral surgery with framing zero on the unknot. -/
theorem isIntegralSurgery_of_isFramedSurgery {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : ManifoldOrientation (𝓡 3) N}
    (h : IsFramedSurgery (ManifoldOrientation.sphere 3) o fun _ : Unit => sphereUnknotTube) :
    (Link.unlink 1).IsIntegralSurgery (fun _ => 0) o := by
  obtain ⟨σ, ψ, g⟩ := h
  have hS : (⋃ _ : Unit, coreCircle sphereUnknotTube) = (Link.unlink 1).sphereImage := by
    rw [iUnion_const, coreCircle_sphereUnknotTube_eq]
  have hinj := g.injOn
  have him := g.image_compl
  have hsm := g.contMDiffOn
  rw [hS] at hinj him hsm
  have hopen : IsOpen (Link.unlink 1).sphereImageᶜ := by
    rw [sphereImage_unlink_one]
    exact isOpen_ne_fun SphereThree.continuous_wCoord continuous_const
  have hor : ∀ q ∉ (Link.unlink 1).sphereImage,
      PreservesOrientationAt (ManifoldOrientation.sphere 3) o ψ q := fun q hq =>
    g.orientation q fun _ => by rwa [coreCircle_sphereUnknotTube_eq]
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hld : ∀ q ∉ (Link.unlink 1).sphereImage, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ q :=
    fun q hq => isLocalDiffeomorphAt_of_injOn hopen hsm hinj
      (fun y hy => (hor y hy).bijective) hq
  refine ⟨fun _ => circleTube 0, ψ, fun _ p => σ () (Link.tubeCover p),
    ⟨isOpenTubeFamily_circleTube _, fun i => ?_⟩,
    { tubes := isOpenTubeFamily_circleTube 0
      exterior_localDiffeomorph := hld
      exterior_injective := hinj
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun _ p => (isLocalDiffeomorph_tubeCover p).comp _ _
        (g.newTube_isLocalDiffeomorph () _)
      solid_periodic := fun _ t z => by
        simp [Link.tubeCover, mul_add, Circle.exp_add, Circle.exp_two_pi]
      gluing := fun _ t u r hr => ?_
      core_eq_imp := fun i j s t h => ⟨Subsingleton.elim (α := Fin 1) i j, ?_⟩
      core_notMem := fun _ t h => ?_
      cover := fun x => ?_ }⟩
  · obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    rw [curve_unlink_one]
    exact linkingNumber_circleTube (Or.inl rfl)
  · have hx' : toSphereThree x ∉ (Link.unlink 1).sphereImage := fun ⟨y, hy, hyx⟩ =>
      hx (toSphereThree_injective hyx ▸ hy)
    exact isPositiveFrame_differential_single ((hor _ hx').comp
      (preservesOrientationAt_toSphereThree x)
      ((hld _ hx').contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_toSphereThree x).mdifferentiableAt (by simp)))
  · have hv : (r : ℂ) * unitPoint t ≠ 0 := mul_ne_zero (by simp [hr.ne']) (Circle.coe_ne_zero _)
    have := g.gluing () (Circle.exp (2 * π * u)) _ hv
    rw [show sphereUnknotTube (Circle.exp (2 * π * u), (r : ℂ) * unitPoint t) =
        toSphereThree (circleTube 0 (u, r * unitPoint t)) from sphereUnknotTube_tubeCover (u, _)]
      at this
    refine Eq.trans ?_ this.symm
    show σ () _ = σ () (exchangeCircles _)
    congr 1
    rw [exchangeCircles, Link.tubeCover]
    refine Prod.ext ?_ ?_
    · apply Circle.ext
      simp only [unitPoint, Complex.arg_real_mul _ hr]
      rw [Circle.exp_arg]
    · simp [unitPoint, abs_of_pos hr, Complex.norm_exp]
  · obtain ⟨-, k, hk⟩ := Link.exists_int_of_tubeCover_eq
      ((g.newTube_isOpenEmbedding ()).injective h)
    exact ⟨k, hk⟩
  · rw [him] at h
    exact h (mem_iUnion.2 ⟨(), _, rfl⟩)
  · by_cases hx : x ∈ ⋃ i, coreCircle (σ i)
    · obtain ⟨_, z, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨⟨0, Nat.zero_lt_one⟩, z.1.arg / (2 * π),
        congrArg (σ ()) (Link.tubeCover_arg z 0)⟩
    · exact Or.inl (him ▸ hx)

/-- Surgery with framing zero on the round unknot does not give a simply connected manifold. -/
theorem not_isFramedSurgery_sphereUnknotTube {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [SimplyConnectedSpace N] (o : ManifoldOrientation (𝓡 3) N) :
    ¬ IsFramedSurgery (ManifoldOrientation.sphere 3) o fun _ : Unit => sphereUnknotTube :=
  fun h => not_isIntegralSurgery_zero_of_simplyConnected o
    ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl⟩ (isIntegralSurgery_of_isFramedSurgery h)

end Canon.CircleSurgery
