import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SphereMotion
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Domain
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Manifold.SmoothTube
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Taming open embeddings into the three-sphere

Where handles can be straightened, an open embedding into the sphere, off the north pole, of a
manifold with a smooth open embedding in space becomes a local diffeomorphism on a given compact
set after a motion of the sphere which is the identity off a compact part of its image and
isotopic to the identity. So every tube becomes a smooth tube after a motion, and a bicollared
torus is made smooth near its middle by a motion supported in the collar.

## Main results

* `Canon.exists_areIsotopic_isLocalDiffeomorphAt`
* `Canon.IsTube.exists_isSmoothTube`
* `Canon.exists_areIsotopic_regular_collar`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem isLocalDiffeomorphAt_toSphereThree' (x : E3) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn
    (fun y _ => by
      let L : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) toSphereThree y
      have h : Function.Injective L.toLinearMap := mfderiv_toSphereThree_injective y
      exact (⟨h, LinearMap.surjective_of_injective h⟩ : Function.Bijective L.toLinearMap))
    (mem_univ x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open embedding in the sphere, off the north pole, of a manifold that embeds smoothly in
space is made regular on a compact set by a motion supported in a compact part of its image. -/
theorem exists_areIsotopic_isLocalDiffeomorphAt (hH : ∀ k ≤ 3, HandleStraightens k)
    {j : M → E3} (hj : IsOpenEmbedding j) (hjd : IsLocalDiffeomorph I (𝓡 3) ∞ j)
    {f : M → SphereThree} (hf : IsOpenEmbedding f) (hN : ∀ x, f x ≠ northPole) {C : Set M}
    (hC : IsCompact C) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      (∃ L, IsCompact L ∧ L ⊆ range f ∧ ∀ q ∉ L, Φ q = q) ∧
      ∀ x ∈ C, IsLocalDiffeomorphAt I (𝓡 3) ∞ (Φ ∘ f) x := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨Homeomorph.refl _, AreIsotopic.refl _, ⟨∅, isCompact_empty, empty_subset _,
      fun _ _ => rfl⟩, fun x hx => absurd hx (notMem_empty x)⟩
  have : Nonempty M := ⟨x₀⟩
  let S := isOpenEmbedding_toSphereThree.toOpenPartialHomeomorph toSphereThree
  let e : OpenPartialHomeomorph E3 E3 :=
    (S.trans (hf.toOpenPartialHomeomorph f).symm).trans (hj.toOpenPartialHomeomorph j)
  have hsrc : e.source = toSphereThree ⁻¹' range f := by
    ext p
    simp [e, S]
  have hval : ∀ x, e (ofSphereThree (f x)) = j x := fun x => by
    show j ((hf.toOpenPartialHomeomorph f).symm (toSphereThree (ofSphereThree (f x)))) = j x
    rw [toSphereThree_ofSphereThree (hN x), hf.toOpenPartialHomeomorph_left_inv]
  set C' := (fun x => ofSphereThree (f x)) '' C with hC'
  have hC'c : IsCompact C' := hC.image
    (continuousOn_ofSphereThree.comp_continuous hf.continuous fun x => hN x)
  have hC's : C' ⊆ e.source := by
    rintro _ ⟨x, -, rfl⟩
    rw [hsrc]
    exact ⟨x, (toSphereThree_ofSphereThree (hN x)).symm⟩
  obtain ⟨η, hη, hηs⟩ := hC'c.exists_cthickening_subset_open e.open_source hC's
  obtain ⟨τ, ⟨D, hD, hDs, hτD⟩, hdist, hreg⟩ :=
    exists_regular_near hH e hC'c.cthickening hηs hη
  have hsymm : EqOn τ.symm id Dᶜ := fun y hy => τ.symm_apply_eq.2 (hτD hy).symm
  obtain ⟨Φ, hΦi, hΦ, hΦid⟩ := exists_areIsotopic_extension τ.symm hD hsymm
  refine ⟨Φ, hΦi, ⟨toSphereThree '' D, hD.image continuous_toSphereThree, ?_, hΦid⟩, fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have := hDs hp
    rwa [hsrc] at this
  set y := ofSphereThree (f x)
  have hy : τ.symm y ∈ cthickening η C' := by
    refine mem_cthickening_of_dist_le _ y η C' (mem_image_of_mem _ hx) ?_
    have := hdist (τ.symm y)
    rwa [τ.apply_symm_apply, dist_comm] at this
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e ∘ τ) (τ.symm y) := hreg hy
  have hev : ∀ᶠ z in 𝓝 x, Φ (f z) = toSphereThree (τ.symm (ofSphereThree (f z))) :=
    Filter.Eventually.of_forall fun z => by
      conv_lhs => rw [← toSphereThree_ofSphereThree (hN z)]
      exact hΦ _
  have h₁ : IsLocalDiffeomorphAt I (𝓡 3) ∞ (fun z => τ.symm (ofSphereThree (f z))) x := by
    refine hd.of_comp (g := fun z => τ.symm (ofSphereThree (f z))) ?_ ?_
    · exact (τ.symm.continuous.comp
        (continuousOn_ofSphereThree.comp_continuous hf.continuous fun x => hN x)).continuousAt
    · refine (hjd x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      show e (τ (τ.symm (ofSphereThree (f z)))) = j z
      rw [τ.apply_symm_apply, hval]
  exact (h₁.comp (K := 𝓡 3) (P := SphereThree)
    (isLocalDiffeomorphAt_toSphereThree' _)).congr_of_eventuallyEq hev

/-- The open disc of radius `r`, parametrised by the plane. -/
def squeezeTube (r : ℝ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) r p.2)

theorem isOpenEmbedding_squeezeTube (r : ℝ) : IsOpenEmbedding (squeezeTube r) :=
  IsOpenEmbedding.id.prodMap
    ((OpenPartialHomeomorph.univBall (0 : ℂ) r).isOpenEmbedding
      (OpenPartialHomeomorph.univBall_source _ _))

theorem norm_squeezeTube_lt {r : ℝ} (hr : 0 < r) (p : Circle × ℂ) : ‖(squeezeTube r p).2‖ < r := by
  have h := (OpenPartialHomeomorph.univBall (0 : ℂ) r).map_source (x := p.2)
    (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hr] at h
  exact mem_ball_zero_iff.1 h

@[simp] theorem squeezeTube_zero (r : ℝ) (z : Circle) : squeezeTube r (z, 0) = (z, 0) := by
  simp [squeezeTube]

theorem isLocalDiffeomorph_squeezeTube {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (squeezeTube r) := fun p => by
  refine IsLocalDiffeomorphAt.prodMap (f := (id : Circle → Circle)) ?_ ?_
  · exact (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1
  · exact ⟨{ toPartialEquiv := (OpenPartialHomeomorph.univBall (0 : ℂ) r).toPartialEquiv
             open_source := (OpenPartialHomeomorph.univBall (0 : ℂ) r).open_source
             open_target := (OpenPartialHomeomorph.univBall (0 : ℂ) r).open_target
             contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
             contMDiffOn_invFun := by
               rw [OpenPartialHomeomorph.univBall_target _ hr]
               exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      by simp, fun _ _ => rfl⟩

/-- Every tube becomes a smooth tube with the same core up to a motion of the sphere: there is a
motion which, after the tube has been narrowed, makes it smooth. -/
theorem IsTube.exists_isSmoothTube (hH : ∀ k ≤ 3, HandleStraightens k)
    {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, IsSmoothTube fun p : SolidTorus =>
        Φ (f (squeezeTube r (squeezeTube 1 (p.1, p.2)))) := by
  have hlt : f (1, 2) ∉ f '' {p | ‖p.2‖ < 1} := by
    rintro ⟨p, hp, h⟩
    rw [hf.injective h] at hp
    norm_num at hp
  obtain ⟨P, hPi, hP⟩ := exists_areIsotopic_apply_eq_northPole (f (1, 2))
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set g := P ∘ f ∘ squeezeTube (1 / 2) with hg
  have hgo : IsOpenEmbedding g :=
    P.isOpenEmbedding.comp (hf.comp (isOpenEmbedding_squeezeTube _))
  have hgN : ∀ x, g x ≠ northPole := fun x h => by
    refine hlt ⟨squeezeTube (1 / 2) x, ?_, P.injective (h.trans hP.symm)⟩
    exact (norm_squeezeTube_lt hr.1 x).trans hr.2
  obtain ⟨Φ, hΦi, -, hΦ⟩ := exists_areIsotopic_isLocalDiffeomorphAt hH
    UnknotTube.isOpenEmbedding_tube UnknotTube.isLocalDiffeomorph_tube hgo hgN
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1))
  refine ⟨P.trans Φ, AreIsotopic.trans_congr hPi hΦi, 1 / 2, hr, Φ ∘ g ∘ squeezeTube 1, ?_, ?_, ?_,
    fun p => rfl⟩
  · exact Φ.isOpenEmbedding.comp (hgo.comp (isOpenEmbedding_squeezeTube _))
  all_goals
    have h : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Φ ∘ g ∘ squeezeTube 1) := fun p =>
      (isLocalDiffeomorph_squeezeTube one_pos p).comp (K := 𝓡 3) (P := SphereThree)
        (hΦ _ ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_squeezeTube_lt one_pos p).le⟩)
  · exact h.contMDiff
  · exact fun p => ((h p).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The bicollar of the torus, as a part of the open solid torus. -/
def collarPoint (x : Torus × ℝ) : Circle × ℂ := (x.1.1, (Real.exp x.2 : ℝ) • (x.1.2 : ℂ))

theorem isLocalDiffeomorph_collarPoint :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ collarPoint :=
  fun x => ⟨{
    toFun := collarPoint
    invFun := fun p => ((p.1, Manifold.CollaredDisc.direction p.2), Real.log ‖p.2‖)
    source := univ
    target := {p | p.2 ≠ 0}
    map_source' := fun q _ => smul_ne_zero (Real.exp_pos q.2).ne' (Circle.coe_ne_zero q.1.2)
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun q _ => by
      refine Prod.ext (Prod.ext rfl ?_) ?_
      · simp only [collarPoint, Complex.real_smul,
          Manifold.PantsDomain.direction_smul_circle (Real.exp_pos q.2)]
      · simp only [collarPoint, Complex.real_smul,
          Manifold.PantsDomain.norm_smul_circle (Real.exp_pos q.2), Real.log_exp]
    right_inv' := fun p hp => Prod.ext rfl (by
      simp [collarPoint, Complex.real_smul, -Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hp),
        Manifold.PantsDomain.norm_mul_coe_direction hp])
    open_source := isOpen_univ
    open_target := isOpen_ne.preimage continuous_snd
    contMDiffOn_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((Manifold.PantsDomain.contMDiff_radius_mul Real.contDiff_exp).comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))).contMDiffOn.congr
      fun q _ => Prod.ext rfl (Complex.real_smul ..)
    contMDiffOn_invFun := by
      refine (contMDiff_fst.contMDiffOn.prodMk
        (Manifold.CollaredDisc.contMDiffOn_direction.comp contMDiff_snd.contMDiffOn
          fun p hp => hp)).prodMk ?_
      exact fun p hp => (((contDiffAt_norm ℝ hp).log (norm_ne_zero_iff.2 hp)).contMDiffAt.comp p
        contMDiff_snd.contMDiffAt).contMDiffWithinAt }, mem_univ x, fun _ _ => rfl⟩

theorem isOpenEmbedding_collarPoint : IsOpenEmbedding collarPoint :=
  .of_continuous_injective_isOpenMap isLocalDiffeomorph_collarPoint.contMDiff.continuous
    (fun q q' h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only [collarPoint, Complex.real_smul] at h₁ h₂
      have hn := congrArg norm h₂
      have hd := congrArg Manifold.CollaredDisc.direction h₂
      rw [Manifold.PantsDomain.norm_smul_circle (Real.exp_pos _),
        Manifold.PantsDomain.norm_smul_circle (Real.exp_pos _), Real.exp_eq_exp] at hn
      rw [Manifold.PantsDomain.direction_smul_circle (Real.exp_pos _),
        Manifold.PantsDomain.direction_smul_circle (Real.exp_pos _)] at hd
      exact Prod.ext (Prod.ext h₁ hd) hn)
    isLocalDiffeomorph_collarPoint.isOpenMap

/-- A bicollared torus off the north pole becomes a local diffeomorphism on the middle slab by a
motion supported in a compact part of the collar. -/
theorem exists_areIsotopic_regular_collar (hH : ∀ k ≤ 3, HandleStraightens k)
    {e : Torus × ℝ → SphereThree} (he : IsOpenEmbedding e) (hN : ∀ x, e x ≠ northPole) (a : ℝ) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      (∃ L, IsCompact L ∧ L ⊆ range e ∧ ∀ q ∉ L, Φ q = q) ∧
      ∀ x : Torus × ℝ, |x.2| ≤ a →
        IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Φ ∘ e) x := by
  obtain ⟨Φ, hΦi, hL, hΦ⟩ := exists_areIsotopic_isLocalDiffeomorphAt hH
    (UnknotTube.isOpenEmbedding_tube.comp isOpenEmbedding_collarPoint)
    (fun x => (isLocalDiffeomorph_collarPoint x).comp (K := 𝓡 3) (P := UnknotTube.V)
      (UnknotTube.isLocalDiffeomorph_tube _))
    he hN (isCompact_univ.prod (isCompact_Icc (a := -a) (b := a)))
  exact ⟨Φ, hΦi, hL, fun x hx => hΦ x ⟨mem_univ _, abs_le.1 hx⟩⟩

end Canon

end
