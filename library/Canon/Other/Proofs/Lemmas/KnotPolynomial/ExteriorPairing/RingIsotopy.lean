import Canon.Other.Proofs.Lemmas.Skein.MeridianExtension
import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Mathlib.Analysis.Complex.Circle

/-!
# Isotopies of rings beside a link in the complement of a knot

A ring is the image of the round unit circle, framed radially, by an embedding of an annulus. A
family of embedded annuli that keeps off the knot and off a link moves the union of the ring with
the link by an isotopy.

## Main results

* `Canon.Knot.exists_ringUnion_isIsotopic`
* `Canon.Knot.IsRingFamily.of_coordinates`
-/

noncomputable section

open Set Function
open Canon.SolidTorus (cover contMDiff_cover bijective_differential_cover)
open scoped Manifold ContDiff Topology

namespace Canon

/-- The annulus of the points at distance between one half and three halves from the origin. -/
def ringDomain : TopologicalSpace.Opens ℂ :=
  ⟨{ζ | 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 3 / 2},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

lemma mem_ringDomain {ζ : ℂ} : ζ ∈ ringDomain ↔ 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 3 / 2 := Iff.rfl

lemma sphere_subset_ringDomain : Metric.sphere (0 : ℂ) 1 ⊆ ringDomain := fun ζ hζ => by
  rw [mem_sphere_zero_iff_norm] at hζ
  exact mem_ringDomain.2 (by rw [hζ]; norm_num)

lemma ne_zero_of_mem_ringDomain {ζ : ℂ} (h : ζ ∈ ringDomain) : ζ ≠ 0 :=
  norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans h.1)

/-- The round unit circle framed radially is a framed link of the annulus. -/
lemma exists_ringCircle : ∃ C : FramedLink 𝓘(ℝ, ℂ) ringDomain,
    tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val '' C.support =
      (fun w : ℂ => (⟨w, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) '' Metric.sphere 0 1 := by
  let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hes : ContDiff ℝ ∞ e := Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hed : ∀ t, HasDerivAt e (e t * ((2 * Real.pi : ℝ) * Complex.I)) t := fun t => by
    simpa [e] using ((((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp).mul_const
      Complex.I).cexp
  have hbs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ).tangent ∞ fun t : ℝ =>
      (⟨e t, e t⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 (hes.prodMk hes) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ _)
  let L : FramedLink 𝓘(ℝ, ℂ) ℂ := ⟨1, fun _ t => ⟨e t, e t⟩, fun _ => hbs,
    fun _ t => by
      show (⟨e (t + 1), e (t + 1)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) = ⟨e t, e t⟩
      have : e (t + 1) = e t := by simp [e, mul_add, add_mul, Complex.exp_add]
      rw [this],
    fun i j s t h => ⟨Subsingleton.elim i j, by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show e t = e s from h.symm)
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp at this
      nlinarith [Real.pi_pos]⟩,
    fun _ t => by
      have hv : (curveVelocity 𝓘(ℝ, ℂ) e t : ℂ) =
          e t * (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        show (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) e t (1 : ℝ) : ℂ) = _
        rw [mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := e) (x := t)).trans (hed t).deriv
      show LinearIndependent ℝ (M := ℂ) ![curveVelocity 𝓘(ℝ, ℂ) e t, e t]
      rw [hv, LinearIndependent.pair_iff]
      intro a b hab
      have h1 : e t * ((a : ℂ) * ((2 * Real.pi : ℝ) * Complex.I) + b) = 0 := by
        rw [← hab]
        simp only [Complex.real_smul]
        ring
      have h2 := (mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _)
      simp [Complex.ext_iff, Real.pi_ne_zero] at h2
      exact ⟨h2.2, h2.1⟩⟩
  have himg : L.image ⊆ (ringDomain : Set ℂ) := fun x hx => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact sphere_subset_ringDomain (by simp [L, e, Complex.norm_exp])
  obtain ⟨C, hC⟩ := L.exists_map_subtypeVal_eq ringDomain himg
  refine ⟨C, ?_⟩
  have hval : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : ringDomain → ℂ) x) :=
    fun x => ((ringDomain.isLocalDiffeomorph_val (I := 𝓘(ℝ, ℂ)) (n := ∞)) x
      ).mfderivToContinuousLinearEquiv (by simp) |>.injective
  rw [← FramedLink.support_map C contMDiff_subtype_val Subtype.val_injective hval,
    hC Subtype.val_injective hval]
  show (⋃ _ : Fin 1, range fun t => (⟨e t, e t⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) = _
  rw [iUnion_const]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e t, by simp [e, Complex.norm_exp], rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨w.arg / (2 * Real.pi), ?_⟩
    have : e (w.arg / (2 * Real.pi)) = w := by
      simp only [e]
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw]
      simp
    exact Bundle.TotalSpace.ext this (heq_of_eq this)

namespace Knot

variable {K : Knot}

/-- The framed points of the image of the round unit circle. -/
def ringSupport (F : ℂ → SphereThree) : Set (TangentBundle (𝓡 3) SphereThree) :=
  (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) F ⟨w, w⟩) '' Metric.sphere 0 1

/-- Maps that agree near the unit circle give the same ring. -/
lemma ringSupport_congr {F F' : ℂ → SphereThree} (h : ∀ ζ ∈ ringDomain, F ζ = F' ζ) :
    ringSupport F = ringSupport F' := by
  refine image_congr fun w hw => ?_
  have he : F =ᶠ[𝓝 w] F' :=
    Filter.eventuallyEq_of_mem (ringDomain.isOpen.mem_nhds (sphere_subset_ringDomain hw)) h
  simp only [tangentMap, he.mfderiv_eq]
  exact Bundle.TotalSpace.ext he.self_of_nhds HEq.rfl

/-- A smooth family of embeddings of the annulus off the knot and off a link. -/
structure IsRingFamily (L : FramedLink (𝓡 3) K.sphereComplement) (F : ℝ → ℂ → SphereThree) :
    Prop where
  smooth : ∀ s, ∀ ζ ∈ ringDomain,
    ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (fun q : ℝ × ℂ => F q.1 q.2) (s, ζ)
  injOn : ∀ s, InjOn (F s) ringDomain
  immersion : ∀ s, ∀ ζ ∈ ringDomain, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F s) ζ)
  avoid : ∀ s, ∀ ζ ∈ ringDomain, F s ζ ∈ K.sphereComplement ∧ F s ζ ∉ Subtype.val '' L.image

namespace IsRingFamily

variable {L : FramedLink (𝓡 3) K.sphereComplement} {F : ℝ → ℂ → SphereThree}

/-- The member of a family as a map of the annulus into the complement. -/
def toComplement (h : IsRingFamily L F) (s : ℝ) (ζ : ringDomain) : K.sphereComplement :=
  ⟨F s ζ, (h.avoid s ζ ζ.2).1⟩

lemma contMDiff_toComplement (h : IsRingFamily L F) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun q : ℝ × ringDomain => h.toComplement q.1 q.2 :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 fun q =>
    (h.smooth q.1 q.2 q.2.2).comp (f := fun q : ℝ × ringDomain => (q.1, (q.2 : ℂ))) q
      ((contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)) q)

lemma contMDiff_member (h : IsRingFamily L F) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (h.toComplement s) :=
  h.contMDiff_toComplement.comp (contMDiff_const.prodMk contMDiff_id)

lemma mdifferentiableAt (h : IsRingFamily L F) (s : ℝ) {ζ : ℂ} (hζ : ζ ∈ ringDomain) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (F s) ζ :=
  ((h.smooth s ζ hζ).comp (f := fun z : ℂ => (s, z)) ζ
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)

lemma tangentMap_val_toComplement (h : IsRingFamily L F) (s : ℝ)
    (v : TangentBundle 𝓘(ℝ, ℂ) ringDomain) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (h.toComplement s) v) =
      tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (F s) (tangentMap 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val v) := by
  rw [← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((h.contMDiff_member s).mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v (h.mdifferentiableAt s v.proj.2)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))]
  rfl

lemma injective_mfderiv_toComplement (h : IsRingFamily L F) (s : ℝ) (ζ : ringDomain) :
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (h.toComplement s) ζ) := by
  have hc := (mfderiv_comp ζ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
      (x := h.toComplement s ζ)) ((h.contMDiff_member s).mdifferentiableAt (by simp))).symm.trans
    (show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F s ∘ Subtype.val) ζ = _ from
      mfderiv_comp ζ (h.mdifferentiableAt s ζ.2)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
  intro v w hvw
  refine ((ringDomain.isLocalDiffeomorph_val (I := 𝓘(ℝ, ℂ)) (n := ∞)) ζ
      ).mfderivToContinuousLinearEquiv (by simp) |>.injective (h.immersion s ζ ζ.2 ?_)
  exact (DFunLike.congr_fun hc v).symm.trans ((congrArg _ hvw).trans (DFunLike.congr_fun hc w))

end IsRingFamily

/-- A union of a link with the ring at the start of a family is isotopic to one with the ring at
the end. -/
theorem exists_ringUnion_isIsotopic {L : FramedLink (𝓡 3) K.sphereComplement}
    {F : ℝ → ℂ → SphereThree} (h : IsRingFamily L F) {U : FramedLink (𝓡 3) K.sphereComplement}
    (hU : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' U.support =
      ringSupport (F 0) ∪ tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support) :
    ∃ U' : FramedLink (𝓡 3) K.sphereComplement,
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' U'.support =
        ringSupport (F 1) ∪ tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support ∧
      U.IsIsotopic U' := by
  obtain ⟨C, hC⟩ := exists_ringCircle
  have hinj : ∀ s, Injective (h.toComplement s) := fun s x y e =>
    Subtype.ext (h.injOn s x.2 y.2 (congrArg Subtype.val e))
  have hid : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (id : K.sphereComplement → _) x) := fun x => by
    rw [mfderiv_id]; exact injective_id
  have hd : ∀ s, Disjoint (h.toComplement s '' C.image) (id '' L.image) := fun s =>
    disjoint_left.2 fun x ⟨ζ, _, e⟩ ⟨y, hy, e'⟩ =>
      (h.avoid s ζ ζ.2).2 ⟨y, hy, congrArg Subtype.val (e'.trans e.symm)⟩
  have hdisj : ∀ s, Disjoint
      (C.map (h.contMDiff_member s) (hinj s) (h.injective_mfderiv_toComplement s)).image
      (L.map contMDiff_id injective_id hid).image := fun s => by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hd s
  have hring : ∀ s, tangentMap (𝓡 3) (𝓡 3) Subtype.val ''
      ((C.map (h.contMDiff_member s) (hinj s) (h.injective_mfderiv_toComplement s)).union
        (L.map contMDiff_id injective_id hid) (hdisj s)).support =
      ringSupport (F s) ∪ tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support := fun s => by
    rw [FramedLink.support_union, image_union, FramedLink.support_map, FramedLink.support_map,
      tangentMap_id, image_id, image_image]
    simp only [h.tangentMap_val_toComplement]
    rw [← image_image (tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (F s)), hC, image_image]
    rfl
  refine ⟨_, hring 1, Relation.EqvGen.trans _ _ _
    (FramedLink.isIsotopic_of_support_eq (K.injective_tangentMap_val.image_injective
      (hU.trans (hring 0).symm))) ?_⟩
  exact FramedLink.isIsotopic_union_families C L (g := h.toComplement)
    (g' := fun _ => (id : K.sphereComplement → K.sphereComplement)) h.contMDiff_toComplement
    contMDiff_snd hinj (fun _ => injective_id) h.injective_mfderiv_toComplement
    (fun _ => hid) hd rfl rfl rfl rfl (hdisj 0) (hdisj 1)

/-- The map of the plane given by coordinates along a tube. -/
def coordinateRing (g : Circle × ℂ → SphereThree) (G : ℂ → ℝ × ℂ) (ζ : ℂ) : SphereThree :=
  g (cover (G ζ))

/-- Coordinates along a thin part of a tube that avoids a link give a family of rings. -/
theorem IsRingFamily.of_coordinates {g : Circle × ℂ → SphereThree} (hg : K.IsSmoothTube g)
    {L : FramedLink (𝓡 3) K.sphereComplement} {η : ℝ}
    (hL : ∀ p : Circle × ℂ, ‖p.2‖ ≤ η → g p ∉ Subtype.val '' L.image) {G : ℝ → ℂ → ℝ × ℂ}
    (hG : ∀ s, ∀ ζ ∈ ringDomain, ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => G q.1 q.2) (s, ζ))
    (hinj : ∀ s, InjOn (fun ζ => cover (G s ζ)) ringDomain)
    (hd : ∀ s, ∀ ζ ∈ ringDomain, Injective (fderiv ℝ (G s) ζ))
    (hz : ∀ s, ∀ ζ ∈ ringDomain, (G s ζ).2 ≠ 0 ∧ ‖(G s ζ).2‖ ≤ η) :
    IsRingFamily L fun s => coordinateRing g (G s) := by
  refine ⟨fun s ζ hζ => ?_, fun s x hx y hy e => hinj s hx hy (hg.1.injective e),
    fun s ζ hζ => ?_, fun s ζ hζ => ⟨hg.mem_sphereComplement (hz s ζ hζ).1, hL _ (hz s ζ hζ).2⟩⟩
  · exact ((hg.2.1.comp contMDiff_cover) _).comp (f := fun q : ℝ × ℂ => G q.1 q.2) (s, ζ)
      (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact (hG s ζ hζ).contMDiffAt)
  · have hGs : DifferentiableAt ℝ (G s) ζ :=
      (((hG s ζ hζ).comp (f := fun z : ℂ => (s, z)) ζ
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) :)
    have hd1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (coordinateRing g (G s)) ζ =
        ((mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) g (cover (G s ζ))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover (G s ζ))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (G s) ζ) := by
      rw [show coordinateRing g (G s) = (g ∘ cover) ∘ G s from rfl,
        mfderiv_comp ζ ((hg.2.1.comp contMDiff_cover).mdifferentiableAt (by simp))
          hGs.mdifferentiableAt,
        mfderiv_comp (G s ζ) (hg.2.1.mdifferentiableAt (by simp))
          (contMDiff_cover.mdifferentiableAt (by simp))]
    rw [hd1, mfderiv_eq_fderiv]
    exact ((hg.2.2.1 _).comp (bijective_differential_cover _).injective).comp (hd s ζ hζ)

end Knot

end Canon

end
