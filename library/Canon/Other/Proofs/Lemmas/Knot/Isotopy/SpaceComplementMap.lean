import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Canon.Other.Proofs.Skein.LocalizedSkeinModule

/-!
# Families of maps of space as isotopies of links in a knot complement

A smooth family of maps of an open subset of space that stay off a knot and have smooth left
inverses moves every framed link of the complement in the sphere that lies over that subset by an
isotopy.

## Main definitions

* `Canon.Knot.spaceMap`

## Main results

* `Canon.Knot.exists_isIsotopic_spaceMap_family`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Knot

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable (K : Knot)

/-- A map of space that carries an open set off a knot, as a map of that set into the complement of
the knot in the sphere. -/
def spaceMap (h : E → E) {U : TopologicalSpace.Opens E} (hh : MapsTo h U (K.1.image)ᶜ) (x : U) :
    K.sphereComplement :=
  ⟨toSphereThree (h x), fun hm => hh x.2 (toSphereThree_injective.mem_set_image.1 hm)⟩

section

variable {K} {h g : E → E} {U : TopologicalSpace.Opens E} (hh : MapsTo h U (K.1.image)ᶜ)
  (hhs : ContDiffOn ℝ ∞ h U) (hgs : ∀ x ∈ U, ContDiffAt ℝ ∞ g (h x)) (hgh : LeftInvOn g h U)

include hhs in
lemma contMDiff_spaceMap : ContMDiff (𝓡 3) (𝓡 3) ∞ (K.spaceMap h hh) :=
  fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
    ((contMDiff_toSphereThree.comp
      (hhs.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y => y.2)) x)

include hgh in
lemma injective_spaceMap : Injective (K.spaceMap h hh) := fun x y e =>
  Subtype.ext (hgh.injOn x.2 y.2 (toSphereThree_injective (congrArg Subtype.val e)))

include hhs hgs hgh in
lemma bijective_mfderiv_spaceMap (x : U) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (K.spaceMap h hh) x) := by
  have hat : ContDiffAt ℝ ∞ h (x : E) := hhs.contDiffAt (U.2.mem_nhds x.2)
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) (K.spaceMap h hh) x) := by
    intro v w e
    have hc := contMDiff_spaceMap hh hhs
    have e1 := mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp) (x := x))
      (g := (Subtype.val : K.sphereComplement → SphereThree))
    have e2 : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ K.spaceMap h hh) x =
        (mfderiv (𝓡 3) (𝓡 3) toSphereThree (h x)).comp
          ((fderiv ℝ h x).comp (ContinuousLinearMap.id ℝ E)) := by
      refine (mfderiv_comp x (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((hat.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt).mdifferentiableAt
          (by simp))).trans ?_
      congr 1
      refine (mfderiv_comp x (hat.contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))).trans ?_
      rw [mfderiv_eq_fderiv, mfderiv_opens_val]
      rfl
    have hd : Injective (fderiv ℝ h x) := by
      refine Injective.of_comp (f := fderiv ℝ g (h x)) ?_
      rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp (x : E)
        ((hgs x x.2).differentiableAt (by simp)) (hat.differentiableAt (by simp)),
        (Filter.eventuallyEq_of_mem (U.2.mem_nhds x.2) hgh : g ∘ h =ᶠ[𝓝 (x : E)] id).fderiv_eq,
        fderiv_id]
      exact injective_id
    have key : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ K.spaceMap h hh) x v =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ K.spaceMap h hh) x w :=
      (DFunLike.congr_fun e1 v).trans ((congrArg _ e).trans (DFunLike.congr_fun e1 w).symm)
    rw [e2] at key
    exact hd (mfderiv_toSphereThree_injective _ key)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (differential (𝓡 3) (𝓡 3) (K.spaceMap h hh) x).toLinearMap)).1 hinj⟩

end

variable {K}

/-- A smooth family of maps with smooth left inverses of an open subset of space, which starts at
the identity and stays off the knot, moves every link over that subset by an isotopy to a link
over the image of its last map. -/
theorem exists_isIsotopic_spaceMap_family {U : TopologicalSpace.Opens E}
    (L : FramedLink (𝓡 3) K.sphereComplement)
    (hL : ∀ p ∈ L.image, ∃ q ∈ U, toSphereThree q = p.1) {h g : ℝ → E → E}
    (hh : ∀ t, MapsTo (h t) U (K.1.image)ᶜ)
    (hhs : ContDiffOn ℝ ∞ (fun p : ℝ × E => h p.1 p.2) (univ ×ˢ U))
    (hgs : ∀ t, ∀ x ∈ U, ContDiffAt ℝ ∞ (g t) (h t x)) (hgh : ∀ t, LeftInvOn (g t) (h t) U)
    (h0 : ∀ x ∈ U, h 0 x = x) :
    ∃ L' : FramedLink (𝓡 3) K.sphereComplement, L.IsIsotopic L' ∧ ∀ p ∈ L'.image,
      ∃ q ∈ U, (∃ p₀ ∈ L.image, toSphereThree q = p₀.1) ∧ toSphereThree (h 1 q) = p.1 := by
  have hs : ∀ t, ContDiffOn ℝ ∞ (h t) U := fun t =>
    hhs.comp (f := fun x : E => (t, x)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun x hx => ⟨trivial, hx⟩
  have hid : MapsTo id (U : Set E) (K.1.image)ᶜ := fun x hx => by
    have := hh 0 hx
    rwa [h0 x hx] at this
  have hidg : LeftInvOn id id (U : Set E) := fun _ _ => rfl
  have hj := contMDiff_spaceMap hid contDiffOn_id
  have hji := injective_spaceMap hid hidg
  have hjb := bijective_mfderiv_spaceMap hid contDiffOn_id (fun _ _ => contDiffAt_id) hidg
  obtain ⟨L₀, hL₀⟩ := FramedLink.exists_map_eq hj hji hjb L fun p hp => by
    obtain ⟨q, hq, e⟩ := hL p hp
    exact ⟨⟨q, hq⟩, Subtype.ext e⟩
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × U => K.spaceMap (h p.1) (hh p.1) p.2 := fun p => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1 ?_
    refine (contMDiff_toSphereThree.comp ?_) p
    exact hhs.contMDiffOn.comp_contMDiff
      (contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))
      fun y => ⟨trivial, y.2.2⟩
  have hstep := L₀.isotopyStep_map_family hG (fun t => injective_spaceMap _ (hgh t))
    (fun t x => (bijective_mfderiv_spaceMap _ (hs t) (hgs t) (hgh t) x).1)
    (f₀ := K.spaceMap id hid) (f₁ := K.spaceMap (h 1) (hh 1))
    (funext fun x => Subtype.ext (congrArg toSphereThree (h0 x x.2))) rfl hj
    (contMDiff_spaceMap _ (hs 1)) hji (injective_spaceMap _ (hgh 1)) (fun x => (hjb x).1)
    (fun x => (bijective_mfderiv_spaceMap _ (hs 1) (hgs 1) (hgh 1) x).1)
  rw [hL₀] at hstep
  refine ⟨_, .rel _ _ hstep, fun p hp => ?_⟩
  rw [FramedLink.image_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨x, x.2, ⟨K.spaceMap id hid x, ?_, rfl⟩, rfl⟩
  rw [← hL₀, FramedLink.image_map]
  exact mem_image_of_mem _ hx

end Canon.Knot

end
