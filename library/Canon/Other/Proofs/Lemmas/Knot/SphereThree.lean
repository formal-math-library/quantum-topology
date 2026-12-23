import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.Isotopy

/-!
# Lemmas on the stereographic embedding of `ℝ³` in the three-sphere

The embedding is smooth with an injective derivative and tends to the north pole at infinity. An
ambient isotopy of `ℝ³` extends to the sphere by fixing the pole, so isotopic links have ambient
isotopic images.
-/

noncomputable section

open Topology Filter unitInterval
open scoped ContDiff

namespace Canon

open SphereThree

lemma contDiff_coe_toSphereThree :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).1 := by
  refine contDiff_euclidean.2 fun i => ?_
  have hne : ∀ p : EuclideanSpace ℝ (Fin 3), sqLength p + 1 ≠ 0 :=
    fun p => (sqLength_add_one_pos p).ne'
  have hs : ContDiff ℝ ∞ sqLength := by unfold sqLength; fun_prop
  fin_cases i <;> simp [toSphereThree, mk'] <;>
    exact ContDiff.div (by fun_prop) (by fun_prop) hne

lemma coe_toSphereThree_three_ne_one (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree p).1 3 ≠ 1 :=
  fun h => toSphereThree_ne_northPole p ((eq_northPole_iff _).2 h)

/-- Stereographic projection, extended to the vectors of `ℝ⁴` off the hyperplane `x₃ = 1`. -/
def stereographicExtension (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 / (1 - x 3), x 1 / (1 - x 3), x 2 / (1 - x 3)]

lemma differentiableAt_stereographicExtension {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 ≠ 1) :
    DifferentiableAt ℝ stereographicExtension x := by
  refine differentiableAt_euclidean.2 fun i => ?_
  have h : ∀ j : Fin 4, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y j) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hd : ∀ j : Fin 4, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) => y j / (1 - y 3)) x :=
    fun j => by
      have hsub : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 3) x :=
        (differentiableAt_const (1 : ℝ)).fun_sub (h 3)
      have hne : (fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 3) x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      simp only [div_eq_mul_inv]
      exact (h j).fun_mul (hsub.fun_inv hne)
  fin_cases i
  exacts [hd 0, hd 1, hd 2]

lemma contDiffAt_stereographicExtension {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 ≠ 1) :
    ContDiffAt ℝ ∞ stereographicExtension x := by
  refine contDiffAt_euclidean.2 fun i => ?_
  have h : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y j) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hd : ∀ j : Fin 4, ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 4) => y j / (1 - y 3)) x :=
    fun j => (h j).div (contDiffAt_const.sub (h 3)) (sub_ne_zero.2 (Ne.symm hx))
  fin_cases i
  exacts [hd 0, hd 1, hd 2]

/-- The embedding sends a curve with non-zero velocity to one with non-zero velocity. -/
lemma deriv_coe_toSphereThree_comp_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (h : deriv γ t ≠ 0) :
    deriv (fun u => (toSphereThree (γ u)).1) t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (fun u => (toSphereThree (γ u)).1) t :=
    (contDiff_coe_toSphereThree.differentiable (by simp) _).comp t hγ
  have hc := (differentiableAt_stereographicExtension
    (coe_toSphereThree_three_ne_one (γ t))).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [h0, map_zero] at hc
  refine h ?_
  rw [show γ = stereographicExtension ∘ fun u => (toSphereThree (γ u)).1 from
    funext fun u => (ofSphereThree_toSphereThree (γ u)).symm]
  exact hc.deriv

lemma tendsto_toSphereThree_cocompact :
    Tendsto toSphereThree (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 northPole) := by
  refine tendsto_nhds.2 fun U hU hN => ?_
  have hsub : Uᶜ ⊆ Set.range toSphereThree := by
    rw [range_toSphereThree]
    exact fun q hq h => hq (Set.mem_singleton_iff.1 h ▸ hN)
  refine mem_cocompact.2 ⟨toSphereThree ⁻¹' Uᶜ,
    isOpenEmbedding_toSphereThree.isEmbedding.isCompact_preimage_iff hsub |>.2
      hU.isClosed_compl.isCompact, fun x hx => by simpa using hx⟩

namespace AmbientIsotopy

open Classical in
/-- An ambient isotopy of `ℝ³` as a map of `[0, 1] × S³`, fixing the north pole. -/
def sphereExtension (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : I × SphereThree) : I × SphereThree :=
  (x.1, if x.2 = northPole then northPole else toSphereThree (f x.1 (ofSphereThree x.2)))

lemma sphereExtension_apply_northPole
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : I) :
    sphereExtension f (t, northPole) = (t, northPole) := by
  simp [sphereExtension]

lemma sphereExtension_apply_toSphereThree
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : I)
    (p : EuclideanSpace ℝ (Fin 3)) :
    sphereExtension f (t, toSphereThree p) = (t, toSphereThree (f t p)) := by
  simp [sphereExtension, toSphereThree_ne_northPole, ofSphereThree_toSphereThree]

lemma continuous_sphereExtension {f g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hgf : ∀ t x, g t (f t x) = x) : Continuous (sphereExtension f) := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun x => ?_)
  obtain ⟨t, q⟩ := x
  by_cases hq : q = northPole
  · subst hq
    rw [ContinuousAt, if_pos rfl, tendsto_nhds]
    intro U hU hN
    have hsub : Uᶜ ⊆ Set.range toSphereThree := by
      rw [range_toSphereThree]
      exact fun q hq h => hq (Set.mem_singleton_iff.1 h ▸ hN)
    have hC : IsCompact (toSphereThree ⁻¹' Uᶜ) :=
      (isOpenEmbedding_toSphereThree.isEmbedding.isCompact_preimage_iff hsub).2
        hU.isClosed_compl.isCompact
    have hK : IsCompact ((fun y : I × EuclideanSpace ℝ (Fin 3) => g y.1 y.2) ''
        (Set.univ ×ˢ (toSphereThree ⁻¹' Uᶜ))) :=
      (isCompact_univ.prod hC).image
        (hg.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    have hopen : IsOpen (toSphereThree '' ((fun y : I × EuclideanSpace ℝ (Fin 3) => g y.1 y.2) ''
        (Set.univ ×ˢ (toSphereThree ⁻¹' Uᶜ))))ᶜ :=
      (hK.image continuous_toSphereThree).isClosed.isOpen_compl
    have hNmem : northPole ∈ (toSphereThree '' ((fun y : I × EuclideanSpace ℝ (Fin 3) =>
        g y.1 y.2) '' (Set.univ ×ˢ (toSphereThree ⁻¹' Uᶜ))))ᶜ :=
      fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p hp
    refine mem_of_superset (prod_mem_nhds univ_mem (hopen.mem_nhds hNmem)) ?_
    rintro ⟨s, r⟩ ⟨-, hr⟩
    by_cases hrN : r = northPole
    · simpa [hrN] using hN
    · simp only [Set.mem_preimage, if_neg hrN]
      by_contra hU'
      refine hr ⟨ofSphereThree r, ⟨(s, f s (ofSphereThree r)), ⟨trivial, hU'⟩, hgf _ _⟩, ?_⟩
      exact toSphereThree_ofSphereThree hrN
  · refine ContinuousAt.congr_of_eventuallyEq (f := fun y : I × SphereThree =>
      toSphereThree (f y.1 (ofSphereThree y.2))) ?_ ?_
    · refine continuous_toSphereThree.continuousAt.comp (hf.continuousAt.comp
        ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk ?_))
      exact ContinuousAt.comp (x := ((t, q) : I × SphereThree)) (g := ofSphereThree) (f := Prod.snd)
        (continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hq))
        continuous_snd.continuousAt
    · filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds hq] with y hy
      exact if_neg hy

lemma sphereExtension_comp {f g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hgf : ∀ t x, g t (f t x) = x) (x : I × SphereThree) :
    sphereExtension g (sphereExtension f x) = x := by
  obtain ⟨t, q⟩ := x
  by_cases hq : q = northPole
  · simp [hq, sphereExtension_apply_northPole]
  · rw [← toSphereThree_ofSphereThree hq]
    simp [sphereExtension_apply_toSphereThree, hgf]

/-- The extension of an ambient isotopy of `ℝ³` to the cylinder over the sphere. -/
def sphereCylinder (ψ : AmbientIsotopy) : I × SphereThree ≃ₜ I × SphereThree where
  toFun := sphereExtension ψ.toFun
  invFun := sphereExtension ψ.invFun
  left_inv := sphereExtension_comp ψ.left_inv
  right_inv := sphereExtension_comp ψ.right_inv
  continuous_toFun :=
    continuous_sphereExtension ψ.smooth.continuous ψ.smooth_inv.continuous ψ.left_inv
  continuous_invFun :=
    continuous_sphereExtension ψ.smooth_inv.continuous ψ.smooth.continuous ψ.right_inv

/-- The homeomorphism of the sphere at time one. -/
def sphereHomeomorph (ψ : AmbientIsotopy) : SphereThree ≃ₜ SphereThree where
  toFun q := (ψ.sphereCylinder (1, q)).2
  invFun q := (ψ.sphereCylinder.symm (1, q)).2
  left_inv q := by
    show (sphereExtension ψ.invFun ((1 : I), (sphereExtension ψ.toFun (1, q)).2)).2 = q
    exact congrArg Prod.snd (sphereExtension_comp ψ.left_inv (1, q))
  right_inv q := by
    show (sphereExtension ψ.toFun ((1 : I), (sphereExtension ψ.invFun (1, q)).2)).2 = q
    exact congrArg Prod.snd (sphereExtension_comp ψ.right_inv (1, q))
  continuous_toFun := continuous_snd.comp (ψ.sphereCylinder.continuous.comp (.prodMk_right 1))
  continuous_invFun :=
    continuous_snd.comp (ψ.sphereCylinder.symm.continuous.comp (.prodMk_right 1))

lemma areIsotopic_sphereHomeomorph (ψ : AmbientIsotopy) :
    AreIsotopic (Homeomorph.refl SphereThree) ψ.sphereHomeomorph := by
  refine ⟨ψ.sphereCylinder, fun _ => rfl, fun q => ?_, fun q => rfl⟩
  by_cases hq : q = northPole
  · subst hq; exact sphereExtension_apply_northPole _ _
  · conv_lhs => rw [← toSphereThree_ofSphereThree hq]
    refine (sphereExtension_apply_toSphereThree _ _ _).trans ?_
    simp [ψ.map_zero, toSphereThree_ofSphereThree hq]

lemma sphereHomeomorph_toSphereThree (ψ : AmbientIsotopy) (p : EuclideanSpace ℝ (Fin 3)) :
    ψ.sphereHomeomorph (toSphereThree p) = toSphereThree (ψ.toFun 1 p) := by
  show (sphereExtension ψ.toFun ((1 : I), toSphereThree p)).2 = _
  simp [sphereExtension_apply_toSphereThree]

end AmbientIsotopy

namespace Link

lemma sphereImage_reverseComponents (L : Link) (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).sphereImage = L.sphereImage := by
  unfold sphereImage image
  congr 1
  refine Set.iUnion_congr fun i => ?_
  show Set.range (fun t => if r i then L.curve i (-t) else L.curve i t) = _
  cases r i
  · simp
  · exact (neg_surjective.range_comp (L.curve i))

/-- An isotopy that carries the components onto the components carries the link onto the link. -/
lemma image_eq_of_isotopy {L L' : Link} (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (ψ : AmbientIsotopy) (g : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t)) :
    ψ.toFun 1 '' L.image = L'.image := by
  simp only [Link.image, Set.image_iUnion, ← Set.range_comp]
  refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) (Set.iUnion_subset fun j => ?_)
  · rintro _ ⟨t, rfl⟩
    exact Set.mem_iUnion.2 ⟨e i, ⟨_, (H i t).symm⟩⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨t, rfl⟩ := (g i).surjective s
    exact Set.mem_iUnion.2 ⟨i, ⟨t, H i t⟩⟩

/-- Isotopic links in `ℝ³` have ambient isotopic images in the sphere. -/
theorem IsIsotopic.areAmbientIsotopic_sphereImage {L L' : Link} (h : L.IsIsotopic L') :
    AreAmbientIsotopic L.sphereImage L'.sphereImage := by
  obtain ⟨e, ψ, g, H⟩ := h
  refine ⟨ψ.sphereHomeomorph, ψ.areIsotopic_sphereHomeomorph, ?_⟩
  rw [sphereImage, sphereImage, ← image_eq_of_isotopy e ψ g H, Set.image_image, Set.image_image]
  simp [AmbientIsotopy.sphereHomeomorph_toSphereThree]

/-- Links isotopic up to direction have ambient isotopic images in the sphere. -/
theorem IsIsotopicUnoriented.areAmbientIsotopic_sphereImage {L L' : Link}
    (h : L.IsIsotopicUnoriented L') : AreAmbientIsotopic L.sphereImage L'.sphereImage := by
  obtain ⟨r, hr⟩ := h
  exact sphereImage_reverseComponents L r ▸ hr.areAmbientIsotopic_sphereImage

end Link

end Canon
