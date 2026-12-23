/-
The sphere values of mirror images of skeins on the hemisphere splitting.
-/
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.WRT.SphereFormValue
import Canon.Lemmas.Skein.MirrorConj
import Canon.Lemmas.Skein.HeightOrientation
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Mirror images in genus zero

The reflection of the 3-sphere in a hyperplane exchanges the two sides of the equator and turns
the collar of one into that of the other.  The two collars are isotopic in the sphere.  So the
bracket of the mirror image of a skein of the collar is the conjugate bracket of the skein.

## Main results

* `WRT.HeegaardSplitting.sphereValue_mirrorConj`: conjugate values of mirror images, where a
  reflection of the sphere exchanges the sides of the collar.
* `WRT.Hemisphere.exists_reflection`: such a reflection for the hemispheres.
* `WRT.HeegaardSplitting.exists_mirror_form`: the form `c ζ v conj (ζ w)` on a splitting whose
  space is a line.
-/

open scoped Manifold ContDiff
open Set Function Metric Skein QuantumRep

noncomputable section

namespace WRT

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The heights of the lower collar moved up by `u`. -/
def shiftedHeight (u t : ℝ) : ℝ := u - 1 / (1 + Real.exp t)

/-- The derivative of the shifted height. -/
theorem hasDerivAt_shiftedHeight (u t : ℝ) :
    HasDerivAt (shiftedHeight u) (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have h : HasDerivAt (fun t => (1 + Real.exp t)⁻¹) (-Real.exp t / (1 + Real.exp t) ^ 2) t :=
    ((Real.hasDerivAt_exp t).const_add 1).inv (by positivity)
  have := h.const_sub u
  rw [neg_div, neg_neg] at this
  rw [show shiftedHeight u = fun t => u - (1 + Real.exp t)⁻¹ from
    funext fun t => by rw [shiftedHeight, one_div]]
  exact this

/-- The shifted height is injective. -/
theorem injective_shiftedHeight (u : ℝ) : Injective (shiftedHeight u) := fun a b h => by
  simp only [shiftedHeight, sub_right_inj, one_div, inv_inj, add_right_inj] at h
  exact Real.exp_injective h

/-- The reflection of the lower collar heights is the shift by one. -/
theorem neg_shiftedHeight_neg (t : ℝ) : -shiftedHeight 0 (-t) = shiftedHeight 1 t := by
  simp only [shiftedHeight, Real.exp_neg]
  field_simp
  ring

namespace HeegaardSplitting

variable (s : HeegaardSplitting oF g)

/-- The two-sided collar at shifted heights. -/
def shiftedCollar (u : ℝ) (q : F × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  s.bicollar (q.1, shiftedHeight u q.2)

/-- The family of shifted collars is smooth. -/
theorem contMDiff_shiftedCollar :
    ContMDiff (𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun p : ℝ × (F × ℝ) => s.shiftedCollar p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => shiftedHeight p.1 p.2 := by
    unfold shiftedHeight
    exact contDiff_fst.sub (contDiff_const.div (contDiff_const.add contDiff_snd.exp)
      fun p => by positivity)
  exact s.isLocalDiffeomorph.contMDiff.comp ((contMDiff_fst.comp contMDiff_snd).prodMk
    (h.comp_contMDiff (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))))

/-- Each shifted collar is smooth. -/
theorem contMDiff_shiftedCollar_apply (u : ℝ) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (s.shiftedCollar u) :=
  s.contMDiff_shiftedCollar.comp (contMDiff_const.prodMk contMDiff_id)

/-- Each shifted collar is injective. -/
theorem injective_shiftedCollar (u : ℝ) : Injective (s.shiftedCollar u) := fun a b h => by
  have h' := Prod.mk.inj (s.injective h)
  exact Prod.ext h'.1 (injective_shiftedHeight u h'.2)

/-- Each shifted collar preserves orientation. -/
theorem preserves_shiftedCollar (u : ℝ) :
    (thickenedOrientation oF).Preserves s.orientation (s.shiftedCollar u) := fun x => by
  have hd : Differentiable ℝ (shiftedHeight u) := fun t =>
    (hasDerivAt_shiftedHeight u t).differentiableAt
  have h := Skein.Height.preserves_prodMap_id oF
    ((Module.Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (Module.finrank_self ℝ).symm)).orientation hd
    (fun t => by rw [(hasDerivAt_shiftedHeight u t).deriv]; positivity)
  exact Manifold.Orientation.PreservesAt.comp (s.preserves _) (h x)
    (s.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hd.mdifferentiable.mdifferentiableAt)

/-- The reflection of the sphere with conjugated coefficients. -/
theorem exists_reflectedClass {oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ
    (Fin 4)) 1)}
    {r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r) (hinj : Injective r) (hor : oN.Preserves (-oN) r) {A : ℂˣ}
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    ∃ Φ : SkeinModule oN ℂ A →ₛₗ[starRingEnd ℂ] SkeinModule oN ℂ A,
      ∀ K K' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          r '' (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
        Φ (SkeinModule.mk oN ℂ A K) = SkeinModule.mk oN ℂ A K' :=
  ⟨(SkeinModule.coeffHom (A := A⁻¹) (A' := A) oN (starRingEnd ℂ)
      (by rw [← hc, starRingEnd_self_apply])).comp
      ((SkeinModule.negEquiv oN ℂ A).toLinearMap ∘ₗ SkeinModule.map oN (-oN) ℂ A r),
    fun K K' h => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        SkeinModule.map_mk_of_coe_eq hr hinj hor h, SkeinModule.negEquiv_mk,
        SkeinModule.coeffHom_mk]⟩

variable [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)

omit [T2Space F] in
/-- The vector of a skein of the collar has in the sphere the class of its image in the collar. -/
theorem map_skeinOperator_empty (x : SkeinAlgebra oF R A) {u : SkeinModule s.lowerOrientation R A}
    (hu : BHMVSpace.mk s R A u =
      skeinOperator s R A x (BHMVSpace.ofLink s R A ∅)) :
    SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val u =
      SkeinModule.map (thickenedOrientation oF) s.orientation R A (s.shiftedCollar 0) x := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : BHMVSpace s R A →ₗ[R] SkeinModule s.orientation R A,
      ∀ u, ζ (BHMVSpace.mk s R A u) =
        SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val u := by
    refine ⟨(BHMVSpace.kernel s R A).liftQ
      (SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val) fun v hv => ?_,
      fun v => rfl⟩
    have hincl : SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val =
        (BHMVSpace.hopfPairing s R A).flip (SkeinModule.mk s.upperOrientation R A ∅) := by
      refine SkeinModule.hom_ext _ R A fun L => ?_
      obtain ⟨K, hK⟩ : ∃ K : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val '' (L : Set s.lower) :=
        ⟨⟨_, FramedLink.exists_bands_image_of_preserves contMDiff_subtype_val
          Subtype.val_injective s.preserves_lower L⟩, rfl⟩
      rw [SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
        s.preserves_lower hK, LinearMap.flip_apply]
      exact (s.isUnionPairing_hopfPairing R A L ∅ K
        (by rw [hK, FramedLink.coe_empty, Set.image_empty, Set.union_empty])).symm
    show _ = _
    rw [hincl, LinearMap.flip_apply, LinearMap.mem_ker.1 hv, LinearMap.zero_apply]
  rw [← hζ u, hu, BHMVSpace.ofLink, s.skeinOperator_mk R A, hζ]
  refine LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
    (g := (SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val).comp
      ((BHMVSpace.collarAction s R A).flip (SkeinModule.mk s.lowerOrientation R A ∅)))
    (g' := SkeinModule.map (thickenedOrientation oF) s.orientation R A (s.shiftedCollar 0))
    fun L => ?_) x
  have := s.compactSpace
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    L (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  show SkeinModule.map _ _ R A Subtype.val (BHMVSpace.collarAction s R A _ _) = _
  rw [s.isCollarAction_collarAction R A L ∅ K (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
      hK]
  obtain ⟨K', hK'⟩ : ∃ K' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val '' (K : Set s.lower) :=
    ⟨⟨_, FramedLink.exists_bands_image_of_preserves contMDiff_subtype_val
      Subtype.val_injective s.preserves_lower K⟩, rfl⟩
  rw [SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
      s.preserves_lower hK',
    SkeinModule.map_mk_of_coe_eq (s.contMDiff_shiftedCollar_apply 0)
      (s.injective_shiftedCollar 0) (s.preserves_shiftedCollar 0) (L' := K') ?_]
  rw [hK', hK, FramedLink.coe_empty, Set.union_empty, image_image]
  refine image_congr fun q _ => ?_
  rw [s.coe_collar]
  simp only [shiftedCollar, shiftedHeight, lowerCollar, zero_sub, neg_div]

variable {A : ℂˣ}

/-- **Mirror images have conjugate values**, where a map of the sphere that reverses orientation
turns the height in the collar. -/
theorem sphereValue_mirrorConj {r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r) (hinj : Injective r)
    (hor : s.orientation.Preserves (-s.orientation) r)
    (hrb : ∀ q : F × ℝ, r (s.bicollar q) = s.bicollar (q.1, -q.2))
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) {ζ : BHMVSpace s ℂ A →ₗ[ℂ] ℂ}
    (hζ : ∀ u, SkeinModule.map s.lowerOrientation s.orientation ℂ A Subtype.val u =
      ζ (BHMVSpace.mk s ℂ A u) • SkeinModule.mk s.orientation ℂ A ∅)
    (x : SkeinAlgebra oF ℂ A) :
    ζ (skeinOperator s ℂ A (mirrorConj oF hc x) (BHMVSpace.ofLink s ℂ A ∅)) =
      starRingEnd ℂ (ζ (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅))) := by
  -- the reflection with conjugated coefficients
  obtain ⟨Φ, hΦ⟩ := exists_reflectedClass hr hinj hor hc
  have hΦ0 : Φ (SkeinModule.mk s.orientation ℂ A ∅) = SkeinModule.mk s.orientation ℂ A ∅ :=
    hΦ ∅ ∅ (by rw [FramedLink.coe_empty, image_empty])
  have hG := s.contMDiff_shiftedCollar_apply
  have hiso : SkeinModule.map (thickenedOrientation oF) s.orientation ℂ A (s.shiftedCollar 0) =
      SkeinModule.map (thickenedOrientation oF) s.orientation ℂ A (s.shiftedCollar 1) :=
    SkeinModule.map_eq_of_family s.contMDiff_shiftedCollar
      (fun u _ => s.injective_shiftedCollar u) fun u _ => s.preserves_shiftedCollar u
  have hkey : ∀ y : SkeinAlgebra oF ℂ A,
      Φ (SkeinModule.map (thickenedOrientation oF) s.orientation ℂ A (s.shiftedCollar 0) y) =
        SkeinModule.map (thickenedOrientation oF) s.orientation ℂ A (s.shiftedCollar 0)
          (mirrorConj oF hc y) := by
    intro y
    induction y using SkeinModule.induction_on with
    | hmk L =>
      obtain ⟨L', hL'⟩ : ∃ L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
          (L' : Set (F × ℝ)) = heightMirror '' (L : Set (F × ℝ)) :=
        ⟨_, SkeinAlgebra.coe_map_heightMirror oF L⟩
      rw [mirrorConj_mk oF hc hL',
        show SkeinModule.map (thickenedOrientation oF) s.orientation ℂ A (s.shiftedCollar 0)
          (SkeinModule.mk (thickenedOrientation oF) ℂ A L') = _ from LinearMap.congr_fun hiso _,
        SkeinModule.map_mk (hG 0) (s.injective_shiftedCollar 0) (s.preserves_shiftedCollar 0),
        SkeinModule.map_mk (hG 1) (s.injective_shiftedCollar 1) (s.preserves_shiftedCollar 1)]
      refine hΦ _ _ ?_
      rw [FramedLink.coe_map (hG 1) (s.injective_shiftedCollar 1) (s.preserves_shiftedCollar 1),
        FramedLink.coe_map (hG 0) (s.injective_shiftedCollar 0) (s.preserves_shiftedCollar 0),
        hL', image_image, image_image]
      refine image_congr fun q _ => ?_
      simp only [shiftedCollar, hrb, heightMirror, Prod.map, id_eq]
      rw [← neg_shiftedHeight_neg (-q.2), neg_neg]
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hsmul a y hy => simp only [map_smulₛₗ, RingHom.id_apply, hy]
  obtain ⟨u, hu⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A)
    (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅))
  obtain ⟨u', hu'⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A)
    (skeinOperator s ℂ A (mirrorConj oF hc x) (BHMVSpace.ofLink s ℂ A ∅))
  rw [← hu, ← hu']
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := ℂ) s.orientation A
  have h := hkey x
  rw [← s.map_skeinOperator_empty ℂ A x hu, ← s.map_skeinOperator_empty ℂ A _ hu', hζ, hζ,
    map_smulₛₗ, hΦ0] at h
  have h' := congrArg e h
  simp only [map_smul, he, smul_eq_mul, mul_one] at h'
  exact h'.symm

/-- **The form of a line.**  Where the empty link spans the space and mirror images have
conjugate values, `c ζ v conj (ζ w)` pairs a vector `v` and the vector of a skein of the collar to
`c` times the value of `v` with the mirror image of the skein. -/
theorem exists_mirror_form {ζ : BHMVSpace s ℂ A →ₗ[ℂ] ℂ}
    (hspan : ∀ v, v = ζ v • BHMVSpace.ofLink s ℂ A ∅)
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (hconj : ∀ x, ζ (skeinOperator s ℂ A (mirrorConj oF hc x) (BHMVSpace.ofLink s ℂ A ∅)) =
      starRingEnd ℂ (ζ (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅)))) (c : ℝ) :
    ∃ B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
      (∀ x v, B v (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅)) =
        (c : ℂ) * ζ (skeinOperator s ℂ A (mirrorConj oF hc x) v)) ∧
      (∀ v w, B v w = (c : ℂ) * (ζ v * starRingEnd ℂ (ζ w))) := by
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun v w => (c : ℂ) * (ζ v * starRingEnd ℂ (ζ w))) ?_ ?_ ?_ ?_, ?_, ?_, fun v w => rfl⟩
  · intro v v' w; simp only [map_add]; ring
  · intro a v w; simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring
  · intro v w w'; simp only [map_add]; ring
  · intro a v w; simp only [map_smul, smul_eq_mul, map_mul]; ring
  · intro v w
    simp only [LinearMap.mk₂'ₛₗ_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  · intro x v
    conv_rhs => rw [hspan v, map_smul, map_smul, smul_eq_mul, hconj]
    rfl

end HeegaardSplitting

namespace Hemisphere

local instance factFour : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **The reflection in the hyperplane of the equator** reverses the orientation of the sphere
and the heights of the collar. -/
theorem exists_reflection {oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3))
    1)}
    (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hoN : (thickenedOrientation oS).Preserves oN (bicollar v)) :
    ∃ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓡 3) (𝓡 3) ∞ r ∧ Injective r ∧ oN.Preserves (-oN) r ∧
      ∀ q, r (bicollar v q) = bicollar v (q.1, -q.2) := by
  set T := Submodule.reflection (ℝ ∙ (v : EuclideanSpace ℝ (Fin 4)))ᗮ
  let r := Manifold.sphereDiffeomorph (n := 3) T
  have hrs : ContMDiff (𝓡 3) (𝓡 3) ∞ r := r.contMDiff_toFun.of_le le_top
  have hswap : ∀ x : EuclideanSpace ℝ (Fin 3),
      r (Manifold.sphereBall v x) = Manifold.sphereBall' v x := fun x => by
    refine Subtype.ext ?_
    rw [Manifold.coe_sphereDiffeomorph, Manifold.sphereBall_coe, Manifold.sphereBall'_coe,
      map_smul, map_add, map_smul, map_smul]
    congr 1
    rw [Submodule.reflection_mem_subspace_eq_self ((Manifold.stereoIso v).symm x).2,
      show T v = -(v : EuclideanSpace ℝ (Fin 4)) from
        Submodule.reflection_orthogonalComplement_singleton_eq_neg (v : EuclideanSpace ℝ (Fin 4)),
      smul_neg, ← neg_smul, neg_sub]
  have hrb : ∀ q, r (bicollar v q) = bicollar v (q.1, -q.2) := fun q => by
    rw [bicollar, bicollar, hswap, Manifold.sphereBall_eq_sphereBall'_inversion v
      (polar_ne_zero (q.1, -q.2)), Manifold.inversion_zero_one, norm_polar]
    congr 1
    show Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3)) =
      (Real.exp (-q.2) ^ 2)⁻¹ • Real.exp (-q.2) • (q.1 : EuclideanSpace ℝ (Fin 3))
    rw [smul_smul, Real.exp_neg]
    congr 1
    field_simp
  refine ⟨r, hrs, r.injective, ?_, hrb⟩
  have hf : ContMDiff (𝓡 3) (𝓡 3) 1 r := hrs.of_le (by norm_num)
  have hf' : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) r x) := fun x =>
    (r.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0
      zero_le_one).isPreconnected
  rw [Manifold.Orientation.preserves_iff_eq_comap hf hf', Manifold.Orientation.comap_neg]
  rcases Manifold.Orientation.eq_or_eq_neg oN (oN.comap r hf hf') with h | h
  · exfalso
    have hp : oN.Preserves oN r := (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h
    have hb := isLocalDiffeomorph_bicollar v
    let q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
      (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
    have h1 : (thickenedOrientation oS).PreservesAt oN (r ∘ bicollar v) q :=
      Manifold.Orientation.PreservesAt.comp (hp _) (hoN q)
        (hrs.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
    have h2 : (thickenedOrientation oS).PreservesAt (-oN) (bicollar v ∘ heightMirror) q := by
      refine Manifold.Orientation.PreservesAt.comp (o' := -thickenedOrientation oS)
        ?_ (preserves_heightMirror oS q) (hb.contMDiff.mdifferentiableAt (by simp))
        (contMDiff_heightMirror.mdifferentiableAt (by simp))
      exact (Manifold.Orientation.preserves_neg_neg_iff (f := bicollar v)).2 hoN _
    rw [show r ∘ bicollar v = bicollar v ∘ heightMirror from funext fun x => by
      simp [hrb, heightMirror, Prod.map]] at h1
    exact h1.not_neg h2
  · exact h

end Hemisphere

end WRT

end
