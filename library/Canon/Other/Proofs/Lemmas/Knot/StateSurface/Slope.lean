import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Charts
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Essential
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Exterior
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity

/-!
# The boundary slope of a surface in space that is a graph in the discs of a tube

A compact surface in space, flat off a knot, that in every disc of a Seifert framed tube about the
knot is the ray in the direction `u z`, has the degree of `u` as a boundary slope when, off the
knot, it is path connected and injective on fundamental groups, no non-zero power of the meridian
is homotopic to a loop in it and its curve along the knot is killed by every homomorphism to
`ℤ / 2`.

## Main results

* `Canon.StateSurface.mem_boundarySlopes_of_spatialSurface`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.StateSurface

/-- Space as the product of the plane and the line of heights, in the sphere. -/
def planeHeightToSphere : C((ℝ × ℝ) × ℝ, SphereThree) :=
  ⟨fun q => toSphereThree (planeHeightHomeomorph q),
    continuous_toSphereThree.comp planeHeightHomeomorph.continuous⟩

/-- The plane with heights is open in the sphere. -/
theorem isOpenEmbedding_planeHeightToSphere : IsOpenEmbedding planeHeightToSphere :=
  isOpenEmbedding_toSphereThree.comp planeHeightHomeomorph.isOpenEmbedding

/-- A point goes to the image of a link in the sphere exactly when it is a point of the link. -/
theorem planeHeightToSphere_mem_sphereImage_iff {L : Link} {q : (ℝ × ℝ) × ℝ} :
    planeHeightToSphere q ∈ L.sphereImage ↔ planeHeightHomeomorph q ∈ L.image :=
  toSphereThree_injective.mem_set_image

variable {K : Knot} {S : Set ((ℝ × ℝ) × ℝ)}

/-- The surface less the knot, in the complement of the knot in space. -/
def sdiffToComplement (K : Knot) (S : Set ((ℝ × ℝ) × ℝ)) :
    C((S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ)), ↥K.1.complement) :=
  ⟨fun x => ⟨planeHeightHomeomorph x, x.2.2⟩,
    (planeHeightHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The boundary slope of a surface in space that is a graph in the discs of a tube. -/
theorem mem_boundarySlopes_of_spatialSurface (hS : IsCompact S) {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) (ho : IsOrientationPreservingTube τ) (hsf : IsSeifertFramed τ)
    (hK : tubeCore τ = K.1.sphereImage) {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) {m : ℤ} {u : C(Circle, Circle)}
    (hu : (⟨fun z => z ^ m, by fun_prop⟩ : C(Circle, Circle)).Homotopic u)
    (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (f (z, w) ∈ planeHeightToSphere '' S ↔ w = ‖w‖ * (u z : ℂ)))
    (hflat : ∀ q ∈ S \ planeHeightHomeomorph ⁻¹' K.1.image, IsFlatAt S q)
    (hconn : IsPathConnected (S \ planeHeightHomeomorph ⁻¹' K.1.image))
    (hinj : ∀ x, Function.Injective (FundamentalGroup.map (sdiffToComplement K S) x))
    (hmer : ∀ (j : ℤ) (z : (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ)))
      (γ : Path z z)
      (δ : Path (K.1.complementMap (sdiffToComplement K S z))
        (K.1.complementMap (sdiffToComplement K S z))) (p : Torus),
      (∀ t, (δ t : SphereThree) = τ (SolidTorus.boundaryMap
        (p.1, p.2 * Circle.exp (2 * π * j * t)))) →
      (γ.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous).Homotopic δ → j = 0)
    (heven : ∀ (z : (S \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ))) (ℓ : Path z z),
      (∀ t, planeHeightToSphere (ℓ t : (ℝ × ℝ) × ℝ) = τ (SolidTorus.boundaryMap
        (Circle.exp (2 * π * t), u (Circle.exp (2 * π * t))))) →
      ∀ φ : FundamentalGroup _ z →* Multiplicative (ZMod 2),
        φ (FundamentalGroup.fromPath ⟦ℓ⟧) = 1) :
    ((m : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage := by
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  let So : Set ((ℝ × ℝ) × ℝ) := S \ planeHeightHomeomorph ⁻¹' K.1.image
  let S' : Set SphereThree := planeHeightToSphere '' S
  have hS' : IsClosed S' := (hS.image planeHeightToSphere.continuous).isClosed
  have hflat' : ∀ p ∈ S', p ∉ tubeCore τ → ∃ e : OpenPartialHomeomorph SphereThree ((ℝ × ℝ) × ℝ),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S' ↔ (e x).2 = 0 := by
    rintro _ ⟨q, hq, rfl⟩ hqK
    obtain ⟨e, hqe, he⟩ := hflat q ⟨hq, fun h => hqK (hK ▸
      planeHeightToSphere_mem_sphereImage_iff.2 h)⟩
    have : Nonempty ((ℝ × ℝ) × ℝ) := ⟨q⟩
    let σ : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      { toFun := fun y => ((y.1.2, y.2), y.1.1)
        invFun := fun y => ((y.2, y.1.1), y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨(isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm.trans
      (e.transHomeomorph σ), ⟨⟨q, mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · show (isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm
        (planeHeightToSphere q) ∈ e.source
      rwa [isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph_left_inv]
    · rintro _ ⟨⟨y, -, rfl⟩, hy⟩
      change (isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm
        (planeHeightToSphere y) ∈ e.source at hy
      show _ ↔ (σ (e ((isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph _).symm
        (planeHeightToSphere y)))).2 = 0
      rw [isOpenEmbedding_planeHeightToSphere.toOpenPartialHomeomorph_left_inv] at hy ⊢
      exact (isOpenEmbedding_planeHeightToSphere.injective.mem_set_image).trans (he y hy)
  -- the surface less the core is the spatial surface less the knot
  have hsd : planeHeightToSphere '' So = S' \ tubeCore τ := by
    rw [hK]
    ext x
    constructor
    · rintro ⟨q, ⟨hq, hqK⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hq, fun h => hqK (planeHeightToSphere_mem_sphereImage_iff.1 h)⟩
    · rintro ⟨⟨q, hq, rfl⟩, hqK⟩
      exact ⟨q, ⟨hq, fun h => hqK (planeHeightToSphere_mem_sphereImage_iff.2 h)⟩, rfl⟩
  let θ : So ≃ₜ (S' \ tubeCore τ : Set SphereThree) :=
    (isOpenEmbedding_planeHeightToSphere.isEmbedding.homeomorphImage So).trans
      (Homeomorph.setCongr hsd)
  have hθ : ∀ x, (θ x : SphereThree) = planeHeightToSphere x := fun _ => rfl
  let κ : C(↥(tubeCore τ)ᶜ, ↥(K.1.sphereImage)ᶜ) :=
    ⟨fun x => ⟨x.1, hK ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι : C((S' \ tubeCore τ : Set SphereThree), ↥(tubeCore τ)ᶜ) :=
    ⟨fun y => ⟨y.1, y.2.2⟩, by fun_prop⟩
  have hκ : ∀ (z : So) (γ : Path z z), ((γ.map θ.continuous).map ι.continuous).map κ.continuous =
      γ.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous := fun z γ =>
    Path.ext (funext fun t => rfl)
  have hinj' : ∀ y, Function.Injective (FundamentalGroup.map ι y) := by
    intro y a b hab
    induction a using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk δ =>
    have h1 := (Path.Homotopic.Quotient.eq.1 hab).map κ
    let γ' := γ.map θ.symm.continuous
    let δ' := δ.map θ.symm.continuous
    have h2 : (γ'.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous).Homotopic
        (δ'.map (K.1.complementMap.comp (sdiffToComplement K S)).continuous) := by
      obtain ⟨H⟩ := h1
      have he : ∀ x, κ (ι x) = K.1.complementMap (sdiffToComplement K S (θ.symm x)) := fun x => by
        conv_lhs => rw [← θ.apply_symm_apply x]
        rfl
      exact ⟨{
        toFun := fun q => H q
        continuous_toFun := map_continuous H
        map_zero_left := fun t => (H.apply_zero t).trans (he _)
        map_one_left := fun t => (H.apply_one t).trans (he _)
        prop' := fun s t ht => (H.prop' s t ht).trans (he _) }⟩
    have h3 : (γ'.map (sdiffToComplement K S).continuous).Homotopic
        (δ'.map (sdiffToComplement K S).continuous) :=
      Path.Homotopic.Quotient.eq.1 ((K.1.bijective_map_complementMap _).1
        (Path.Homotopic.Quotient.eq.2 h2))
    have h4 : γ'.Homotopic δ' :=
      Path.Homotopic.Quotient.eq.1 (@hinj _ (Path.Homotopic.Quotient.mk γ')
        (Path.Homotopic.Quotient.mk δ') (Path.Homotopic.Quotient.eq.2 h3))
    obtain ⟨H⟩ := h4.map ⟨θ, θ.continuous⟩
    exact Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => H q
      continuous_toFun := map_continuous H
      map_zero_left := fun t => (H.apply_zero t).trans (θ.apply_symm_apply _)
      map_one_left := fun t => (H.apply_one t).trans (θ.apply_symm_apply _)
      prop' := fun s t ht => (H.prop' s t ht).trans (θ.apply_symm_apply _) }⟩
  have hpc : IsPathConnected (S' \ tubeCore τ) :=
    hsd ▸ hconn.image planeHeightToSphere.continuous
  have hsurf := isProperlyEmbeddedSurface_exterior hf hfτ hray hflat' hS'
  refine ⟨τ, hτ, ho, hsf, hK, Subtype.val ⁻¹' S', ?_⟩
  refine hasBoundarySlope_of_connected hτ hX hsurf (isPathConnected_exterior hf hfτ hray hpc)
    (isLocallyFlat_exterior hf hfτ hray hflat') hu (preimage_boundaryTorus_exterior hfτ hray hτ)
    (isPi1Injective_exterior hf hfτ hray hinj') ?_ ?_
  · intro j z γ δ p hδ hγδ
    let e : C((Subtype.val ⁻¹' S' : Set (knotExterior τ)), So) :=
      ⟨fun y => θ.symm (toSdiffCore τ S' y), θ.symm.continuous.comp (toSdiffCore τ S').continuous⟩
    let T : C(knotExterior τ, ↥(K.1.sphereImage)ᶜ) := κ.comp (knotExteriorToCompl τ)
    have he : ∀ y : (Subtype.val ⁻¹' S' : Set (knotExterior τ)),
        T y.1 = K.1.complementMap (sdiffToComplement K S (e y)) :=
      fun y => Subtype.ext (congrArg Subtype.val (θ.apply_symm_apply (toSdiffCore τ S' y))).symm
    refine hmer j (e z) (γ.map e.continuous) ((δ.map T.continuous).cast (he z).symm (he z).symm)
      p (fun t => congrArg (fun x : knotExterior τ => (x : SphereThree)) (hδ t)) ?_
    obtain ⟨H⟩ := hγδ.map T
    exact ⟨{
      toFun := fun q => H q
      continuous_toFun := map_continuous H
      map_zero_left := fun t => (H.apply_zero t).trans (he _)
      map_one_left := fun t => H.apply_one t
      prop' := fun s t ht => (H.prop' s t ht).trans (he _) }⟩
  · intro z ℓ hℓ φ
    obtain ⟨r, hr⟩ := exists_surfaceRetraction hf hfτ hray
    let e : C((Subtype.val ⁻¹' S' : Set (knotExterior τ)), So) :=
      ⟨fun y => θ.symm (toSdiffCore τ S' y), θ.symm.continuous.comp (toSdiffCore τ S').continuous⟩
    let g : C(So, (Subtype.val ⁻¹' S' : Set (knotExterior τ))) :=
      r.comp ⟨θ, θ.continuous⟩
    have hge : ∀ y, g (e y) = y := fun y => by
      show r (θ (θ.symm (toSdiffCore τ S' y))) = y
      rw [θ.apply_symm_apply, hr]
    have h := heven (e z) (ℓ.map e.continuous) (fun t => by
        show planeHeightToSphere (θ.symm (toSdiffCore τ S' (ℓ t)) : (ℝ × ℝ) × ℝ) = _
        rw [← hθ, θ.apply_symm_apply]
        exact congrArg (fun x : knotExterior τ => (x : SphereThree)) (hℓ t))
      (φ.comp (FundamentalGroup.mapOfEq g (hge z)))
    refine Eq.trans (congrArg φ ?_) h
    refine ((FundamentalGroup.mapOfEq_apply _ _ _).trans ?_).symm
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hge (ℓ t)))

end Canon.StateSurface

end
