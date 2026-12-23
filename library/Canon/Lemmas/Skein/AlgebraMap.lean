/-
The homomorphism of skein algebras induced by an embedding of surfaces is an algebra homomorphism.
-/
import Canon.Skein.Algebra
import Canon.Skein.Functoriality
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.SurfaceChart

/-!
# The homomorphism of skein algebras induced by an embedding of surfaces

For a smooth injective orientation-preserving map `f : F → F'` of oriented surfaces, the
thickened map `(x, t) ↦ (f x, t)` is a smooth injective orientation-preserving map of the
thickened surfaces which commutes with every change of heights.  Hence the homomorphism of skein
modules `Skein.SkeinModule.map` induced by the thickened map sends the class of a framed link to
the class of its image, the image of a stack is the stack of the images, and the homomorphism
preserves units and products: it is a homomorphism of skein algebras.

## Main results

* `Skein.SkeinModule.map_prodMap_id_mk`, `Skein.SkeinModule.map_prodMap_id_mk_of_coe_eq`: the
  value on the class of a framed link.
* `Skein.SkeinModule.map_prodMap_id_one`, `Skein.SkeinModule.map_prodMap_id_mul`: units and
  products.
* `Skein.SkeinAlgebra.mapAlgHom`: the induced map as a homomorphism of algebras.
* `Skein.SkeinModule.map_prodMap_id_comp`: composites.
* `Skein.SkeinModule.map_prodMap_id_eq_of_family`: invariance under isotopies of embeddings.
* `Skein.SkeinAlgebra.mapAlgEquiv`: a diffeomorphism induces an isomorphism.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {F'' : Type*} [TopologicalSpace F''] [ChartedSpace H'' F''] [IsManifold I'' ∞ F'']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {o'' : Manifold.Orientation I'' F''} {R : Type*} [CommRing R] {A : Rˣ} {f : F → F'}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [FiniteDimensional ℝ E'] [IsManifold I' ∞ F'] in
/-- The thickening `(x, t) ↦ (f x, t)` of a smooth map of surfaces is smooth. -/
theorem contMDiff_prodMap_id (hf : ContMDiff I I' ∞ f) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
  hf.prodMap contMDiff_id

/-- The thickening `(x, t) ↦ (f x, t)` of a smooth orientation-preserving map of oriented
surfaces preserves the orientations of the thickened surfaces. -/
theorem preserves_prodMap_id_of_contMDiff (hf : ContMDiff I I' ∞ f)
    (ho : o.Preserves o' f) :
    (thickenedOrientation o).Preserves (thickenedOrientation o') (Prod.map f (id : ℝ → ℝ)) :=
  preserves_prodMap_realLine ho (hf.mdifferentiable (by simp))

variable [T2Space F] [T2Space F'] [T2Space F'']

namespace FramedLink

/-- The underlying set of the image of a framed link under the thickening of a smooth injective
orientation-preserving map of surfaces is the image of its underlying set. -/
theorem coe_map_prodMap_id (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((L.map (Prod.map f id) : FramedLink (I'.prod 𝓘(ℝ, ℝ)) (F' × ℝ)) : Set (F' × ℝ)) =
      Prod.map f id '' (L : Set (F × ℝ)) :=
  FramedLink.coe_map (contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hf ho) L

/-- The image of a stack of two framed links under the thickening of a smooth injective
orientation-preserving map of surfaces is the stack of the images: the thickened map commutes
with the changes of heights. -/
theorem map_prodMap_id_stack (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((L₁.stack L₂).map (Prod.map f id) : FramedLink (I'.prod 𝓘(ℝ, ℝ)) (F' × ℝ)) =
      (L₁.map (Prod.map f id)).stack (L₂.map (Prod.map f id)) := by
  refine FramedLink.ext ?_
  rw [coe_map_prodMap_id hf hinj ho, FramedLink.coe_stack, FramedLink.coe_stack,
    coe_map_prodMap_id hf hinj ho, coe_map_prodMap_id hf hinj ho, image_union, image_image,
    image_image, image_image, image_image]
  rfl

end FramedLink

namespace SkeinModule

/-- **The induced homomorphism on classes.**  For a smooth injective orientation-preserving map
`f` of oriented surfaces, the homomorphism induced by the thickened map `(x, t) ↦ (f x, t)` sends
the class of a framed link to the class of its image. -/
theorem map_prodMap_id_mk (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)
        (mk (thickenedOrientation o) R A L) =
      mk (thickenedOrientation o') R A (L.map (Prod.map f id)) :=
  map_mk (contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hf ho) L

/-- Relational form of `Skein.SkeinModule.map_prodMap_id_mk`: the induced homomorphism sends the
class of a framed link `L` to the class of any framed link whose underlying set is the image of
`L` under the thickened map. -/
theorem map_prodMap_id_mk_of_coe_eq (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {L' : FramedLink (I'.prod 𝓘(ℝ, ℝ)) (F' × ℝ)}
    (hL' : (L' : Set (F' × ℝ)) = Prod.map f id '' (L : Set (F × ℝ))) :
    map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)
        (mk (thickenedOrientation o) R A L) =
      mk (thickenedOrientation o') R A L' :=
  map_mk_of_coe_eq (contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hf ho) hL'

/-- The homomorphism induced by the thickening of a smooth injective orientation-preserving map
of surfaces preserves the unit of the skein algebra. -/
theorem map_prodMap_id_one (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) :
    map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id) 1 = 1 := by
  rw [SkeinAlgebra.one_def, SkeinAlgebra.one_def, map_prodMap_id_mk hf hinj ho,
    FramedLink.map_empty]

/-- The homomorphism induced by the thickening of a smooth injective orientation-preserving map
of surfaces preserves the products of the skein algebras. -/
theorem map_prodMap_id_mul (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) (x y : SkeinAlgebra o R A) :
    map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id) (x * y) =
      map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id) x *
        map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id) y := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [SkeinAlgebra.mk_mul_mk, map_prodMap_id_mk hf hinj ho, map_prodMap_id_mk hf hinj ho,
        map_prodMap_id_mk hf hinj ho, SkeinAlgebra.mk_mul_mk,
        FramedLink.map_prodMap_id_stack hf hinj ho]
    | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
    | hsmul r y h => rw [mul_smul_comm, map_smul, h, map_smul, mul_smul_comm]
  | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | hsmul r x h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc]

/-- The homomorphism induced by the thickening of a composite of smooth injective
orientation-preserving maps of surfaces is the composite of the induced homomorphisms. -/
theorem map_prodMap_id_comp {g : F' → F''} (hg : ContMDiff I' I'' ∞ g) (hginj : Injective g)
    (hgo : o'.Preserves o'' g) (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) :
    map (thickenedOrientation o) (thickenedOrientation o'') R A (Prod.map (g ∘ f) id) =
      (map (thickenedOrientation o') (thickenedOrientation o'') R A (Prod.map g id)).comp
        (map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id)) := by
  have h : Prod.map (g ∘ f) (id : ℝ → ℝ) = Prod.map g id ∘ Prod.map f id := by
    ext p <;> rfl
  rw [h]
  exact map_comp (contMDiff_prodMap_id hg) (hginj.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hg hgo) (contMDiff_prodMap_id hf)
    (hinj.prodMap injective_id) (preserves_prodMap_id_of_contMDiff hf ho)

/-- **Isotopy invariance.**  Let `G u : F → F'` be a family of maps of surfaces such that
`(u, x) ↦ G u x` is smooth and such that `G u` is injective and preserves orientation for every
`u` in `[0, 1]`.  Then the thickenings of `G 0` and `G 1` induce the same homomorphism. -/
theorem map_prodMap_id_eq_of_family {G : ℝ → F → F'}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) I' ∞ fun p : ℝ × F => G p.1 p.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective (G u))
    (ho : ∀ u ∈ Icc (0 : ℝ) 1, o.Preserves o' (G u)) :
    map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map (G 0) id) =
      map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map (G 1) id) := by
  have hGu : ∀ u, ContMDiff I I' ∞ (G u) := fun u =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  refine map_eq_of_family (G := fun u => Prod.map (G u) (id : ℝ → ℝ)) ?_
    (fun u hu => (hinj u hu).prodMap injective_id)
    (fun u hu => preserves_prodMap_id_of_contMDiff (hGu u) (ho u hu))
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) I' ∞
      fun p : ℝ × F × ℝ => G p.1 p.2.1 :=
    hG.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))
  exact h1.prodMk (contMDiff_snd.comp contMDiff_snd)

end SkeinModule

namespace SkeinAlgebra

/-- The homomorphism of skein algebras induced by a smooth injective orientation-preserving map
of oriented surfaces, as a homomorphism of algebras: the homomorphism of skein modules induced by
the thickened map `(x, t) ↦ (f x, t)`. -/
def mapAlgHom (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f) :
    SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o' R A :=
  AlgHom.ofLinearMap
    (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id))
    (SkeinModule.map_prodMap_id_one hf hinj ho) (SkeinModule.map_prodMap_id_mul hf hinj ho)

/-- As a linear map, `Skein.SkeinAlgebra.mapAlgHom` is the homomorphism of skein modules induced
by the thickened map. -/
theorem mapAlgHom_toLinearMap (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : o.Preserves o' f) :
    (mapAlgHom (R := R) (A := A) hf hinj ho).toLinearMap =
      SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map f id) :=
  rfl

/-- The isomorphism of skein algebras induced by an orientation-preserving diffeomorphism of
oriented surfaces; its inverse is induced by the inverse diffeomorphism. -/
def mapAlgEquiv (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ) :
    SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o' R A :=
  AlgEquiv.ofAlgHom (mapAlgHom Φ.contMDiff Φ.injective ho)
    (mapAlgHom Φ.symm.contMDiff Φ.symm.injective ho.diffeomorph_symm)
    (AlgHom.toLinearMap_injective (by
      change (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A
          (Prod.map Φ id)).comp
        (SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
          (Prod.map Φ.symm id)) = LinearMap.id
      rw [← SkeinModule.map_prodMap_id_comp Φ.contMDiff Φ.injective ho Φ.symm.contMDiff
        Φ.symm.injective ho.diffeomorph_symm]
      have h : (Φ : F → F') ∘ (Φ.symm : F' → F) = id := funext Φ.apply_symm_apply
      rw [h, Prod.map_id]
      exact SkeinModule.map_id))
    (AlgHom.toLinearMap_injective (by
      change (SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
          (Prod.map Φ.symm id)).comp
        (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A
          (Prod.map Φ id)) = LinearMap.id
      rw [← SkeinModule.map_prodMap_id_comp Φ.symm.contMDiff Φ.symm.injective
        ho.diffeomorph_symm Φ.contMDiff Φ.injective ho]
      have h : (Φ.symm : F' → F) ∘ (Φ : F → F') = id := funext Φ.symm_apply_apply
      rw [h, Prod.map_id]
      exact SkeinModule.map_id))

/-- The values of the isomorphism induced by an orientation-preserving diffeomorphism are those
of the homomorphism of skein modules induced by the thickened diffeomorphism. -/
theorem mapAlgEquiv_apply (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ)
    (x : SkeinAlgebra o R A) :
    mapAlgEquiv (R := R) (A := A) Φ ho x =
      SkeinModule.map (thickenedOrientation o) (thickenedOrientation o') R A (Prod.map Φ id) x :=
  rfl

end SkeinAlgebra

end Skein
