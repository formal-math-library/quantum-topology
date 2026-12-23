/-
The change of sign of the parameter for the skein algebra of a planar surface.
-/
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.AlgebraHomOfLinear
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Gauge.LieGaugeTransform

/-!
# The skein algebras of a planar surface at `A` and at `-A`

Let `F` be an oriented surface with a smooth injective orientation-preserving map `j` into the
complex plane.  The thickened surface `F × ℝ` is then mapped into Euclidean 3-space by
`(x, t) ↦ (re (j x), im (j x), t)`, and every framed link of `F × ℝ` has a linking sign: the
parity of the total self-linking number of its image.  The linking sign of a stack of two framed
links is the product of their linking signs, and the vertical band over a simple closed curve has
linking sign `1`.  Hence multiplying the class of every framed link by its linking sign is a
homomorphism of algebras from the skein algebra of `F` with parameter `A` to the one with
parameter `-A`, which sends the class of every simple closed curve to the class of the same
curve, and whose inverse is the homomorphism in the other direction.

## Main definitions and results

* `Skein.FramedLink.linkingSign_map_toSpace_stack`: the linking sign of a stack in the thickened
  plane.
* `Skein.FramedLink.linkingSign_map_toSpace_of_coe_eq`: the vertical band over a simple closed
  curve of the plane has linking sign `1`.
* `Skein.SkeinAlgebra.planarBarrett`, `Skein.SkeinAlgebra.planarBarrett_mk`,
  `Skein.SkeinAlgebra.planarBarrett_curveClass`: the homomorphism and its values.
* `Skein.SkeinAlgebra.planarBarrett_planarBarrett`: changing the sign twice is the identity.
* `Skein.curveClass_ne_neg`: at `A = -1`, over a ring in which `4 ≠ 0`, the class of a simple
  closed curve is not its own opposite.
* `Skein.ComplexPlane.exists_orientation_units`: the punctured plane `ℂˣ` is a planar surface.
-/

open scoped Manifold ContDiff

open Function Set

noncomputable section

namespace Skein

open ComplexPlane

namespace ComplexPlane

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
  (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)

/-- Over the integers at `A = 1`, the Kauffman bracket of the plane sends the class of a framed
link with `c` components to `(-2) ^ c` times its linking sign. -/
theorem bracketHom_one_mk (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :
    bracketHom (1 : ℤˣ) ho (SkeinModule.mk (thickenedOrientation o) ℤ 1 L) =
      (-2) ^ (L.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).numComponentsB *
        (((L.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).linkingSign : ℤˣ) : ℤ) := by
  rw [bracketHom_mk, FramedLink.bracket_eq_linkingValue (by simp)]
  unfold linkingValue FramedLink.linkingSign linkingUnit
  simp

/-- Over the integers at `A = -1`, the Kauffman bracket of the plane sends the class of a framed
link with `c` components to `(-2) ^ c`. -/
theorem bracketHom_neg_one_mk (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :
    bracketHom (-1 : ℤˣ) ho (SkeinModule.mk (thickenedOrientation o) ℤ (-1) L) =
      (-2) ^ (L.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).numComponentsB := by
  rw [bracketHom_mk, FramedLink.bracket_eq_linkingValue (by decide : (-1 : ℤˣ) ^ 12 = 1)]
  unfold linkingValue linkingUnit
  simp

end ComplexPlane

namespace FramedLink

/-- **The linking sign of a stack in the thickened plane** is the product of the linking signs:
the Kauffman bracket of the plane is multiplicative, at `A = 1` and at `A = -1`. -/
theorem linkingSign_map_toSpace_stack (L₁ L₂ : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :
    ((L₁.stack L₂).map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign =
      (L₁.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign *
      (L₂.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign := by
  obtain ⟨o, ho⟩ := exists_orientation_preserves
  have h1 := map_mul (bracketHom (1 : ℤˣ) ho) (SkeinModule.mk (thickenedOrientation o) ℤ 1 L₁)
    (SkeinModule.mk (thickenedOrientation o) ℤ 1 L₂)
  have hm := map_mul (bracketHom (-1 : ℤˣ) ho)
    (SkeinModule.mk (thickenedOrientation o) ℤ (-1) L₁)
    (SkeinModule.mk (thickenedOrientation o) ℤ (-1) L₂)
  rw [SkeinAlgebra.mk_mul_mk, bracketHom_one_mk, bracketHom_one_mk, bracketHom_one_mk] at h1
  rw [SkeinAlgebra.mk_mul_mk, bracketHom_neg_one_mk, bracketHom_neg_one_mk,
    bracketHom_neg_one_mk] at hm
  rw [hm] at h1
  have hne : (-2 : ℤ) ^ (L₁.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).numComponentsB *
      (-2) ^ (L₂.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).numComponentsB ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  refine Units.ext (mul_left_cancel₀ hne ?_)
  rw [h1, Units.val_mul]
  ring

/-- **The vertical band over a simple closed curve of the plane has linking sign `1`**: at
`A = 1` and at `A = -1` the Kauffman bracket of the plane has the same value `-2` on its
class. -/
theorem linkingSign_map_toSpace_of_coe_eq (γ : C(Circle, ℂ)) (hinj : Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {K : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)}
    (hK : (K : Set (ℂ × ℝ)) = range γ ×ˢ Icc (-1 : ℝ) 1) :
    (K.map toSpace : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).linkingSign = 1 := by
  obtain ⟨o, ho⟩ := exists_orientation_preserves
  have h1 := bracketHom_curveClass (1 : ℤˣ) ho (by simp) γ hinj hsm hreg
  have hm := bracketHom_curveClass (-1 : ℤˣ) ho (by decide) γ hinj hsm hreg
  rw [curveClass_eq_mk_of_coe_eq _ _ _ hK, bracketHom_one_mk] at h1
  rw [curveClass_eq_mk_of_coe_eq _ _ _ hK, bracketHom_neg_one_mk] at hm
  rw [hm] at h1
  refine Units.ext (mul_left_cancel₀ (a := (-2 : ℤ)) (by norm_num) ?_)
  have h2 : -((-1 : ℤˣ) : ℤ) ^ 2 - ((((-1 : ℤˣ)⁻¹ : ℤˣ)) : ℤ) ^ 2 = -2 := by decide
  have h3 : -((1 : ℤˣ) : ℤ) ^ 2 - ((((1 : ℤˣ)⁻¹ : ℤˣ)) : ℤ) ^ 2 = -2 := by decide
  rw [h2] at h1
  rw [h1, h3, Units.val_one, mul_one]

end FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

section Planar

variable {j : F → ℂ} (hj : ContMDiff I 𝓘(ℝ, ℂ) ∞ j) (hinj : Injective j)
  (hoj : o.Preserves o' j)
  (ho' : (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace)

include hj in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The map `(x, t) ↦ (re (j x), im (j x), t)` of a thickened surface into `ℝ³` is smooth when
`j` is. -/
theorem contMDiff_toSpace_comp_prodMap :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (toSpace ∘ Prod.map j (id : ℝ → ℝ)) :=
  contMDiff_toSpace.comp (contMDiff_prodMap_id hj)

include hinj in
omit [TopologicalSpace F] in
/-- The map `(x, t) ↦ (re (j x), im (j x), t)` of a thickened surface into `ℝ³` is injective
when `j` is. -/
theorem injective_toSpace_comp_prodMap : Injective (toSpace ∘ Prod.map j (id : ℝ → ℝ)) :=
  injective_toSpace.comp (hinj.prodMap injective_id)

include hj hoj ho' in
/-- The map `(x, t) ↦ (re (j x), im (j x), t)` of a thickened surface into `ℝ³` preserves
orientation when `j` does, for an orientation of the plane which the identification of the
thickened plane with `ℝ³` carries to the standard orientation. -/
theorem preserves_toSpace_comp_prodMap :
    (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
      (toSpace ∘ Prod.map j (id : ℝ → ℝ)) := fun x =>
  Manifold.Orientation.PreservesAt.comp (ho' _) (preserves_prodMap_id_of_contMDiff hj hoj x)
    (contMDiff_toSpace.mdifferentiableAt (by simp))
    ((contMDiff_prodMap_id hj).mdifferentiableAt (by simp))

include hj hinj hoj in
/-- The image in `ℝ³` of a framed link of a thickened planar surface is the image in `ℝ³` of
its image in the thickened plane. -/
theorem FramedLink.map_toSpace_comp_prodMap [T2Space F] (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (L.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) =
      ((L.map (Prod.map j id) : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)).map toSpace :
        FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  (FramedLink.map_map (FramedLink.coe_map_prodMap_id hj hinj hoj L) toSpace).symm

include hj hinj hoj in
/-- The linking sign of a stack of two framed links of a thickened planar surface is the product
of their linking signs. -/
theorem FramedLink.linkingSign_map_stack [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((L₁.stack L₂).map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign =
      (L₁.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign *
      (L₂.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign := by
  rw [FramedLink.map_toSpace_comp_prodMap hj hinj hoj,
    FramedLink.map_toSpace_comp_prodMap hj hinj hoj,
    FramedLink.map_toSpace_comp_prodMap hj hinj hoj, FramedLink.map_prodMap_id_stack hj hinj hoj,
    FramedLink.linkingSign_map_toSpace_stack]

include hj hinj hoj in
/-- The vertical band over a simple closed curve of a planar surface has linking sign `1`. -/
theorem FramedLink.linkingSign_map_of_coe_eq [T2Space F] (γ : C(Circle, F)) (hγ : Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (-1 : ℝ) 1) :
    (K.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).linkingSign = 1 := by
  rw [FramedLink.map_toSpace_comp_prodMap hj hinj hoj]
  refine FramedLink.linkingSign_map_toSpace_of_coe_eq
    ((⟨j, hj.continuous⟩ : C(F, ℂ)).comp γ) (hinj.comp hγ) (hj.comp hsm) (fun t h0 => ?_) ?_
  · have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (j ∘ fun t : ℝ => γ (Circle.exp t)) t =
        (mfderiv I 𝓘(ℝ, ℂ) j (γ (Circle.exp t))).comp
          (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t) :=
      mfderiv_comp t (hj.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
    have h1 : ∀ v, mfderiv I 𝓘(ℝ, ℂ) j (γ (Circle.exp t))
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t v) = 0 := fun v => by
      have := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) _ => L v)
        (hc.symm.trans h0)
      exact this
    refine hreg t (ContinuousLinearMap.ext fun v => ?_)
    exact injective_mfderiv_of_preserves hoj (γ (Circle.exp t)) ((h1 v).trans (map_zero _).symm)
  · rw [FramedLink.coe_map_prodMap_id hj hinj hoj, hK]
    ext ⟨z, s⟩
    constructor
    · rintro ⟨⟨x, u⟩, ⟨⟨w, rfl⟩, hu⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨w, rfl⟩, hu⟩
    · rintro ⟨⟨w, rfl⟩, hu⟩
      exact ⟨(γ w, s), ⟨⟨w, rfl⟩, hu⟩, rfl⟩

namespace SkeinAlgebra

variable (R : Type*) [CommRing R] (A A' : Rˣ) (hA : A' = -A) [T2Space F]

/-- **The change of sign of the parameter for a planar surface.**  Let `j` be a smooth injective
orientation-preserving map of the oriented surface `F` into the complex plane, and let
`A' = -A`.  The homomorphism of algebras from the skein algebra of `F` with parameter `A` to the
one with parameter `A'` which multiplies the class of every framed link by its linking sign,
the parity of the total self-linking number of its image under
`(x, t) ↦ (re (j x), im (j x), t)` in `ℝ³`. -/
def planarBarrett : SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R A' :=
  algHomOfLinear
    (SkeinModule.linkingSignMap (thickenedOrientation o) R A (contMDiff_toSpace_comp_prodMap hj)
      (injective_toSpace_comp_prodMap hinj) (preserves_toSpace_comp_prodMap hj hoj ho') A' hA)
    (by
      rw [SkeinModule.linkingSignMap_mk, FramedLink.map_empty, FramedLink.linkingSign_empty,
        Units.val_one, Int.cast_one, one_smul, one_def])
    (fun L₁ L₂ => by
      rw [SkeinModule.linkingSignMap_mk, SkeinModule.linkingSignMap_mk,
        SkeinModule.linkingSignMap_mk, FramedLink.linkingSign_map_stack hj hinj hoj,
        smul_mul_smul_comm, mk_mul_mk, Units.val_mul, Int.cast_mul])

/-- The change of sign of the parameter multiplies the class of a framed link by its linking
sign. -/
theorem planarBarrett_mk (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    planarBarrett hj hinj hoj ho' R A A' hA (SkeinModule.mk (thickenedOrientation o) R A L) =
      (((L.map (toSpace ∘ Prod.map j id) : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).linkingSign : ℤ) : R) •
        SkeinModule.mk (thickenedOrientation o) R A' L :=
  SkeinModule.linkingSignMap_mk (thickenedOrientation o) R A (contMDiff_toSpace_comp_prodMap hj)
    (injective_toSpace_comp_prodMap hinj) (preserves_toSpace_comp_prodMap hj hoj ho') A' hA L

/-- **The change of sign of the parameter is an isomorphism**: changing the sign twice is the
identity, since the square of a linking sign is `1`. -/
theorem planarBarrett_planarBarrett (hA' : A = -A') (x : SkeinAlgebra o R A) :
    planarBarrett hj hinj hoj ho' R A' A hA' (planarBarrett hj hinj hoj ho' R A A' hA x) = x := by
  induction x using SkeinModule.induction_on with
  | hmk L =>
    rw [planarBarrett_mk, map_smul, planarBarrett_mk, smul_smul, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- **The change of sign of the parameter on a simple closed curve.**  The homomorphism sends the
class of a simple closed curve of the planar surface, framed vertically, to the class of the
same curve. -/
theorem planarBarrett_curveClass (γ : C(Circle, F)) (hγ : Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    planarBarrett hj hinj hoj ho' R A A' hA (curveClass o R A (range γ)) =
      curveClass o R A' (range γ) := by
  have hK' := coe_ofSet_range_prod_Icc γ hγ hsm hreg hint (by norm_num : (-1 : ℝ) < 1)
  rw [curveClass_eq_mk_of_coe_eq o R A hK', curveClass_eq_mk_of_coe_eq o R A' hK',
    planarBarrett_mk, FramedLink.linkingSign_map_of_coe_eq hj hinj hoj γ hγ hsm hreg hK',
    Units.val_one, Int.cast_one, one_smul]

end SkeinAlgebra

end Planar

/-- In the skein algebra at `A = -1` of a Hausdorff surface, over a ring in which `4 ≠ 0`, the
class of a simple closed curve is not its own opposite: the augmentation by the number of
components sends it to `-2`. -/
theorem curveClass_ne_neg [T2Space F] (o : Manifold.Orientation I F) {R : Type*} [CommRing R]
    (h4 : (4 : R) ≠ 0) (γ : C(Circle, F)) (hinj : Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    curveClass o R (-1) (range γ) ≠ -curveClass o R (-1) (range γ) := by
  intro h
  have h3 : (((-1 : Rˣ) : R)) ^ 3 = -1 := by
    rw [Units.val_neg, Units.val_one]
    ring
  have hK := coe_ofSet_range_prod_Icc γ hinj hsm hreg hint (by norm_num : (-1 : ℝ) < 1)
  have hc : IsConnected ((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
    rw [hK]
    exact (isConnected_range γ.continuous).prod (isConnected_Icc (by norm_num))
  have : ConnectedSpace ↥((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := isConnected_iff_connectedSpace.1 hc
  have hk : (FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).numComponentsB = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  have e := congrArg (SkeinAlgebra.componentAugmentation o R (-1) h3) h
  rw [map_neg, curveClass_eq_mk_of_coe_eq o R (-1) hK, SkeinAlgebra.componentAugmentation_mk, hk,
    pow_one, inv_neg, inv_one, Units.val_neg, Units.val_one] at e
  exact h4 (by linear_combination -e)

/-- **The punctured plane is a planar surface.**  The punctured plane `ℂˣ` has an orientation
which the inclusion into the plane carries to an orientation of the plane, itself carried to the
standard orientation of `ℝ³` by the identification of the thickened plane with `ℝ³`. -/
theorem ComplexPlane.exists_orientation_units :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂˣ) (o' : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ),
      o.Preserves o' (Units.val : ℂˣ → ℂ) ∧
        (thickenedOrientation o').Preserves (Manifold.Orientation.euclidean 3) toSpace := by
  obtain ⟨o', ho'⟩ := exists_orientation_preserves
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves o'
    (f := (Units.val : ℂˣ → ℂ)) Units.contMDiff_val (fun x => by
      rw [(Units.hasMFDerivAt_val (𝕜 := ℝ) x).mfderiv]
      exact Function.bijective_id)
  exact ⟨o, o', ho, ho'⟩

end Skein
