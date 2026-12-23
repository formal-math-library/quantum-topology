import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet.ProductOverPoint

variable (E F : SSet.{0})

/-- Exponentiating by `A` preserves the binary product `E × F`: the pair of whiskered
projections `(E × F)^A ⟶ E^A × F^A` is an isomorphism. -/
theorem isIso_lift_eHomWhiskerLeft (A : SSet.{0}) :
    IsIso (lift (eHomWhiskerLeft SSet A (fst E F)) (eHomWhiskerLeft SSet A (snd E F))) := by
  have : PreservesLimitsOfSize.{0, 0} (FunctorToTypes.rightAdj.{0} A) :=
    (FunctorToTypes.adj A).rightAdjoint_preservesLimits
  exact isIso_prodComparison_of_preservesLimit_pair (FunctorToTypes.rightAdj.{0} A) E F

/-- The comparison functor `h((E × F)^A) ⥤ h(E^A) × h(F^A)` is an isomorphism in `Cat`. -/
theorem isIso_comparison (A : SSet.{0}) :
    IsIso (lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))) := by
  have := isIso_lift_eHomWhiskerLeft E F A
  have h : lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))) =
      hoFunctor.map (lift (eHomWhiskerLeft SSet A (fst E F))
        (eHomWhiskerLeft SSet A (snd E F))) ≫ prodComparison hoFunctor _ _ := by
    ext1
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
        lift_fst, lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
        lift_snd, lift_snd]
  rw [h]
  infer_instance

/-- A simplicial set isomorphic to a quasi-category is a quasi-category. -/
theorem quasicategory_of_iso {X Y : SSet.{0}} (e : X ≅ Y) [X.Quasicategory] :
    Y.Quasicategory :=
  { hornFilling' := fun n i σ₀ h0 hn ↦ by
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ e.inv)
      exact ⟨σ ≫ e.hom, by rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id,
        Category.comp_id]⟩ }

/-- The product of the nerves of two small categories is a quasi-category: it is isomorphic to
the nerve of the product category. -/
theorem quasicategory_nerve_tensor (C D : Type) [Category.{0} C] [Category.{0} D] :
    (nerve C ⊗ nerve D).Quasicategory := by
  have : PreservesLimitsOfSize.{0, 0} nerveFunctor.{0, 0} :=
    nerveAdjunction.rightAdjoint_preservesLimits
  have hI := isIso_prodComparison_of_preservesLimit_pair nerveFunctor.{0, 0} (Cat.of C) (Cat.of D)
  exact quasicategory_of_iso (X := nerve (C × D)) (@asIso _ _ _ _ _ hI)

/-- The objects clause: over the point, each pair of objects `(x, y)` of `h(E^A) × h(F^A)` has
exactly one preimage in `h((E × F)^A)`. -/
theorem bijective_obj (A : SSet.{0}) (x : hoFunctor.obj (sHom A E))
    (y : hoFunctor.obj (sHom A F))
    (_h : (hoFunctor.map (eHomWhiskerLeft SSet A (toUnit E))).toFunctor.obj x =
      (hoFunctor.map (eHomWhiskerLeft SSet A (toUnit F))).toFunctor.obj y) :
    ∃! z, (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z = x ∧
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.obj z = y := by
  have := isIso_comparison E F A
  let Φ := lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))
  refine ⟨(inv Φ).toFunctor.obj (x, y), Prod.ext_iff.1 congr($(IsIso.inv_hom_id Φ).toFunctor.obj
    (x, y)), fun z hz ↦ ?_⟩
  rw [← hz.1, ← hz.2]
  exact congr($(IsIso.hom_inv_id Φ).toFunctor.obj z).symm

/-- The fullness clause: over the point, each pair of morphisms `(u, v)` between images of `z`,
`z'` lifts to a morphism `z ⟶ z'` of `h((E × F)^A)`. -/
theorem full (A : SSet.{0}) {z z' : hoFunctor.obj (sHom A (E ⊗ F))}
    (u : (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z ⟶
      (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.obj z')
    (v : (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.obj z ⟶
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.obj z')
    (_h : Arrow.mk ((hoFunctor.map (eHomWhiskerLeft SSet A (toUnit E))).toFunctor.map u) =
      Arrow.mk ((hoFunctor.map (eHomWhiskerLeft SSet A (toUnit F))).toFunctor.map v)) :
    ∃ w : z ⟶ z', (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.map w = u ∧
      (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.map w = v := by
  have := isIso_comparison E F A
  let e := Cat.equivOfIso (asIso (lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))))
  obtain ⟨w, hw⟩ := e.functor.map_surjective (X := z) (Y := z') (u, v)
  exact ⟨w, congrArg Prod.fst hw, congrArg Prod.snd hw⟩

/-- The conservativity clause: over the point, a morphism of `h((E × F)^A)` whose two projections
are isomorphisms is an isomorphism. -/
theorem reflectsIso (A : SSet.{0}) {z z' : hoFunctor.obj (sHom A (E ⊗ F))} (w : z ⟶ z')
    (hu : IsIso ((hoFunctor.map (eHomWhiskerLeft SSet A (fst E F))).toFunctor.map w))
    (hv : IsIso ((hoFunctor.map (eHomWhiskerLeft SSet A (snd E F))).toFunctor.map w)) :
    IsIso w := by
  have := isIso_comparison E F A
  let e := Cat.equivOfIso (asIso (lift (hoFunctor.map (eHomWhiskerLeft SSet A (fst E F)))
    (hoFunctor.map (eHomWhiskerLeft SSet A (snd E F)))))
  have : IsIso (e.functor.map w) := (isIso_prod_iff _ _).2 ⟨hu, hv⟩
  exact isIso_of_reflects_iso w e.functor

/-- The unexponentiated comparison: the functor `h(E × F) ⥤ hE × hF` induced by the two
projections is bijective on objects, full and conservative. -/
theorem bijective_full_reflectsIso_hoFunctor :
    Function.Bijective ((hoFunctor.map (fst E F)).toFunctor.prod'
        (hoFunctor.map (snd E F)).toFunctor).obj ∧
      ((hoFunctor.map (fst E F)).toFunctor.prod' (hoFunctor.map (snd E F)).toFunctor).Full ∧
      ((hoFunctor.map (fst E F)).toFunctor.prod'
        (hoFunctor.map (snd E F)).toFunctor).ReflectsIsomorphisms := by
  let φ := CartesianMonoidalCategory.prodComparison hoFunctor E F
  have : IsIso φ := isIso_prodComparison_of_preservesLimit_pair hoFunctor E F
  let e := Cat.equivOfIso (asIso φ)
  refine ⟨⟨fun a b hab ↦ ?_, fun c ↦ ⟨e.inverse.obj c, ?_⟩⟩, e.full_functor,
    inferInstanceAs e.functor.ReflectsIsomorphisms⟩
  · have ha := congr($(IsIso.hom_inv_id φ).toFunctor.obj a)
    have hb := congr($(IsIso.hom_inv_id φ).toFunctor.obj b)
    exact ha.symm.trans ((congrArg e.inverse.obj hab).trans hb)
  · exact congr($(IsIso.inv_hom_id φ).toFunctor.obj c)

/-- The nerve of `[1] × [1]` is isomorphic to the product of the nerve of `[1]` with itself
(the nerve functor, being a right adjoint, preserves this binary product). -/
theorem nonempty_iso_nerve_prod :
    Nonempty (nerve (Fin 2 × Fin 2) ≅ nerve (Fin 2) ⊗ nerve (Fin 2)) := by
  have : PreservesLimitsOfSize.{0, 0} nerveFunctor.{0, 0} :=
    nerveAdjunction.rightAdjoint_preservesLimits
  have hI := isIso_prodComparison_of_preservesLimit_pair nerveFunctor.{0, 0}
    (Cat.of (Fin 2)) (Cat.of (Fin 2))
  exact ⟨@asIso _ _ _ _ _ hI⟩

/-- The vertex `i` of the nerve of `[1]`. -/
abbrev vertex (i : Fin 2) : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ i

/-- The two vertices of the nerve of `[1]` are distinct. -/
theorem vertex_zero_ne_one : vertex 0 ≠ vertex 1 := fun h ↦
  absurd (congrArg (fun a ↦ a.obj 0) h) (by decide)

/-- The first projection `N × N ⟶ N`, for `N` the nerve of `[1]`, is not a monomorphism: it
identifies the vertices `(0, 0)` and `(0, 1)`. -/
theorem not_mono_fst : ¬ Mono (fst (nerve (Fin 2)) (nerve (Fin 2))) := by
  intro h
  have hinj : Function.Injective ((fst (nerve (Fin 2)) (nerve (Fin 2))).app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 h _)
  have := @hinj (vertex 0, vertex 0) (vertex 0, vertex 1) rfl
  exact vertex_zero_ne_one (congrArg Prod.snd this)

/-- The objects of `h(Δ⁰^A)` over the point: there is at most one. -/
theorem subsingleton_hoFunctor_sHom_unit (A : SSet.{0}) :
    Subsingleton (hoFunctor.obj (sHom A (𝟙_ SSet.{0}))) :=
  ⟨fun a b ↦ (hoFunctor.obj.equiv _).injective (Functor.functorHom_ext fun _ _ ↦ by
    ext; exact Subsingleton.elim (α := PUnit) _ _)⟩

/-- The diagonal square `N ⟵ N ⟶ N` (both legs the identity) over the point fails the objects
clause, for `N` the nerve of `[1]`: the pair of vertices `(0, 1)` has no preimage. -/
theorem not_bijective_obj_diagonal :
    ¬ ∀ (A : SSet.{0}) (x : hoFunctor.obj (sHom A (nerve (Fin 2))))
      (y : hoFunctor.obj (sHom A (nerve (Fin 2))))
      (_ : (hoFunctor.map (eHomWhiskerLeft SSet A (toUnit (nerve (Fin 2))))).toFunctor.obj x =
        (hoFunctor.map (eHomWhiskerLeft SSet A (toUnit (nerve (Fin 2))))).toFunctor.obj y),
      ∃! z, (hoFunctor.map (eHomWhiskerLeft SSet A (𝟙 (nerve (Fin 2))))).toFunctor.obj z = x ∧
        (hoFunctor.map (eHomWhiskerLeft SSet A (𝟙 (nerve (Fin 2))))).toFunctor.obj z = y := by
  intro h
  let x (i : Fin 2) : hoFunctor.obj (sHom Δ[0] (nerve (Fin 2))) :=
    (hoFunctor.obj.equiv _).symm (homEquiv' _ _ (yonedaEquiv.symm (vertex i)))
  have := subsingleton_hoFunctor_sHom_unit Δ[0]
  obtain ⟨z, ⟨h0, h1⟩, -⟩ := h Δ[0] (x 0) (x 1) (Subsingleton.elim _ _)
  simp only [eHomWhiskerLeft_id, CategoryTheory.Functor.map_id, Cat.Hom.id_toFunctor,
    Functor.id_obj] at h0 h1
  have h01 : x 0 = x 1 := h0.symm.trans h1
  exact vertex_zero_ne_one (yonedaEquiv.symm.injective ((homEquiv' _ _).injective
    ((hoFunctor.obj.equiv _).symm.injective h01)))

end SSet.ProductOverPoint
