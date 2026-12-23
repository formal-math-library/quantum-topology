import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# One-sided inverses of exact functors on finite abelian categories

Let `C` be an abelian category in which all objects have finite length and which has finitely many
simple objects up to isomorphism.  If exact endofunctors `T` and `S` of `C` compose to the identity,
`T ⋙ S ≅ 𝟭 C`, then every simple object is isomorphic to the image under `S` of a simple object; by
finiteness both functors preserve simple objects.  If moreover they have exact right adjoints, then
`T` is an equivalence.  So in a finite tensor category an object with a left tensor inverse acts by
an equivalence.

## Main results

* `TensorCat.simple_obj_of_comp_iso_id`: `S` preserves simple objects.
* `TensorCat.isEquivalence_of_comp_iso_id`: `T` is an equivalence.
* `TensorCat.isEquivalence_tensorLeft_of_iso`: `x ⊗ y ≅ 𝟙_ C` makes tensoring with `y` an
  equivalence.
-/

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

universe w v u

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The short exact sequence of a cokernel of a monomorphism. -/
theorem shortExact_of_isColimit_cokernelCofork {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} {w : i ≫ p = 0}
    (hi : Mono i) (hp : IsColimit (CokernelCofork.ofπ p w)) :
    (ShortComplex.mk i p w).ShortExact :=
  .mk' (ShortComplex.exact_of_g_is_cokernel _ hp) hi (Cofork.IsColimit.epi hp)

variable (S : C ⥤ C) [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- An exact functor that takes an object of finite length to a simple object takes some simple
object to an isomorphic one. -/
theorem exists_simple_obj_iso {X : C} (hX : HasFiniteLength X) :
    Simple (S.obj X) → ∃ L : C, Simple L ∧ Nonempty (S.obj L ≅ S.obj X) := by
  induction hX with
  | zero X h => exact fun _ => absurd (S.map_isZero h) (Simple.not_isZero _)
  | @step X Y Z i p w hi hp hX hZ ih =>
    intro hY
    have h := (shortExact_of_isColimit_cokernelCofork hi hp.some).map_of_exact S
    have : Mono (S.map i) := h.mono_f
    have : Epi (S.map p) := h.epi_g
    by_cases hp0 : S.map p = 0
    · have : Epi (S.map i) := h.exact.epi_f hp0
      have : IsIso (S.map i) := isIso_of_mono_of_epi _
      obtain ⟨L, hL, ⟨e⟩⟩ := ih (Simple.of_iso (asIso (S.map i)))
      exact ⟨L, hL, ⟨e ≪≫ asIso (S.map i)⟩⟩
    · have : IsIso (S.map p) := isIso_of_epi_of_nonzero hp0
      exact ⟨Z, hZ, ⟨(asIso (S.map p)).symm⟩⟩

/-- An exact functor that preserves simple objects takes only zero objects to zero, among the
objects of finite length. -/
theorem isZero_of_isZero_obj (hS : ∀ L : C, Simple L → Simple (S.obj L)) {X : C}
    (hX : HasFiniteLength X) : IsZero (S.obj X) → IsZero X := by
  induction hX with
  | zero X h => exact fun _ => h
  | @step X Y Z i p w hi hp hX hZ ih =>
    intro hY
    have h := (shortExact_of_isColimit_cokernelCofork hi hp.some).map_of_exact S
    have : Epi (S.map p) := h.epi_g
    exact absurd (hY.of_epi (S.map p)) (have := hS Z hZ; Simple.not_isZero _)

variable {S} {T : C ⥤ C} (hC : ∀ X : C, HasFiniteLength X)

include hC in
/-- If `T` and `S` compose to the identity and `S` is exact, then `S` preserves simple objects: it
reaches all of the finitely many simple objects from simple objects. -/
theorem simple_obj_of_comp_iso_id [Finite (SimpleClass C)] (e : T ⋙ S ≅ 𝟭 C) (X : C)
    (hX : Simple X) : Simple (S.obj X) := by
  have key (a : SimpleClass C) : ∃ b : SimpleClass C, Nonempty (S.obj b.out ≅ a.out) := by
    have : Simple (S.obj (T.obj a.out)) := Simple.of_iso (Y := a.out) (e.app a.out)
    obtain ⟨Y, hY, ⟨i⟩⟩ := exists_simple_obj_iso S (hC (T.obj a.out)) this
    obtain ⟨b, ⟨j⟩⟩ := SimpleClass.exists_nonempty_iso_out Y hY
    exact ⟨b, ⟨S.mapIso j.symm ≪≫ i ≪≫ e.app a.out⟩⟩
  choose f hf using key
  have inj : Function.Injective f := fun a b h => SimpleClass.eq_of_nonempty_out_iso
    ⟨(hf a).some.symm ≪≫ eqToIso (by rw [h]) ≪≫ (hf b).some⟩
  obtain ⟨a, ha⟩ := Finite.injective_iff_surjective.1 inj (.mk X)
  exact Simple.of_iso (S.mapIso ((SimpleClass.nonempty_out_mk_iso X).some.symm ≪≫
    eqToIso (by rw [ha])) ≪≫ (hf a).some)

include hC in
/-- If `T` and `S` compose to the identity and `S` is exact and preserves simple objects, then `T`
preserves simple objects. -/
theorem simple_obj_of_comp_iso_id' (hS : ∀ L : C, Simple L → Simple (S.obj L)) (e : T ⋙ S ≅ 𝟭 C)
    (X : C) (hX : Simple X) : Simple (T.obj X) := by
  have : Simple ((𝟭 C).obj X) := hX
  have : Simple (S.obj (T.obj X)) := Simple.of_iso (e.app X)
  refine ⟨fun {Y} f hf => ⟨fun _ h => ?_, fun h => ?_⟩⟩
  · exact Simple.not_isZero (S.obj (T.obj X)) (S.map_isZero (.of_epi_eq_zero f h))
  · have hs := (ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf
      inferInstance).map_of_exact S
    have : Mono (S.map f) := hs.mono_f
    have : Epi (S.map (cokernel.π f)) := hs.epi_g
    have hY : S.map f ≠ 0 := fun h0 => h <|
      (isZero_of_isZero_obj S hS (hC Y) (.of_mono_eq_zero _ h0)).eq_of_src _ _
    have : IsIso (S.map f) := isIso_of_mono_of_nonzero hY
    have h0 : S.map (cokernel.π f) = 0 := by
      rw [← cancel_epi (S.map f), ← S.map_comp, cokernel.condition, S.map_zero, comp_zero]
    have : Epi f := Preadditive.epi_of_isZero_cokernel _
      (isZero_of_isZero_obj S hS (hC _) (.of_epi_eq_zero _ h0))
    exact isIso_of_mono_of_epi f

variable [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- A natural transformation between exact functors that is invertible at simple objects is
invertible at the objects of finite length. -/
theorem isIso_app_of_simple (α : S ⟶ T) (h : ∀ L : C, Simple L → IsIso (α.app L)) {X : C}
    (hX : HasFiniteLength X) : IsIso (α.app X) := by
  induction hX with
  | zero X h0 =>
    rw [(S.map_isZero h0).eq_of_src (α.app X) ((S.map_isZero h0).iso (T.map_isZero h0)).hom]
    infer_instance
  | @step X Y Z i p w hi hp hX hZ ih =>
    have hE := shortExact_of_isColimit_cokernelCofork hi hp.some
    let φ := (ShortComplex.mk i p w).mapNatTrans α
    have : IsIso φ.τ₁ := ih
    have : IsIso φ.τ₃ := h Z hZ
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ (hE.map_of_exact S) (hE.map_of_exact T)

include hC in
/-- Adjoint exact functors that preserve simple objects are equivalences. -/
theorem isEquivalence_of_adjunction (adj : T ⊣ S) (hT : ∀ L : C, Simple L → Simple (T.obj L))
    (hS : ∀ L : C, Simple L → Simple (S.obj L)) : T.IsEquivalence := by
  have := comp_preservesFiniteLimits T S
  have := comp_preservesFiniteColimits T S
  have := comp_preservesFiniteLimits S T
  have := comp_preservesFiniteColimits S T
  have (X : C) : IsIso (adj.unit.app X) :=
    isIso_app_of_simple adj.unit (fun L hL => by
      have := hT L hL
      have : Simple ((T ⋙ S).obj L) := hS _ this
      have : Simple ((𝟭 C).obj L) := hL
      refine isIso_of_hom_simple fun h => id_nonzero (T.obj L) ?_
      rw [← adj.left_triangle_components, h, T.map_zero, zero_comp]) (hC X)
  have (X : C) : IsIso (adj.counit.app X) :=
    isIso_app_of_simple adj.counit (fun L hL => by
      have := hS L hL
      have : Simple ((S ⋙ T).obj L) := hT _ this
      have : Simple ((𝟭 C).obj L) := hL
      refine isIso_of_hom_simple fun h => id_nonzero (S.obj L) ?_
      rw [← adj.right_triangle_components, h, S.map_zero, comp_zero]) (hC X)
  exact adj.toEquivalence.isEquivalence_functor

include hC in
/-- If `T` and `S` are exact with exact right adjoints and compose to the identity, then `T` is an
equivalence. -/
theorem isEquivalence_of_comp_iso_id [Finite (SimpleClass C)] (e : T ⋙ S ≅ 𝟭 C) {T' S' : C ⥤ C}
    [PreservesFiniteLimits T'] [PreservesFiniteColimits T'] (aT : T ⊣ T') (aS : S ⊣ S') :
    T.IsEquivalence :=
  isEquivalence_of_adjunction hC aT
    (simple_obj_of_comp_iso_id' hC (simple_obj_of_comp_iso_id hC e) e)
    (simple_obj_of_comp_iso_id hC (((aT.comp aS).ofNatIsoLeft e).rightAdjointUniq Adjunction.id))

end Abelian

/-- In a finite tensor category an object with a left tensor inverse acts by an equivalence. -/
theorem isEquivalence_tensorLeft_of_iso (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [IsFiniteAbelian k C] [MonoidalCategory C] [RigidCategory C]
    {x y : C} (t : x ⊗ y ≅ 𝟙_ C) : (tensorLeft y).IsEquivalence := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have lim (z : C) : PreservesFiniteLimits (tensorLeft z) :=
    have := (tensorLeftAdjunction z zᘁ).rightAdjoint_preservesLimits
    inferInstance
  have colim (z : C) : PreservesFiniteColimits (tensorLeft z) :=
    have := (tensorLeftAdjunction (ᘁz) z).leftAdjoint_preservesColimits
    inferInstance
  let e : tensorLeft y ⋙ tensorLeft x ≅ 𝟭 C :=
    (tensorLeftTensor x y).symm ≪≫ (curriedTensor C).mapIso t ≪≫ leftUnitorNatIso C
  exact isEquivalence_of_comp_iso_id (IsLocallyFinite.hasFiniteLength (k := k)) e
    (tensorLeftAdjunction (ᘁy) y) (tensorLeftAdjunction (ᘁx) x)

end TensorCat
