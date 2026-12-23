/-
Ring isomorphisms of Grothendieck rings that match the classes of simple objects: they form an
equivalence relation, are induced by tensor equivalences, and preserve the largest eigenvalues
of the classes of simple objects.
-/
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Functor
import Canon.RingTheory.FrobeniusPerronDim

/-!
# Ring isomorphisms of Grothendieck rings matching the simple classes

Two monoidal categories are Grothendieck equivalent when there is a ring isomorphism between
their Grothendieck rings that maps the classes of simple objects of the first onto those of
the second.  The lemmas of this file are stated for such isomorphisms directly.

* `ZPlusRingB.perronEigenvalue_ringEquiv`: a ring isomorphism preserves the largest non-negative
  eigenvalue of left multiplication by an element.
* `TensorCat.GrothendieckRing.exists_ringEquiv_refl`, `exists_ringEquiv_symm`,
  `exists_ringEquiv_trans`: the relation is an equivalence relation.
* `TensorCat.GrothendieckRing.exists_ringEquiv_of_isEquivalence`: a monoidal equivalence of
  categories that preserves zero morphisms induces such an isomorphism; in particular tensor
  equivalent categories have one (`TensorCat.IsTensorEquivalent.exists_ringEquiv`).
* `TensorCat.GrothendieckRing.exists_simple_perronEigenvalue_eq`: under such an isomorphism the
  classes of simple objects have the same largest eigenvalues.
-/

open TensorProduct

namespace ZPlusRingB

/-- A ring isomorphism carries eigenvalues of left multiplication by `x`, on the real span of
the ring, to eigenvalues of left multiplication by the image of `x`. -/
theorem hasEigenvalue_baseChange_mul_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (x : A) (r : ℝ) :
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A x).baseChange ℝ) r →
      Module.End.HasEigenvalue ((LinearMap.mul ℤ B (e x)).baseChange ℝ) r := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  let E : A →ₗ[ℤ] B := e.toAddMonoidHom.toIntLinearMap
  let E' : B →ₗ[ℤ] A := e.symm.toAddMonoidHom.toIntLinearMap
  have hconj : (E.baseChange ℝ) ∘ₗ ((LinearMap.mul ℤ A x).baseChange ℝ) =
      ((LinearMap.mul ℤ B (e x)).baseChange ℝ) ∘ₗ (E.baseChange ℝ) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    ext a
    simp [E]
  have hinv : (E'.baseChange ℝ) ∘ₗ (E.baseChange ℝ) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    have : E' ∘ₗ E = LinearMap.id := by
      ext a
      simp [E, E']
    rw [this, LinearMap.baseChange_id]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := E.baseChange ℝ v) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have h1 := congrArg (fun f => f v) hconj
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, Module.End.mem_eigenspace_iff.mp hv.1, map_smul]
  · intro h0
    have h2 := congrArg (fun f => f v) hinv
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [h0, map_zero] at h2
    exact hv.2 h2.symm

/-- A ring isomorphism preserves the largest non-negative real eigenvalue of left
multiplication by an element. -/
theorem perronEigenvalue_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) (x : A) :
    perronEigenvalue (e x) = perronEigenvalue x := by
  unfold perronEigenvalue
  congr 1
  ext r
  refine and_congr_right fun _ => ⟨fun h => ?_, hasEigenvalue_baseChange_mul_ringEquiv e x r⟩
  have := hasEigenvalue_baseChange_mul_ringEquiv e.symm (e x) r h
  rwa [RingEquiv.symm_apply_apply] at this

end ZPlusRingB

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace GrothendieckRing

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E] [MonoidalCategory E]

variable (C) in
/-- The identity of the Grothendieck ring matches the classes of simple objects. -/
theorem exists_ringEquiv_refl :
    ∃ e : GrothendieckRing C ≃+* GrothendieckRing C, e '' simpleClasses C = simpleClasses C :=
  ⟨RingEquiv.refl _, Set.image_id _⟩

/-- The inverse of a ring isomorphism of Grothendieck rings that matches the classes of simple
objects matches them as well. -/
theorem exists_ringEquiv_symm
    (h : ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
      e '' simpleClasses C = simpleClasses D) :
    ∃ e : GrothendieckRing D ≃+* GrothendieckRing C, e '' simpleClasses D = simpleClasses C := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← he, ← Set.image_comp]
  have : (⇑e.symm ∘ ⇑e) = id := funext fun x => e.symm_apply_apply x
  rw [this, Set.image_id]

/-- Ring isomorphisms of Grothendieck rings that match the classes of simple objects
compose. -/
theorem exists_ringEquiv_trans
    (h₁ : ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
      e '' simpleClasses C = simpleClasses D)
    (h₂ : ∃ e : GrothendieckRing D ≃+* GrothendieckRing E,
      e '' simpleClasses D = simpleClasses E) :
    ∃ e : GrothendieckRing C ≃+* GrothendieckRing E, e '' simpleClasses C = simpleClasses E := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, ?_⟩
  rw [← he₂, ← he₁, ← Set.image_comp]
  rfl

/-- Under a ring isomorphism of Grothendieck rings that matches the classes of simple objects,
every class of a simple object of the first category corresponds to the class of a simple
object of the second with the same largest eigenvalue of left multiplication on the
Grothendieck ring. -/
theorem exists_simple_perronEigenvalue_eq
    (h : ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
      e '' simpleClasses C = simpleClasses D) (X : C) (hX : Simple X) :
    ∃ Y : D, Simple Y ∧ ZPlusRingB.perronEigenvalue (mk Y) = ZPlusRingB.perronEigenvalue (mk X) := by
  obtain ⟨e, he⟩ := h
  have hmem : e (mk X) ∈ simpleClasses D := by
    rw [← he]
    exact ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  obtain ⟨Y, hY, hYe⟩ := hmem
  exact ⟨Y, hY, by rw [← hYe, ZPlusRingB.perronEigenvalue_ringEquiv]⟩

/-- Two categories whose Grothendieck rings are isomorphic by an isomorphism matching the
classes of simple objects have the same number of such classes. -/
theorem ncard_simpleClasses_eq_of_exists_ringEquiv
    (h : ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
      e '' simpleClasses C = simpleClasses D) :
    (simpleClasses C).ncard = (simpleClasses D).ncard := by
  obtain ⟨e, he⟩ := h
  rw [← he, Set.ncard_image_of_injective _ e.injective]

/-- If the Grothendieck ring of one of two categories with isomorphic Grothendieck rings is
commutative, so is the other. -/
theorem mul_comm_of_exists_ringEquiv
    (h : ∃ e : GrothendieckRing C ≃+* GrothendieckRing D,
      e '' simpleClasses C = simpleClasses D)
    (hC : ∀ x y : GrothendieckRing C, x * y = y * x) (x y : GrothendieckRing D) :
    x * y = y * x := by
  obtain ⟨e, -⟩ := h
  have := congrArg e (hC (e.symm x) (e.symm y))
  simpa using this

/-- An equivalence of categories whose functor is monoidal and preserves zero morphisms
induces an isomorphism of Grothendieck rings matching the classes of simple objects. -/
theorem exists_ringEquiv_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.PreservesZeroMorphisms] :
    ∃ f : GrothendieckRing C ≃+* GrothendieckRing D, f '' simpleClasses C = simpleClasses D := by
  let _ : e.inverse.Monoidal := e.inverseMonoidal
  have : e.inverse.PreservesZeroMorphisms := inferInstance
  have hleft : ∀ x, map e.inverse (map e.functor x) = x := by
    intro x
    have : (map e.inverse).comp (map e.functor) = RingHom.id (GrothendieckRing C) :=
      ringHom_ext fun X => by
        rw [RingHom.comp_apply, map_mk, map_mk, RingHom.id_apply]
        exact mk_eq_of_iso (e.unitIso.app X).symm
    exact congrArg (fun f => f x) this
  have hright : ∀ y, map e.functor (map e.inverse y) = y := by
    intro y
    have : (map e.functor).comp (map e.inverse) = RingHom.id (GrothendieckRing D) :=
      ringHom_ext fun Y => by
        rw [RingHom.comp_apply, map_mk, map_mk, RingHom.id_apply]
        exact mk_eq_of_iso (e.counitIso.app Y)
    exact congrArg (fun f => f y) this
  refine ⟨RingEquiv.ofRingHom (map e.functor) (map e.inverse)
    (RingHom.ext hright) (RingHom.ext hleft), ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨e.functor.obj X, simple_obj e.functor X, ?_⟩
    exact map_mk e.functor X
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨mk (e.inverse.obj Y), ⟨e.inverse.obj Y, simple_obj e.inverse Y, rfl⟩, ?_⟩
    change map e.functor (mk (e.inverse.obj Y)) = _
    rw [map_mk]
    exact mk_eq_of_iso (e.counitIso.app Y)

/-- A monoidal functor that preserves zero morphisms and is an equivalence of categories
induces an isomorphism of Grothendieck rings matching the classes of simple objects. -/
theorem exists_ringEquiv_of_isEquivalence (F : C ⥤ D) [hF : F.Monoidal]
    [hz : F.PreservesZeroMorphisms] [F.IsEquivalence] :
    ∃ f : GrothendieckRing C ≃+* GrothendieckRing D, f '' simpleClasses C = simpleClasses D :=
  @exists_ringEquiv_of_equivalence C _ _ _ D _ _ _ F.asEquivalence hF hz

end GrothendieckRing

section Tensor

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- Tensor equivalent categories have isomorphic Grothendieck rings, by an isomorphism matching
the classes of simple objects. -/
theorem IsTensorEquivalent.exists_ringEquiv (h : IsTensorEquivalent k C D) :
    ∃ f : GrothendieckRing C ≃+* GrothendieckRing D,
      f '' GrothendieckRing.simpleClasses C = GrothendieckRing.simpleClasses D := by
  obtain ⟨F, hF, ⟨hadd, -, -, -, -⟩, hequiv⟩ := h
  exact GrothendieckRing.exists_ringEquiv_of_isEquivalence F

end Tensor

end TensorCat
