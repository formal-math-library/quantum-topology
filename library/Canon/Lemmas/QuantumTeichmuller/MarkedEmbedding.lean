/-
Lemmas on the modular groupoid: the classes of pairs of marked embeddings and their algebra.
-/
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid

/-!
# Classes of pairs of embeddings in the modular groupoid

The morphisms of the modular groupoid are the classes `|e, e'|` of pairs of marked embeddings under
the diagonal action of the mapping class group.  This file gives the rules for computing with them,
and with the classes of pairs of ideal triangulations, the images of the embeddings.

## Main results

* `FareySet.mappingClass_eq_iff`: two symmetries of the Farey set are lifts of one mapping class
  exactly when they differ by an element of the fundamental group.
* `FareySet.MarkedEmbedding.hom_eq_hom_iff`, `hom_self`, `hom_comp_hom`, `inv_hom`: two pairs of
  embeddings have the same class exactly when a mapping class carries one to the other, and
  `|e, e| = 𝟙`, `|e, e'| ≫ |e', e''| = |e, e''|`, `|e, e'|⁻¹ = |e', e|`.
* `FareySet.MarkedEmbedding.autEquiv`: the automorphisms of an object of the modular groupoid form
  the mapping class group.
* `FareySet.IdealTriangulation.exists_isModularHom`, `exists_forall_isModularHom`: every pair of
  triangulations has a class, and the classes can be chosen to compose.
* `FareySet.IdealTriangulation.IsModularHom.comp`, `IsModularHom.inv`,
  `IsModularHom.iff_exists_smul`: composites and inverses of classes, and the pairs in a class.
* `FareySet.IdealTriangulation.IsModularHom.unique`: when the mapping classes act freely on the
  triangulations, a pair has one class only.
-/

open CategoryTheory

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Two symmetries of the Farey set are lifts of the same mapping class exactly when they differ by
an element of the fundamental group. -/
theorem mappingClass_eq_iff {φ ψ : orderNormalizer G C} :
    (φ : MappingClassGroup G C) = ψ ↔
      ∃ g : G, ∀ x : C, (φ : Equiv.Perm C) x = g • (ψ : Equiv.Perm C) x := by
  refine QuotientGroup.eq_iff_div_mem.trans (mem_deckSymmetries.trans (exists_congr fun g => ?_))
  have h : ∀ x : C, ((φ / ψ : orderNormalizer G C) : Equiv.Perm C) x =
      (φ : Equiv.Perm C) ((ψ : Equiv.Perm C).symm x) := fun x => by
    rw [div_eq_mul_inv]
    rfl
  refine ⟨fun hg x => ?_, fun hg x => ?_⟩
  · rw [← hg, h, Equiv.symm_apply_apply]
  · rw [h, hg, Equiv.apply_symm_apply]

/-! ### The classes of pairs of marked embeddings -/

namespace MarkedEmbedding

variable {a b c : modularGroupoid G p cusp ι}

/-- The image of a marked embedding has the combinatorial type of the graph. -/
theorem modularClass_image (e : MarkedEmbedding a) : e.image.modularClass = a := by
  obtain ⟨T, φ, h⟩ := e
  induction φ using QuotientGroup.induction_on with
  | _ φ =>
    obtain rfl : φ • ModularClass.graph a = T := h
    exact (IdealTriangulation.modularClass_smul φ _).trans (Quotient.out_eq' a)

/-- Every ideal triangulation is the image of a marked embedding of the graph of its type. -/
theorem exists_image_eq {T : IdealTriangulation G p cusp ι} (h : T.modularClass = a) :
    ∃ e : MarkedEmbedding a, e.image = T := by
  obtain ⟨φ, hφ⟩ := IdealTriangulation.modularClass_eq_iff.1 ((Quotient.out_eq' a).trans h.symm)
  exact ⟨⟨T, φ, hφ⟩, rfl⟩

/-- The image of the composite of a marked embedding with a mapping class. -/
theorem image_smul (φ : orderNormalizer G C) (e : MarkedEmbedding a) :
    ((φ : MappingClassGroup G C) • e).image = φ • e.image :=
  rfl

/-- Two pairs of marked embeddings have the same class exactly when a mapping class carries the
first to the second. -/
theorem hom_eq_hom_iff {e e₁ : MarkedEmbedding a} {e' e₁' : MarkedEmbedding b} :
    e.hom e' = e₁.hom e₁' ↔ ∃ φ : MappingClassGroup G C, φ • e = e₁ ∧ φ • e' = e₁' := by
  constructor
  · intro h
    have h1 : (e₁, e₁') ∈ MulAction.orbit (MappingClassGroup G C) (e, e') := by
      rw [show MulAction.orbit (MappingClassGroup G C) (e, e') = _ from congrArg Subtype.val h]
      exact MulAction.mem_orbit_self _
    obtain ⟨φ, hφ⟩ := h1
    exact ⟨φ, Prod.mk.inj hφ⟩
  · rintro ⟨φ, rfl, rfl⟩
    exact Subtype.ext (MulAction.orbit_eq_iff.2 ⟨φ⁻¹, inv_smul_smul φ (e, e')⟩)

/-- A mapping class carries a pair of marked embeddings to a pair with the same class. -/
theorem smul_hom_smul (φ : MappingClassGroup G C) (e : MarkedEmbedding a)
    (e' : MarkedEmbedding b) : (φ • e).hom (φ • e') = e.hom e' :=
  (hom_eq_hom_iff.2 ⟨φ, rfl, rfl⟩).symm

/-- The class of the pair `(e, e)` is the identity. -/
theorem hom_self (e : MarkedEmbedding a) : e.hom e = 𝟙 a :=
  ModularHom.eq_of_mem (q := (e, e)) (MulAction.mem_orbit_self _) rfl

/-- The class of `(e, e')` followed by the class of `(e', e'')` is the class of `(e, e'')`. -/
theorem hom_comp_hom (e : MarkedEmbedding a) (e' : MarkedEmbedding b) (e'' : MarkedEmbedding c) :
    e.hom e' ≫ e'.hom e'' = e.hom e'' :=
  ModularHom.eq_of_mem (q := (e, e''))
    ⟨e', MulAction.mem_orbit_self _, MulAction.mem_orbit_self _⟩ (MulAction.mem_orbit_self _)

/-- The inverse of the class of `(e, e')` is the class of `(e', e)`. -/
theorem inv_hom (e : MarkedEmbedding a) (e' : MarkedEmbedding b) :
    Groupoid.inv (e.hom e') = e'.hom e :=
  ModularHom.eq_of_mem (q := (e', e)) (MulAction.mem_orbit_self (e, e'))
    (MulAction.mem_orbit_self _)

/-- Every morphism is the class of a pair with a given first embedding. -/
theorem exists_eq_hom (e : MarkedEmbedding a) (f : a ⟶ b) :
    ∃ e' : MarkedEmbedding b, f = e.hom e' := by
  obtain ⟨e', h⟩ := ModularHom.exists_mem f e
  exact ⟨e', ModularHom.eq_of_mem h (MulAction.mem_orbit_self _)⟩

/-- The class of `(e, φ • e)` followed by the class of `(e, ψ • e)` is the class of
`(e, (φ * ψ) • e)`: composition of automorphisms is multiplication of mapping classes. -/
theorem hom_smul_comp_hom_smul (e : MarkedEmbedding a) (φ ψ : MappingClassGroup G C) :
    e.hom (φ • e) ≫ e.hom (ψ • e) = e.hom ((φ * ψ) • e) := by
  rw [← smul_hom_smul φ e (ψ • e), hom_comp_hom, mul_smul]

/-- Different mapping classes give different automorphisms. -/
theorem hom_smul_injective (e : MarkedEmbedding a) :
    Function.Injective fun φ : MappingClassGroup G C => e.hom (φ • e) := by
  intro φ ψ h
  obtain ⟨χ, h1, h2⟩ := hom_eq_hom_iff.1 h
  obtain rfl : χ = 1 := smul_left_injective (h1.trans (one_smul _ e).symm)
  exact smul_left_injective ((one_smul _ _).symm.trans h2)

/-- **The automorphisms of an object of the modular groupoid form the mapping class group.**  For
a marked embedding `e` of the graph, the mapping class `φ` corresponds to the class of the pair
`(φ • e, e)`. -/
noncomputable def autEquiv (e : MarkedEmbedding a) : MappingClassGroup G C ≃* Aut a :=
  MulEquiv.ofBijective
    (⟨⟨fun φ => ⟨(φ • e).hom e, e.hom (φ • e),
        ((φ • e).hom_comp_hom e (φ • e)).trans (φ • e).hom_self,
        (e.hom_comp_hom (φ • e) e).trans e.hom_self⟩,
      Iso.ext_inv ((congrArg e.hom (one_smul _ e)).trans e.hom_self)⟩,
      fun φ ψ => Iso.ext_inv (e.hom_smul_comp_hom_smul φ ψ).symm⟩ :
      MappingClassGroup G C →* Aut a)
    ⟨fun _ _ h => e.hom_smul_injective (congrArg Iso.inv h), fun f => by
      obtain ⟨e', h⟩ := e.exists_eq_hom f.inv
      obtain ⟨φ, rfl⟩ := e.exists_smul_eq e'
      exact ⟨φ, Iso.ext_inv h.symm⟩⟩

end MarkedEmbedding

/-! ### The classes of pairs of triangulations -/

namespace IdealTriangulation

variable {T T' T'' T₁ T₁' : IdealTriangulation G p cusp ι} {a b c : modularGroupoid G p cusp ι}

/-- A class of a pair is a morphism from the type of the first triangulation to the type of the
second. -/
theorem IsModularHom.modularClass_eq {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    T.modularClass = a ∧ T'.modularClass = b := by
  obtain ⟨e, e', rfl, rfl, -⟩ := hf
  exact ⟨e.modularClass_image, e'.modularClass_image⟩

/-- Any pair of triangulations has a class between any two objects that are the types of the two
triangulations. -/
theorem exists_isModularHom_of_modularClass_eq (ha : T.modularClass = a)
    (hb : T'.modularClass = b) : ∃ f : a ⟶ b, T.IsModularHom T' f := by
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq ha
  obtain ⟨e', he'⟩ := MarkedEmbedding.exists_image_eq hb
  exact ⟨e.hom e', e, e', he, he', rfl⟩

/-- Any pair of triangulations has a class, a morphism from the type of the first to the type of
the second. -/
theorem exists_isModularHom (T T' : IdealTriangulation G p cusp ι) :
    ∃ f : T.modularClass ⟶ T'.modularClass, T.IsModularHom T' f :=
  exists_isModularHom_of_modularClass_eq rfl rfl

/-- A morphism relates every triangulation of the type of its source to some triangulation. -/
theorem exists_isModularHom_right (f : a ⟶ b) (h : T.modularClass = a) :
    ∃ T' : IdealTriangulation G p cusp ι, T.IsModularHom T' f := by
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq h
  obtain ⟨e', rfl⟩ := e.exists_eq_hom f
  exact ⟨e'.image, e, e', he, rfl, rfl⟩

/-- Every morphism of the modular groupoid is a class of a pair of triangulations. -/
theorem exists_isModularHom_of_hom (f : a ⟶ b) :
    ∃ T T' : IdealTriangulation G p cusp ι, T.IsModularHom T' f := by
  obtain ⟨T, hT⟩ := exists_modularClass_eq a
  exact ⟨T, exists_isModularHom_right f hT⟩

/-- The identity of the type of `T` is a class of the pair `(T, T)`. -/
theorem isModularHom_id (T : IdealTriangulation G p cusp ι) :
    T.IsModularHom T (𝟙 T.modularClass) := by
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  exact ⟨e, e, he, he, e.hom_self.symm⟩

/-- A symmetry carries a pair to a pair with the same class. -/
theorem IsModularHom.smul {f : a ⟶ b} (hf : T.IsModularHom T' f) (φ : orderNormalizer G C) :
    (φ • T).IsModularHom (φ • T') f := by
  obtain ⟨e, e', rfl, rfl, rfl⟩ := hf
  exact ⟨(φ : MappingClassGroup G C) • e, (φ : MappingClassGroup G C) • e', rfl, rfl,
    (MarkedEmbedding.smul_hom_smul _ e e').symm⟩

/-- The pairs with the same class as `(T, T')` are the translates of `(T, T')` by the
symmetries. -/
theorem IsModularHom.iff_exists_smul {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    T₁.IsModularHom T₁' f ↔ ∃ φ : orderNormalizer G C, φ • T = T₁ ∧ φ • T' = T₁' := by
  constructor
  · rintro ⟨e₁, e₁', rfl, rfl, h⟩
    obtain ⟨e, e', rfl, rfl, rfl⟩ := hf
    obtain ⟨φ, rfl, rfl⟩ := MarkedEmbedding.hom_eq_hom_iff.1 h
    induction φ using QuotientGroup.induction_on with
    | _ φ => exact ⟨φ, rfl, rfl⟩
  · rintro ⟨φ, rfl, rfl⟩
    exact hf.smul φ

/-- A morphism relates a triangulation to at most one triangulation. -/
theorem IsModularHom.eq_right {f : a ⟶ b} (hf : T.IsModularHom T' f)
    (hf' : T.IsModularHom T'' f) : T' = T'' := by
  obtain ⟨φ, h, rfl⟩ := hf.iff_exists_smul.1 hf'
  exact ((smul_eq_iff_smul_eq T T' φ).1 h).symm

/-- A pair with an identity for a class consists of one triangulation taken twice. -/
theorem IsModularHom.eq_of_id (hf : T.IsModularHom T' (𝟙 a)) : T = T' := by
  obtain ⟨rfl, -⟩ := hf.modularClass_eq
  exact (isModularHom_id T).eq_right hf

/-- A class of `(T, T')` followed by a class of `(T', T'')` is a class of `(T, T'')`. -/
theorem IsModularHom.comp {f : a ⟶ b} {g : b ⟶ c} (hf : T.IsModularHom T' f)
    (hg : T'.IsModularHom T'' g) : T.IsModularHom T'' (f ≫ g) := by
  obtain ⟨e, e', rfl, rfl, rfl⟩ := hf
  obtain ⟨e'', rfl⟩ := e'.exists_eq_hom g
  refine ⟨e, e'', rfl, ?_, MarkedEmbedding.hom_comp_hom e e' e''⟩
  exact IsModularHom.eq_right ⟨e', e'', rfl, rfl, rfl⟩ hg

/-- The inverse of a class of `(T, T')` is a class of `(T', T)`. -/
theorem IsModularHom.inv {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    T'.IsModularHom T (Groupoid.inv f) := by
  obtain ⟨e, e', he, he', rfl⟩ := hf
  exact ⟨e', e, he', he, MarkedEmbedding.inv_hom e e'⟩

/-- Classes of all pairs of triangulations can be chosen so that `|T, T| = 𝟙` and
`|T, T'| ≫ |T', T''| = |T, T''|`: take the classes of one marked embedding with each image. -/
theorem exists_forall_isModularHom :
    ∃ F : ∀ T T' : IdealTriangulation G p cusp ι, T.modularClass ⟶ T'.modularClass,
      (∀ T T' : IdealTriangulation G p cusp ι, T.IsModularHom T' (F T T')) ∧
        (∀ T : IdealTriangulation G p cusp ι, F T T = 𝟙 T.modularClass) ∧
        ∀ T T' T'' : IdealTriangulation G p cusp ι, F T T' ≫ F T' T'' = F T T'' := by
  choose e he using fun T : IdealTriangulation G p cusp ι =>
    MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  exact ⟨fun T T' => (e T).hom (e T'), fun T T' => ⟨e T, e T', he T, he T', rfl⟩,
    fun T => (e T).hom_self, fun T T' T'' => (e T).hom_comp_hom (e T') (e T'')⟩

/-- When only the lifts of the trivial mapping class fix `T`, a pair `(T, T')` has at most one class
between two given objects. -/
theorem IsModularHom.unique (hT : ∀ φ : orderNormalizer G C, φ • T = T → φ ∈ deckSymmetries G C)
    {f f' : a ⟶ b} (hf : T.IsModularHom T' f) (hf' : T.IsModularHom T' f') : f = f' := by
  obtain ⟨e, e', rfl, rfl, rfl⟩ := hf
  obtain ⟨e'', rfl⟩ := e.exists_eq_hom f'
  obtain ⟨φ, rfl⟩ := e'.exists_smul_eq e''
  induction φ using QuotientGroup.induction_on with
  | _ φ =>
    have h : φ • e'.image = e'.image := IsModularHom.eq_right ⟨e, _, rfl, rfl, rfl⟩ hf'
    have h' := hT φ ((smul_eq_iff_smul_eq _ _ φ).1 h)
    rw [(QuotientGroup.eq_one_iff φ).2 h', one_smul]

/-- Every endomorphism of the type of `T` is a class of a pair `(T, φ • T)`. -/
theorem exists_isModularHom_smul_of_end (f : T.modularClass ⟶ T.modularClass) :
    ∃ φ : orderNormalizer G C, T.IsModularHom (φ • T) f := by
  obtain ⟨T', hT'⟩ := exists_isModularHom_right f (T := T) rfl
  obtain ⟨φ, rfl⟩ := modularClass_eq_iff.mp hT'.modularClass_eq.2.symm
  exact ⟨φ, hT'⟩

/-- Every pair `(T, φ • T)` has a class that is an endomorphism of the type of `T`. -/
theorem exists_isModularHom_smul_end (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    ∃ f : T.modularClass ⟶ T.modularClass, T.IsModularHom (φ • T) f :=
  exists_isModularHom_of_modularClass_eq rfl (modularClass_smul φ T)

/-- A class of `(T, φ • T)` followed by a class of `(T, ψ • T)` is a class of `(T, (φ * ψ) • T)`:
composition of automorphisms of an object is multiplication of mapping classes. -/
theorem IsModularHom.smul_comp {f g : T.modularClass ⟶ T.modularClass}
    {φ ψ : orderNormalizer G C} (hf : T.IsModularHom (φ • T) f) (hg : T.IsModularHom (ψ • T) g) :
    T.IsModularHom ((φ * ψ) • T) (f ≫ g) := by
  rw [mul_smul]
  exact hf.comp (hg.smul φ)

end IdealTriangulation

end FareySet
