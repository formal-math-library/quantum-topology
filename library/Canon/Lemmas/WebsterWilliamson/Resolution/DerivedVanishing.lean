import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.EffaceableExt
import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.Lemmas.CategoryTheory.Abelian.ExtExactFunctor
import Canon.Lemmas.StatementNotions.EtaleCohomology.DirectImageExt

/-!
# Derived functors of the right adjoint of an exact functor

Let `F` be right adjoint to an exact functor `E`, such as the direct and the inverse image for a map
of spaces. If `E` is surjective on the extensions of `V` by enough objects in a positive degree,
then the derived functor of `F` in this degree vanishes at `E V`.

## Main results

* `WebsterWilliamson.Resolution.exists_mapExactFunctor_eq`: a criterion for surjectivity.
* `WebsterWilliamson.Resolution.isIso_unit_app`: the unit of the adjunction.
* `WebsterWilliamson.Resolution.isZero_derivedFunctor_map`: the derived functors.
-/

open CategoryTheory Limits DerivedCategory Abelian ComplementaryLemmas.CohomologicalFunctor
  StatementNotions.EtaleCohomology

universe w w'

namespace WebsterWilliamson.Resolution

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {E : A ⥤ B}

section Classes

variable [HasExt.{w} A] [HasExt.{w'} B] [EnoughInjectives A] [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E]

/-- An exact functor is surjective on the extensions of `V` by `T`, if those of `V` by `T'` come
from `T` and are the extensions of the image of `V` by the image of `T`. -/
theorem exists_mapExactFunctor_eq {T T' V : A} {g : T' ⟶ T} {P : B} {t : P ⟶ E.obj T'}
    (hg : IsIso (t ≫ E.map g)) (ht : ∀ M : A, Function.Bijective fun f : T' ⟶ M ↦ t ≫ E.map f)
    (hI : ∀ (I : A) [Injective I] (n : ℕ) (x : Ext P (E.obj I) (n + 1)), x = 0) {n : ℕ}
    (hV : ∀ x : Ext T' V n, ∃ y, (Ext.mk₀ g).comp y (zero_add n) = x)
    (x : Ext (E.obj T) (E.obj V) n) : ∃ y : Ext T V n, y.mapExactFunctor E = x := by
  let s := t ≫ E.map g
  obtain ⟨z, hz⟩ := (bijective_precomp_mapExtAddHom E ht hI V n).2 ((Ext.mk₀ s).comp x (zero_add n))
  obtain ⟨y, rfl⟩ := hV z
  refine ⟨y, ?_⟩
  have h : (Ext.mk₀ s).comp (y.mapExactFunctor E) (zero_add n) =
      (Ext.mk₀ s).comp x (zero_add n) := by
    refine Eq.trans ?_ hz
    simp [s, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have := congrArg ((Ext.mk₀ (inv s)).comp · (zero_add n)) h
  simpa using this

end Classes

section Derived

variable {F : B ⥤ A} (adj : E ⊣ F) {G : ObjectProperty A} (hG : G.IsSeparating)

include adj hG

omit [Abelian B] in
/-- The unit of an adjunction is an isomorphism at `V`, if the left adjoint is bijective on the maps
from enough objects to `V`. -/
theorem isIso_unit_app {V : A} (h : ∀ T, G T → Function.Bijective fun f : T ⟶ V ↦ E.map f) :
    IsIso (adj.unit.app V) := by
  refine hG.isDetecting _ fun T hT f ↦ ?_
  have key (g : T ⟶ V) : g ≫ adj.unit.app V = adj.homEquiv _ _ (E.map g) :=
    (adj.unit.naturality g).trans (adj.homEquiv_unit _ _ _).symm
  obtain ⟨g, hg, hg'⟩ := (h T hT).existsUnique ((adj.homEquiv _ _).symm f)
  exact ⟨g, (key g).trans ((adj.homEquiv _ _).eq_symm_apply.1 hg), fun g' h' ↦
    hg' g' ((adj.homEquiv _ _).eq_symm_apply.2 ((key g').symm.trans h'))⟩

variable [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives B]
  [F.Additive] [PreservesFiniteLimits F]

/-- A derived functor of a right adjoint vanishes at `M`, if the extensions of `M` in its degree by
the values of the left adjoint vanish locally. -/
theorem isZero_derivedFunctor_of_forall_exists {n : ℕ} {M : B}
    (h : ∀ T, G T → ∀ x : Ext (E.obj T) M (n + 1), ∃ (T' : A) (p : T' ⟶ T), Epi p ∧
      (Ext.mk₀ (E.map p)).comp x (zero_add _) = 0) :
    IsZero ((derivedFunctor F (n + 1 : ℕ)).obj M) := by
  induction n using Nat.strong_induction_on generalizing M with | _ n ih
  let I : InjectivePresentation M := Classical.arbitrary _
  let S := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective S.X₂ := I.injective
  have hT := derivedTriangle_distinguished F hS
  refine (HomologySequence.exact₁ _ hT n (n + 1 : ℕ) rfl).isZero_of_both_zeros ?_
    ((F.isZero_homology_of_injective S.X₂ (j := (n + 1 : ℕ)) (by omega)).eq_of_tgt _ _)
  have key {T : A} (hT : G T) (x : Ext (E.obj T) S.X₃ n) : ∃ (T' : A) (p : T' ⟶ T), Epi p ∧
      ∃ y : Ext (E.obj T') S.X₂ n,
        y.comp (.mk₀ S.g) (add_zero n) = (Ext.mk₀ (E.map p)).comp x (zero_add n) := by
    obtain ⟨T', p, hp, h⟩ := h T hT (x.comp hS.extClass rfl)
    refine ⟨T', p, hp, Ext.covariant_sequence_exact₃ _ hS _ rfl ?_⟩
    rwa [Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)]
  obtain _ | n := n
  · have : Epi (F.map S.g) := epi_of_isSeparating hG _ fun T hT f ↦ by
      obtain ⟨T', p, hp, y, hy⟩ := key hT (.mk₀ ((adj.homEquiv _ _).symm f))
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀] at hy
      refine ⟨T', p, adj.homEquiv _ _ y, hp, ?_⟩
      rw [← adj.homEquiv_naturality_right, (Ext.mk₀_bijective _ _).1 hy,
        adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
    have : Epi ((derivedFunctor F 0).map S.g) := by
      rw [← NatIso.naturality_2 (derivedFunctorZeroIso F) S.g]
      infer_instance
    exact (HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 (0 + 1 : ℕ) rfl).1 this
  · refine (ih n n.lt_succ_self fun T hT x ↦ ?_).eq_of_src _ _
    obtain ⟨T', p, hp, y, hy⟩ := key hT x
    exact ⟨T', p, hp, by rw [← hy, y.eq_zero_of_injective, Ext.zero_comp]⟩

variable [HasExt.{w} A] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- A derived functor of a right adjoint of an exact functor vanishes at the image of `V`, if the
exact functor is surjective on the extensions of `V` in this degree by enough objects. -/
theorem isZero_derivedFunctor_map {n : ℕ} {V : A} (h : ∀ T, G T →
    Function.Surjective fun x : Ext T V (n + 1) ↦ x.mapExactFunctor E) :
    IsZero ((derivedFunctor F (n + 1 : ℕ)).obj (E.obj V)) := by
  refine isZero_derivedFunctor_of_forall_exists adj hG fun T hT x ↦ ?_
  obtain ⟨y, rfl⟩ := h T hT x
  obtain ⟨T', p, hp, hy⟩ := FurtherTheory.exists_epi_comp_eq_zero y
  refine ⟨T', p, hp, ?_⟩
  have := congrArg (Ext.mapExactFunctor E) hy
  simpa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using this

end Derived

end WebsterWilliamson.Resolution
