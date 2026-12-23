/-
The fusion graph of an object as its matrix on the Grothendieck group of a module category.
-/
import Canon.Lemmas.Checks.SemisimpleObject
import Canon.Published3.Category.GrothendieckBasis
import Canon.TensorCat.FusionGraph
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The fusion graph and the Grothendieck group

An object `X` of a monoidal category that acts on a semisimple category `M` acts on the
Grothendieck group of `M` by `[m] ↦ [X ⊙ m]` (`TensorCat.grothendieckAction`). The fusion graphs of
`X` are the matrices of this action in the basis of the classes of simple objects
(`TensorCat.isFusionGraph_iff_grothendieckAction`).
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
  MonoidalLeftAction Module

open Published3

universe w v₁ u₁ v₂ u₂ z

attribute [local instance] Abelian.hasFiniteBiproducts

variable {M : Type u₂} [Category.{v₂} M] [Abelian M] [IsSemisimple M]

variable (M) in
/-- The objects of a semisimple abelian category have finite length. -/
theorem hasFiniteLength_of_isSemisimple (m : M) : HasFiniteLength m :=
  (IsSemisimple.isSemisimpleObject m).hasFiniteLength

/-- Short exact sequences in a semisimple abelian category split. -/
theorem nonempty_splitting_of_isSemisimple {S : ShortComplex M} (hS : S.ShortExact) :
    Nonempty S.Splitting := by
  have := hS.mono_f
  obtain ⟨r, hr⟩ := (Checks.SemisimpleObject.isSplitMono
    (IsSemisimple.isSemisimpleObject S.X₂) S.f).exists_splitMono
  exact ⟨.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩

section Action

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalLeftAction C M] (X : C)
  [(actionLeft M X).Additive]

/-- The action `[m] ↦ [X ⊙ m]` of an object `X` on the Grothendieck group of a semisimple module
category. -/
def grothendieckAction : Export.GrothendieckGroup M →+ Export.GrothendieckGroup M :=
  GrothendieckClassGroup.map (actionLeft M X) fun _ hS =>
    ((nonempty_splitting_of_isSemisimple hS).some.map (actionLeft M X)).shortExact

/-- It takes the class of `m` to the class of `X ⊙ m`. -/
theorem grothendieckAction_grothendieckClass (m : M) :
    grothendieckAction X (grothendieckClass m) = grothendieckClass (X ⊙ₗ m) :=
  GrothendieckClassGroup.map_grothendieckClass _ _ m

end Action

variable (k : Type w) [Field k] [Linear k M] [∀ m m' : M, FiniteDimensional k (m ⟶ m')]

/-- In a semisimple category the dimension of the morphisms to an object is additive on short exact
sequences. -/
theorem finrank_hom_of_shortExact {S : ShortComplex M} (hS : S.ShortExact) (T : M) :
    finrank k (S.X₂ ⟶ T) = finrank k (S.X₁ ⟶ T) + finrank k (S.X₃ ⟶ T) := by
  let s := (nonempty_splitting_of_isSemisimple hS).some
  let e : (S.X₂ ⟶ T) ≃ₗ[k] (S.X₁ ⟶ T) × (S.X₃ ⟶ T) :=
    { toFun := fun f => (S.f ≫ f, s.s ≫ f)
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp
      invFun := fun p => s.r ≫ p.1 + S.g ≫ p.2
      left_inv := fun f => by
        simp only [← Category.assoc, ← Preadditive.add_comp, s.id, Category.id_comp]
      right_inv := fun p => by ext <;> simp }
  rw [e.finrank_eq, finrank_prod]

variable [IsAlgClosed k]

/-- The coordinate of the class of `m` at a class of simple objects is the multiplicity, the
dimension of the morphisms to a representative. -/
theorem repr_grothendieckClass (m : M) (a : SimpleClass M) :
    (GrothendieckGroup.basis (hasFiniteLength_of_isSemisimple M)).repr (grothendieckClass m) a =
      finrank k (m ⟶ a.out) := by
  classical
  let B := GrothendieckGroup.basis (hasFiniteLength_of_isSemisimple M)
  have hadd (S : ShortComplex M) (hS : S.ShortExact) : (finrank k (S.X₂ ⟶ a.out) : ℤ) =
      finrank k (S.X₁ ⟶ a.out) + finrank k (S.X₃ ⟶ a.out) := by
    rw [finrank_hom_of_shortExact k hS, Nat.cast_add]
  let φ : Export.GrothendieckGroup M →+ ℤ :=
    GrothendieckClassGroup.lift (fun m : M => (finrank k (m ⟶ a.out) : ℤ)) hadd
  have h : B.coord a = φ.toIntLinearMap := B.ext fun b => by
    have hb : B b = grothendieckClass b.out := Basis.mk_apply _ _ b
    have hφ : φ (grothendieckClass b.out) = finrank k (b.out ⟶ a.out) :=
      GrothendieckClassGroup.lift_grothendieckClass _ hadd b.out
    have := a.simple_out
    have := b.simple_out
    have hba : Nonempty (b.out ≅ a.out) ↔ b = a :=
      ⟨GrothendieckGroup.eq_of_nonempty_iso_out b a, fun h => h ▸ ⟨Iso.refl _⟩⟩
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, AddMonoidHom.coe_toIntLinearMap,
      hb, hφ, finrank_hom_simple_simple, ← hba]
    split_ifs <;> rfl
  exact (LinearMap.congr_fun h (grothendieckClass m)).trans
    (GrothendieckClassGroup.lift_grothendieckClass _ hadd m)

/-- **The fusion graph is the matrix on the Grothendieck group.** A table `A` is the fusion graph
of `X` on the semisimple module category `M` exactly when, for a numbering of the classes of simple
objects, it is the matrix by which `X` acts on the Grothendieck group in the basis of these
classes. -/
theorem isFusionGraph_iff_grothendieckAction {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [MonoidalLeftAction C M] (X : C) [(actionLeft M X).Additive] [(actionLeft M X).Linear k]
    {V : Type z} (A : V → V → ℕ) :
    IsFusionGraph k M X A ↔ ∃ e : V ≃ SimpleClass M, ∀ v w,
      (GrothendieckGroup.basis (hasFiniteLength_of_isSemisimple M)).repr
        (grothendieckAction X (GrothendieckGroup.basis (hasFiniteLength_of_isSemisimple M) (e v)))
        (e w) = A v w := by
  have hB (a : SimpleClass M) : GrothendieckGroup.basis (hasFiniteLength_of_isSemisimple M) a =
      grothendieckClass a.out := Basis.mk_apply _ _ a
  simp only [hB, grothendieckAction_grothendieckClass, repr_grothendieckClass k, Nat.cast_inj]
  constructor
  · rintro ⟨-, -, -, L, hL, hinj, hex, -, hA⟩
    have hbij : Function.Bijective fun v => SimpleClass.mk (L v) :=
      ⟨fun v w h => hinj v w (Quotient.exact h), fun a => by
        obtain ⟨v, ⟨i⟩⟩ := hex a.out a.simple_out
        have := a.simple_out
        exact ⟨v, (GrothendieckGroup.mk_eq_mk i.symm).trans (GrothendieckGroup.mk_out a)⟩⟩
    refine ⟨.ofBijective _ hbij, fun v w => ?_⟩
    obtain ⟨i⟩ := GrothendieckGroup.nonempty_iso_out (L v)
    obtain ⟨j⟩ := GrothendieckGroup.nonempty_iso_out (L w)
    rw [← hA]
    exact (Linear.homCongr k ((actionLeft M X).mapIso i) j).finrank_eq.symm
  · rintro ⟨e, he⟩
    have hs v : Simple (e v).out := (e v).simple_out
    have hinj v w (h : Nonempty ((e v).out ≅ (e w).out)) : v = w :=
      e.injective (GrothendieckGroup.eq_of_nonempty_iso_out _ _ h)
    refine ⟨inferInstance, inferInstance, inferInstance, fun v => (e v).out, hs, hinj,
      fun m _ => ⟨e.symm (.mk m), ?_⟩, ⟨fun v w hvw => ?_, fun v => ?_⟩, he⟩
    · beta_reduce
      rw [e.apply_symm_apply]
      exact GrothendieckGroup.nonempty_iso_out m
    · exact finrank_zero_iff.1 (finrank_hom_simple_simple_eq_zero_of_not_iso k fun i =>
        hvw (hinj v w ⟨i⟩))
    · exact finrank_endomorphism_simple_eq_one k _

end TensorCat
