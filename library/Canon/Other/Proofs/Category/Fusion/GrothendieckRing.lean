import Canon.Other.Proofs.Category.BasedRing.Basic
import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing.Multiplicity
import Canon.Other.Proofs.Lemmas.Category.TensorExact

/-!
# Grothendieck rings of monoidal categories

Let `C` be an abelian monoidal category whose objects have finite length and whose tensor product
is additive and exact in each variable. The Grothendieck group of `C` is then a ring, with the
classes of simple objects as basis and `[X ⊗ Y] = [X] * [Y]`. Tensor products of semisimple and of
rigid categories are exact (`Canon.Lemmas.Category.TensorExact`). When `C` is semisimple and rigid
over an algebraically closed field this basis makes the ring a based ring
(`GrothendieckRing.isBasedRing`). Categorifications of a based ring and Grothendieck equivalence
of categories are defined at the end.

## Main definitions

* `Canon.GrothendieckRing.instRing`, `Canon.GrothendieckRing.dualClass`
* `Canon.Categorification k b`
* `Canon.GrothendieckEquivalent k C D`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u v' u'

noncomputable section

namespace Canon

namespace GrothendieckRing

section Ring

variable (k : Type w) (C : Type u) [Category.{v} C] [Abelian C]
  [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)] [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The multiplication, as a bilinear map: two basis elements go to the class of the tensor
product of representatives. -/
def mulLinear : GrothendieckRing k C →ₗ[ℤ] GrothendieckRing k C →ₗ[ℤ] GrothendieckRing k C :=
  (basis k C).constr ℤ fun s => (basis k C).constr ℤ fun t => classOf k (s.rep ⊗ t.rep)

omit [MonoidalPreadditive C] [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
theorem mulLinear_basis (s t : SimpleClass C) :
    mulLinear k C (basis k C s) (basis k C t) = classOf k (s.rep ⊗ t.rep) := by
  simp [mulLinear]

omit [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)] [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
/-- The class of the image of an extension under an exact functor. -/
theorem classOf_map_of_epi (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {X Y : C} (p : X ⟶ Y) [Epi p] :
    classOf k (F.obj X) = classOf k (F.obj Y) + classOf k (F.obj (kernel p)) := by
  rw [classOf_of_epi k (F.map p), classOf_congr k (PreservesKernel.iso F p)]

theorem classOf_tensor_eq (X Y : C) :
    classOf k (X ⊗ Y) = mulLinear k C (classOf k X) (classOf k Y) := by
  revert Y
  induction X using induction_simple_quotient with
  | zero hX =>
    intro Y
    have hXY : classOf k (_ ⊗ Y) = 0 := classOf_of_isZero k ((tensorRight Y).map_isZero hX)
    rw [hXY, classOf_of_isZero k hX, map_zero, LinearMap.zero_apply]
  | @step X S _ p _ ih =>
    intro Y
    have hS : classOf k (S ⊗ Y) = mulLinear k C (classOf k S) (classOf k Y) := by
      clear ih
      induction Y using induction_simple_quotient with
      | zero hY =>
        have hSY : classOf k (S ⊗ _) = 0 := classOf_of_isZero k ((tensorLeft S).map_isZero hY)
        rw [hSY, classOf_of_isZero k hY, map_zero]
      | @step Y T _ q _ ih =>
        rw [classOf_of_epi k q, map_add, ← ih, classOf_simple k S, classOf_simple k T,
          mulLinear_basis]
        exact (classOf_map_of_epi k C (tensorLeft S) q).trans (congrArg (· + _) (classOf_congr k
          ((SimpleClass.rep_mk S).some ⊗ᵢ (SimpleClass.rep_mk T).some).symm))
    rw [classOf_of_epi k p, map_add, LinearMap.add_apply, ← hS, ← ih]
    exact classOf_map_of_epi k C (tensorRight Y) p

theorem mulLinear_assoc (x y z : GrothendieckRing k C) :
    mulLinear k C (mulLinear k C x y) z = mulLinear k C x (mulLinear k C y z) := by
  have h₀ : ∀ s t u, mulLinear k C (mulLinear k C (basis k C s) (basis k C t)) (basis k C u) =
      mulLinear k C (basis k C s) (mulLinear k C (basis k C t) (basis k C u)) := fun s t u => by
    rw [mulLinear_basis, mulLinear_basis, ← classOf_rep k s, ← classOf_rep k u,
      ← classOf_tensor_eq, ← classOf_tensor_eq]
    exact classOf_congr k (α_ _ _ _)
  have h₁ : ∀ s t, mulLinear k C (mulLinear k C (basis k C s) (basis k C t)) z =
      mulLinear k C (basis k C s) (mulLinear k C (basis k C t) z) := fun s t => by
    have h : mulLinear k C (mulLinear k C (basis k C s) (basis k C t)) =
        (mulLinear k C (basis k C s)).comp (mulLinear k C (basis k C t)) :=
      (basis k C).ext fun u => h₀ s t u
    exact LinearMap.congr_fun h z
  have h₂ : ∀ s, mulLinear k C (mulLinear k C (basis k C s) y) z =
      mulLinear k C (basis k C s) (mulLinear k C y z) := fun s => by
    have h : ((mulLinear k C).flip z).comp (mulLinear k C (basis k C s)) =
        (mulLinear k C (basis k C s)).comp ((mulLinear k C).flip z) :=
      (basis k C).ext fun t => h₁ s t
    exact LinearMap.congr_fun h y
  have h : ((mulLinear k C).flip z).comp ((mulLinear k C).flip y) =
      (mulLinear k C).flip (mulLinear k C y z) :=
    (basis k C).ext fun s => h₂ s
  exact LinearMap.congr_fun h x

theorem mulLinear_one (x : GrothendieckRing k C) :
    mulLinear k C x (classOf k (𝟙_ C)) = x := by
  have h : (mulLinear k C).flip (classOf k (𝟙_ C)) = LinearMap.id :=
    (basis k C).ext fun s => by
      rw [LinearMap.flip_apply, LinearMap.id_apply, ← classOf_rep k s, ← classOf_tensor_eq]
      exact classOf_congr k (ρ_ _)
  exact LinearMap.congr_fun h x

theorem one_mulLinear (x : GrothendieckRing k C) :
    mulLinear k C (classOf k (𝟙_ C)) x = x := by
  have h : mulLinear k C (classOf k (𝟙_ C)) = LinearMap.id :=
    (basis k C).ext fun s => by
      rw [LinearMap.id_apply, ← classOf_rep k s, ← classOf_tensor_eq]
      exact classOf_congr k (λ_ _)
  exact LinearMap.congr_fun h x

/-- The ring structure of the Grothendieck ring, induced by the tensor product.


-/
instance instRing : Ring (GrothendieckRing k C) :=
  { instAddCommGroup k C with
    mul := fun x y => mulLinear k C x y
    one := classOf k (𝟙_ C)
    left_distrib := fun x y z => (mulLinear k C x).map_add y z
    right_distrib := fun x y z => LinearMap.map_add₂ (mulLinear k C) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (mulLinear k C) x
    mul_zero := fun x => (mulLinear k C x).map_zero
    mul_assoc := mulLinear_assoc k C
    one_mul := one_mulLinear k C
    mul_one := mulLinear_one k C }

variable {C}

theorem one_eq_classOf : (1 : GrothendieckRing k C) = classOf k (𝟙_ C) :=
  rfl

theorem classOf_tensor (X Y : C) :
    classOf k (X ⊗ Y) = classOf k X * classOf k Y :=
  classOf_tensor_eq k C X Y

theorem basis_mul_basis (s t : SimpleClass C) :
    basis k C s * basis k C t = classOf k (s.rep ⊗ t.rep) :=
  mulLinear_basis k C s t

theorem isZPlusRing : IsZPlusRing (basis k C) where
  isZPlusBasis s t u := by rw [basis_mul_basis, repr_classOf]; positivity
  repr_one_nonneg u := by rw [one_eq_classOf, repr_classOf]; positivity

end Ring

section Rigid

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [IsSemisimpleCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- In a semisimple category the dimension of the space of morphisms is symmetric. -/
theorem finrank_hom_comm (X Y : C) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  obtain ⟨m, g, hg, ⟨e'⟩⟩ := exists_iso_biproduct Y
  rw [HomFinrank.finrank_hom_congr e e', HomFinrank.finrank_hom_congr e' e,
    HomFinrank.finrank_biproduct_hom, HomFinrank.finrank_biproduct_hom]
  simp only [HomFinrank.finrank_hom_biproduct, finrank_hom_simple_simple]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact if_congr ⟨fun ⟨a⟩ => ⟨a.symm⟩, fun ⟨a⟩ => ⟨a.symm⟩⟩ rfl rfl

/-- An object with scalar endomorphisms only is simple. -/
theorem simple_of_finrank_end_eq_one {X : C} (h : Module.finrank k (X ⟶ X) = 1) :
    Simple X := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  rw [HomFinrank.finrank_hom_congr e e, HomFinrank.finrank_biproduct_hom] at h
  simp only [HomFinrank.finrank_hom_biproduct, finrank_hom_simple_simple] at h
  have hn : n ≤ 1 := by
    rw [← h]
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => le_trans (le_of_eq (if_pos ⟨Iso.refl _⟩).symm)
          (Finset.single_le_sum (f := fun j => if Nonempty (f i ≅ f j) then 1 else 0)
            (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
  interval_cases n
  · simp at h
  · exact Simple.of_iso (e ≪≫ biproductUniqueIso f)

variable [MonoidalCategory C]

omit [Linear k C] [Field k] [IsAlgClosed k] [∀ X Y : C, Module.Finite k (X ⟶ Y)] in
/-- The unit object is multiplicity free. -/
theorem multiplicity_unit_le_one (s : SimpleClass C) : multiplicity k (𝟙_ C) s ≤ 1 := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct (𝟙_ C)
  rw [multiplicity_eq_card k e, Finset.card_le_one]
  intro i hi j hj
  rw [Finset.mem_filter] at hi hj
  by_contra hij
  obtain ⟨a⟩ := SimpleClass.mk_eq_mk_iff.mp (hi.2.trans hj.2.symm)
  have hc := HomFinrank.unit_end_comm (e.hom ≫ (biproduct.π f i ≫ biproduct.ι f i) ≫ e.inv)
    (e.hom ≫ (biproduct.π f i ≫ a.hom ≫ biproduct.ι f j) ≫ e.inv)
  have hc' := congr(biproduct.ι f i ≫ e.inv ≫ $hc ≫ e.hom ≫ biproduct.π f j)
  simp [biproduct.ι_π_ne_assoc _ (Ne.symm hij)] at hc'
  exact id_nonzero (f i) (by rw [← a.hom_inv_id, hc', zero_comp])

variable [MonoidalPreadditive C]

/-- The functional `τ` of the Grothendieck ring sends the class of `Z` to the dimension of the
space of morphisms from the unit object to `Z`. -/
theorem unitTrace_classOf (Z : C) :
    unitTrace (basis k C) (classOf k Z) = Module.finrank k (𝟙_ C ⟶ Z) := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct Z
  rw [classOf_congr k e, classOf_biproduct, map_sum,
    HomFinrank.finrank_hom_congr (Iso.refl _) e, HomFinrank.finrank_hom_biproduct, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [classOf_simple, unitTrace_apply, one_eq_classOf, repr_classOf, finrank_hom_comm,
    HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (f i)).some.symm (Iso.refl _)]
  rw [← multiplicity_eq_finrank_hom]
  have := multiplicity_unit_le_one k (SimpleClass.mk (f i))
  split_ifs <;> omega

variable [MonoidalLinear k C] [RightRigidCategory C]

include k in
theorem simple_rightDual (X : C) [Simple X] : Simple (Xᘁ) := by
  refine simple_of_finrank_end_eq_one k ?_
  rw [HomFinrank.finrank_hom_dual X (Xᘁ) X (Xᘁ), finrank_endomorphism_simple_eq_one]

/-- The involution `s ↦ s*` on classes of simple objects: the class of the dual of a simple
object.


-/
def dualClass (s : SimpleClass C) : SimpleClass C :=
  haveI := simple_rightDual k s.rep
  SimpleClass.mk (s.repᘁ)

theorem dualClass_eq_iff (s t : SimpleClass C) :
    dualClass k s = t ↔ Nonempty (s.repᘁ ≅ t.rep) := by
  have := simple_rightDual k s.rep
  conv_lhs => rw [← SimpleClass.mk_rep t]
  exact SimpleClass.mk_eq_mk_iff

open scoped Classical in
theorem finrank_hom_unit_rep_tensor_rep (s t : SimpleClass C) :
    Module.finrank k (𝟙_ C ⟶ s.rep ⊗ t.rep) = if dualClass k s = t then 1 else 0 := by
  have := simple_rightDual k s.rep
  rw [HomFinrank.finrank_hom_unit_tensor s.rep (s.repᘁ) t.rep, finrank_hom_simple_simple]
  exact if_congr (dualClass_eq_iff k s t).symm rfl rfl

theorem dualClass_eq_comm (s t : SimpleClass C) : dualClass k s = t ↔ dualClass k t = s := by
  classical
  have key : ∀ s t : SimpleClass C, dualClass k s = t → dualClass k t = s := by
    intro s t h
    have := simple_rightDual k s.rep
    have h1 := finrank_hom_unit_rep_tensor_rep k t s
    rw [finrank_hom_comm, HomFinrank.finrank_hom_tensor_unit s.rep (s.repᘁ) t.rep,
      (finrank_hom_simple_simple_eq_one_iff k t.rep (s.repᘁ)).mpr
        ((dualClass_eq_iff k s t).mp h |>.map Iso.symm)] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact one_ne_zero h1
  exact ⟨key s t, key t s⟩

theorem dualClass_dualClass (s : SimpleClass C) : dualClass k (dualClass k s) = s :=
  (dualClass_eq_comm k s _).mp rfl

theorem multiplicity_of_exactPairing (X X' : C) [ExactPairing X X'] (s : SimpleClass C) :
    multiplicity k X' s = multiplicity k X (dualClass k s) := by
  obtain ⟨a⟩ := (dualClass_eq_iff k _ _).mp (dualClass_dualClass k s)
  rw [multiplicity_eq_finrank_hom, HomFinrank.finrank_hom_congr a.symm (Iso.refl X'),
    HomFinrank.finrank_hom_dual X X' (dualClass k s).rep ((dualClass k s).repᘁ), finrank_hom_comm,
    multiplicity_eq_finrank_hom]

theorem constr_dualClass_classOf (X X' : C) [ExactPairing X X'] :
    (basis k C).constr ℤ (fun u => basis k C (dualClass k u)) (classOf k X) = classOf k X' := by
  classical
  refine (basis k C).ext_elem fun s => ?_
  rw [repr_classOf, multiplicity_of_exactPairing k X X', ← repr_classOf]
  have h : ((basis k C).coord s).comp
      ((basis k C).constr ℤ fun u => basis k C (dualClass k u)) =
      (basis k C).coord (dualClass k s) := by
    refine (basis k C).ext fun u => ?_
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr ⟨fun h => ((dualClass_eq_comm k u s).mp h).symm,
      fun h => (dualClass_eq_comm k u s).mpr h.symm⟩ rfl rfl
  exact LinearMap.congr_fun h (classOf k X)

theorem isBasedInvolution_dualClass : IsBasedInvolution (basis k C) (dualClass k) where
  involutive := dualClass_dualClass k
  constr_mul s t := by
    have := simple_rightDual k s.rep
    have := simple_rightDual k t.rep
    rw [basis_mul_basis, constr_dualClass_classOf k (s.rep ⊗ t.rep) (t.repᘁ ⊗ s.repᘁ),
      classOf_tensor, classOf_simple, classOf_simple]
    rfl
  unitTrace_mul s t := by
    classical
    rw [basis_mul_basis, unitTrace_classOf, finrank_hom_unit_rep_tensor_rep, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    exact if_congr ⟨fun h => ((dualClass_eq_comm k s t).mp h).symm,
      fun h => (dualClass_eq_comm k s t).mpr h.symm⟩ rfl rfl

variable (C)

/-- The Grothendieck ring of a semisimple rigid category is a based ring. -/
theorem isBasedRing : IsBasedRing (basis k C) where
  toIsZPlusRing := isZPlusRing k
  exists_involution := ⟨_, isBasedInvolution_dualClass k⟩

end Rigid

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- The Grothendieck ring of a multifusion category is a multifusion ring. -/
theorem isMultifusionRing [IsMultifusionCategory k C] : IsMultifusionRing (basis k C) where
  toIsBasedRing := isBasedRing k C
  finite := IsMultifusionCategory.finite_simpleClass k

/-- The Grothendieck ring of a fusion category is a fusion ring. -/
theorem isFusionRing [IsFusionCategory k C] : IsFusionRing (basis k C) :=
  have : Simple (𝟙_ C) := simple_of_finrank_end_eq_one k IsFusionCategory.finrank_end_unit
  { toIsMultifusionRing := isMultifusionRing k C
    one_mem_basis := ⟨SimpleClass.mk (𝟙_ C), by rw [one_eq_classOf, classOf_simple]⟩ }

end Fusion

end GrothendieckRing

/-- A categorification of a based ring over `k`: a multifusion category over `k` together with an
isomorphism of based rings from the given ring to its Grothendieck ring.

-/
structure Categorification (k : Type w) [Field k] [IsAlgClosed k] {ι : Type*} {A : Type*} [Ring A]
    (b : Module.Basis ι ℤ A) where
  /-- The underlying multifusion category. -/
  category : MultifusionCat.{w, v, u} k
  /-- The identification of the based ring with the Grothendieck ring. -/
  ringEquiv : BasedRingEquiv b (GrothendieckRing.basis k category.carrier)

/-- Two semisimple linear monoidal categories are Grothendieck equivalent if their Grothendieck
rings are isomorphic as based rings, that is, if they have the same fusion rules up to a
bijection between the classes of simple objects.


-/
def GrothendieckEquivalent (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [IsSemisimpleCategory C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] [MonoidalCategory C] [MonoidalPreadditive C]
    (D : Type u') [Category.{v'} D] [Abelian D] [Linear k D] [IsSemisimpleCategory D]
    [∀ X Y : D, Module.Finite k (X ⟶ Y)] [MonoidalCategory D] [MonoidalPreadditive D] : Prop :=
  Nonempty (BasedRingEquiv (GrothendieckRing.basis k C) (GrothendieckRing.basis k D))

end Canon
