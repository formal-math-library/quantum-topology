import Canon.NumberTheory.PAdicHodge.Admissible
import Canon.NumberTheory.PAdicHodge.PotentiallyAdmissible
import Canon.NumberTheory.PAdicHodge.Isocrystal

open CategoryTheory TensorProduct

universe u v

namespace Representation

variable {E G : Type*} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V] [Module E V]
  (ρ : Representation E G V)

/-- The endomorphism of `D_B(V)` inherited from a `G`-equivariant `E`-linear endomorphism `f` of
`B` (a Frobenius, a monodromy operator, a derivation): the restriction of `f ⊗ id_V`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.9.1, unnumbered.
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
noncomputable def periodModule.inheritedEnd (f : B →ₗ[E] B)
    (hf : ∀ (g : G) (b : B), f (g • b) = g • f b) :
    Module.End E ((periodModule B ρ).restrictScalars E) :=
  (f.rTensor V).restrict fun x hx g => by
    have key (y : B ⊗[E] V) : (ofDistribMulAction E G B).tprod ρ g (f.rTensor V y) =
        f.rTensor V ((ofDistribMulAction E G B).tprod ρ g y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b v => simp only [LinearMap.rTensor_tmul, tprod_apply, map_tmul,
          ofDistribMulAction_apply_apply, hf]
      | add y z hy hz => simp only [map_add, hy, hz]
    exact (key x).trans (congrArg _ (hx g))

/-- The family inherited by `D_B(V)` from a family `(Bᵢ)` of `E`-subspaces of `B` (the pieces
`Filⁱ B` of a `G`-stable filtration, or `Bᵢ` of a grading): `Filⁱ D_B(V) = D_B(V) ∩ (Bᵢ ⊗_E V)`,
`Bᵢ ⊗_E V` meaning its image in `B ⊗_E V`.
See more: Fontaine, Représentations p-adiques semi-stables, §1.9.1, unnumbered.
Catalogue: nt-con-d-b-inherits-additional-algebraic-structures-carried-by-b. -/
noncomputable def periodModule.inheritedFamily {ι : Type*} (Fil : ι → Submodule E B) (i : ι) :
    Submodule E (B ⊗[E] V) :=
  (periodModule B ρ).restrictScalars E ⊓ LinearMap.range ((Fil i).subtype.rTensor V)

/-- `ρ` is *potentially unipotent*: there is a finite-index subgroup `H` on which every `ρ(h) − 1`
is nilpotent. For `G` infinite cyclic with generator `h` this says `ρ(h^m)` is unipotent for some
`m > 0`; these span `Rep_B^{pot}(G)` for `B = E[X]`, `h(X) = X + 1`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-potentially-unipotent-representation. -/
def IsPotentiallyPointwiseUnipotent : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPointwiseUnipotent (ρ.comp H.subtype)

end Representation

/-- `Rep_B^{pot}(G)`: the potentially unipotent objects of `FDRep E G`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-potentially-unipotent-representation. -/
def FDRep.potentiallyUnipotent (E G : Type u) [Field E] [Group G] : ObjectProperty (FDRep E G) :=
  fun V => Representation.IsPotentiallyPointwiseUnipotent V.ρ

/-- An object of `Nil(E)`: a finite-dimensional `E`-vector space `D` with a nilpotent
endomorphism `N`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
structure NilpotentEndCat (E : Type u) [Field E] where
  /-- The underlying vector space. -/ carrier : Type u
  /-- The additive group structure. -/ [isAddCommGroup : AddCommGroup carrier]
  /-- The `E`-vector space structure. -/ [isModule : Module E carrier]
  /-- `dim_E D < ∞`. -/ [finiteDimensional : FiniteDimensional E carrier]
  /-- The endomorphism `N`. -/ N : Module.End E carrier
  /-- `N` is nilpotent. -/ isNilpotent_N : IsNilpotent N

namespace NilpotentEndCat

variable {E : Type u} [Field E]

/-- An object of `Nil(E)` coerces to its underlying type.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
instance : CoeSort (NilpotentEndCat E) (Type u) := ⟨carrier⟩
attribute [instance] isAddCommGroup isModule finiteDimensional

/-- A morphism of `Nil(E)`: an `E`-linear map `f` with `f ∘ N₁ = N₂ ∘ f`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
@[ext] structure Hom (D₁ D₂ : NilpotentEndCat E) where
  /-- The underlying linear map. -/
  hom : D₁ →ₗ[E] D₂
  /-- `f` commutes with `N`. -/
  comm : hom ∘ₗ D₁.N = D₂.N ∘ₗ hom

/-- The category `Nil(E)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
instance : Category (NilpotentEndCat E) where
  Hom := Hom
  id D := ⟨LinearMap.id, rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, by rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc,
    g.comm, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The tensor product in `Nil(E)`: `D₁ ⊗_E D₂` with `N(d₁ ⊗ d₂) = N d₁ ⊗ d₂ + d₁ ⊗ N d₂`,
nilpotent as a sum of commuting nilpotents.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable def tensorObj (D₁ D₂ : NilpotentEndCat E) : NilpotentEndCat E where
  carrier := D₁ ⊗[E] D₂
  N := D₁.N.rTensor D₂ + D₂.N.lTensor D₁
  isNilpotent_N := by
    obtain ⟨m, hm⟩ := D₁.isNilpotent_N
    obtain ⟨n, hn⟩ := D₂.isNilpotent_N
    refine Commute.isNilpotent_add ?_ ⟨m, ?_⟩ ⟨n, ?_⟩
    · show D₁.N.rTensor D₂ ∘ₗ D₂.N.lTensor D₁ = D₂.N.lTensor D₁ ∘ₗ D₁.N.rTensor D₂
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    · rw [LinearMap.rTensor_pow, hm, LinearMap.rTensor_zero]
    · rw [LinearMap.lTensor_pow, hn, LinearMap.lTensor_zero]

/-- The unit object of `Nil(E)`: `E` with `N = 0`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
def unit (E : Type u) [Field E] : NilpotentEndCat E := ⟨E, 0, IsNilpotent.zero⟩

/-- An isomorphism of `Nil(E)` from an `E`-linear equivalence commuting with `N`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
def isoMk {D₁ D₂ : NilpotentEndCat E} (e : D₁ ≃ₗ[E] D₂)
    (h : e.toLinearMap ∘ₗ D₁.N = D₂.N ∘ₗ e.toLinearMap) : D₁ ≅ D₂ where
  hom := ⟨e, h⟩
  inv := ⟨e.symm, LinearMap.ext fun x => e.injective (by
    simpa using (LinearMap.congr_fun h (e.symm x)).symm)⟩
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

/-- The tensor product of morphisms of `Nil(E)`: `f ⊗ g : D₁ ⊗ D₃ → D₂ ⊗ D₄`, which commutes with
the Leibniz `N`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable def tensorHom {D₁ D₂ D₃ D₄ : NilpotentEndCat E} (f : D₁ ⟶ D₂) (g : D₃ ⟶ D₄) :
    tensorObj D₁ D₃ ⟶ tensorObj D₂ D₄ :=
  ⟨TensorProduct.map f.hom g.hom, TensorProduct.ext' fun x y => by
    have hf := LinearMap.congr_fun f.comm x
    have hg := LinearMap.congr_fun g.comm y
    simp only [LinearMap.comp_apply] at hf hg
    show TensorProduct.map f.hom g.hom ((D₁.N.rTensor D₃ + D₃.N.lTensor D₁) (x ⊗ₜ y)) =
      (D₂.N.rTensor D₄ + D₄.N.lTensor D₂) (TensorProduct.map f.hom g.hom (x ⊗ₜ y))
    simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
      TensorProduct.map_tmul, hf, hg]⟩

/-- The tensor structure of `Nil(E)`: `tensorObj`, `tensorHom`, the unit `(E, 0)`, and the
associator and unitors of `E`-vector spaces, which commute with `N`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable instance : MonoidalCategoryStruct (NilpotentEndCat E) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit E
  associator X Y Z := isoMk (TensorProduct.assoc E X Y Z) (TensorProduct.ext_threefold
    fun x y z => by
      show TensorProduct.assoc E X Y Z (((X.N.rTensor Y + Y.N.lTensor X).rTensor Z +
          Z.N.lTensor (X ⊗[E] Y)) ((x ⊗ₜ y) ⊗ₜ z)) = (X.N.rTensor (Y ⊗[E] Z) +
          (Y.N.rTensor Z + Z.N.lTensor Y).lTensor X) (TensorProduct.assoc E X Y Z ((x ⊗ₜ y) ⊗ₜ z))
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.assoc_tmul, map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
        add_assoc])
  leftUnitor X := isoMk (TensorProduct.lid E X) (by
    show (TensorProduct.lid E X).toLinearMap ∘ₗ ((0 : Module.End E E).rTensor X + X.N.lTensor E) =
      X.N ∘ₗ (TensorProduct.lid E X).toLinearMap
    refine TensorProduct.ext' fun a x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul, LinearMap.zero_apply,
      TensorProduct.zero_tmul, zero_add, map_smul])
  rightUnitor X := isoMk (TensorProduct.rid E X) (by
    show (TensorProduct.rid E X).toLinearMap ∘ₗ (X.N.rTensor E + (0 : Module.End E E).lTensor X) =
      X.N ∘ₗ (TensorProduct.rid E X).toLinearMap
    refine TensorProduct.ext' fun x a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.zero_apply,
      TensorProduct.tmul_zero, add_zero, map_smul])

/-- The fibre functor of `Nil(E)`: it forgets `N`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
def forget (E : Type u) [Field E] : NilpotentEndCat E ⥤ ModuleCat.{u} E where
  obj D := ModuleCat.of E D
  map f := ModuleCat.ofHom f.hom

/-- The fibre functor of `Nil(E)` is faithful.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
instance : (forget E).Faithful := ⟨fun h => Hom.ext (congrArg ModuleCat.Hom.hom h)⟩

/-- The fibre functor carries the tensor structure of `Nil(E)` to that of `E`-vector spaces.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable def inducingFunctorData : Monoidal.InducingFunctorData (forget E) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  whiskerRight_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  tensorHom_eq _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  εIso := Iso.refl _
  associator_eq _ _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The monoidal category `Nil(E)`, induced along the faithful fibre functor.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable instance : MonoidalCategory (NilpotentEndCat E) :=
  Monoidal.induced (forget E) inducingFunctorData

/-- The fibre functor of `Nil(E)` is monoidal.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable instance : (forget E).Monoidal :=
  Monoidal.fromInducedMonoidal (forget E) inducingFunctorData

/-- The symmetry `D₁ ⊗ D₂ ≅ D₂ ⊗ D₁`, `d₁ ⊗ d₂ ↦ d₂ ⊗ d₁`, of `Nil(E)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable instance : BraidedCategory (NilpotentEndCat E) :=
  .ofFaithful (forget E) (fun X Y => isoMk (TensorProduct.comm E X Y) (TensorProduct.ext'
    fun x y => by
      show TensorProduct.comm E X Y ((X.N.rTensor Y + Y.N.lTensor X) (x ⊗ₜ y)) =
        (Y.N.rTensor X + X.N.lTensor Y) (TensorProduct.comm E X Y (x ⊗ₜ y))
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.comm_tmul, map_add, add_comm]))
    (fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

/-- The fibre functor of `Nil(E)` is braided.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable instance : (forget E).Braided where

/-- `Nil(E)` is a symmetric monoidal category.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable instance : SymmetricCategory (NilpotentEndCat E) := .ofFaithful (forget E)

/-- The dual object `(D*, −Nᵗ)` of `Nil(E)`: `(−Nᵗ φ)(d) = −φ(N d)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.2, unnumbered.
Catalogue: nt-def-category-of-vector-spaces-with-a-nilpotent-endomorphism. -/
noncomputable def dual (D : NilpotentEndCat E) : NilpotentEndCat E where
  carrier := Module.Dual E D
  N := -D.N.dualMap
  isNilpotent_N := by
    obtain ⟨n, hn⟩ := D.isNilpotent_N
    suffices h : IsNilpotent D.N.dualMap from
      IsNilpotent.neg (R := Module.End E (Module.Dual E D)) h
    refine ⟨n, ?_⟩
    have key (m : ℕ) : D.N.dualMap ^ m = (D.N ^ m).dualMap := by
      induction m with
      | zero => exact LinearMap.dualMap_id.symm
      | succ m ih => rw [pow_succ, ih, pow_succ', Module.End.mul_eq_comp,
          Module.End.mul_eq_comp, LinearMap.dualMap_comp_dualMap]
    rw [key, hn]
    exact LinearMap.ext fun φ => LinearMap.ext fun x => by
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply, map_zero]

end NilpotentEndCat

/-- An object of `Nil(E,G)`: an object `(D, N)` of `Nil(E)` with a finite action `ρ` of `G`
(its kernel has finite index, i.e. it factors through a finite quotient) commuting with `N`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
structure NilpotentEndRepCat (E : Type u) [Field E] (G : Type v) [Group G]
    extends NilpotentEndCat E where
  /-- The action of `G`. -/
  ρ : Representation E G toNilpotentEndCat
  /-- The action is finite: `ker ρ` has finite index. -/
  finiteIndex_ker : (MonoidHom.ker ρ).FiniteIndex
  /-- `ρ(g) N = N ρ(g)`. -/
  commute (g : G) : ρ g * toNilpotentEndCat.N = toNilpotentEndCat.N * ρ g

namespace NilpotentEndRepCat

variable {E : Type u} [Field E] {G : Type v} [Group G]

/-- An object of `Nil(E,G)` coerces to its underlying type.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
instance : CoeSort (NilpotentEndRepCat E G) (Type u) := ⟨fun D => D.carrier⟩

/-- A morphism of `Nil(E,G)`: an `E`-linear map commuting with `N` and with `G`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
@[ext] structure Hom (D₁ D₂ : NilpotentEndRepCat E G) extends
    NilpotentEndCat.Hom D₁.toNilpotentEndCat D₂.toNilpotentEndCat where
  /-- `f` is `G`-equivariant. -/
  equivariant (g : G) : hom ∘ₗ D₁.ρ g = D₂.ρ g ∘ₗ hom

/-- The category `Nil(E,G)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
instance : Category (NilpotentEndRepCat E G) where
  Hom := Hom
  id D := ⟨⟨LinearMap.id, rfl⟩, fun _ => rfl⟩
  comp f g := ⟨⟨g.hom ∘ₗ f.hom, by rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc,
    g.comm, LinearMap.comp_assoc]⟩, fun x => by rw [LinearMap.comp_assoc, f.equivariant,
    ← LinearMap.comp_assoc, g.equivariant, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- An isomorphism of `Nil(E,G)` from a `G`-equivariant isomorphism of `Nil(E)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
def isoMk {D₁ D₂ : NilpotentEndRepCat E G} (e : D₁.toNilpotentEndCat ≅ D₂.toNilpotentEndCat)
    (h : ∀ γ, e.hom.hom ∘ₗ D₁.ρ γ = D₂.ρ γ ∘ₗ e.hom.hom) : D₁ ≅ D₂ where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun γ => LinearMap.ext fun x => by
    have hi (y : D₁) : e.inv.hom (e.hom.hom y) = y :=
      LinearMap.congr_fun (congrArg NilpotentEndCat.Hom.hom e.hom_inv_id) y
    have hh (y : D₂) : e.hom.hom (e.inv.hom y) = y :=
      LinearMap.congr_fun (congrArg NilpotentEndCat.Hom.hom e.inv_hom_id) y
    have hx := LinearMap.congr_fun (h γ) (e.inv.hom x)
    simp only [LinearMap.comp_apply, hh] at hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hx, hi]⟩
  hom_inv_id := Hom.ext (congrArg NilpotentEndCat.Hom.hom e.hom_inv_id)
  inv_hom_id := Hom.ext (congrArg NilpotentEndCat.Hom.hom e.inv_hom_id)

/-- The tensor product in `Nil(E,G)`: the tensor product `D₁ ⊗ D₂` of `Nil(E)` (Leibniz `N`) with
`G` acting by `ρ₁ ⊗ ρ₂`, a finite action since `ker ρ₁ ∩ ker ρ₂ ⊆ ker (ρ₁ ⊗ ρ₂)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable def tensorObj (D₁ D₂ : NilpotentEndRepCat E G) : NilpotentEndRepCat E G where
  toNilpotentEndCat := D₁.toNilpotentEndCat.tensorObj D₂.toNilpotentEndCat
  ρ := D₁.ρ.tprod D₂.ρ
  finiteIndex_ker := by
    have := D₁.finiteIndex_ker
    have := D₂.finiteIndex_ker
    refine Subgroup.finiteIndex_of_le (H := MonoidHom.ker D₁.ρ ⊓ MonoidHom.ker D₂.ρ)
      fun γ hγ => ?_
    refine MonoidHom.mem_ker.2 (?_ : D₁.ρ.tprod D₂.ρ γ = 1)
    rw [Representation.tprod_apply, MonoidHom.mem_ker.1 hγ.1, MonoidHom.mem_ker.1 hγ.2]
    exact TensorProduct.map_one
  commute γ := TensorProduct.ext' fun x y => by
    have h₁ := LinearMap.congr_fun (D₁.commute γ) x
    have h₂ := LinearMap.congr_fun (D₂.commute γ) y
    simp only [Module.End.mul_apply] at h₁ h₂
    show D₁.ρ.tprod D₂.ρ γ ((D₁.N.rTensor D₂ + D₂.N.lTensor D₁) (x ⊗ₜ y)) =
      (D₁.N.rTensor D₂ + D₂.N.lTensor D₁) (D₁.ρ.tprod D₂.ρ γ (x ⊗ₜ y))
    simp only [Representation.tprod_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, TensorProduct.map_tmul, h₁, h₂]

/-- The unit object of `Nil(E,G)`: `E` with `N = 0` and the trivial action of `G`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
def unit (E : Type u) [Field E] (G : Type v) [Group G] : NilpotentEndRepCat E G where
  toNilpotentEndCat := NilpotentEndCat.unit E
  ρ := Representation.trivial E G E
  finiteIndex_ker := Subgroup.finiteIndex_of_le (H := ⊤) fun _ _ => MonoidHom.mem_ker.2 rfl
  commute _ := (mul_zero _).trans (zero_mul _).symm

/-- The tensor product of morphisms of `Nil(E,G)`: that of `Nil(E)`, which is `G`-equivariant.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable def tensorHom {D₁ D₂ D₃ D₄ : NilpotentEndRepCat E G} (f : D₁ ⟶ D₂) (g : D₃ ⟶ D₄) :
    tensorObj D₁ D₃ ⟶ tensorObj D₂ D₄ :=
  ⟨NilpotentEndCat.tensorHom f.toHom g.toHom, fun γ => TensorProduct.ext' fun x y => by
    have hf := LinearMap.congr_fun (f.equivariant γ) x
    have hg := LinearMap.congr_fun (g.equivariant γ) y
    simp only [LinearMap.comp_apply] at hf hg
    show TensorProduct.map f.hom g.hom (TensorProduct.map (D₁.ρ γ) (D₃.ρ γ) (x ⊗ₜ y)) =
      TensorProduct.map (D₂.ρ γ) (D₄.ρ γ) (TensorProduct.map f.hom g.hom (x ⊗ₜ y))
    simp only [TensorProduct.map_tmul, hf, hg]⟩

/-- The tensor structure of `Nil(E,G)`: `tensorObj`, `tensorHom`, the unit `(E, 0, 1)`, and the
associator and unitors of `Nil(E)`, which are `G`-equivariant.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable instance : MonoidalCategoryStruct (NilpotentEndRepCat E G) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit E G
  associator X Y Z := isoMk (MonoidalCategoryStruct.associator X.toNilpotentEndCat
    Y.toNilpotentEndCat Z.toNilpotentEndCat) fun _ => TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor X := isoMk (MonoidalCategoryStruct.leftUnitor X.toNilpotentEndCat)
    fun γ => TensorProduct.ext' fun a x => (map_smul (X.ρ γ) (show E from a) x).symm
  rightUnitor X := isoMk (MonoidalCategoryStruct.rightUnitor X.toNilpotentEndCat)
    fun γ => TensorProduct.ext' fun x a => (map_smul (X.ρ γ) (show E from a) x).symm

/-- The forgetful functor `Nil(E,G) → Nil(E)`: it forgets the action of `G`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
def forget (E : Type u) [Field E] (G : Type v) [Group G] :
    NilpotentEndRepCat E G ⥤ NilpotentEndCat E where
  obj D := D.toNilpotentEndCat
  map f := f.toHom

/-- The forgetful functor `Nil(E,G) → Nil(E)` is faithful.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
instance : (forget E G).Faithful := ⟨fun h => Hom.ext (congrArg NilpotentEndCat.Hom.hom h)⟩

/-- The forgetful functor carries the tensor structure of `Nil(E,G)` to that of `Nil(E)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable def inducingFunctorData : Monoidal.InducingFunctorData (forget E G) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  whiskerRight_eq _ _ := by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  tensorHom_eq _ _ := by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  εIso := Iso.refl _
  associator_eq _ _ _ := by
    exact NilpotentEndCat.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- The monoidal category `Nil(E,G)`, induced along the faithful forgetful functor to `Nil(E)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable instance : MonoidalCategory (NilpotentEndRepCat E G) :=
  Monoidal.induced (forget E G) inducingFunctorData

/-- The forgetful functor `Nil(E,G) → Nil(E)` is monoidal.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable instance : (forget E G).Monoidal :=
  Monoidal.fromInducedMonoidal (forget E G) inducingFunctorData

/-- The symmetry `D₁ ⊗ D₂ ≅ D₂ ⊗ D₁` of `Nil(E,G)`, that of `Nil(E)`.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable instance : BraidedCategory (NilpotentEndRepCat E G) :=
  .ofFaithful (forget E G)
    (fun X Y => isoMk (D₁ := tensorObj X Y) (D₂ := tensorObj Y X)
      (BraidedCategory.braiding X.toNilpotentEndCat Y.toNilpotentEndCat)
      fun _ => TensorProduct.ext' fun _ _ => rfl)
    (fun _ _ => by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl))

/-- The forgetful functor `Nil(E,G) → Nil(E)` is braided.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable instance : (forget E G).Braided where
  braided _ _ := by exact NilpotentEndCat.Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- `Nil(E,G)` is a symmetric monoidal category.
See more: Fontaine, Représentations p-adiques semi-stables, §2.3.3, unnumbered.
Catalogue: nt-def-the-tannakian-category-nil-e-g-of-nilpotent-endomorphisms-wi. -/
noncomputable instance : SymmetricCategory (NilpotentEndRepCat E G) := .ofFaithful (forget E G)

end NilpotentEndRepCat

open scoped Isocrystal

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (K : Type*) [Field K] [Algebra K(p, k) K] (D : Type*) [AddCommGroup D] [Isocrystal p k D]

/-- A *filtered isocrystal* over `K ⊇ K₀ = W(k)[1/p]`: a finite-dimensional `K₀`-space `D` with a
bijective `σ`-semilinear Frobenius (the Mathlib isocrystal on `D`) and a decreasing, exhaustive,
separated filtration `(Filⁱ D_K)_{i ∈ ℤ}` of `D_K = K ⊗_{K₀} D` by `K`-subspaces.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 84, prose (§7).
Catalogue: nt-def-filtered-isocrystal. -/
structure FilteredIsocrystal where
  /-- `dim_{K₀} D < ∞`. -/
  finiteDimensional : FiniteDimensional K(p, k) D
  /-- The filtration `Filⁱ D_K`. -/
  fil : ℤ → Submodule K (K ⊗[K(p, k)] D)
  /-- Decreasing: `Filʲ ⊆ Filⁱ` for `i ≤ j`. -/
  antitone : Antitone fil
  /-- Exhaustive: `⋃ Filⁱ = D_K`. -/
  exhaustive : ⨆ i, fil i = ⊤
  /-- Separated: `⋂ Filⁱ = 0`. -/
  separated : ⨅ i, fil i = ⊥

end WittVector
