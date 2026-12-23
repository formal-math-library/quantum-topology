import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.GCentre.Regular
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.TensorCat.SplittingSimple

/-!
# The neutral component and the centre in degree one

* `Grading.IsGFusion.isFusion_component_one`: the neutral component of a pivotal fusion graded
  category is a fusion category.
* `Grading.GCentre.toCenter`, `Grading.GCentre.ofCenter`: an object of degree `1` of the `G`-centre
  is an object of the Drinfeld centre of the neutral component.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  (γ : Grading G C)

section Rigid

variable [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The neutral component of a pivotal graded category has left and right duals. -/
@[reducible]
def componentRigid : RigidCategory (γ.component 1).FullSubcategory where
  toRightRigidCategory := (γ.component 1).rightRigidFullSubcategory fun _ h => γ.rightDual_mem h
  toLeftRigidCategory :=
    { leftDual := fun X =>
        letI := PivotalCategoryB.leftDualPairing X.obj
        { leftDual := ⟨(X.objᘁ : C), γ.rightDual_mem X.property⟩
          exact := (γ.component 1).exactPairingFullSubcategory
            ⟨(X.objᘁ : C), γ.rightDual_mem X.property⟩ X } }

end Rigid

/-- The component of degree `1` has finite direct sums. -/
theorem hasFiniteBiproducts_component_one [HasFiniteBiproducts C] :
    HasFiniteBiproducts (γ.component 1).FullSubcategory := by
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  let b := biproduct.bicone fun j => (F j).obj
  let b' : Bicone F :=
    { pt := ⟨b.pt, γ.biproduct_mem 1 b (biproduct.isBilimit _) fun j => (F j).property⟩
      π := fun j => ObjectProperty.homMk (b.π j)
      ι := fun j => ObjectProperty.homMk (b.ι j)
      ι_π := fun i j => by
        apply ObjectProperty.hom_ext
        by_cases h : i = j
        · subst h
          simp [b]
        · simp [b, h] }
  refine HasBiproduct.mk ⟨b', isBilimitOfTotal _ ?_⟩
  refine ObjectProperty.hom_ext _ ?_
  change (γ.component 1).ι.map (∑ j, _) = _
  rw [Functor.map_sum]
  exact biproduct.total (f := fun j => (F j).obj)

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]

variable {γ}

/-- The neutral component of a pivotal fusion graded category is a fusion category. -/
theorem IsGFusion.isFusion_component_one (hγ : γ.IsGFusion k) :
    IsFusion k (γ.component 1).FullSubcategory := by
  have := hγ.hasFiniteBiproducts
  have := γ.hasFiniteBiproducts_component_one
  have hI := hγ.isRepresentativeSimples 1
  let S : Fin (hγ.rank 1) → (γ.component 1).FullSubcategory := fun i =>
    ⟨hγ.simples 1 i, hI.mem i⟩
  refine SemisimpleAbelian.isFusion_of_split_family k S ?_ ?_ ?_ ⟨γ.componentRigid⟩ inferInstance
    inferInstance (SemisimpleAbelian.bijective_algebraMap_end_fullSubcategory k (γ.component 1)
      (𝟙_ (γ.component 1).FullSubcategory) hγ.unit_end)
  · intro i f
    obtain ⟨c, hc⟩ := hγ.end_eq_smul 1 i f.hom
    exact ⟨c, ObjectProperty.hom_ext _ hc⟩
  · exact fun i j h f => ObjectProperty.hom_ext _ (hI.eq_zero i j h f.hom)
  · intro X
    obtain ⟨m, c, b, ⟨hb⟩, ⟨e⟩⟩ := hI.exists_decomposition X.obj X.property
    let b' : Bicone fun a => S (c a) :=
      { pt := ⟨b.pt, γ.biproduct_mem 1 b hb fun a => hI.mem _⟩
        π := fun a => ObjectProperty.homMk (b.π a)
        ι := fun a => ObjectProperty.homMk (b.ι a)
        ι_π := fun i j => by
          apply ObjectProperty.hom_ext
          by_cases h : i = j
          · subst h
            rw [dif_pos rfl]
            exact bicone_ι_π_self b i
          · rw [dif_neg h]
            exact bicone_ι_π_ne b h }
    refine ⟨m, c, b', ⟨isBilimitOfTotal _ ?_⟩, ⟨(γ.component 1).isoMk e⟩⟩
    refine ObjectProperty.hom_ext _ ?_
    change (γ.component 1).ι.map (∑ j, _) = _
    rw [Functor.map_sum]
    exact IsBilimit.total hb

/-- The dimension of the neutral component, as a fusion category, is the sum of the squares of
the dimensions of a representative family of its simple objects, read in the whole category. -/
theorem IsGFusion.categoryDim_component_one [IsSpherical C] (hγ : γ.IsGFusion k) {n : ℕ}
    {I : Fin n → C} (hI : γ.IsRepresentativeSimples k 1 I) :
    letI := γ.componentRigid
    letI := (γ.component 1).pivotalFullSubcategory fun _ h => γ.rightDual_mem h
    PivotalCategoryB.categoryDim k
      (fun a : SimpleClass (γ.component 1).FullSubcategory => a.out) =
      ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 := by
  let _ := γ.componentRigid
  let _ := (γ.component 1).pivotalFullSubcategory fun _ h => γ.rightDual_mem h
  let P := γ.component 1
  have hN : IsFusion k P.FullSubcategory := hγ.isFusion_component_one
  let S : Fin n → P.FullSubcategory := fun i => ⟨I i, hI.mem i⟩
  have hs : ∀ i, Function.Bijective (algebraMap k (End (S i))) := fun i =>
    SemisimpleAbelian.bijective_algebraMap_end_fullSubcategory k P (S i) (hI.end_scalar i)
  obtain ⟨e, he⟩ := Splitting.exists_equiv_simpleClass_self hs
    (fun i j h f => ObjectProperty.hom_ext _ (hI.eq_zero i j h f.hom)) fun X => by
      obtain ⟨D⟩ := hI.nonempty_decomposition X.property
      refine ⟨D.n, fun a => ⟨D.idx a, ObjectProperty.homMk (D.π a), ObjectProperty.homMk (D.ι a)⟩,
        ObjectProperty.hom_ext _ ?_⟩
      change P.ι.map (∑ a, _) = _
      rw [Functor.map_sum]
      exact D.total
  have hd : ∀ i, PivotalCategoryB.scalarDim k (S i) = PivotalCategoryB.scalarDim k (I i) :=
    fun i => by
      refine hγ.unit_end.1 ?_
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (congrArg (fun f => f.hom) (endScalar_smul_id_eq
        (IsTensor.unit_end (k := k) (C := P.FullSubcategory)) (PivotalCategoryB.dim (S i)))).trans
        (endScalar_smul_id_eq hγ.unit_end (PivotalCategoryB.dim (I i))).symm
  rw [← finsum_eq_sum_of_fintype, PivotalCategoryB.categoryDim]
  exact (finsum_eq_of_bijective e e.bijective fun i => by
    rw [← hd, PivotalCategoryB.scalarDim_eq_of_iso k (he i).some]).symm

/-- If the squares of the dimensions of the simple objects of degree `1` do not add up to zero,
the dimension of the neutral component is not zero. -/
theorem IsGFusion.categoryDim_component_one_ne_zero [IsSpherical C] (hγ : γ.IsGFusion k)
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0) :
    letI := γ.componentRigid
    letI := (γ.component 1).pivotalFullSubcategory fun _ h => γ.rightDual_mem h
    PivotalCategoryB.categoryDim k
      (fun a : SimpleClass (γ.component 1).FullSubcategory => a.out) ≠ 0 := by
  intro h0
  have hI := hγ.isRepresentativeSimples 1
  rw [hγ.categoryDim_component_one hI] at h0
  refine hdim _ _ hI ?_
  rw [Finset.sum_congr rfl fun i _ => show PivotalCategoryB.dim (hγ.simples 1 i) ≫
      PivotalCategoryB.dim (hγ.simples 1 i) =
        PivotalCategoryB.scalarDim k (hγ.simples 1 i) ^ 2 • 𝟙 (𝟙_ C) by
    rw [PivotalCategoryB.scalarDim]
    conv_lhs => rw [← endScalar_smul_id_eq hγ.unit_end (PivotalCategoryB.dim (hγ.simples 1 i))]
    simp [smul_smul, pow_two],
    ← Finset.sum_smul, h0, zero_smul]

section Center

/-- An object of degree `1` of the `G`-centre as an object of the Drinfeld centre of the neutral
component. -/
def GCentre.toCenter (A : γ.GCentre) (hA : γ.component 1 A.1) :
    DrinfeldCenter (γ.component 1).FullSubcategory :=
  DrinfeldCenter.mk ⟨A.1, hA⟩
    { β := fun U => (γ.component 1).isoMk (A.2.β U.obj U.property)
      monoidal := fun U U' => ObjectProperty.hom_ext _
        (A.2.monoidal U.obj U'.obj U.property U'.property (U ⊗ U').property)
      naturality := fun {U U'} f => ObjectProperty.hom_ext _
        (A.2.naturality U.property U'.property f.hom) }

/-- An object of the Drinfeld centre of the neutral component as an object of the `G`-centre. -/
def GCentre.ofCenter (X : DrinfeldCenter (γ.component 1).FullSubcategory) : γ.GCentre :=
  ⟨((DrinfeldCenter.forget _).obj X).obj,
    { β := fun U hU => (γ.component 1).ι.mapIso (DrinfeldCenter.halfBraiding X ⟨U, hU⟩)
      monoidal := fun U U' hU hU' _ => congrArg (fun f => f.hom)
        (DrinfeldCenter.halfBraiding_tensor X ⟨U, hU⟩ ⟨U', hU'⟩)
      naturality := fun {U U'} hU hU' f => congrArg (fun g => g.hom)
        (DrinfeldCenter.halfBraiding_naturality X
          (ObjectProperty.homMk (X := ⟨U, hU⟩) (Y := ⟨U', hU'⟩) f)) }⟩

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The object of the centre of the neutral component given back by the `G`-centre. -/
theorem GCentre.toCenter_ofCenter (X : DrinfeldCenter (γ.component 1).FullSubcategory) :
    GCentre.toCenter (GCentre.ofCenter X) ((DrinfeldCenter.forget _).obj X).property = X :=
  rfl

/-- A morphism between objects of degree `1` of the `G`-centre as a morphism of the centre of the
neutral component. -/
def GCentre.toCenterHom {A B : γ.GCentre} (hA : γ.component 1 A.1) (hB : γ.component 1 B.1)
    (f : A ⟶ B) : GCentre.toCenter A hA ⟶ GCentre.toCenter B hB :=
  DrinfeldCenter.homMk (ObjectProperty.homMk (X := ⟨A.1, hA⟩) (Y := ⟨B.1, hB⟩) f.f)
    fun U => ObjectProperty.hom_ext _ (f.comm U.obj U.property)

/-- A morphism of the centre of the neutral component as a morphism of the `G`-centre. -/
def GCentre.ofCenterHom {A B : γ.GCentre} {hA : γ.component 1 A.1} {hB : γ.component 1 B.1}
    (f : GCentre.toCenter A hA ⟶ GCentre.toCenter B hB) : A ⟶ B :=
  ⟨((DrinfeldCenter.forget _).map f).hom, fun U hU => congrArg (fun g => g.hom)
    (DrinfeldCenter.halfBraiding_comm f ⟨U, hU⟩)⟩

end Center

end TensorCat.Grading
