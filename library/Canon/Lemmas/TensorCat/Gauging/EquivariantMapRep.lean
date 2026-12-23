/-
Equivariantizations of functors respect the embeddings of the representations.
-/
import Canon.TensorCat.Gauging.RepEmbedding
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.Lemmas.TensorCat.Gauging.RepEmbedding

/-!
# The embedding of the representations is natural and unique

* `TensorCat.Equivariant.IsRepEmbedding.comp_mapFunctor`: the functor between equivariantizations
  of an equivariant linear monoidal functor carries an embedding of the representations to one.
* `TensorCat.Equivariant.IsRepEmbeddingVia.exists_iso`: two embeddings of the representations are
  monoidally isomorphic, by an isomorphism carrying vectors to vectors.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v v' u u'

namespace TensorCat

namespace Gauging

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {V : Type w} [AddCommGroup V] [Module k V] [Module.Finite k V] {X : C}

/-- A finite dimensional space of vectors with the universal property of the multiple of the
unit object makes the object such a multiple. -/
theorem isUnitMultiple_of_bijective (ι : V →ₗ[k] (𝟙_ C ⟶ X))
    (h : ∀ Z : C, Function.Bijective fun f : X ⟶ Z => (Linear.rightComp k (𝟙_ C) f).comp ι) :
    IsUnitMultiple ι := by
  let b := Module.finBasis k V
  choose π hπ using fun j => (h (𝟙_ C)).2 ((unitVec k C).comp (b.coord j))
  have hπ' : ∀ i j, ι (b i) ≫ π j = if i = j then 𝟙 (𝟙_ C) else 0 := fun i j => by
    have h1 := LinearMap.congr_fun (hπ j) (b i)
    simp only [LinearMap.comp_apply, Linear.rightComp_apply] at h1
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp [unitVec]
  refine ⟨_, b, π, hπ', (h X).1 (b.ext fun j => ?_)⟩
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.comp_id,
    Preadditive.comp_sum]
  rw [Finset.sum_eq_single j]
  · rw [← Category.assoc, hπ', if_pos rfl, Category.id_comp]
  · intro i _ hij
    rw [← Category.assoc, hπ', if_neg (Ne.symm hij), Limits.zero_comp]
  · simp

omit [Preadditive C] in
/-- The tensor product of two morphisms from the unit object under a monoidal functor. -/
theorem map_unitPair {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] {Y Z : C} (f : 𝟙_ C ⟶ Y) (g : 𝟙_ C ⟶ Z) :
    (λ_ (𝟙_ D)).inv ≫ ((ε F ≫ F.map f) ⊗ₘ (ε F ≫ F.map g)) ≫ μ F Y Z =
      ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) := by
  rw [← tensorHom_comp_tensorHom_assoc, μ_natural, MonoidalCategory.tensorHom_def' (ε F),
    Category.assoc, Functor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [← leftUnitor_inv_naturality]
  simp

end Gauging

namespace Equivariant

open Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {T : GroupAction G C}
  {ι : Rep.FinDim k G ⥤ Equivariant T} [ι.Monoidal]

variable {v : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι.obj V).obj)}

/-- The functor between equivariantizations of an equivariant linear monoidal functor carries an
embedding of the representations to one. -/
theorem IsRepEmbeddingVia.comp_mapFunctor (hv : IsRepEmbeddingVia ι v) {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] {T' : GroupAction G D} {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [Functor.Linear k F] {e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g}
    [∀ g, NatTrans.IsMonoidal (e g).hom] (hγ : CompatibleWithγ F e) :
    IsRepEmbeddingVia (ι ⋙ mapFunctor hγ) fun V => mapVec F (v V) := by
  obtain ⟨hnat, hbij, heq, hε, hμ⟩ := hv
  refine ⟨fun V V' f x => ?_, fun V X => ?_, fun V g x => ?_, ?_, fun V V' x x' => ?_⟩
  · change ε F ≫ F.map (v V' (f.hom.hom x)) = (ε F ≫ F.map (v V x)) ≫ F.map (ι.map f).1
    rw [hnat, F.map_comp, Category.assoc]
  · have : Module.Finite k V.obj.V := V.property
    have h := (isUnitMultiple_of_bijective (v V) (hbij V)).map F
    exact ⟨fun f f' hf => h.hom_ext fun x => LinearMap.congr_fun hf x,
      fun L => ⟨h.desc L, LinearMap.ext fun x => h.fac L x⟩⟩
  · change ε (T'.F g) ≫ (T'.F g).map (ε F ≫ F.map (v V x)) ≫ (e g).inv.app (ι.obj V).obj ≫
        F.map ((ι.obj V).u g).hom = ε F ≫ F.map (v V (V.obj.ρ g x))
    have hu := NatTrans.IsMonoidal.unit (τ := (e g).hom)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc] at hu
    have n := (e g).inv.naturality (v V x)
    simp only [Functor.comp_obj, Functor.comp_map] at n
    rw [Functor.map_comp, Category.assoc, reassoc_of% n, ← reassoc_of% hu,
      Iso.hom_inv_id_app_assoc, ← F.map_comp, ← F.map_comp, heq]
  · change ε F ≫ F.map (v _ (1 : k)) = ε F ≫ F.map (ε ι).1
    rw [hε]
  · change ε F ≫ F.map (v (V ⊗ V') (x ⊗ₜ x')) = (λ_ (𝟙_ D)).inv ≫
      ((ε F ≫ F.map (v V x)) ⊗ₘ (ε F ≫ F.map (v V' x'))) ≫
        μ F (ι.obj V).obj (ι.obj V').obj ≫ F.map (μ ι V V').1
    rw [reassoc_of% map_unitPair F (v V x) (v V' x'), ← F.map_comp, hμ, Category.assoc]

/-- The functor between equivariantizations of an equivariant linear monoidal functor carries an
embedding of the representations to one. -/
theorem IsRepEmbedding.comp_mapFunctor (hι : IsRepEmbedding ι) {D : Type u'} [Category.{v'} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] {T' : GroupAction G D} {F : C ⥤ D}
    [F.Monoidal] [F.Additive] [Functor.Linear k F] {e : ∀ g : G, T.F g ⋙ F ≅ F ⋙ T'.F g}
    [∀ g, NatTrans.IsMonoidal (e g).hom] (hγ : CompatibleWithγ F e) :
    IsRepEmbedding (ι ⋙ mapFunctor hγ) :=
  let ⟨_, hv⟩ := hι
  ⟨_, hv.comp_mapFunctor hγ⟩

/-- Morphisms out of an embedding of the representations are equal when they agree on the
vectors. -/
theorem IsRepEmbeddingVia.natTrans_ext (hv : IsRepEmbeddingVia ι v) {ι' : Rep.FinDim k G ⥤ Equivariant T}
    {φ φ' : ι ⟶ ι'}
    (h : ∀ V x, v V x ≫ (φ.app V).1 = v V x ≫ (φ'.app V).1) : φ = φ' :=
  NatTrans.ext <| funext fun V => Equivariant.hom_ext
    ((hv.2.1 V _).1 (LinearMap.ext fun x => h V x))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [∀ g, (T.F g).Additive]

/-- Two embeddings of the representations are monoidally isomorphic, by an isomorphism that
carries the vectors of the one to those of the other. -/
theorem IsRepEmbeddingVia.exists_iso (hv₀ : IsRepEmbeddingVia ι v) {ι' : Rep.FinDim k G ⥤ Equivariant T}
    [ι'.Monoidal] {v' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι'.obj V).obj)}
    (hv₀' : IsRepEmbeddingVia ι' v') :
    ∃ φ : ι ≅ ι', NatTrans.IsMonoidal φ.hom ∧ ∀ V x, v V x ≫ (φ.hom.app V).1 = v' V x := by
  obtain ⟨hnat, hbij, heq, hε, hμ⟩ := hv₀
  obtain ⟨hnat', hbij', heq', hε', hμ'⟩ := hv₀'
  have hu : ∀ V, IsUnitMultiple (v V) := fun V =>
    haveI : Module.Finite k V.obj.V := V.property
    isUnitMultiple_of_bijective _ (hbij V)
  have hu' : ∀ V, IsUnitMultiple (v' V) := fun V =>
    haveI : Module.Finite k V.obj.V := V.property
    isUnitMultiple_of_bijective _ (hbij' V)
  have hv : ∀ V, IsEquivariantVec T (ι.obj V) (fun g => V.obj.ρ g) (v V) := fun V g x => by
    rw [← cancel_epi (ε (T.F g)), Functor.Monoidal.ε_η_assoc, heq]
  have hv' : ∀ V, IsEquivariantVec T (ι'.obj V) (fun g => V.obj.ρ g) (v' V) := fun V g x => by
    rw [← cancel_epi (ε (T.F g)), Functor.Monoidal.ε_η_assoc, heq']
  let φ : ι ≅ ι' := NatIso.ofComponents
    (fun V => isoMk ((hu V).compare (hu' V))
      ((hv V).isHom (hv' V) (hu V) _ LinearMap.id
        (fun x => IsUnitMultiple.comp_compare_hom _ _ x) (fun _ _ => rfl)))
    (fun {V W} f => hom_ext ((hu V).hom_ext fun x => by
      change v V x ≫ (ι.map f).1 ≫ ((hu W).compare (hu' W)).hom =
        v V x ≫ ((hu V).compare (hu' V)).hom ≫ (ι'.map f).1
      rw [← reassoc_of% hnat V W f x, IsUnitMultiple.comp_compare_hom,
        IsUnitMultiple.comp_compare_hom_assoc, hnat']))
  refine ⟨φ, ⟨hom_ext ?_, fun V W => hom_ext ?_⟩,
    fun V x => IsUnitMultiple.comp_compare_hom (hu V) (hu' V) x⟩
  · change (ε ι).1 ≫ ((hu _).compare (hu' _)).hom = (ε ι').1
    rw [← hε, ← hε']
    exact IsUnitMultiple.comp_compare_hom _ _ _
  · rw [comp_val, comp_val, tensorHom_val]
    refine ((hu V).tensor (hu W)).hom_ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
    | tmul x y =>
      change ((λ_ (𝟙_ C)).inv ≫ (v V x ⊗ₘ v W y)) ≫ (μ ι V W).1 ≫
          ((hu (V ⊗ W)).compare (hu' (V ⊗ W))).hom =
        ((λ_ (𝟙_ C)).inv ≫ (v V x ⊗ₘ v W y)) ≫
          (((hu V).compare (hu' V)).hom ⊗ₘ ((hu W).compare (hu' W)).hom) ≫ (μ ι' V W).1
      rw [Category.assoc, Category.assoc, ← reassoc_of% hμ V W x y,
        IsUnitMultiple.comp_compare_hom, tensorHom_comp_tensorHom_assoc,
        IsUnitMultiple.comp_compare_hom, IsUnitMultiple.comp_compare_hom, hμ']

/-- Two embeddings of the representations are monoidally isomorphic. -/
theorem IsRepEmbedding.exists_iso (hι : IsRepEmbedding ι) {ι' : Rep.FinDim k G ⥤ Equivariant T}
    [ι'.Monoidal] (hι' : IsRepEmbedding ι') : ∃ φ : ι ≅ ι', NatTrans.IsMonoidal φ.hom :=
  let ⟨_, hv⟩ := hι
  let ⟨_, hv'⟩ := hι'
  let ⟨φ, hφ, _⟩ := hv.exists_iso hv'
  ⟨φ, hφ⟩

end Equivariant

end TensorCat
