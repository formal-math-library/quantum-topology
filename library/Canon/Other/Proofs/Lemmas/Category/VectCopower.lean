import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.MonoidalExtension
import Canon.Other.Proofs.Lemmas.Category.GeneratorExtension
import Canon.Other.Proofs.Lemmas.Category.Split.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.VectBalanced
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Vector spaces act through the unit object

For an abelian linear monoidal category there is an additive linear monoidal functor out of
finite-dimensional vector spaces: it sends the field to the unit object and is determined by this.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 4.2.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k]

/-- The line splits finite-dimensional vector spaces. -/
theorem FGModuleCat.isSplittingFamily_unit :
    IsSplittingFamily k fun _ : Unit => 𝟙_ (FGModuleCat.{w} k) where
  eq_zero i j h := absurd (Subsingleton.elim i j) h
  exists_smul _ f := FGModuleCat.exists_eq_smul_id f
  id_ne_zero _ := by
    have : Simple (𝟙_ (FGModuleCat.{w} k)) := FGModuleCat.simple_self k
    exact id_nonzero _
  id_mem_span X := by
    obtain ⟨n, p, s, h⟩ := FGModuleCat.exists_sum_unit (k := k) X
    rw [← h]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨(), p i, s i, rfl⟩

/-- The functor from a point that picks the unit object is monoidal. -/
@[implicit_reducible]
def unitPointMonoidal (W : Type u) [Category.{v} W] [MonoidalCategory W] :
    (Discrete.functor fun _ : PUnit.{1} => 𝟙_ W).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ _
      μIso_hom_natural_left := fun {X Y} f Z => by
        obtain rfl : X = Y := Subsingleton.elim _ _
        obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
        simp
      μIso_hom_natural_right := fun {X Y} Z f => by
        obtain rfl : X = Y := Subsingleton.elim _ _
        obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
        simp
      associativity := fun X Y Z => by
        simp only [Subsingleton.elim (α_ X Y Z).hom (𝟙 _)]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        change (λ_ (𝟙_ W)).hom ▷ 𝟙_ W ≫ (λ_ (𝟙_ W)).hom = _
        monoidal
      left_unitality := fun X => by
        simp only [Subsingleton.elim (λ_ X).hom (eqToHom (Subsingleton.elim _ _))]
        simp
      right_unitality := fun X => by
        simp only [Subsingleton.elim (ρ_ X).hom (eqToHom (Subsingleton.elim _ _))]
        simp [unitors_equal] }

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k C) in
/-- There is an additive linear monoidal functor from finite-dimensional vector spaces. -/
theorem exists_monoidal_copower :
    ∃ (T : FGModuleCat.{w} k ⥤ C) (_ : T.Monoidal), T.Additive ∧ T.Linear k := by
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨T, hTa, hTl, hT⟩ :=
    (FGModuleCat.isSplittingFamily_unit (k := k)).exists_functor fun _ => 𝟙_ C
  let b : Discrete PUnit.{1} ⥤ FGModuleCat.{w} k := Discrete.functor fun _ => 𝟙_ _
  let Φ : Discrete PUnit.{1} ⥤ C := Discrete.functor fun _ => 𝟙_ C
  let _ : b.Monoidal := unitPointMonoidal _
  let _ : Φ.Monoidal := unitPointMonoidal _
  let τ : b ⋙ T ≅ Φ := NatIso.ofComponents (fun _ => (hT ()).some) fun {X Y} f => by
    obtain rfl : X = Y := Subsingleton.elim _ _
    obtain rfl : f = 𝟙 X := Subsingleton.elim _ _
    simp
  obtain ⟨hM, -⟩ := exists_monoidal_extension (b := b)
    (Adm := fun F : FGModuleCat.{w} k ⥤ C => F.Additive ∧ F.Linear k)
    (fun F G hF hG => by
      obtain ⟨_, _⟩ := hF
      obtain ⟨_, _⟩ := hG
      refine ⟨fun η η' h => NatTrans.ext (funext fun X => ?_), fun θ => ?_⟩
      · refine hom_ext_of_generator F (FGModuleCat.exists_sum_unit (k := k)) fun t => ?_
        rw [η.naturality, η'.naturality]
        exact congrArg (· ≫ G.map t) (congr_app h ⟨PUnit.unit⟩)
      · obtain ⟨η, hη⟩ := exists_natTrans_of_generator F G (FGModuleCat.exists_sum_unit (k := k))
          FGModuleCat.exists_eq_smul_id (θ.app ⟨PUnit.unit⟩)
        exact ⟨η, NatTrans.ext (funext fun _ => hη)⟩)
    ⟨hTa, hTl⟩
    (fun F A hF => by
      obtain ⟨_, _⟩ := hF
      exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩)
    (fun F A hF => by
      obtain ⟨_, _⟩ := hF
      exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩)
    (Φ := Φ) τ
  exact ⟨T, hM, hTa, hTl⟩

end Canon
