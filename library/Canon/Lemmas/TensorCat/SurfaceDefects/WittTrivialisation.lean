/-
Surface defects are Witt trivialisations of any presentation of `C ⊠ D^rev`.
-/
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductUnique
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.TensorCat.SurfaceDefects.Defect

/-!
# Surface defects as braided equivalences out of `C ⊠ D^rev`

A surface defect gives its trivialisation on pairs of objects.  Let `T : C × D ⥤ P` exhibit a
braided category `P` as `C ⊠ D^rev`.  Then surface defects are the fusion categories `W` with a
linear braided equivalence `P ≌ Z(W)`.

* `TensorCat.SurfaceDefect.ofBraidedEquivalence`: such an equivalence `G` gives a surface defect,
  with `T ⋙ G` as its functor.
* `TensorCat.SurfaceDefect.exists_braidedEquivalence`: the functor of a surface defect is `T ⋙ G`
  for such a `G`, up to a monoidal isomorphism.
* `TensorCat.SurfaceDefect.exists_monoidal_iso`: `G` is unique up to a monoidal isomorphism.
-/

noncomputable section

namespace TensorCat.SurfaceDefect

open CategoryTheory MonoidalCategory

universe w v u u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P]
  {T : C × D ⥤ P} [T.Monoidal]

/-- A fusion category `W` with a linear braided equivalence `G : P ⥤ Z(W)` out of a presentation
`T : C × D ⥤ P` of `C ⊠ D^rev` is a surface defect. -/
def ofBraidedEquivalence (hT : IsDeligneProduct k T)
    (hb : letI := reverseBraiding D; IsProdBraided T) (W : FinTensorCat.{w, v, u} k)
    (hW : IsFusion k W.carrier) (G : P ⥤ DrinfeldCenter W.carrier) [G.Braided] [G.Additive]
    [G.Linear k] [G.IsEquivalence] : SurfaceDefect.{w, v, u} k C D where
  wall := W
  isFusion := hW
  functor := T ⋙ G
  isDeligneProduct := ⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k W.carrier,
    hT.comp_isEquivalence G⟩
  isProdBraided := letI := reverseBraiding D
    FurtherTheorems.SymmetricCentre.isProdBraided_comp_braided hb G

/-- **A surface defect is a Witt trivialisation of `C ⊠ D^rev`**: for each presentation
`T : C × D ⥤ P` of `C ⊠ D^rev` its functor on pairs comes from a linear braided equivalence of `P`
with the centre of its fusion category. -/
theorem exists_braidedEquivalence [MonoidalPreadditive P] (hT : IsDeligneProduct k T)
    (hb : letI := reverseBraiding D; IsProdBraided T) (S : SurfaceDefect.{w, v, u} k C D) :
    ∃ (G : P ⥤ DrinfeldCenter S.wall.carrier) (_ : G.Braided) (e : T ⋙ G ≅ S.functor),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ NatTrans.IsMonoidal e.hom := by
  obtain ⟨P₀, L₀, hI, hφ⟩ := S.isDeligneProduct
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have hS := S.isProdBraided
  let _ := reverseBraiding D
  exact hT.exists_monoidal_equivalence hb hφ hS

omit [BraidedCategory P] in
/-- The equivalence of `C ⊠ D^rev` with the centre that gives the functor of a surface defect is
unique up to a monoidal isomorphism. -/
theorem exists_monoidal_iso (hT : IsDeligneProduct k T) (S : SurfaceDefect.{w, v, u} k C D)
    {G G' : P ⥤ DrinfeldCenter S.wall.carrier} [G.Monoidal] [G'.Monoidal] [G.Additive]
    [G'.Additive] (e : T ⋙ G ≅ S.functor) [NatTrans.IsMonoidal e.hom] (e' : T ⋙ G' ≅ S.functor)
    [NatTrans.IsMonoidal e'.hom] : ∃ ψ : G ≅ G', NatTrans.IsMonoidal ψ.hom := by
  have : NatTrans.IsMonoidal (e ≪≫ e'.symm).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  obtain ⟨ψ, hψ, -⟩ := hT.exists_monoidal_iso (e ≪≫ e'.symm)
  exact ⟨ψ, hψ⟩

end TensorCat.SurfaceDefect

end
