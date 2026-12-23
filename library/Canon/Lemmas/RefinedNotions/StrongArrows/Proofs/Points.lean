import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.AlgImages
import Canon.Lemmas.HigherCat.AlgUpleTrivial
import Canon.Lemmas.HigherCat.RowAlgZero
import Canon.Lemmas.RefinedNotions.StrongArrows.Exchange
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# Maps to the algebras of a row

A family of maps to a power of a row is a family of algebras of the row if it lies over the pointed
finite sets and its members are algebras of the row. The same holds for composite algebras in a
symmetric monoidal infinity-category.

## Main results

* `RefinedNotions.exists_hom_rowAlg`
* `RefinedNotions.exists_hom_compositeAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows FieldTheoryResults.DefectTriple

namespace RefinedNotions

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {I : Fin n → SimplexCategory}
  {l : Fin m → SimplexCategory} {T : SSet.{u}}

/-- The algebras of a row lie over the base. -/
private theorem uncurry_comp_rowMaps (G : T ⟶ (rowAlg π n k I l : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ rowMaps π n k I l) ≫ snd _ _ =
      fst _ _ ≫ NDelta.overProj.{u} I := by
  have h : Subcomplex.range (G ≫ (rowAlg π n k I l).ι) ≤
      fibre ((ihom (NDelta.over.{u} I)).map (deltaPower.proj (π.app (op l)) n k))
        (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
    rintro Δ _ ⟨x, rfl⟩
    exact (G.app Δ x).2.1.1
  refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
  refine Eq.trans (congrArg MonoidalClosed.uncurry ?_) (MonoidalClosed.uncurry_curry _)
  refine Eq.trans ?_ (HigherCat.const_homVertexEquiv _)
  have e := congrArg (Subcomplex.lift _ h ≫ ·) (fibre_ι_comp
    ((ihom (NDelta.over.{u} I)).map (deltaPower.proj (π.app (op l)) n k))
      (homVertexEquiv _ _ (NDelta.overProj.{u} I)))
  refine Eq.trans ?_ (e.trans (comp_const _ _))
  refine Eq.trans ?_ ((congrArg (· ≫ _) (Subcomplex.lift_ι _ h)).symm.trans (Category.assoc _ _ _))
  simp only [Category.assoc, deltaPower.proj, Functor.map_comp]

/-- The powers of a row lie over the powers of the base. -/
private theorem uncurry_comp_rowMaps_fst_map (G : T ⟶ (rowAlg π n k I l : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ rowMaps π n k I l) ≫ fst _ _ ≫
        (ihom (gammaUnder.{u}.obj (op k))).map (π.app (op l)) =
      fst _ _ ≫ MonoidalClosed.curry
        (gammaUnder.{u}.obj (op k) ◁ NDelta.overProj.{u} I ≫ gammaBase.{u} n k) := by
  rw [MonoidalClosed.curry_natural_left, ← Category.assoc (fst _ _), ← uncurry_comp_rowMaps G,
    Category.assoc, ← Category.assoc G, MonoidalClosed.uncurry_natural_right, Category.assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) (deltaPower_ι_fst_comp (π.app (op l)) n k)

/-- Families of maps whose members are algebras of a row are families of algebras of the row. -/
theorem exists_hom_rowAlg (g : T ⟶ (ihom (NDelta.over.{u} I)).obj (rowBase 𝒱 n k l))
    (h : total g ≫ (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
      _ ◁ (fst _ _ ≫ NDelta.overProj.{u} I) ≫ gammaBase.{u} n k)
    (h' : MonoidalClosed.uncurry g ≫ snd _ _ = fst _ _ ≫ NDelta.overProj.{u} I)
    (hv : ∀ t : T _⦋0⦌, ∃ x : (rowAlg π n k I l : SSet.{u}) _⦋0⦌,
      (rowMaps π n k I l).app _ x = g.app _ t) :
    ∃ G : T ⟶ (rowAlg π n k I l : SSet.{u}), G ≫ rowMaps π n k I l = g := by
  have hr : Subcomplex.range g ≤ rowImage π n k I l := by
    have h₁ : Subcomplex.range (MonoidalClosed.uncurry g) ≤ powerEq π n k l := by
      have e : MonoidalClosed.uncurry g ≫ fst _ _ ≫ (ihom _).map
          (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
            MonoidalClosed.uncurry g ≫ snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
        refine MonoidalClosed.uncurry_injective ?_
        rw [← Category.assoc, ← Category.assoc, h']
        refine (MonoidalClosed.uncurry_natural_right _ _).trans (h.trans ?_)
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      rintro Δ _ ⟨x, rfl⟩
      exact congrArg (fun φ => φ.app Δ x) e
    have h₂ : g ≫ (ihom _).map (snd _ (NDelta.{u} n)) =
        SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} I)) := by
      rw [HigherCat.const_homVertexEquiv, ← h', MonoidalClosed.curry_natural_right,
        MonoidalClosed.curry_uncurry]
    rintro Δ _ ⟨x, rfl⟩
    refine mem_rowImage_of_vertices ?_ (range_le_fibre _ _ _ h₂ _ ⟨x, rfl⟩) fun v => ?_
    · refine ⟨(MonoidalClosed.curry (Subcomplex.lift _ h₁)).app Δ x, ?_⟩
      have e : MonoidalClosed.curry (Subcomplex.lift _ h₁) ≫
          (ihom _).map (powerEq π n k l).ι = g := by
        rw [← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]
      exact congrArg (fun φ => φ.app Δ x) e
    · obtain ⟨y, hy⟩ := hv (T.map v.op x)
      rw [← NatTrans.naturality_apply, ← hy]
      exact ⟨y.1, y.2, rfl⟩
  have hi : Subcomplex.range (rowMaps π n k I l) = rowImage π n k I l :=
    (Subcomplex.range_comp _ _).trans (congrArg (Subcomplex.image · _) (Subfunctor.range_ι _))
  have : Mono (rowMaps π n k I l) := mono_comp _ _
  exact exists_fac_mono _ g (hr.trans hi.ge)

/-- Families of algebras of a row lie over the pointed finite sets. -/
theorem total_comp_rowMaps (G : T ⟶ (rowAlg π n k I l : SSet.{u})) :
    total (G ≫ rowMaps π n k I l) ≫ (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) =
      _ ◁ (fst _ _ ≫ NDelta.overProj.{u} I) ≫ gammaBase.{u} n k := by
  refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
  refine (congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans
    (uncurry_comp_rowMaps_fst_map G))).trans ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalCategory.whiskerLeft_comp_assoc]

section Composite

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The composite algebras in a power, as maps to the simplicial set containing the power. -/
noncomputable abbrev algMaps (n : ℕ) (k : SegalGamma) (I : Fin n → SimplexCategory) :
    (compositeAlg (deltaPower.proj q n k) I : SSet.{u}) ⟶ (ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n) :=
  (compositeAlg (deltaPower.proj q n k) I).ι ≫ (ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι

variable {q}

/-- Families of composite algebras are families of algebras of constant rows. -/
theorem exists_rowAlg_constRows (G : T ⟶ (compositeAlg (deltaPower.proj q n k) I : SSet.{u})) :
    ∃ G' : T ⟶ (rowAlg (constRows 0 q) n k I (zeroIndex 0) : SSet.{u}),
      G' ≫ rowMaps (constRows 0 q) n k I (zeroIndex 0) = G ≫ algMaps q n k I :=
  ⟨G ≫ Subcomplex.homOfLE (rowAlg_zeroIndex (constRows 0 q) n k I).ge, Category.assoc _ _ _⟩

/-- Families of composite algebras lie over the pointed finite sets. -/
theorem total_comp_algMaps (G : T ⟶ (compositeAlg (deltaPower.proj q n k) I : SSet.{u})) :
    total (G ≫ algMaps q n k I) ≫ q =
      _ ◁ (fst _ _ ≫ NDelta.overProj.{u} I) ≫ gammaBase.{u} n k := by
  obtain ⟨G', e⟩ := exists_rowAlg_constRows G
  rw [← e]
  exact total_comp_rowMaps G'

/-- Families of composite algebras have their shape as projection. -/
theorem uncurry_comp_algMaps_snd (G : T ⟶ (compositeAlg (deltaPower.proj q n k) I : SSet.{u})) :
    MonoidalClosed.uncurry (G ≫ algMaps q n k I) ≫ snd _ _ = fst _ _ ≫ NDelta.overProj.{u} I := by
  obtain ⟨G', e⟩ := exists_rowAlg_constRows G
  rw [← e]
  exact uncurry_comp_rowMaps G'

/-- The vertices of the simplicial set of composite algebras are the composite algebras. -/
theorem exists_isComposite (x : (compositeAlg (deltaPower.proj q n k) I : SSet.{u}) _⦋0⦌) :
    ∃ M, DeltaAlg.IsComposite (deltaPower.proj q n k) I M ∧
      M ≫ (deltaPower q n k).ι = (homVertexEquiv _ _).symm ((algMaps q n k I).app _ x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨M, rfl⟩ := (homVertexEquiv _ _).surjective x
  exact ⟨M, (homVertexEquiv_mem_compositeAlg_iff _ I M).1 hx, rfl⟩

/-- Families of maps whose members are composite algebras are families of composite algebras. -/
theorem exists_hom_compositeAlg
    (g : T ⟶ (ihom (NDelta.over.{u} I)).obj
      ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n))
    (h : total g ≫ q = _ ◁ (fst _ _ ≫ NDelta.overProj.{u} I) ≫ gammaBase.{u} n k)
    (h' : MonoidalClosed.uncurry g ≫ snd _ _ = fst _ _ ≫ NDelta.overProj.{u} I)
    (hv : ∀ t : T _⦋0⦌, ∃ M, DeltaAlg.IsComposite (deltaPower.proj q n k) I M ∧
      M ≫ (deltaPower q n k).ι = (homVertexEquiv _ _).symm (g.app _ t)) :
    ∃ G : T ⟶ (compositeAlg (deltaPower.proj q n k) I : SSet.{u}), G ≫ algMaps q n k I = g := by
  obtain ⟨G, hG⟩ := exists_hom_rowAlg (π := constRows 0 q) (l := zeroIndex 0) g h h' fun t => by
    obtain ⟨M, hM, e⟩ := hv t
    exact ⟨⟨homVertexEquiv _ _ M, (rowAlg_zeroIndex (constRows 0 q) n k I).ge _
      ((homVertexEquiv_mem_compositeAlg_iff _ I M).2 hM)⟩, (Equiv.eq_symm_apply _).1 e⟩
  exact ⟨G ≫ Subcomplex.homOfLE (rowAlg_zeroIndex (constRows 0 q) n k I).le,
    (Category.assoc _ _ _).trans hG⟩

end Composite

end RefinedNotions
