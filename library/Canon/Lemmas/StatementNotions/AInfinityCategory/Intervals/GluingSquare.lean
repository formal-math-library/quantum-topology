/-
Families of embeddings of adjacent intervals that fit together.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.ConstantComplexes
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Category
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Contraction
import Canon.Lemmas.StatementNotions.ChainPairing.ContractibleAction

/-!
# Families on adjacent intervals

Let the chains on the families of embeddings act on complexes so that single homeomorphisms act as
they do on the complexes.  Then families on two adjacent intervals act on what is glued together, up
to homotopy, through the two parts.  For the families are contractible, so that both actions are the
one of any single homeomorphism that respects the division of the intervals.

## Main results

* `PLBlob.intervalEmbeddings.exists_vertex`: homeomorphisms are embeddings.
* `PLBlob.GluingMap.nonempty_homotopy_families`: the actions of families on adjacent
  intervals.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions StatementNotions.ChainPairing FieldTheoryResults.BlobAction

universe u w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K]

/-- Every homeomorphism of intervals is a vertex of the simplicial set of embeddings. -/
theorem intervalEmbeddings.exists_vertex {T : Set (Icc (0 : ℝ) 1)} (hT : T ⊆ {0, 1})
    {J J' : OneBall} (f : J ⟶ J') :
    ∃ φ : (intervalEmbeddings.{w} T J J') _⦋0⦌, ∀ p u, φ.down.1 p u = f.1 u := by
  refine ⟨⟨fun _ => f.1, f.1.isPL.isPLFamily,
    fun _ => f.2.strictMono_of_injective (EquivLike.injective f.1), fun p t ht => ?_⟩,
    fun _ _ => rfl⟩
  rcases hT ht with rfl | rfl
  · exact (congrArg f.1 (OneBall.map_first (OneBall.param J))).trans
      ((OneBall.map_first f).trans (OneBall.map_first (OneBall.param J')).symm)
  · exact (congrArg f.1 (OneBall.map_last (OneBall.param J))).trans
      ((OneBall.map_last f).trans (OneBall.map_last (OneBall.param J')).symm)

/-- Let the chains on the families of embeddings act on the values of `F`, `G` and `H` so that every
homeomorphism acts as it does on these.  Then families on adjacent intervals act, up to homotopy, on
what a natural gluing map makes of values of `F` and `G` as they act on these. -/
theorem GluingMap.nonempty_homotopy_families
    {F G H : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {m : GluingMap F G H} (hm : m.IsNatural)
    {S T U : Set (Icc (0 : ℝ) 1)} {eF : ∀ J J', familyChains K S J J' ⊗ F.obj J ⟶ F.obj J'}
    {eG : ∀ J J', familyChains K T J J' ⊗ G.obj J ⟶ G.obj J'}
    {eH : ∀ J J', familyChains K U J J' ⊗ H.obj J ⟶ H.obj J'}
    (hF : ∀ {J J'} (f : J ⟶ J'), ∃ φ : (intervalEmbeddings S J J') _⦋0⦌,
      unitHom (simplexChain K φ) ▷ _ ≫ eF J J' = (λ_ _).hom ≫ F.map f)
    (hG : ∀ {J J'} (f : J ⟶ J'), ∃ φ : (intervalEmbeddings T J J') _⦋0⦌,
      unitHom (simplexChain K φ) ▷ _ ≫ eG J J' = (λ_ _).hom ≫ G.map f)
    (hH : ∀ {J J'} (f : J ⟶ J'), ∃ φ : (intervalEmbeddings U J J') _⦋0⦌,
      unitHom (simplexChain K φ) ▷ _ ≫ eH J J' = (λ_ _).hom ≫ H.map f)
    {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b') (hbc' : b' < c')
    {L M : SSet.{w}} (i : L ⟶ intervalEmbeddings S (.mk hab) (.mk hab'))
    (j : M ⟶ intervalEmbeddings T (.mk hbc) (.mk hbc'))
    (k : L ⊗ M ⟶ intervalEmbeddings U (.mk (hab.trans hbc)) (.mk (hab'.trans hbc'))) :
    Nonempty (Homotopy (((shuffleMap K L M ≫ SSet.chainComplexMap k _) ⊗ₘ m hab hbc) ≫ eH _ _)
      (exchange _ _ _ _ ≫ ((SSet.chainComplexMap i _ ▷ _ ≫ eF _ _) ⊗ₘ
        (SSet.chainComplexMap j _ ▷ _ ≫ eG _ _)) ≫ m hab' hbc')) := by
  obtain ⟨h, hb⟩ := OneBall.exists_hom_apply_eq hab hbc hab' hbc'
  obtain ⟨f, g, hf, hg⟩ := OneBall.exists_restrict hab hbc hab' hbc' h hb
  obtain ⟨_, hφ⟩ := hF f
  obtain ⟨_, hψ⟩ := hG g
  obtain ⟨_, hχ⟩ := hH h
  obtain ⟨h1⟩ := nonempty_homotopy_augmentation (intervalEmbeddings.contraction _ _ _) i _ hφ
  obtain ⟨h2⟩ := nonempty_homotopy_augmentation (intervalEmbeddings.contraction _ _ _) j _ hψ
  obtain ⟨h3⟩ := nonempty_homotopy_augmentation (intervalEmbeddings.contraction _ _ _) k _ hχ
  refine ⟨(Homotopy.ofEq ?_).trans ((h3.compLeft (_ ◁ m hab hbc ≫ shuffleMap K L M ▷ _)).trans
    ((Homotopy.ofEq ?_).trans
      (((tensorHomotopy h1 h2).symm.compRight (m hab' hbc')).compLeft (exchange _ _ _ _))))⟩
  · simp only [tensorHom_def', comp_whiskerRight, Category.assoc]
  · have e1 : shuffleMap K L M ▷ H.obj (.mk (hab.trans hbc)) ≫ augmentation K (L ⊗ M) ▷ _ =
        (augmentation K L ⊗ₘ augmentation K M) ▷ _ ≫ (λ_ _).hom ▷ _ := by
      rw [← comp_whiskerRight, shuffleMap_augmentation, comp_whiskerRight]
    have e2 : (augmentation K L ▷ F.obj (.mk hab) ≫ (λ_ _).hom ≫ F.map f) ⊗ₘ
        (augmentation K M ▷ G.obj (.mk hbc) ≫ (λ_ _).hom ≫ G.map g) =
        (augmentation K L ▷ F.obj (.mk hab) ⊗ₘ augmentation K M ▷ G.obj (.mk hbc)) ≫
          ((λ_ _).hom ⊗ₘ (λ_ _).hom) ≫ (F.map f ⊗ₘ G.map g) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    have e3 := whiskerRight_exchange (augmentation K L) (augmentation K M) (F.obj (.mk hab))
      (G.obj (.mk hbc))
    have e4 := exchange_unit (F.obj (.mk hab)) (G.obj (.mk hbc))
    rw [e2, Category.assoc, Category.assoc, reassoc_of% e1, Category.assoc,
      ← hm hab hbc hab' hbc' f g h hf hg, ← reassoc_of% e3, reassoc_of% e4, whisker_exchange_assoc,
      whisker_exchange_assoc, leftUnitor_naturality_assoc]

end PLBlob

end
