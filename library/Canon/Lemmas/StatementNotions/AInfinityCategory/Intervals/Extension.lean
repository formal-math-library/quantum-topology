/-
A-infinity categories, with actions extended to all intervals.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.EmbeddingsActTrivially
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.ExtendedAction

/-!
# Extension to all intervals

In an A∞ `1`-category the families of embeddings of the unit interval in itself act.  Carried over
by the affine homeomorphisms of the unit interval to the others, this is an action of the families
of embeddings between any two intervals.

## Main definitions

* `PLBlob.AInfinityCategory.intervalFamilies A x y J J'`: the action.

## Main results

* `PLBlob.AInfinityCategory.intervalFamilies_homeo`,
  `PLBlob.AInfinityCategory.intervalFamilies_collar`: the action of single homeomorphisms and collar
  maps.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.AInfinityCategory

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (A : AInfinityCategory hom)

/-- The action of the chains on the families of embeddings between two intervals. -/
def intervalFamilies (x y : Obj) (J J' : OneBall) :
    familyChains K ∅ J J' ⊗ (hom x y).obj J ⟶ (hom x y).obj J' :=
  extendedAction (hom x y) (A.families x y) J J'

theorem vertex_intervalFamilies (x y : Obj) {J J' : OneBall}
    (φ : (intervalEmbeddings ∅ J J') _⦋0⦌) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (f : J ⟶ .mk hab)
    (hf : ∀ p u, (((OneBall.param J').1.symm (φ.down.1 p u) : Icc (0 : ℝ) 1) : ℝ) = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ A.intervalFamilies x y J J' =
      (λ_ _).hom ≫ (hom x y).map f ≫ GluingMap.padAbove (A.comp x y y) (A.product y) hab hb ≫
        GluingMap.padBelow (A.comp x x y) (A.product x) ha (hab.trans_le hb) ≫
          (hom x y).map (OneBall.paramIso J').hom := by
  refine (vertex_extendedAction φ (A.families_vertex x y
    ((intervalEmbeddings.toUnit ∅ J J').app _ φ).down ha hab hb
      ((OneBall.paramIso J).hom ≫ f) fun p u => hf p _)).trans ?_
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- A single homeomorphism acts as it does on the complexes of morphisms. -/
theorem intervalFamilies_homeo (x y : Obj) {J J' : OneBall} (f : J ⟶ J')
    (φ : (intervalEmbeddings ∅ J J') _⦋0⦌) (hφ : ∀ p u, φ.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ A.intervalFamilies x y J J' =
      (λ_ _).hom ≫ (hom x y).map f := by
  refine (A.vertex_intervalFamilies x y φ le_rfl zero_lt_one le_rfl
    (f ≫ (OneBall.paramIso J').inv) fun p u => ?_).trans ?_
  · exact congrArg (fun v => (((OneBall.param J').1.symm v : Icc (0 : ℝ) 1) : ℝ)) (hφ p u)
  · rw [GluingMap.padAbove_refl, GluingMap.padBelow_refl, Category.id_comp, Category.id_comp,
      ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A single collar map glues product morphisms on and maps the result back by a homeomorphism. -/
theorem intervalFamilies_collar (x y : Obj) {a' a b b' : ℝ} (ha : a' ≤ a) (hab : a < b)
    (hb : b ≤ b') (s : OneBall.mk (ha.trans_lt (hab.trans_le hb)) ⟶ .mk hab)
    (φ : (intervalEmbeddings ∅ (.mk hab) (.mk hab)) _⦋0⦌)
    (hφ : ∀ p (u : Icc a b) (v : Icc a' b'), (u : ℝ) = v → φ.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ A.intervalFamilies x y (.mk hab) (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padAbove (A.comp x y y) (A.product y) hab hb ≫
        GluingMap.padBelow (A.comp x x y) (A.product x) ha (hab.trans_le hb) ≫ (hom x y).map s := by
  obtain ⟨K, f, h0, h1, hf⟩ := OneBall.exists_restricts (K := .mk hab)
    (s ≫ (OneBall.paramIso (.mk hab)).inv) (Icc_subset_Icc ha hb)
  have hp : 0 ≤ K.1.fst := ((s ≫ (OneBall.paramIso (.mk hab)).inv).1 _).2.1.trans_eq h0.symm
  have hq : K.1.snd ≤ 1 := h1.trans_le ((s ≫ (OneBall.paramIso (.mk hab)).inv).1 _).2.2
  refine (A.vertex_intervalFamilies x y φ hp K.2 hq f fun t u => ?_).trans ?_
  · let v : Icc a' b' := ⟨u, ha.trans u.2.1, u.2.2.trans hb⟩
    exact (congrArg (fun v => (((OneBall.param (.mk hab)).1.symm v : Icc (0 : ℝ) 1) : ℝ))
      (hφ t u v rfl)).trans (hf u v rfl).symm
  · have h := GluingMap.pad_map (A.comp_natural x y y) (A.comp_natural x x y) (A.product_map y)
      (A.product_map x) ha hab hb hp K.2 hq f _ hf
    simp only [GluingMap.pad, Category.assoc] at h
    rw [← reassoc_of% h, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PLBlob.AInfinityCategory

end
