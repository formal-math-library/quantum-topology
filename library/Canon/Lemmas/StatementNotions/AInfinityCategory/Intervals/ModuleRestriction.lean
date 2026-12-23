/-
Modules over A-infinity categories with actions on all marked intervals, restricted to the unit
interval.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Module
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Restriction

/-!
# Modules: restriction to the unit interval

A module over an A∞ `1`-category in which families of homeomorphisms and collar maps act on all
marked intervals restricts to one in which they act on the unit interval.

## Main definitions

* `PLBlob.IntervalRightModule.restrict R`, `PLBlob.IntervalLeftModule.restrict L`: the restrictions.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : IntervalCategory hom}

namespace IntervalRightModule

variable {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (R : IntervalRightModule A M)

/-- The action of the families of embeddings of the unit interval in itself that fix `0`. -/
def unitFamilies (x : Obj) : (embeddingChains K {0}).X ⊗ (M x).obj .unit ⟶ (M x).obj .unit :=
  intervalEmbeddings.ofUnitChains K {0} ▷ _ ≫ R.families x .unit .unit

/-- A single embedding moves an element to the image and glues a product morphism on. -/
theorem vertexChain_unitFamilies (x : Obj) (φ : (embeddings {0}) _⦋0⦌) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1) (f : OneBall.unit ⟶ .mk hb)
    (hf : ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) :
    vertexChain K φ ▷ _ ≫ R.unitFamilies x =
      (λ_ _).hom ≫ (M x).map f ≫ GluingMap.padAbove (R.act x x) (A.product x) hb hb' := by
  obtain ⟨a', b', ha', hb'', s, hs⟩ := OneBall.exists_extension le_rfl hb hb' f
  obtain rfl : a' = 0 := congrArg Subtype.val (EquivLike.injective s.1 ((OneBall.map_first s).trans
    (Subtype.ext ((congrArg Subtype.val (OneBall.map_first f)).symm.trans
      (hs ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨0, ha', zero_le_one.trans hb''⟩ rfl)))))
  rw [unitFamilies, ← comp_whiskerRight_assoc, vertexChain_ofUnitChains]
  refine (R.families_collar x zero_lt_one hb'' s _ fun p u v huv => ?_).trans ?_
  · exact Subtype.ext ((hf p u).trans (hs u v huv))
  · exact congrArg _ (GluingMap.padAbove_map zero_lt_one (R.act_natural x x) (A.product_map x) hb
      hb'' hb' f s hs)

/-- The identity of the unit interval acts as the identity. -/
theorem vertexChain_one_unitFamilies (x : Obj) :
    vertexChain K 1 ▷ _ ≫ R.unitFamilies x = (λ_ _).hom :=
  (R.vertexChain_unitFamilies x 1 zero_lt_one le_rfl (𝟙 _) fun _ _ => rfl).trans (by simp)

/-- The **restriction** of the actions on all marked intervals to the unit interval. -/
def restrict : A.restrict.RightModule M where
  act := R.act
  act_natural := R.act_natural
  act_assoc := R.act_assoc
  families := R.unitFamilies
  families_coherent x := isCoherentAction_of_vertex (R.vertexChain_one_unitFamilies x)
  families_vertex := R.vertexChain_unitFamilies
  families_below x y _ _ _ f := actsOnPart_of_vertex f (R.vertexChain_one_unitFamilies x)
    (R.vertexChain_one_unitFamilies y) _
  families_above x y _ _ _ f := actsOnPart_of_vertex f (A.vertexChain_one_unitFamilies x y)
    (R.vertexChain_one_unitFamilies y) _

end IntervalRightModule

namespace IntervalLeftModule

variable {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (L : IntervalLeftModule A N)

/-- The action of the families of embeddings of the unit interval in itself that fix `1`. -/
def unitFamilies (x : Obj) : (embeddingChains K {1}).X ⊗ (N x).obj .unit ⟶ (N x).obj .unit :=
  intervalEmbeddings.ofUnitChains K {1} ▷ _ ≫ L.families x .unit .unit

/-- A single embedding moves an element to the image and glues a product morphism on. -/
theorem vertexChain_unitFamilies (x : Obj) (φ : (embeddings {1}) _⦋0⦌) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a < 1) (f : OneBall.unit ⟶ .mk ha')
    (hf : ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) :
    vertexChain K φ ▷ _ ≫ L.unitFamilies x =
      (λ_ _).hom ≫ (N x).map f ≫ GluingMap.padBelow (L.act x x) (A.product x) ha ha' := by
  obtain ⟨a', b', ha'', hb', s, hs⟩ := OneBall.exists_extension ha ha' le_rfl f
  obtain rfl : b' = 1 := congrArg Subtype.val (EquivLike.injective s.1 ((OneBall.map_last s).trans
    (Subtype.ext ((congrArg Subtype.val (OneBall.map_last f)).symm.trans
      (hs ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨1, ha''.trans zero_le_one, hb'⟩ rfl)))))
  rw [unitFamilies, ← comp_whiskerRight_assoc, vertexChain_ofUnitChains]
  refine (L.families_collar x ha'' zero_lt_one s _ fun p u v huv => ?_).trans ?_
  · exact Subtype.ext ((hf p u).trans (hs u v huv))
  · exact congrArg _ (GluingMap.padBelow_map (L.act_natural x x) (A.product_map x) ha'' zero_lt_one
      ha ha' f s hs)

/-- The identity of the unit interval acts as the identity. -/
theorem vertexChain_one_unitFamilies (x : Obj) :
    vertexChain K 1 ▷ _ ≫ L.unitFamilies x = (λ_ _).hom :=
  (L.vertexChain_unitFamilies x 1 le_rfl zero_lt_one (𝟙 _) fun _ _ => rfl).trans (by simp)

/-- The **restriction** of the actions on all marked intervals to the unit interval. -/
def restrict : A.restrict.LeftModule N where
  act := L.act
  act_natural := L.act_natural
  act_assoc := L.act_assoc
  families := L.unitFamilies
  families_coherent x := isCoherentAction_of_vertex (L.vertexChain_one_unitFamilies x)
  families_vertex := L.vertexChain_unitFamilies
  families_below x y _ _ _ f := actsOnPart_of_vertex f (A.vertexChain_one_unitFamilies x y)
    (L.vertexChain_one_unitFamilies x) _
  families_above x y _ _ _ f := actsOnPart_of_vertex f (L.vertexChain_one_unitFamilies y)
    (L.vertexChain_one_unitFamilies x) _

end IntervalLeftModule

namespace AInfinityCategory.RightModule

variable {A : AInfinityCategory hom} {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  (R : A.RightModule M)

/-- On all marked intervals a single homeomorphism acts as it does on the complexes of the module. -/
theorem extendedAction_homeo (x : Obj) {J J' : OneBall} (f : J ⟶ J')
    (φ : (intervalEmbeddings {0} J J') _⦋0⦌) (hφ : ∀ p u, φ.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ extendedAction (M x) (R.families x) J J' =
      (λ_ _).hom ≫ (M x).map f := by
  refine (vertex_extendedAction φ (g := (M x).map
    ((OneBall.paramIso J).hom ≫ f ≫ (OneBall.paramIso J').inv)) ?_).trans ?_
  · refine (R.families_vertex x _ zero_lt_one le_rfl _ fun p u => ?_).trans (by
      rw [GluingMap.padAbove_refl, Category.comp_id])
    exact congrArg (fun v => (((OneBall.param J').1.symm v : Icc (0 : ℝ) 1) : ℝ)) (hφ p _)
  · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]

/-- On all marked intervals a single collar map glues a product morphism on and maps the result back
by a homeomorphism. -/
theorem extendedAction_collar (x : Obj) {a b b' : ℝ} (hab : a < b) (hb : b ≤ b')
    (s : OneBall.mk (hab.trans_le hb) ⟶ .mk hab)
    (φ : (intervalEmbeddings {0} (.mk hab) (.mk hab)) _⦋0⦌)
    (hφ : ∀ p (u : Icc a b) (v : Icc a b'), (u : ℝ) = v → φ.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ extendedAction (M x) (R.families x) (.mk hab) (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padAbove (R.act x x) (A.product x) hab hb ≫ (M x).map s := by
  let h := s ≫ (OneBall.paramIso (.mk hab)).inv
  obtain ⟨q, hpq, hq, f, hf⟩ : ∃ (q : ℝ) (hpq : 0 < q) (_ : q ≤ 1) (f : OneBall.mk hab ⟶ .mk hpq),
      OneBall.Restricts h f := by
    obtain ⟨⟨⟨⟨p, q⟩, _⟩, hpq⟩, f, hp, hq, hf⟩ :=
      OneBall.exists_restricts (K := .mk hab) h (Icc_subset_Icc_right hb)
    obtain rfl : p = 0 := hp.trans (congrArg Subtype.val (OneBall.map_first h))
    exact ⟨q, hpq, hq.trans_le (h.1 _).2.2, f, hf⟩
  refine (vertex_extendedAction φ (g := (M x).map ((OneBall.paramIso (.mk hab)).hom ≫ f) ≫
    GluingMap.padAbove (R.act x x) (A.product x) hpq hq) ?_).trans ?_
  · refine R.families_vertex x _ hpq hq _ fun t u => ?_
    let w : Icc a b := (OneBall.param (.mk hab)).1 u
    let v : Icc a b' := ⟨w, w.2.1, w.2.2.trans hb⟩
    exact (congrArg (fun v => (((OneBall.param (.mk hab)).1.symm v : Icc (0 : ℝ) 1) : ℝ))
      (hφ t w v rfl)).trans (hf w v rfl).symm
  · have h := GluingMap.padAbove_map hab (R.act_natural x x) (A.product_map x) hpq hb hq f
      (s ≫ (OneBall.paramIso (.mk hab)).inv) hf
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc, ← reassoc_of% h,
      ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end AInfinityCategory.RightModule

namespace AInfinityCategory.LeftModule

variable {A : AInfinityCategory hom} {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
  (L : A.LeftModule N)

/-- On all marked intervals a single homeomorphism acts as it does on the complexes of the module. -/
theorem extendedAction_homeo (x : Obj) {J J' : OneBall} (f : J ⟶ J')
    (φ : (intervalEmbeddings {1} J J') _⦋0⦌) (hφ : ∀ p u, φ.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ extendedAction (N x) (L.families x) J J' =
      (λ_ _).hom ≫ (N x).map f := by
  refine (vertex_extendedAction φ (g := (N x).map
    ((OneBall.paramIso J).hom ≫ f ≫ (OneBall.paramIso J').inv)) ?_).trans ?_
  · refine (L.families_vertex x _ le_rfl zero_lt_one _ fun p u => ?_).trans (by
      rw [GluingMap.padBelow_refl, Category.comp_id])
    exact congrArg (fun v => (((OneBall.param J').1.symm v : Icc (0 : ℝ) 1) : ℝ)) (hφ p _)
  · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]

/-- On all marked intervals a single collar map glues a product morphism on and maps the result back
by a homeomorphism. -/
theorem extendedAction_collar (x : Obj) {a' a b : ℝ} (ha : a' ≤ a) (hab : a < b)
    (s : OneBall.mk (ha.trans_lt hab) ⟶ .mk hab)
    (φ : (intervalEmbeddings {1} (.mk hab) (.mk hab)) _⦋0⦌)
    (hφ : ∀ p (u : Icc a b) (v : Icc a' b), (u : ℝ) = v → φ.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ extendedAction (N x) (L.families x) (.mk hab) (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padBelow (L.act x x) (A.product x) ha hab ≫ (N x).map s := by
  let h := s ≫ (OneBall.paramIso (.mk hab)).inv
  obtain ⟨p, hpq, hp, f, hf⟩ : ∃ (p : ℝ) (hpq : p < 1) (_ : 0 ≤ p) (f : OneBall.mk hab ⟶ .mk hpq),
      OneBall.Restricts h f := by
    obtain ⟨⟨⟨⟨p, q⟩, _⟩, hpq⟩, f, hp, hq, hf⟩ :=
      OneBall.exists_restricts (K := .mk hab) h (Icc_subset_Icc_left ha)
    obtain rfl : q = 1 := hq.trans (congrArg Subtype.val (OneBall.map_last h))
    exact ⟨p, hpq, (h.1 _).2.1.trans_eq hp.symm, f, hf⟩
  refine (vertex_extendedAction φ (g := (N x).map ((OneBall.paramIso (.mk hab)).hom ≫ f) ≫
    GluingMap.padBelow (L.act x x) (A.product x) hp hpq) ?_).trans ?_
  · refine L.families_vertex x _ hp hpq _ fun t u => ?_
    let w : Icc a b := (OneBall.param (.mk hab)).1 u
    let v : Icc a' b := ⟨w, ha.trans w.2.1, w.2.2⟩
    exact (congrArg (fun v => (((OneBall.param (.mk hab)).1.symm v : Icc (0 : ℝ) 1) : ℝ))
      (hφ t w v rfl)).trans (hf w v rfl).symm
  · have h := GluingMap.padBelow_map (L.act_natural x x) (A.product_map x) ha hab hp hpq f
      (s ≫ (OneBall.paramIso (.mk hab)).inv) hf
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc, ← reassoc_of% h,
      ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end AInfinityCategory.LeftModule

end PLBlob

end
