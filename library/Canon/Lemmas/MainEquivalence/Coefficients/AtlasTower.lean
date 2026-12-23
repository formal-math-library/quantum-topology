/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.MainEquivalence.FreeAtlas

/-!
# Free atlases in towers

Let `P → P' → M` be homomorphisms of groups, for instance from a Borel subgroup through one of a
Levi subgroup to the torus.  A universal bundle for `P` over a free atlas of the bundles for `P'` of
a given type is a free atlas of the bundles for `P` of this type.

## Main results

* `MainEquivalence.IsFreeAtlas.of_isInitial`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard Limits MonoidalCategory

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P P' M : Over (Spec (.of k))} [GrpObj P] [GrpObj P']
  [GrpObj M] {π : P ⟶ P'} {π' : P' ⟶ M} [IsMonHom π] [IsMonHom π'] [IsAffineHom P'.hom]
  [Flat P'.hom] [LocallyOfFinitePresentation P'.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom]

/-- **The universal bundle over a free atlas is a free atlas.**  If `c` is a free atlas of the
bundles for `P'` of type `V`, and `E` is universal among the bundles for `P` of type `c`, then `E`
is a free atlas of the bundles for `P` of type `V`. -/
theorem IsFreeAtlas.of_isInitial {V : BunPoint X M} {c : BundlesOfType X π' V}
    (hc : IsFreeAtlas (BundlesOfType.toAlgebra X π' V) c) {E : BundlesOfType X π c.right}
    (hE : Nonempty (Limits.IsInitial E))
    (θ : inducedFunctor X π ⋙ inducedFunctor X π' ≅ inducedFunctor X (π ≫ π')) :
    IsFreeAtlas (BundlesOfType.toAlgebra X (π ≫ π') V)
      (StructuredArrow.mk (c.hom ≫ (inducedFunctor X π').map E.hom ≫ θ.hom.app E.right)) := by
  obtain ⟨hE⟩ := hE
  let F := inducedFunctor X π
  let F' := inducedFunctor X π'
  let G := inducedFunctor X (π ≫ π')
  let b : BundlesOfType X (π ≫ π') V :=
    StructuredArrow.mk (c.hom ≫ F'.map E.hom ≫ θ.hom.app E.right)
  change IsFreeAtlas _ b
  have hθ {A B : BunPoint X P} (f : A ⟶ B) :
      F'.map (F.map f) ≫ θ.hom.app B = θ.hom.app A ≫ G.map f := θ.hom.naturality f
  have hθ' {A B : BunPoint X P} (f : A ⟶ B) :
      G.map f ≫ θ.inv.app B = θ.inv.app A ≫ F'.map (F.map f) := θ.inv.naturality f
  intro a
  let a' : BundlesOfType X π' V := StructuredArrow.mk (a.hom ≫ θ.inv.app a.right)
  obtain ⟨t, ht, n, x, hx⟩ := hc a'
  let d : BunPoint X P' := t.pt.right
  let l : F.obj a.right ⟶ d := t.inl.right
  let q : c.right ⟶ d := t.inr.right
  have hl : a'.hom ≫ F'.map l = t.pt.hom := StructuredArrow.w t.inl
  have hq : c.hom ≫ F'.map q = t.pt.hom := StructuredArrow.w t.inr
  let A : BunPoint X P := ⟨d.algebra, a.right.torsor.pullback (X ◁ (algSpec (.of k)).map l.map.op)⟩
  let u : a.right ⟶ A := { map := l.map, torsor := .ofPullback _ _ }
  obtain ⟨e, he, hle⟩ : ∃ e : d ⟶ F.obj A, e.map = 𝟙 _ ∧ l ≫ e = F.map u :=
    (bunStack X P').exists_factor l (F.map u) (𝟙 _) (Category.comp_id _).symm
  let v' : E ⟶ StructuredArrow.mk (q ≫ e) := hE.to _
  let v : E.right ⟶ A := v'.right
  have hv : E.hom ≫ F.map v = q ≫ e := StructuredArrow.w v'
  let c' : BundlesOfType X (π ≫ π') V := StructuredArrow.mk (a.hom ≫ G.map u)
  let i : a ⟶ c' := StructuredArrow.homMk u rfl
  have hbv : b.hom ≫ G.map v = c'.hom := by
    change (c.hom ≫ F'.map E.hom ≫ θ.hom.app E.right) ≫ G.map v = a.hom ≫ G.map u
    rw [Category.assoc, Category.assoc, ← hθ v, ← F'.map_comp_assoc, hv, F'.map_comp_assoc,
      reassoc_of% hq, ← hl, Category.assoc, ← F'.map_comp_assoc, hle, hθ u]
    change (a.hom ≫ θ.inv.app a.right) ≫ θ.hom.app a.right ≫ G.map u = _
    rw [Category.assoc, θ.inv_hom_id_app_assoc]
  let i' : b ⟶ c' := StructuredArrow.homMk v hbv
  have huniv {Y : BundlesOfType X (π ≫ π') V} (f : a ⟶ Y) (g : b ⟶ Y) :
      ∃ w : A ⟶ Y.right, (u ≫ w = f.right ∧ v ≫ w = g.right) ∧
        ∀ w', u ≫ w' = f.right → v ≫ w' = g.right → w' = w := by
    let Y' : BundlesOfType X π' V := StructuredArrow.mk (Y.hom ≫ θ.inv.app Y.right)
    have hf : a'.hom ≫ F'.map (F.map f.right) = Y'.hom := by
      change (a.hom ≫ θ.inv.app a.right) ≫ F'.map (F.map f.right) = Y.hom ≫ θ.inv.app Y.right
      rw [Category.assoc, ← hθ', ← Category.assoc]
      exact congrArg (· ≫ θ.inv.app Y.right) (StructuredArrow.w f)
    have hg : c.hom ≫ F'.map (E.hom ≫ F.map g.right) = Y'.hom := by
      have h : (c.hom ≫ F'.map E.hom ≫ θ.hom.app E.right) ≫ G.map g.right = Y.hom :=
        StructuredArrow.w g
      change _ = Y.hom ≫ θ.inv.app Y.right
      rw [← h, Category.assoc, Category.assoc, Category.assoc, hθ', θ.hom_inv_id_app_assoc,
        F'.map_comp]
    let f' : a' ⟶ Y' := StructuredArrow.homMk (F.map f.right) hf
    let g' : c ⟶ Y' := StructuredArrow.homMk (E.hom ≫ F.map g.right) hg
    let h : t.pt ⟶ Y' := ht.desc (BinaryCofan.mk f' g')
    have h₁ : l ≫ h.right = F.map f.right :=
      congrArg CommaMorphism.right (ht.fac (BinaryCofan.mk f' g') ⟨.left⟩)
    have h₂ : q ≫ h.right = E.hom ≫ F.map g.right :=
      congrArg CommaMorphism.right (ht.fac (BinaryCofan.mk f' g') ⟨.right⟩)
    have huniq (w : d ⟶ F.obj Y.right) (hw : l ≫ w = F.map f.right)
        (hw' : q ≫ w = E.hom ≫ F.map g.right) : w = h.right := by
      have h₃ : t.pt.hom ≫ F'.map w = Y'.hom := by
        rw [← hl, Category.assoc, ← F'.map_comp, hw, hf]
      let w' : t.pt ⟶ Y' := StructuredArrow.homMk w h₃
      have h₄ : w' = h := BinaryCofan.IsColimit.hom_ext ht
        (StructuredArrow.hom_ext _ _ (hw.trans h₁.symm))
        (StructuredArrow.hom_ext _ _ (hw'.trans h₂.symm))
      exact congrArg CommaMorphism.right h₄
    obtain ⟨w, hw, huw⟩ : ∃ w : A ⟶ Y.right, w.map = h.right.map ∧ u ≫ w = f.right :=
      (bunStack X P).exists_factor u f.right h.right.map (congrArg BunPoint.Hom.map h₁).symm
    have hlew : l ≫ e ≫ F.map w = l ≫ h.right := by rw [h₁, reassoc_of% hle, ← F.map_comp, huw]
    have hew : e ≫ F.map w = h.right := (bunStack X P').hom_ext_of_factor l
      ((congrArg₂ (· ≫ ·) he hw).trans (Category.id_comp _)) hlew
    refine ⟨w, ⟨huw, ?_⟩, fun w' h₃ h₄ => ?_⟩
    · let s : E ⟶ StructuredArrow.mk (E.hom ≫ F.map g.right) := StructuredArrow.homMk g.right rfl
      let s' : E ⟶ StructuredArrow.mk (E.hom ≫ F.map g.right) := StructuredArrow.homMk (v ≫ w) (by
        change E.hom ≫ F.map (v ≫ w) = E.hom ≫ F.map g.right
        rw [F.map_comp, reassoc_of% hv, hew, h₂])
      exact congrArg CommaMorphism.right (hE.hom_ext s' s)
    · have h₅ : e ≫ F.map w' = h.right := huniq _ (by rw [reassoc_of% hle, ← F.map_comp, h₃])
        (by rw [← reassoc_of% hv, ← F.map_comp, h₄])
      refine (bunStack X P).hom_ext_of_factor u ?_ (h₃.trans huw.symm)
      refine Eq.trans ?_ hw.symm
      rw [← h₅]
      exact ((congrArg (· ≫ w'.map) he).trans (Category.id_comp _)).symm
  have hcol {Y : BundlesOfType X (π ≫ π') V} (f : a ⟶ Y) (g : b ⟶ Y) :
      ∃ w : c' ⟶ Y, i ≫ w = f ∧ i' ≫ w = g ∧ ∀ e, i ≫ e = f → i' ≫ e = g → e = w := by
    obtain ⟨w, ⟨h₁, h₂⟩, hw⟩ := huniv f g
    refine ⟨StructuredArrow.homMk w ?_, StructuredArrow.hom_ext _ _ h₁,
      StructuredArrow.hom_ext _ _ h₂, fun e h h' => StructuredArrow.hom_ext _ _
        (hw e.right (congrArg CommaMorphism.right h) (congrArg CommaMorphism.right h'))⟩
    change (a.hom ≫ G.map u) ≫ G.map w = Y.hom
    rw [Category.assoc, ← G.map_comp, h₁]
    exact StructuredArrow.w f
  exact ⟨BinaryCofan.mk i i', BinaryCofan.IsColimit.mk _ (fun f g => (hcol f g).choose)
    (fun f g => (hcol f g).choose_spec.1) (fun f g => (hcol f g).choose_spec.2.1)
    fun f g => (hcol f g).choose_spec.2.2, n, x, hx⟩

end MainEquivalence
