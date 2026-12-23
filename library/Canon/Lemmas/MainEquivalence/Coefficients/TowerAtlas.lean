import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.DeepBundles.FreeAtlases
import Canon.MainEquivalence.TypeTower

/-!
# Free atlases over a free atlas

Let `B → B' → T` be homomorphisms of groups, for instance from a Borel subgroup through one of a
Levi subgroup to the torus. If the bundles for `B` and those for `B'` of a given type have free
atlases, then so have the bundles for `B` over the atlas for `B'`: one that is an affine space over
the atlas for `B`.

## Main results

* `MainEquivalence.IsFreeAtlas.exists_tower`: the free atlas over a free atlas.
* `CategoryTheory.StructuredArrow.exists_desc`,
  `CategoryTheory.StructuredArrow.hom_ext_of_isColimit`: maps out of a coproduct of objects under an
  object.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands LanglandsTheory.BunPicard Limits MonoidalCategory
open LanglandsStatement

namespace CategoryTheory.StructuredArrow

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {G : 𝒞 ⥤ 𝒟} {F : 𝒟} {a b : StructuredArrow F G}
  {t : BinaryCofan a b} (ht : IsColimit t) {d : 𝒞}

include ht

/-- Morphisms out of a coproduct of objects under an object are determined by their parts. -/
theorem hom_ext_of_isColimit {w w' : t.pt.right ⟶ d} (h : t.inl.right ≫ w = t.inl.right ≫ w')
    (h' : t.inr.right ≫ w = t.inr.right ≫ w') : w = w' := by
  have e (v : t.pt.right ⟶ d) : t.pt.hom ≫ G.map v = a.hom ≫ G.map (t.inl.right ≫ v) :=
    (congrArg (· ≫ G.map v) (StructuredArrow.w t.inl).symm).trans ((Category.assoc _ _ _).trans
      (congrArg (a.hom ≫ ·) (G.map_comp _ _).symm))
  let m : t.pt ⟶ mk (t.pt.hom ≫ G.map w) := homMk w
  let m' : t.pt ⟶ mk (t.pt.hom ≫ G.map w) := homMk w'
    ((e w').trans ((congrArg (a.hom ≫ G.map ·) h.symm).trans (e w).symm))
  exact congrArg (·.right) (BinaryCofan.IsColimit.hom_ext ht (f := m) (g := m')
    (StructuredArrow.ext _ _ h) (StructuredArrow.ext _ _ h'))

/-- Morphisms out of a coproduct of objects under an object. -/
theorem exists_desc (g : a.right ⟶ d) (g' : b.right ⟶ d) (h : b.hom ≫ G.map g' = a.hom ≫ G.map g) :
    ∃ w : t.pt.right ⟶ d, t.inl.right ≫ w = g ∧ t.inr.right ≫ w = g' := by
  let i : a ⟶ mk (a.hom ≫ G.map g) := homMk g
  let i' : b ⟶ mk (a.hom ≫ G.map g) := homMk g' h
  exact ⟨(ht.desc (BinaryCofan.mk i i')).right,
    congrArg (·.right) (ht.fac (BinaryCofan.mk i i') ⟨.left⟩),
    congrArg (·.right) (ht.fac (BinaryCofan.mk i i') ⟨.right⟩)⟩

end CategoryTheory.StructuredArrow

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X B B' T : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] [GrpObj T] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ]
  [IsMonHom π] [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] (h : ρ ≫ τ = π)

/-- **Free atlases over a free atlas.** Let `b` and `c` be free atlases of the bundles for `B` and
`B'` of type `V`. The bundles for `B` over `c` have a free atlas, an affine space over `b`. -/
theorem IsFreeAtlas.exists_tower {V : BunPoint X T} {b : BundlesOfType X π V}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {c : BundlesOfType X τ V}
    (hc : IsFreeAtlas (BundlesOfType.toAlgebra X τ V) c) :
    ∃ (E : BundlesOfType X ρ c.right) (m : b ⟶ (c.tower h).obj E) (n : ℕ)
      (x : Fin n → E.right.algebra), BunUnipotent.IsFreeExtension m.right.map x ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X ρ c.right) E := by
  let F := inducedFunctor X ρ
  let F' := inducedFunctor X τ
  let G := inducedFunctor X π
  have (A : BunPoint X B) : IsIso ((inducedSteps X h).app A) := by
    have := (bunStack X T).isStronglyCocartesian ((inducedSteps X h).app A)
    have : IsIso ((bunStack X T).p.map ((inducedSteps X h).app A)) :=
      ⟨𝟙 A.algebra, (congrArg (· ≫ 𝟙 A.algebra) (map_inducedSteps h A)).trans (Category.comp_id _),
        (congrArg (𝟙 A.algebra ≫ ·) (map_inducedSteps h A)).trans (Category.comp_id _)⟩
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (bunStack X T).p
      ((bunStack X T).p.map ((inducedSteps X h).app A)) _
  have := NatIso.isIso_of_isIso_app (inducedSteps X h)
  let θ : F ⋙ F' ≅ G := asIso (inducedSteps X h)
  have hθ {A D : BunPoint X B} (f : A ⟶ D) :
      F'.map (F.map f) ≫ θ.hom.app D = θ.hom.app A ≫ G.map f := θ.hom.naturality f
  have hθ' {A D : BunPoint X B} (f : A ⟶ D) :
      θ.inv.app A ≫ F'.map (F.map f) = G.map f ≫ θ.inv.app D := (θ.inv.naturality f).symm
  let b' : BundlesOfType X τ V := StructuredArrow.mk (b.hom ≫ θ.inv.app b.right)
  obtain ⟨t, ht, n, x, hx⟩ := hc b'
  let d : BunPoint X B' := t.pt.right
  let l : F.obj b.right ⟶ d := t.inl.right
  let q : c.right ⟶ d := t.inr.right
  have hlq : b'.hom ≫ F'.map l = c.hom ≫ F'.map q :=
    (StructuredArrow.w t.inl).trans (StructuredArrow.w t.inr).symm
  let A : BunPoint X B := ⟨d.algebra, b.right.torsor.pullback (X ◁ (algSpec (.of k)).map l.map.op)⟩
  let u : b.right ⟶ A := { map := l.map, torsor := .ofPullback _ _ }
  obtain ⟨e, he, hle⟩ : ∃ e : d ⟶ F.obj A, e.map = 𝟙 _ ∧ l ≫ e = F.map u :=
    (bunStack X B').exists_factor l (F.map u) (𝟙 _) (Category.comp_id _).symm
  let E : BundlesOfType X ρ c.right := StructuredArrow.mk (q ≫ e)
  have hE (a : BundlesOfType X ρ c.right) :
      ((c.tower h).obj a).hom = c.hom ≫ F'.map a.hom ≫ θ.hom.app a.right :=
    rfl
  let m : b ⟶ (c.tower h).obj E := StructuredArrow.homMk u (by
    rw [hE]
    change _ = c.hom ≫ F'.map (q ≫ e) ≫ θ.hom.app A
    rw [F'.map_comp, Category.assoc, ← reassoc_of% hlq, ← F'.map_comp_assoc, hle, hθ u]
    exact ((Category.assoc _ _ _).trans
      (congrArg (b.hom ≫ ·) (θ.inv_hom_id_app_assoc b.right (G.map u)))).symm)
  refine ⟨E, m, n, x, hx, fun a => ?_⟩
  obtain ⟨y, hy, n, x, hx⟩ := hb ((c.tower h).obj a)
  let Y : BunPoint X B := y.pt.right
  let i₁ : a.right ⟶ Y := y.inl.right
  let i₂ : b.right ⟶ Y := y.inr.right
  have hi : (c.hom ≫ F'.map a.hom ≫ θ.hom.app a.right) ≫ G.map i₁ = b.hom ≫ G.map i₂ := by
    rw [← hE]
    exact (StructuredArrow.w y.inl).trans (StructuredArrow.w y.inr).symm
  -- the map of `E` to the coproduct
  obtain ⟨r, hr, hr'⟩ := StructuredArrow.exists_desc ht (F.map i₂) (a.hom ≫ F.map i₁)
    (by
      change c.hom ≫ F'.map (a.hom ≫ F.map i₁) = (b.hom ≫ θ.inv.app b.right) ≫ F'.map (F.map i₂)
      rw [Category.assoc, hθ' i₂, ← Category.assoc, ← hi, F'.map_comp, Category.assoc,
        Category.assoc, Category.assoc, ← reassoc_of% hθ i₁, θ.hom_inv_id_app]
      simp)
  obtain ⟨w, hw, huw⟩ : ∃ w : A ⟶ Y, w.map = r.map ∧ u ≫ w = i₂ :=
    (bunStack X B).exists_factor u i₂ r.map (congrArg BunPoint.Hom.map hr).symm
  have hew : e ≫ F.map w = r := (bunStack X B').hom_ext_of_factor l
    ((congrArg₂ (· ≫ ·) he hw).trans (Category.id_comp _)) <| calc
      l ≫ e ≫ F.map w = (l ≫ e) ≫ F.map w := (Category.assoc _ _ _).symm
      _ = F.map (u ≫ w) := by rw [hle, F.map_comp]
      _ = l ≫ r := (congrArg F.map huw).trans hr.symm
  obtain ⟨hcol⟩ := StructuredArrow.nonempty_isColimit_binaryCofan (a := a) (b := E) i₁ w (by
    change (q ≫ e) ≫ F.map w = _
    rw [Category.assoc, hew]
    exact hr') fun {D} p (f : A ⟶ D) hf => by
      have h₁ : b.hom ≫ G.map (u ≫ f) =
          (c.hom ≫ F'.map a.hom ≫ θ.hom.app a.right) ≫ G.map p := by
        have hm : b.hom ≫ G.map u = c.hom ≫ F'.map (q ≫ e) ≫ θ.hom.app A := StructuredArrow.w m
        have hf' : (q ≫ e) ≫ F.map f = a.hom ≫ F.map p := hf
        rw [G.map_comp, reassoc_of% hm, ← hθ f, ← F'.map_comp_assoc, hf', F'.map_comp,
          Category.assoc, hθ p, Category.assoc, Category.assoc]
      obtain ⟨z, hz, hz'⟩ := StructuredArrow.exists_desc hy p (u ≫ f) h₁
      have huz : u ≫ w ≫ z = u ≫ f :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ z) huw).trans hz')
      have h₂ : e ≫ F.map (w ≫ z) = e ≫ F.map f := by
        have hl (v : A ⟶ D) : l ≫ e ≫ F.map v = F.map (u ≫ v) :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map v) hle).trans
            (F.map_comp _ _).symm)
        refine StructuredArrow.hom_ext_of_isColimit ht ((hl _).trans ((congrArg F.map huz).trans
          (hl f).symm)) ?_
        change q ≫ e ≫ F.map (w ≫ z) = q ≫ e ≫ F.map f
        have hqr : q ≫ r = a.hom ≫ F.map i₁ := hr'
        have hp : i₁ ≫ z = p := hz
        rw [F.map_comp, reassoc_of% hew, reassoc_of% hqr, ← F.map_comp, hp]
        exact hf.symm.trans (Category.assoc _ _ _)
      refine ⟨z, ⟨hz, (bunStack X B).hom_ext_of_factor u ?_ huz⟩, fun z' h' =>
        StructuredArrow.hom_ext_of_isColimit hy (h'.1.trans hz.symm) (Eq.trans ?_ hz'.symm)⟩
      · have h₃ := congrArg BunPoint.Hom.map h₂
        exact ((congrArg (· ≫ (w ≫ z).map) he).trans (Category.id_comp _)).symm.trans
          (h₃.trans ((congrArg (· ≫ f.map) he).trans (Category.id_comp _)))
      · exact (congrArg (· ≫ z') huw.symm).trans ((Category.assoc _ _ _).trans
          (congrArg (u ≫ ·) h'.2))
  exact ⟨_, hcol, n, x, hx⟩

end MainEquivalence
