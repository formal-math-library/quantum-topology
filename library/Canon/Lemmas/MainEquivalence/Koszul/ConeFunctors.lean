import Canon.Lemmas.MainEquivalence.Coefficients.IteratedConeFunctor

/-!
# Natural maps of iterated cones

Commuting endomorphisms act on a functor to complexes. Equivariant maps of functors act on the
iterated cones, and additive functors commute with them. A map that kills the first endomorphisms
gives a map to the iterated cone of the others, which is a quasi-isomorphism if the first ones
resolve the target.

## Main definitions and results

* `CochainComplex.iteratedConeFunctorMap`: equivariant maps.
* `CochainComplex.exists_iteratedConeFunctor_map`: endomorphisms that may be left out.
* `CochainComplex.nonempty_iteratedConeFunctor_comp_iso`: additive functors.
* `CochainComplex.nonempty_comp_homologyFunctor_iso`: natural quasi-isomorphisms.
-/

noncomputable section

open CategoryTheory Limits

namespace CochainComplex

variable {B C : Type*} [Category* B] [Category* C]

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] {m : ℕ} {F F' : B ⥤ CochainComplex C ℤ}

/-- An equivariant map of functors acts on the iterated cones. -/
def iteratedConeFunctorMap {u : Fin m → (F ⟶ F)} (h : ∀ i j, u i ≫ u j = u j ≫ u i)
    {u' : Fin m → (F' ⟶ F')} (h' : ∀ i j, u' i ≫ u' j = u' j ≫ u' i) (a : F ⟶ F')
    (ha : ∀ i, u i ≫ a = a ≫ u' i) : iteratedConeFunctor u h ⟶ iteratedConeFunctor u' h' where
  app M := iteratedConeMap m _ _ (app_comp_app_comm h M) (app_comp_app_comm h' M) (a.app M)
    fun i => NatTrans.congr_app (ha i) M
  naturality {M N} b := by
    refine (iteratedConeMap_comp m _ _ _ _ _ _ _ _ _ _).symm.trans
      (Eq.trans ?_ (iteratedConeMap_comp m _ _ _ _ _ _ _ _ _ _))
    exact iteratedConeMap_congr _ _ (a.naturality b) _

/-- Commuting endomorphisms of a functor induce commuting ones of the cone of the first. -/
theorem coneFunctorMap_comm {u : Fin (m + 1) → (F ⟶ F)} (h : ∀ i j, u i ≫ u j = u j ≫ u i)
    (i j : Fin m) : coneFunctorMap (u i.succ) (u i.succ) (h 0 _) ≫
      coneFunctorMap (u j.succ) (u j.succ) (h 0 _) =
        coneFunctorMap (u j.succ) (u j.succ) (h 0 _) ≫
          coneFunctorMap (u i.succ) (u i.succ) (h 0 _) :=
  NatTrans.ext (funext fun b => coneEndo_comm _ _ _ (app_comp_app_comm h b 0 _)
    (app_comp_app_comm h b 0 _) (app_comp_app_comm h b _ _))

/-- **Additive functors commute with iterated cones**, naturally. -/
theorem nonempty_iteratedConeFunctor_comp_iso {D : Type*} [Category* D] [Preadditive D]
    [HasBinaryBiproducts D] (G : C ⥤ D) [G.Additive] {u : Fin m → (F ⟶ F)}
    (h : ∀ i j, u i ≫ u j = u j ≫ u i) :
    Nonempty (iteratedConeFunctor u h ⋙ G.mapHomologicalComplex _ ≅
      iteratedConeFunctor (fun i => Functor.whiskerRight (u i) (G.mapHomologicalComplex _))
        fun i j => by simp only [← Functor.whiskerRight_comp, h]) := by
  induction m generalizing F with
  | zero => exact ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ m ih =>
    let T := G.mapHomologicalComplex (ComplexShape.up ℤ)
    have h' (i j : Fin (m + 1)) : Functor.whiskerRight (u i) T ≫ Functor.whiskerRight (u j) T =
        Functor.whiskerRight (u j) T ≫ Functor.whiskerRight (u i) T := by
      simp only [← Functor.whiskerRight_comp, h]
    let e : coneFunctor (u 0) ⋙ T ≅ coneFunctor (Functor.whiskerRight (u 0) T) :=
      NatIso.ofComponents (fun b => mappingCone.mapHomologicalComplexIso ((u 0).app b) G)
        fun f => map_map_comp_mapHomologicalComplexIso _ _ _ _ ((u 0).naturality f).symm
    obtain ⟨i⟩ := ih (coneFunctorMap_comm h)
    let j := i ≪≫ iteratedConeFunctorIso _ (coneFunctorMap_comm h') e fun i =>
      NatTrans.ext (funext fun b => map_map_comp_mapHomologicalComplexIso _ _ _ _
        (app_comp_app_comm h b 0 _))
    exact ⟨NatIso.ofComponents (fun b => j.app b) fun f => j.hom.naturality f⟩

end Preadditive

variable [Abelian C]

/-- Natural quasi-isomorphisms are natural isomorphisms of the cohomology. -/
theorem nonempty_comp_homologyFunctor_iso {F F' : B ⥤ CochainComplex C ℤ} (φ : F ⟶ F')
    (hφ : ∀ X, QuasiIso (φ.app X)) (i : ℤ) :
    Nonempty (F ⋙ HomologicalComplex.homologyFunctor C _ i ≅
      F' ⋙ HomologicalComplex.homologyFunctor C _ i) := by
  let ψ := Functor.whiskerRight φ (HomologicalComplex.homologyFunctor C _ i)
  have h (X : B) : IsIso (ψ.app X) :=
    have := hφ X
    inferInstanceAs (IsIso (HomologicalComplex.homologyMap (φ.app X) i))
  have := NatIso.isIso_of_isIso_app ψ
  exact ⟨asIso ψ⟩

/-- **The first endomorphisms may be left out of an iterated cone** if they resolve the target of a
map that respects the others. -/
theorem exists_iteratedConeFunctor_map {m p : ℕ} {F N : B ⥤ CochainComplex C ℤ}
    {u : Fin (m + p) → (F ⟶ F)} (h : ∀ i j, u i ≫ u j = u j ≫ u i) {v : Fin m → (N ⟶ N)}
    (h' : ∀ i j, v i ≫ v j = v j ≫ v i) (a : F ⟶ N)
    (h0 : ∀ i : Fin p, u (i.castLE (Nat.le_add_left p m)) ≫ a = 0)
    (ha : ∀ j, u (j.addNat p) ≫ a = a ≫ v j)
    (hq : ∀ b, QuasiIso (iteratedConeAug p (fun i => (u (i.castLE (Nat.le_add_left p m))).app b)
      (fun _ _ => app_comp_app_comm h b _ _) (a.app b) fun i => NatTrans.congr_app (h0 i) b)) :
    ∃ φ : iteratedConeFunctor u h ⟶ iteratedConeFunctor v h', ∀ b, QuasiIso (φ.app b) := by
  induction p generalizing F with
  | zero => exact ⟨iteratedConeFunctorMap h h' a ha, fun b =>
      quasiIso_iteratedConeMap m _ _ _ _ _ _ (hq b)⟩
  | succ p ih =>
    let S (b : B) : ShortComplex (CochainComplex C ℤ) :=
      ShortComplex.mk ((u 0).app b) (a.app b) (NatTrans.congr_app (h0 0) b)
    let a' : coneFunctor (u 0) ⟶ N :=
      { app := fun b => mappingCone.descShortComplex (S b)
        naturality := fun b b' f => mappingCone.map_descShortComplex (S b) (S b')
          { τ₁ := F.map f, τ₂ := F.map f, τ₃ := N.map f
            comm₁₂ := (u 0).naturality f
            comm₂₃ := a.naturality f } }
    have hu {i : Fin (m + p)} {c : N ⟶ N} (hc : u i.succ ≫ a = a ≫ c) :
        coneFunctorMap (u i.succ) (u i.succ) (h 0 _) ≫ a' = a' ≫ c :=
      NatTrans.ext (funext fun b => mappingCone.map_descShortComplex (S b) (S b)
        { τ₁ := (u i.succ).app b, τ₂ := (u i.succ).app b, τ₃ := c.app b
          comm₁₂ := NatTrans.congr_app (h _ _) b
          comm₂₃ := NatTrans.congr_app hc b })
    obtain ⟨φ, hφ⟩ := ih (coneFunctorMap_comm h) a'
      (fun i => (hu (i := i.castLE (Nat.le_add_left p m)) (c := 0)
        ((h0 i.succ).trans comp_zero.symm)).trans comp_zero) (fun j => hu (ha j)) hq
    exact ⟨{ app := φ.app, naturality := φ.naturality }, hφ⟩

end CochainComplex

end
