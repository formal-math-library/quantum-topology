import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartRoots

/-!
# Roots on a chain of two parts with a common bundle

Let a chain map along isomorphisms of algebras to two chains with roots that have together all its
cuts and one in common.  A map of the roots there, over that of the bundles, gives the chain roots
with maps to both.

## Main results

* `SatakeTheory.MainEquivalence.exists_rooted_of_common`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory.SegalSquare

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {P Q : RootedGlobalChain.{u, w} L} {C : GlobalChain.{u, w} X G}
  (u₀ : GlobalChain.Hom C P.chain) (v₀ : GlobalChain.Hom C Q.chain)
  [IsIso u₀.map] [IsIso v₀.map]
  (hcover : ∀ D : GlobalCut C.operation, (∃ p, D = GlobalCut.lift u₀.operation p) ∨
    ∃ d, D = GlobalCut.lift v₀.operation d)
  (hu : Function.Injective (GlobalCut.lift u₀.operation))
  (hv : Function.Injective (GlobalCut.lift v₀.operation))
  {c : GlobalCut P.chain.operation} {c' : GlobalCut Q.chain.operation}
  (m : P.rootPoint c ⟶ Q.rootPoint c')
  (hm : ∀ {D : GlobalCut C.operation} (h : D.1 ≤ c.1.lift u₀.operation)
    (h' : D.1 ≤ c'.1.lift v₀.operation),
    GlobalChain.cutMap u₀ h ≫ m.point = GlobalChain.cutMap v₀ h')
  (hmeet : ∀ p d, GlobalCut.lift u₀.operation p = GlobalCut.lift v₀.operation d → p = c ∧ d = c')

include hcover hu hv hm hmeet in
/-- A root at a cut with maps to those of the parts that agree at the common one. -/
theorem exists_commonRoot (D : GlobalCut C.operation) :
    ∃ (N : ModuleCat.{u} ((bunStack X G).p.obj (C.cutBundle D.1 D.2)))
      (hN : Module.Invertible _ N)
      (s : N →ₗ[_] N →ₗ[_] L.module (C.cutBundle D.1 D.2))
      (hs : Function.Surjective (TensorProduct.lift s))
      (r : ∀ p, D = GlobalCut.lift u₀.operation p →
        ((⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ P.rootPoint p))
      (r' : ∀ d, D = GlobalCut.lift v₀.operation d →
        ((⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ Q.rootPoint d)),
      (∀ p e, (r p e).point = GlobalChain.cutMap u₀ (congrArg Subtype.val e).le) ∧
      (∀ d e, (r' d e).point = GlobalChain.cutMap v₀ (congrArg Subtype.val e).le) ∧
      ∀ e e', r c e ≫ m = r' c' e' := by
  by_cases hP : ∃ p, D = GlobalCut.lift u₀.operation p
  · obtain ⟨p₀, rfl⟩ := hP
    obtain ⟨N, hN, s, hs, r₀, hr₀⟩ := @exists_root_pullback _ _ _ _ (P.rootPoint p₀) _ _
      (isIso_cutMap_of_isIso_map u₀ (le_refl (p₀.1.lift u₀.operation))
        (D := GlobalCut.lift u₀.operation p₀) (c := p₀))
    have hA : ∀ p (e : GlobalCut.lift u₀.operation p₀ = GlobalCut.lift u₀.operation p),
        ∃ r : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ P.rootPoint p,
          r.point = GlobalChain.cutMap u₀ (congrArg Subtype.val e).le := fun p e => by
      obtain rfl := hu e
      exact ⟨r₀, hr₀⟩
    choose r hr using hA
    have hB : ∀ d (e : GlobalCut.lift u₀.operation p₀ = GlobalCut.lift v₀.operation d),
        ∃ r' : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ Q.rootPoint d,
          r'.point = GlobalChain.cutMap v₀ (congrArg Subtype.val e).le ∧
          ∀ (h : c' = d) (e' : GlobalCut.lift u₀.operation p₀ = GlobalCut.lift u₀.operation c),
            r c e' ≫ m ≫ eqToHom (congrArg Q.rootPoint h) = r' := fun d e => by
      obtain ⟨rfl, rfl⟩ := hmeet p₀ d e
      refine ⟨r p₀ rfl ≫ m, ?_, fun h e' => by simp⟩
      rw [SquareRootPoint.comp_point, hr]
      exact hm _ _
    choose r' hr' hrc' using hB
    exact ⟨N, hN, s, hs, r, r', hr, hr', fun e e' => by simpa using hrc' c' e' rfl e⟩
  · obtain ⟨d₀, rfl⟩ := (hcover D).resolve_left hP
    obtain ⟨N, hN, s, hs, r₀, hr₀⟩ := @exists_root_pullback _ _ _ _ (Q.rootPoint d₀) _ _
      (isIso_cutMap_of_isIso_map v₀ (le_refl (d₀.1.lift v₀.operation))
        (D := GlobalCut.lift v₀.operation d₀) (c := d₀))
    have hB : ∀ d (e : GlobalCut.lift v₀.operation d₀ = GlobalCut.lift v₀.operation d),
        ∃ r' : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ Q.rootPoint d,
          r'.point = GlobalChain.cutMap v₀ (congrArg Subtype.val e).le := fun d e => by
      obtain rfl := hv e
      exact ⟨r₀, hr₀⟩
    choose r' hr' using hB
    exact ⟨N, hN, s, hs, fun p e => absurd ⟨p, e⟩ hP, r', fun p e => absurd ⟨p, e⟩ hP, hr',
      fun e => absurd ⟨c, e⟩ hP⟩

include hcover hu hv hm hmeet in
/-- **A chain covered by two chains with roots has roots with maps to both**, that agree at the
common cut. -/
theorem exists_rooted_of_common :
    ∃ (N : ∀ D : GlobalCut C.operation, ModuleCat.{u} ((bunStack X G).p.obj (C.cutBundle D.1 D.2)))
      (hN : ∀ D, Module.Invertible _ (N D))
      (s : ∀ D, N D →ₗ[_] N D →ₗ[_] L.module (C.cutBundle D.1 D.2))
      (hs : ∀ D, Function.Surjective (TensorProduct.lift (s D)))
      (u : RootedGlobalChain.Hom (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) P)
      (v : RootedGlobalChain.Hom (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) Q),
      u.chain = u₀ ∧ v.chain = v₀ ∧ ∀ {D : GlobalCut C.operation}
        (h : D = c.lift u.chain.operation) (h' : D = c'.lift v.chain.operation),
        u.root h ≫ m = v.root h' := by
  choose N hN s hs r r' hr hr' hc using
    exists_commonRoot u₀ v₀ hcover hu hv m hm hmeet
  exact ⟨N, hN, s, hs, ⟨u₀, fun {D p} h => r D p h, fun {D p} h => hr D p h⟩,
    ⟨v₀, fun {D d} h => r' D d h, fun {D d} h => hr' D d h⟩, rfl, rfl, fun {D} h h' => hc D _ _⟩

end SatakeTheory.MainEquivalence

end
