import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootCover

/-!
# Roots of a map of chains on the curve from their first root and their disc

Let one Hecke colour act, so that a chain on the curve has a first and a last bundle, and let two
such chains with roots map to one chain on the disc of the colour, the second one over an
isomorphism of algebras.  Then a map of chains through which the first one maps to the disc has one
lift to the roots for every map of the first roots.

## Main results

* `SatakeTheory.CoarseFunctor.existsUnique_rootedHom_of_cross`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A B : RootedGlobalChain.{u, w} L} {F : RootedColourChain.{u, w} k H X}
  {y : RootedCrossChain χ B F} {D : RootSet F.colourChain.chain.operation}

/-- Maps of chains with roots agree when their chains, their first roots and their composites to
the disc do. -/
theorem rootedHom_eq_of_cross [IsIso y.chain.map] (hχ : IsDetRatio χ)
    (hcut : ∀ c, c = y.chain.cutBefore D ∨ c = y.chain.cutAfter D) {g g' : A ⟶ B}
    (hg : RootedGlobalChain.Hom.chain g = RootedGlobalChain.Hom.chain g')
    (hr : ∀ {E} h h' (x : A.rootModule E),
      RootedGlobalChain.Hom.rootMap g (c := y.chain.cutBefore D) h x =
        RootedGlobalChain.Hom.rootMap g' h' x)
    (hy : y.precomp g hχ = y.precomp g' hχ) : g = g' := by
  obtain ⟨h, r, hp⟩ := g
  obtain ⟨h', r', hp'⟩ := g'
  change h = h' at hg
  subst hg
  let g : RootedGlobalChain.Hom A B := ⟨h, r, hp⟩
  let g' : RootedGlobalChain.Hom A B := ⟨h, r', hp'⟩
  refine RootedGlobalChain.Hom.ext' rfl fun {E c} e _ => AddMonoidHom.ext fun x => ?_
  change g.rootMap e x = g'.rootMap e x
  have eb := cutBefore_precomp y.chain h D
  have ea := cutAfter_precomp y.chain h D
  rcases hcut c with rfl | rfl
  · exact hr e e x
  have hb : g.rootMap eb = g'.rootMap eb := LinearMap.ext fun z => hr eb eb z
  have h₁ : IsStep y h D (y.precompRoot g D) (g.rootMap eb) (g.rootMap ea) :=
    fun u U hU => congrArg (y.root D) (transfer_eq _ _ hU).symm
  have h₂ : IsStep y h D (y.precompRoot g D) (g.rootMap eb) (g'.rootMap ea) :=
    fun u U hU => (congrArg (y.root D) (transfer_eq _ _
      (fun z => (congrArg U (LinearMap.congr_fun hb.symm z)).trans (hU z))).symm).trans
        (crossRoot_eq_of_eq hy D u u fun _ _ _ => rfl).symm
  have hra := rootStep_unique (bijective_toRingHom_of_isIso _) (g.span_range_rootMap eb) h₁ h₂
  obtain rfl : E = (y.chain.precomp h).cutAfter D := e.trans ea.symm
  exact LinearMap.congr_fun hra x

/-- **A map of chains through which one chain with roots maps to the disc of another has one lift
to the roots** for every map of the first roots. -/
theorem existsUnique_rootedHom_of_cross (hχ : IsDetRatio χ) (y : RootedCrossChain χ B F)
    (x : RootedCrossChain χ A F) [IsIso y.chain.map] (f : GlobalChain.Hom A.chain B.chain)
    (hf : y.chain.precomp f = x.chain) {D : RootSet F.colourChain.chain.operation}
    (hD : ∀ E, E = D) (hcut : ∀ c, c = y.chain.cutBefore D ∨ c = y.chain.cutAfter D)
    (hne : y.chain.cutAfter D ≠ y.chain.cutBefore D)
    (r : A.rootPoint ((y.chain.cutBefore D).lift f.operation) ⟶
      B.rootPoint (y.chain.cutBefore D)) (hr : r.point = GlobalChain.cutMap f le_rfl) :
    ∃! g : A ⟶ B, RootedGlobalChain.Hom.chain g = f ∧
      (∀ h, RootedGlobalChain.Hom.root g h = r) ∧ y.precomp g hχ = x := by
  classical
  obtain ⟨xc, t, hts, htsq, htm⟩ := x
  dsimp only at hf
  subst hf
  have hy : Function.Bijective y.chain.map.hom.toRingHom := bijective_toRingHom_of_isIso _
  have eb := cutBefore_precomp y.chain f D
  have ea := cutAfter_precomp y.chain f D
  let r₀ : A.rootModule ((y.chain.cutBefore D).lift f.operation) →ₛₗ[f.map.hom.toRingHom]
      B.rootModule (y.chain.cutBefore D) :=
    { toFun := r.root
      map_add' := map_add r.root
      map_smul' := fun a z => (r.root_smul a z).trans (by rw [hr]; rfl) }
  have key : ∀ {E} (e : E = (y.chain.cutBefore D).lift f.operation),
      Submodule.span B.chain.algebra (Set.range (r₀.comp (A.rootCast e))) = ⊤ ∧
        ∀ u v, RootedGlobalChain.lineMap f (congrArg Subtype.val e).le (A.square E u v) =
          B.square (y.chain.cutBefore D) (r₀ (A.rootCast e u)) (r₀ (A.rootCast e v)) := by
    rintro _ rfl
    refine ⟨r.span_range_root, fun u v => Eq.trans ?_ (r.map_square u v)⟩
    rw [hr]
    rfl
  obtain ⟨ra, hra, hrasp, hrasq⟩ := exists_rootStep (f := y) (t := t D)
    (rb := r₀.comp (A.rootCast eb)) hχ hy (hts D) (htsq D) (key eb).1
    (hb := (congrArg Subtype.val eb).le) (key eb).2 (congrArg Subtype.val ea).le
  let R : RootFamily A B f := fun {E c} e =>
    if hc : c = y.chain.cutBefore D then
      (B.rootCast hc.symm).comp (r₀.comp
        (A.rootCast (e.trans (congrArg (GlobalCut.lift f.operation) hc))))
    else
      (B.rootCast ((hcut c).resolve_left hc).symm).comp (ra.comp (A.rootCast (e.trans
        ((congrArg (GlobalCut.lift f.operation) ((hcut c).resolve_left hc)).trans ea.symm))))
  have hR₀ : ∀ {E} (e : E = (y.chain.cutBefore D).lift f.operation),
      R e = r₀.comp (A.rootCast e) := fun e => dif_pos rfl
  have hR₁ : ∀ {E} (e : E = (y.chain.cutAfter D).lift f.operation),
      R e = ra.comp (A.rootCast (e.trans ea.symm)) := fun e => dif_neg hne
  have hR : ∀ c, IsRootMap f R c := by
    have hm : ∀ {E c} (e : E = c.lift f.operation) {m m' : A.rootModule E →ₛₗ[f.map.hom.toRingHom]
        B.rootModule c}, m = m' → (Submodule.span B.chain.algebra (Set.range m') = ⊤ ∧
          ∀ u v, RootedGlobalChain.lineMap f (congrArg Subtype.val e).le (A.square E u v) =
            B.square c (m' u) (m' v)) → (Submodule.span B.chain.algebra (Set.range m) = ⊤ ∧
          ∀ u v, RootedGlobalChain.lineMap f (congrArg Subtype.val e).le (A.square E u v) =
            B.square c (m u) (m v)) := by
      rintro E c e m _ rfl h
      exact h
    intro c E e
    rcases hcut c with rfl | rfl
    · exact hm e (hR₀ e) (key e)
    · obtain rfl : E = (y.chain.precomp f).cutAfter D := e.trans ea.symm
      exact hm e (hR₁ e) ⟨hrasp, hrasq⟩
  let g : A ⟶ B := homOfRootFamily f R hR
  have hg : ∀ h, RootedGlobalChain.Hom.root g h = r := fun h => SquareRootPoint.Hom.ext hr.symm
    (AddMonoidHom.ext fun z => LinearMap.congr_fun (hR₀ h) z)
  have hy' : y.precomp g hχ = ⟨y.chain.precomp f, t, hts, htsq, htm, hχ⟩ := by
    refine RootedCrossChain.ext' rfl fun E u u' hu => ?_
    obtain rfl := hD E
    rw [show u' = u from LinearMap.ext fun x => hu rfl rfl x]
    refine hra u _ fun z => ?_
    have h := y.chain.transferRatio_apply g E u z
    exact (congrArg _ (LinearMap.congr_fun (hR₀ eb) z).symm).trans
      (h.trans (LinearMap.congr_fun (hR₁ ea) (u z)))
  refine ⟨g, ⟨rfl, hg, hy'⟩, fun g' ⟨h₁, h₂, h₃⟩ =>
    rootedHom_eq_of_cross (y := y) (D := D) hχ hcut h₁ (fun {E} h h' z => ?_) (h₃.trans hy'.symm)⟩
  obtain rfl : E = (y.chain.cutBefore D).lift f.operation := h'
  exact congrArg (fun m : A.rootPoint _ ⟶ B.rootPoint _ => m.root z)
    ((h₂ h).trans (hg rfl).symm)

end SatakeTheory.CoarseFunctor

end
