import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ColourCoverRoots

/-!
# Roots of a chain of one step from its first root and its disc

Let a chain on the curve of one step map to a chain on discs with roots.  Then it has roots with a
given one at its start, over the roots on the discs.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rooted_of_step`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open LanglandsTheory.SegalSquare

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {C : GlobalChain.{u, w} X (hopfGroup k H)} {F : RootedColourChain.{u, w} k H X}

/-- **A chain of one step that maps to a chain with roots on discs has roots** with a given one at
its start. -/
theorem exists_rooted_of_step (hχ : IsDetRatio χ) (f : CrossChain C F.colourChain)
    (hσ : Function.Bijective f.map.hom.toRingHom)
    {D : RootSet F.colourChain.chain.operation} (hone : ∀ D', D' = D)
    (hsplit : ∀ {D₁ D₂ D₃ : RootSet F.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    {d : GlobalCut C.operation} (hd : f.cut D.before rfl = d) (hne : f.cut D.after rfl ≠ d)
    (hcut : ∀ c, c = d ∨ f.cut D.after rfl = c) (b : SquareRootPoint L)
    (g : b.point ⟶ C.cutBundle d.1 d.2) :
    ∃ (N : ∀ c : GlobalCut C.operation,
        ModuleCat.{u} ((bunStack X (hopfGroup k H)).p.obj (C.cutBundle c.1 c.2)))
      (hN : ∀ c, Module.Invertible _ (N c))
      (s : ∀ c, N c →ₗ[_] N c →ₗ[_] L.module (C.cutBundle c.1 c.2))
      (hs : ∀ c, Function.Surjective (TensorProduct.lift (s c)))
      (m : b ⟶ (⟨C.cutBundle d.1 d.2, N d, hN d, s d, hs d⟩ : SquareRootPoint L))
      (y : RootedCrossChain χ (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) F),
      m.point = g ∧ y.chain = f := by
  have := invertible_runDet F D
  have : Module.Invertible C.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible C.algebra (f.cutLine L D.after rfl) :=
    L.invertible (f.cutPoint D.after rfl)
  have : Module.Invertible C.algebra (f.LineRatio L D.before D.after rfl rfl) :=
    invertible_linearMap (M := f.cutLine L D.before rfl) (M' := f.cutLine L D.after rfl)
  have hcuts : Function.Bijective
      (Sum.elim (fun _ : Unit => d) fun _ : Unit => f.cut D.after rfl) :=
    ⟨Function.Injective.sumElim (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => hne.symm,
      fun c => (hcut c).elim (fun h => ⟨.inl (), h.symm⟩) fun h => ⟨.inr (), h⟩⟩
  obtain ⟨N, hN, s, hs, hgood, hafter⟩ := exists_lineRoots hσ hcuts () (b := fun _ =>
    f.cut D.before rfl) (fun _ => hd) (fun c => L.module (C.cutBundle c.1 c.2))
    (fun c => L.invertible (C.cutBundle c.1 c.2)) (fun _ N hN s hs => ∃ m : b ⟶
      (⟨C.cutBundle d.1 d.2, N, hN, s, hs⟩ : SquareRootPoint L), m.point = g)
    (fun _ => exists_squareRootPoint_push b g) (fun _ => F.rootModule D) (fun _ => inferInstance)
    (fun _ => F.colourChain.chain.RunDet D) (fun _ => F.square D)
    (fun _ => (F.point.square_bijective D).2) (fun _ => χ f D)
    fun _ => bijective_of_span_range hσ (χ f D) (hχ.span_range f D)
  obtain ⟨m, hm⟩ := hgood ()
  obtain ⟨t, ht⟩ := hafter ()
  let A : RootedGlobalChain.{u, w} L := ⟨C, N, hN, s, hs⟩
  let f' : CrossChain A.chain F.colourChain := f
  have key : ∀ D', ∃ t : f'.RootRatio D' →ₛₗ[f'.map.hom.toRingHom] F.rootModule D',
      f'.RootSquaresTo t (F.square D') (χ f' D') := fun D' => by
    obtain rfl := hone D'
    exact ⟨t, ht⟩
  choose r hr using key
  exact ⟨N, hN, s, hs, m, ⟨f', r, fun D' => span_of_rootSquaresTo hχ f' (hr D'), hr,
    fun h => (hsplit h).elim, hχ⟩, hm, rfl⟩

end SatakeTheory.CoarseFunctor

end
