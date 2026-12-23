/-
Uniqueness and stalks of the perverse sheaf of a pair with generators of vanishing cycles.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PieceCount
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorDescent

/-!
# The perverse sheaf is unique in clean examples

Let the vanishing cycles of all families have generators on disjoint covering pieces and let one
family lie over the intersection by an open surjection with connected fibres.  Then all complexes
which are the perverse sheaf of the pair are isomorphic in the derived category, and each has on
a piece stalks of dimension one in the degree of the piece and zero in the others.

## Main results

* `FarTopology.SkeinFloer.StalkGenerators.nonempty_iso_of_isPerverseSheafOfPair`: uniqueness.
* `FarTopology.SkeinFloer.StalkGenerators.finrank_stalk_of_isPerverseSheafOfPair`: the stalks.
-/

open CategoryTheory Limits TopologicalSpace Topology Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {k : Type} [Field k] {ι : Type} {Z : ι → Opens L.intersection} {d : ι → ℤ}
  (G : StalkGenerators L k Z d) (hd : Pairwise fun a b => Disjoint (Z a) (Z b))
  (hc : ⨆ a, Z a = ⊤) (c : ChartFamily L) (S : Opens c.crit)
  (hsurj : ∀ x : L.intersection, ∃ z ∈ S, c.toIntersection z = x)
  (hopen : IsOpenMap fun z : S => c.toIntersection z.1)
  (hconn : ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}))

include G hd hc hsurj hopen hconn

/-- **Uniqueness**: any two perverse sheaves of the pair are isomorphic in the derived
category. -/
theorem StalkGenerators.nonempty_iso_of_isPerverseSheafOfPair [Finite ι]
    {K K' : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair L k K) (hK' : IsPerverseSheafOfPair L k K') :
    Nonempty (DerivedCategory.Q.obj K.obj ≅ DerivedCategory.Q.obj K'.obj) := by
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators hc c S hsurj hopen hconn hK
  obtain ⟨s', hs'⟩ := G.exists_pieceGenerators hc c S hsurj hopen hconn hK'
  obtain ⟨f, -⟩ := exists_iso_of_pieceGenerators hd hc hs hs'
  exact ⟨f⟩

/-- **The stalks**: on a piece a perverse sheaf of the pair has cohomology of dimension one in
the degree of the piece and none in the others. -/
theorem StalkGenerators.finrank_stalk_of_isPerverseSheafOfPair
    {K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair L k K) (i : ι) {x : L.intersection} (hx : x ∈ Z i) (j : ℤ) :
    Module.finrank k ((moduleStalk k x).obj (K.obj.homology j)) = if j = d i then 1 else 0 := by
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators hc c S hsurj hopen hconn hK
  split_ifs with hj
  · let g : k →ₗ[k] (moduleStalk k x).obj (K.obj.homology j) :=
      LinearMap.toSpanSingleton k ((moduleStalk k x).obj (K.obj.homology j))
        ((K.obj.homology j).presheaf.germ ⊤ x (Opens.mem_top x) (s j))
    exact (LinearEquiv.ofBijective g
      ((hs j).2 x (mem_degreePiece hj.symm hx))).finrank_eq.symm.trans
      (Module.finrank_self k)
  · have : Subsingleton ((moduleStalk k x).obj (K.obj.homology j)) :=
      ModuleCat.subsingleton_of_isZero (isZero_stalk_of_pieceGenerators hd hs i j hj x hx)
    exact Module.finrank_zero_of_subsingleton

end FarTopology.SkeinFloer

end
