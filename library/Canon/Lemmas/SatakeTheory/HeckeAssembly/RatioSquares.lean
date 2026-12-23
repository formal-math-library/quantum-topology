import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.SemilinearTransfer

/-!
# Ratios of a determinant line along squares of chains

A map of chains on the curve and one of chains on discs, with maps from the former to the latter
that commute with them, take the ratio of a map of values of a determinant line to that of the
corresponding map.

## Main results

* `SatakeTheory.HeckeAssembly.isRunPushed_ratio_iff`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory.HeckeAssembly

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- The map of the values of a line along a map of the bundles under nodes on discs. -/
def lineRatioMap (L : StackLine (bunStack X (hopfGroup k H))) (f : CrossChain A B)
    (f' : CrossChain A' B') (a : A ⟶ A') {n : ChainNode B.chain.operation} {hn : n.punctured = ∅}
    {n' : ChainNode B'.chain.operation} {hn' : n'.punctured = ∅}
    (h : (f.cut n hn).1 ≤ (f'.cut n' hn').1.lift (GlobalChain.Hom.operation a)) :
    f.cutLine L n hn →ₛₗ[(GlobalChain.Hom.map a).hom.toRingHom] f'.cutLine L n' hn' where
  toFun := L.map (GlobalChain.cutMap a h)
  map_add' := map_add _
  map_smul' r x := L.map_smul (GlobalChain.cutMap a h) r x

omit [Algebra.FiniteType k H] in
/-- The map of a line along a map of bundles through one over the identity. -/
theorem map_cutMap_id_comp (L : StackLine (bunStack X (hopfGroup k H)))
    (a : GlobalChain.Hom A A') {c d : GlobalCut A.operation} {c' : GlobalCut A'.operation}
    (h : c.1 ≤ c'.1.lift a.operation) (h₁ : c.1 ≤ d.1.lift (GlobalChain.Hom.id A).operation)
    (h₂ : d.1 ≤ c'.1.lift a.operation) (x : L.module (A.cutBundle c.1 c.2)) :
    L.map (GlobalChain.cutMap a h) x =
      L.map (GlobalChain.cutMap a h₂) (L.map (GlobalChain.cutMap (GlobalChain.Hom.id A) h₁) x) := by
  have key (b : GlobalChain.Hom A A') (hb : b = a) (h' : c.1 ≤ c'.1.lift b.operation) :
      GlobalChain.cutMap b h' = GlobalChain.cutMap a h := by
    subst hb
    rfl
  have h' : c.1 ≤ c'.1.lift (GlobalChain.Hom.comp (GlobalChain.Hom.id A) a).operation :=
    (GlobalChain.Hom.id_comp a).symm ▸ h
  exact (DFunLike.congr_fun (congrArg L.map ((key _ (GlobalChain.Hom.id_comp a) h').symm.trans
    (GlobalChain.cutMap_comp (GlobalChain.Hom.id A) a h' h₁ h₂))) x).trans
      (L.map_comp (GlobalChain.cutMap (GlobalChain.Hom.id A) h₁) (GlobalChain.cutMap a h₂) x)

/-- **Ratios along squares of chains**: the ratio of a map of values is carried to that of the map
under it. -/
theorem isRunPushed_ratio_iff (hχ : IsDetRatio χ) {f : CrossChain A B} {f' : CrossChain A' B'}
    {a : A ⟶ A'} {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a) {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    {u : f.LineRatio L D.before D.after rfl rfl} {u' : f'.LineRatio L D'.before D'.after rfl rfl}
    {h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a)}
    {h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a)}
    (hu : L.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) u u')
    (z : B'.chain.RunDet D') :
    ChainPoint.IsRunPushed (ColourChain.Hom.chain h) hD (χ f D u) z ↔ z = χ f' D' u' := by
  have : Module.Invertible A.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible A.algebra ((f.postcomp h).cutLine L D'.before rfl) :=
    L.invertible ((f.postcomp h).cutPoint D'.before rfl)
  obtain ⟨u₁, hu₁, -⟩ := existsUnique_transfer (φ := lineRatioMap L f (f.postcomp h) (𝟙 A) _)
    (L.span_range_map (f.postcompCutMap h hD.before_le_lift D'.labels_nonempty rfl rfl))
    (lineRatioMap L f (f.postcomp h) (𝟙 A) _) u
  refine (hχ.postcomp f h hD u u₁ hu₁ z).trans ?_
  have key {g : CrossChain A B'} (e : g = f'.precomp a)
      (v : g.LineRatio L D'.before D'.after rfl rfl)
      (k₀ : (f.cut D.before rfl).1 ≤ (g.cut D'.before rfl).1.lift (GlobalChain.Hom.operation (𝟙 A)))
      (k₁ : (f.cut D.after rfl).1 ≤ (g.cut D'.after rfl).1.lift (GlobalChain.Hom.operation (𝟙 A)))
      (hv : L.Carries (GlobalChain.cutMap (𝟙 A) k₀) (GlobalChain.cutMap (𝟙 A) k₁) u v) :
      χ g D' v = χ f' D' u' := by
    subst e
    let p₀ := lineRatioMap L (f'.precomp a) f' a (n := D'.before) (hn := rfl) (n' := D'.before)
      (hn' := rfl) (f'.operation.lift_precomp (GlobalChain.Hom.operation a) (B'.node D'.before)).le
    let p₁ := lineRatioMap L (f'.precomp a) f' a (n := D'.after) (hn := rfl) (n' := D'.after)
      (hn' := rfl) (f'.operation.lift_precomp (GlobalChain.Hom.operation a) (B'.node D'.after)).le
    have hF : u'.comp p₀ = p₁.comp v :=
      LinearMap.ext_on (L.span_range_map (GlobalChain.cutMap (𝟙 A) k₀)) fun _ ⟨x, hx⟩ => by
        subst hx
        exact (congrArg u' (map_cutMap_id_comp L a h₀ k₀ _ x).symm).trans ((hu x).trans
          ((map_cutMap_id_comp L a h₁ k₁ _ (u x)).trans (congrArg p₁ (hv x).symm)))
    exact hχ.precomp f' a D' v u' fun x => DFunLike.congr_fun hF x
  rw [key e u₁ _ _ hu₁]

end SatakeTheory.HeckeAssembly

end
