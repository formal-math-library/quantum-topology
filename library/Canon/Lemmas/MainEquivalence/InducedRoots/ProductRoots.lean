import Canon.Lemmas.MainEquivalence.InducedRoots.CommutingRoots
import Canon.Lemmas.MainEquivalence.InducedRoots.RatioProducts
import Canon.Lemmas.MainEquivalence.Isogeny.LineRatios
import Canon.MainEquivalence.InducedRoots

/-!
# Products of the roots of a chain with a line

Along a homomorphism `M → G` let the line `L` of `G` become the line `L'` of `M` times the square of
a line `R`.  The products of the roots of a chain of `M`-bundles with `R` are roots of the induced
chain, and maps on ratios of these products come from maps on ratios of the roots and of `R`.

## Main definitions

* `MainEquivalence.ProductRoots`: roots of the induced chain that are such products.

## Main results

* `MainEquivalence.exists_crossRootMap`: a map on the ratios of the products.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open SatakeTheory.Tori (bunHopfMap)
open TensorProduct

namespace MainEquivalence

section Products

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The product of three elements of lines. -/
def tripleTensor {Y : DerivedGeometry.ClassicalPrestack k} {L R : StackLine Y} {P : Y.obj}
    (z : L.module P) (r s : R.module P) : (L.tensor (R.tensor R)).module P :=
  z ⊗ₜ[Y.p.obj P] (r ⊗ₜ[Y.p.obj P] s)

/-- The value of a line at the bundle of a cut. -/
def lineAt (R : StackLine (bunStack X (hopfGroup k H'))) {A : GlobalChain.{u, w} X (hopfGroup k H')}
    (c : GlobalCut A.operation) : ModuleCat.{u} A.algebra :=
  R.module (A.cutBundle c.1 c.2)

instance (R : StackLine (bunStack X (hopfGroup k H'))) {A : GlobalChain.{u, w} X (hopfGroup k H')}
    (c : GlobalCut A.operation) : Module.Invertible A.algebra (lineAt R c) :=
  R.invertible (A.cutBundle c.1 c.2)

theorem tensorRatio_triple {A : GlobalChain.{u, w} X (hopfGroup k H')}
    {B : ColourChain.{u, w} X (hopfGroup k H')} (f : CrossChain A B)
    {n n' : ChainNode B.chain.operation} {hn : n.punctured = ∅} {hn' : n'.punctured = ∅}
    (c : f.LineRatio L' n n' hn hn') (r s : f.LineRatio R n n' hn hn')
    (z : L'.module (f.cutPoint n hn)) (p q : R.module (f.cutPoint n hn)) :
    tensorRatio f c (tensorRatio f r s) (tripleTensor z p q) = tripleTensor (c z) (r p) (s q) :=
  rfl

/-- Roots of a line at the cuts of an induced chain that are products of the roots of a chain with a
line. -/
structure ProductRoots (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
    (A : RootedGlobalChain.{u, w} L') where
  /-- The root at a cut. -/
  root (c : GlobalCut A.chain.operation) : ModuleCat.{u} A.chain.algebra
  invertible (c : GlobalCut A.chain.operation) : Module.Invertible A.chain.algebra (root c)
  /-- The square of a root. -/
  square (c : GlobalCut A.chain.operation) : root c →ₗ[A.chain.algebra] root c →ₗ[A.chain.algebra]
    bunLine L ((inducedGlobal π A.chain).chain.cutBundle c.1 c.2)
  square_surjective (c : GlobalCut A.chain.operation) :
    Function.Surjective (TensorProduct.lift (square c))
  /-- The product of a root of the chain and an element of the line. -/
  mul (c : GlobalCut A.chain.operation) : A.rootModule c →ₗ[A.chain.algebra]
    lineAt R c →ₗ[A.chain.algebra] root c
  isTensorProduct_mul (c : GlobalCut A.chain.operation) : IsTensorProduct (mul c)
  square_mul (c : GlobalCut A.chain.operation) (x y : A.rootModule c)
    (r s : lineAt R c) : square c (mul c x r) (mul c y s) =
      (inducedGlobal π A.chain).cutLine i c
        (tripleTensor (A.square c x y) r s)

namespace ProductRoots

variable {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {A : RootedGlobalChain.{u, w} L'} (G : ProductRoots i A)

/-- The induced chain with the products. -/
@[reducible] def rootedChain : RootedGlobalChain.{u, w} L :=
  ⟨(inducedGlobal π A.chain).chain, G.root, G.invertible, G.square, G.square_surjective⟩

variable {B : ColourChain.{u, w} X (hopfGroup k H')} (f : CrossChain A.chain B)
  {D : RootSet B.chain.operation}

/-- The ratios of the products at the cuts of a run. -/
abbrev Ratio (D : RootSet B.chain.operation) : Type u :=
  G.root (f.cutBefore D) →ₗ[A.chain.algebra] G.root (f.cutAfter D)

/-- A ratio of products is the product of a ratio of roots and one of the line. -/
def IsProduct (θ : G.Ratio f D) (u : f.RootRatio D)
    (r : f.LineRatio R D.before D.after rfl rfl) : Prop :=
  ∀ x s, θ (G.mul _ x s) = G.mul _ (u x) (r s)

/-- The product of two ratios of products. -/
theorem isRatioProduct {θ θ' : G.Ratio f D} {u u' : f.RootRatio D}
    {r r' : f.LineRatio R D.before D.after rfl rfl} (h : G.IsProduct f θ u r)
    (h' : G.IsProduct f θ' u' r') {c : f.LineRatio L' D.before D.after rfl rfl}
    (hc : f.IsRatioProduct D u u' c) :
    (crossMap (inducedGlobal π A.chain) (induced π B.chain) f).IsRatioProduct
      (A := G.rootedChain) D θ θ' (lineRatio i (inducedGlobal π A.chain) (induced π B.chain) f
        D.before D.after rfl rfl (tensorRatio f c (tensorRatio f r r'))) := by
  let T := inducedGlobal π A.chain
  let w := tensorRatio f c (tensorRatio f r r')
  let φ : bunLine L (T.chain.cutBundle (f.cutBefore D).1 (f.cutBefore D).2) →ₗ[A.chain.algebra]
      bunLine L (T.chain.cutBundle (f.cutAfter D).1 (f.cutAfter D).2) :=
    lineRatio i T (induced π B.chain) f D.before D.after rfl rfl w
  have hφ z : φ (T.cutLine i (f.cutBefore D) z) = T.cutLine i (f.cutAfter D) (w z) :=
    congrArg (fun z ↦ T.cutLine i (f.cutAfter D) (w z))
      ((T.cutLine i (f.cutBefore D)).symm_apply_apply z)
  suffices H : ∀ x y, φ (G.square _ x y) = G.square _ (θ x) (θ' y) from H
  intro x y
  induction x using (G.isTensorProduct_mul _).inductionOn with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a p =>
    induction y using (G.isTensorProduct_mul _).inductionOn with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b q =>
      refine (congrArg φ (G.square_mul _ a b p q)).trans ((hφ _).trans (Eq.trans ?_
        ((congrArg₂ (G.square _ · ·) (h a p) (h' b q)).trans
          (G.square_mul _ (u a) (u' b) (r p) (r' q))).symm))
      refine congrArg (T.cutLine i (f.cutAfter D)) ((tensorRatio_triple f c r r' _ p q).trans ?_)
      exact congrArg
        (fun z : L'.module (f.cutPoint D.after rfl) ↦ tripleTensor z (r p) (r' q)) (hc a b)

end ProductRoots

end Products

section Cross

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {R L' : StackLine (bunStack X (hopfGroup k H'))} {L : StackLine (bunStack X (hopfGroup k H))}
  {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {χ : RatioFamily.{u, w} L} {A : RootedGlobalChain.{u, w} L'} (G : ProductRoots i A)
  {B : ColourChain.{u, w} X (hopfGroup k H')} (f : CrossChain A.chain B) (w : (B.chain.algebra)ˣ)
  {D : RootSet B.chain.operation} {J K : ModuleCat.{u} B.chain.algebra}
  (ρ : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] J)
  (m : f.LineRatio R D.before D.after rfl rfl →ₛₗ[f.map.hom.toRingHom] J →ₗ[B.chain.algebra] K)

/-- A map of the ratios of the products. -/
theorem exists_crossRootMap : ∃ T : G.Ratio f D →ₛₗ[f.map.hom.toRingHom] K,
    ∀ u r θ, G.IsProduct f θ u r → T θ = (↑w⁻¹ : B.chain.algebra) • m r (ρ u) :=
  exists_homTensorLift (G.isTensorProduct_mul _) (G.isTensorProduct_mul _) ρ m w⁻¹

variable {G f w ρ m} {T : G.Ratio f D →ₛₗ[f.map.hom.toRingHom] K}
  (hT : ∀ u r θ, G.IsProduct f θ u r → T θ = (↑w⁻¹ : B.chain.algebra) • m r (ρ u))

include hT

/-- Their images span. -/
theorem span_range_of_isProduct (hρ : Submodule.span B.chain.algebra (Set.range ρ) = ⊤)
    (hm : Submodule.span B.chain.algebra {z | ∃ r x, m r x = z} = ⊤) :
    Submodule.span B.chain.algebra (Set.range T) = ⊤ :=
  span_range_of_homTensorLift (G.isTensorProduct_mul _) (G.isTensorProduct_mul _) ρ m w⁻¹ hT hρ hm

end Cross

section Maps

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The map of a line at cuts. -/
def lineAtMap (R : StackLine (bunStack X (hopfGroup k H')))
    {A A' : GlobalChain.{u, w} X (hopfGroup k H')} (a : A ⟶ A') {c : GlobalCut A.operation}
    {c' : GlobalCut A'.operation} (h : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation a)) :
    lineAt R c →ₛₗ[(GlobalChain.Hom.map a).hom.toRingHom] lineAt R c' where
  toFun := R.map (GlobalChain.cutMap a h)
  map_add' := map_add _
  map_smul' r x := R.map_smul (GlobalChain.cutMap a h) r x

theorem span_range_lineAtMap (R : StackLine (bunStack X (hopfGroup k H')))
    {A A' : GlobalChain.{u, w} X (hopfGroup k H')} (a : A ⟶ A') {c : GlobalCut A.operation}
    {c' : GlobalCut A'.operation} (h : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation a)) :
    Submodule.span A'.algebra (Set.range (lineAtMap R a h)) = ⊤ :=
  R.span_range_map (GlobalChain.cutMap a h)

variable {i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π))}
  {A A' : RootedGlobalChain.{u, w} L'} (G : ProductRoots i A) (G' : ProductRoots i A')

/-- The maps of induced chains that take products to products. -/
structure ProductRoots.IsProductMap (a : A ⟶ A') (g : G.rootedChain ⟶ G'.rootedChain) : Prop where
  chain_eq : g.chain = (inducedGlobal π A.chain).map (inducedGlobal π A'.chain) a.chain
  rootMap_mul {c : GlobalCut A.chain.operation} {c' : GlobalCut A'.chain.operation}
    (e : c = c'.lift a.chain.operation) (e' : c = c'.lift g.chain.operation) (x : A.rootModule c)
    (s : lineAt R c) : g.rootMap e' (G.mul c x s) =
      G'.mul c' (a.rootMap e x) (lineAtMap R a.chain (congrArg Subtype.val e).le s)

variable (i) in
/-- The roots of the induced chain with roots are products. -/
@[reducible] def inducedProduct (A : RootedGlobalChain.{u, w} L') : ProductRoots i A where
  root := ((inducedRoots i).obj A).root
  invertible := ((inducedRoots i).obj A).invertible
  square := ((inducedRoots i).obj A).square
  square_surjective := ((inducedRoots i).obj A).square_surjective
  mul c := TensorProduct.mk A.chain.algebra (A.rootModule c) (lineAt R c)
  isTensorProduct_mul c :=
    TensorProduct.isTensorProduct A.chain.algebra (A.rootModule c) (lineAt R c)
  square_mul _ _ _ _ _ := rfl

theorem rootedChain_inducedProduct (A : RootedGlobalChain.{u, w} L') :
    (inducedProduct i A).rootedChain = (inducedRoots i).obj A :=
  rfl

theorem isProductMap_inducedRoots (a : A ⟶ A') :
    (inducedProduct i A).IsProductMap (inducedProduct i A') a ((inducedRoots i).map a) where
  chain_eq := rfl
  rootMap_mul {c c'} e e' x s := by
    have h : R.map (a.root e).point s = R.map (GlobalChain.cutMap a.chain _) s :=
      DFunLike.congr_fun (congrArg R.map (a.root_point e)) s
    exact congrArg ((inducedProduct i A').mul c' (a.rootMap e x)) h


variable {G G'} {a : A ⟶ A'} {g : G.rootedChain ⟶ G'.rootedChain}
  (hg : G.IsProductMap G' a g) {B B' : ColourChain.{u, w} X (hopfGroup k H')}
  {f : CrossChain A.chain B} {f' : CrossChain A'.chain B'} {D : RootSet B.chain.operation}
  {D' : RootSet B'.chain.operation}
  (eb : f.cutBefore D = (f'.cutBefore D').lift a.chain.operation)
  (ea : f.cutAfter D = (f'.cutAfter D').lift a.chain.operation)

include hg in
/-- What corresponds to a product is a product. -/
theorem ProductRoots.IsProductMap.isProduct
    (eb' : f.cutBefore D = (f'.cutBefore D').lift g.chain.operation)
    (ea' : f.cutAfter D = (f'.cutAfter D').lift g.chain.operation) {θ : G.Ratio f D}
    {θ' : G'.Ratio f' D'} (hθ : ∀ x, θ' (g.rootMap eb' x) = g.rootMap ea' (θ x))
    {u : f.RootRatio D} {u' : f'.RootRatio D'}
    (hu : ∀ x, u' (a.rootMap eb x) = a.rootMap ea (u x))
    {r : f.LineRatio R D.before D.after rfl rfl} {r' : f'.LineRatio R D'.before D'.after rfl rfl}
    (hr : R.Carries (GlobalChain.cutMap a.chain (congrArg Subtype.val eb).le)
      (GlobalChain.cutMap a.chain (congrArg Subtype.val ea).le) r r') (h : G.IsProduct f θ u r) :
    G'.IsProduct f' θ' u' r' := by
  obtain ⟨hc, hm⟩ := hg
  obtain ⟨gc, gr, gp⟩ := g
  dsimp only at hc
  subst hc
  let g : G.rootedChain ⟶ G'.rootedChain := ⟨_, gr, gp⟩
  let φ : G.root (f.cutBefore D) →ₛₗ[a.chain.map.hom.toRingHom] G'.root (f'.cutBefore D') :=
    g.rootMap eb'
  let ψ : G.root (f.cutAfter D) →ₛₗ[a.chain.map.hom.toRingHom] G'.root (f'.cutAfter D') :=
    g.rootMap ea'
  exact map_mul_of_carried (fZ := φ) (fY := ψ) (a.span_range_rootMap eb)
    (span_range_lineAtMap R a.chain _) (hm eb eb') (hm ea ea') hu hr hθ h

include hg in
/-- Maps on the ratios of products agree when they do on products. -/
theorem ProductRoots.IsProductMap.map_eq_map {K : ModuleCat.{u} B.chain.algebra}
    {K' : ModuleCat.{u} B'.chain.algebra} {T : G.Ratio f D →ₛₗ[f.map.hom.toRingHom] K}
    {T' : G'.Ratio f' D' →ₛₗ[f'.map.hom.toRingHom] K'} {κ : K →+ K'}
    (H : ∀ (u : f.RootRatio D) (r : f.LineRatio R D.before D.after rfl rfl)
      (u' : f'.RootRatio D') (r' : f'.LineRatio R D'.before D'.after rfl rfl) (θ : G.Ratio f D)
      (θ' : G'.Ratio f' D'), G.IsProduct f θ u r → G'.IsProduct f' θ' u' r' →
        (∀ x, u' (a.rootMap eb x) = a.rootMap ea (u x)) →
          R.Carries (GlobalChain.cutMap a.chain (congrArg Subtype.val eb).le)
            (GlobalChain.cutMap a.chain (congrArg Subtype.val ea).le) r r' → κ (T θ) = T' θ')
    (eb' : f.cutBefore D = (f'.cutBefore D').lift g.chain.operation)
    (ea' : f.cutAfter D = (f'.cutAfter D').lift g.chain.operation) {θ : G.Ratio f D}
    {θ' : G'.Ratio f' D'} (hθ : ∀ x, θ' (g.rootMap eb' x) = g.rootMap ea' (θ x)) :
    κ (T θ) = T' θ' := by
  have hp : AddSubmonoid.closure {θ : G.Ratio f D | ∃ u r, G.IsProduct f θ u r} = ⊤ :=
    closure_homTensor_eq_top (G.isTensorProduct_mul (f.cutBefore D))
      (G.isTensorProduct_mul (f.cutAfter D))
  have : Module.Invertible G.rootedChain.chain.algebra
    (G.rootedChain.rootModule (f.cutBefore D)) := G.invertible _
  have : Module.Invertible G'.rootedChain.chain.algebra
    (G'.rootedChain.rootModule (f'.cutBefore D')) := G'.invertible _
  refine map_eq_map_of_closure (g.span_range_rootMap eb') (g.rootMap ea')
    (α := κ.comp T.toAddMonoidHom) (β := T'.toAddMonoidHom) hp ?_ hθ
  rintro θ ⟨u, r, h⟩ θ' hθ
  have hu := transfer_apply (a.span_range_rootMap eb) (a.rootMap ea) u
  have hr := transfer_apply (span_range_lineAtMap R a.chain (congrArg Subtype.val eb).le)
    (lineAtMap R a.chain (congrArg Subtype.val ea).le) r
  exact H u r _ _ θ θ' h (hg.isProduct eb ea eb' ea' hθ hu hr h) hu hr


end Maps

end MainEquivalence
