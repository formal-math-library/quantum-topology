import Canon.Lemmas.LanglandsTheory.DetRatio.PostcompSides
import Canon.Lemmas.LanglandsTheory.DetRatio.RunPrecomp
import Canon.Lemmas.MainEquivalence.RootRatio.ScalarChange

/-!
# Scalars of maps of determinant lines along maps of runs

A morphism of chains on the curve and one of chains on discs between two runs give maps of the disc
squares of the runs and of the sides before and after a step.  The scalars of maps between the
values of a line before and after the step go to those in the images of the frames.

## Main definitions

* `MainEquivalence.RootRatio.runMap`: the map of the disc squares.
* `MainEquivalence.RootRatio.beforeHom`, `MainEquivalence.RootRatio.afterHom`: the maps of sides.

## Main results

* `MainEquivalence.RootRatio.IsFrameScalar.eq_of_runs`: scalars go to scalars.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint
open LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}

/-- Restrictions along equal maps of chains agree. -/
theorem restriction_comp_restrict {F F' : CrossChain A B} (e : F = F')
    (m : ChainNode B.chain.operation) {c : GlobalNode A.operation}
    (h : c ≤ F.operation.lift (B.node m)) (h' : c ≤ F'.operation.lift (B.node m)) :
    (F.restriction m).torsor.hom ≫ (A.restrict h).hom =
      (F'.restriction m).torsor.hom ≫ (A.restrict h').hom := by
  subst e
  rfl

variable {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'} {g : B ⟶ B'}
  (e : f.postcomp g = f'.precomp a) {L : Set (Label B.chain.operation)}
  {L' : Set (Label B'.chain.operation)}
  (hsub : labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) '' L' ⊆ L)

include e in
/-- The maps of algebras of a map of runs commute. -/
theorem map_comp_pushDiscHom :
    f.map ≫ (pushDiscHom (ColourChain.Hom.chain g) hsub).map = GlobalChain.Hom.map a ≫ f'.map :=
  congrArg CrossChain.map e

include e in
/-- Nodes on discs over a map of runs, as nodes on the curves. -/
theorem lift_le_lift {m : ChainNode B.chain.operation} {m' : ChainNode B'.chain.operation}
    (hle : m ≤ m'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain g)))
    (hs : m'.support.Nonempty) : f.operation.lift (B.node m) ≤
      (f'.operation.lift (B'.node m')).lift (GlobalChain.Hom.operation a) := by
  have h := (postcomp_le f g hle hs).trans (GlobalNode.lift_id _).le
  rw [e] at h
  exact h.trans (f'.operation.lift_precomp (GlobalChain.Hom.operation a) (B'.node m')).le

variable {n n₀ : ChainNode B.chain.operation} {n' n₀' : ChainNode B'.chain.operation}

include e in
/-- The map of bundles on the discs, after the restriction from the curve. -/
theorem pushTorsor_comp_restriction (hL' : L'.Nonempty)
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain g)))
    (hD : f.operation.lift (B.node (n.around L)) ≤
      (f'.operation.lift (B'.node (n'.around L'))).lift (GlobalChain.Hom.operation a)) :
    (pushTorsor (ColourChain.Hom.chain g) hle).hom ≫ (f.restriction (n.around L)).torsor.hom =
      (f'.restriction (n'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor a _).hom ≫
        (A.restrict hD).hom := by
  have h₂ : f.operation.lift (B.node (n.around L)) ≤
      (f'.precomp a).operation.lift (B'.node (n'.around L')) :=
    hD.trans (f'.operation.lift_precomp (GlobalChain.Hom.operation a) (B'.node _)).ge
  refine (pushTorsor_restriction f g hL' hle).trans ?_
  refine (congrArg (((f.postcomp g).restriction (n'.around L')).torsor.hom ≫ ·)
    (A.restrict_trans _ _)).trans ?_
  refine (restriction_comp_restrict e (n'.around L') _ h₂).trans ?_
  have h₃ := precomp_restriction (L := L') f' a n'
  refine (congrArg (· ≫ _) ((Category.id_comp _).symm.trans h₃)).trans ?_
  rw [Category.assoc, Category.assoc, A.restrict_trans]

variable [IsAlgClosed k]

/-- **Maps of two sides of runs respect the lattices** of a representation. -/
theorem isLatticeHom_runSideHom (f : CrossChain A B) (f' : CrossChain A' B') (a : A ⟶ A')
    (V : FDComod.{u, u} k H) (d : runDisc B.chain L ⟶ runDisc B'.chain L')
    (hν : f.map ≫ d.map = GlobalChain.Hom.map a ≫ f'.map)
    {n₁ : ChainNode B.chain.operation} {n₁' : ChainNode B'.chain.operation}
    {hL : L.Nonempty} {hL' : L'.Nonempty}
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hD : f.operation.lift (B.node (n.around L)) ≤
      (f'.operation.lift (B'.node (n'.around L'))).lift (GlobalChain.Hom.operation a))
    (q : MapOver (functionsTestHom X d) (B'.chain.torsor (n'.around L'))
      (B.chain.torsor (n.around L)))
    (hq : q.hom ≫ (f.restriction (n.around L)).torsor.hom =
      (f'.restriction (n'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor a _).hom ≫
        (A.restrict hD).hom)
    (h₁ : ChainNode.AgreesOff n₁ n₀ L) (h₁' : ChainNode.AgreesOff n₁' n₀' L')
    (hD₁ : f.operation.lift (B.node (n₁.around L)) ≤
      (f'.operation.lift (B'.node (n₁'.around L'))).lift (GlobalChain.Hom.operation a))
    (q₁ : MapOver (functionsTestHom X d) (B'.chain.torsor (n₁'.around L'))
      (B.chain.torsor (n₁.around L)))
    (hq₁ : q₁.hom ≫ (f.restriction (n₁.around L)).torsor.hom =
      (f'.restriction (n₁'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor a _).hom ≫
        (A.restrict hD₁).hom)
    (hD₀ : f.operation.lift (B.node (n₀.offPoints L)) ≤
      (f'.operation.lift (B'.node (n₀'.offPoints L'))).lift (GlobalChain.Hom.operation a))
    (hcov : ∀ p ∈ (runDisc B.chain L).points,
      testHom d.map ≫ p ∈ (runDisc B'.chain L').points)
    {M M' N' : ℕ} (hl : (runSide f hL h).IsLattice (runSide f hL h₁) V M M')
    (hl' : (runSide f' hL' h').IsLattice (runSide f' hL' h₁') V M N') :
    IsLatticeHom (runSideHom f f' a d hν (hL := hL) (hL' := hL') h h' hD q hq)
      (runSideHom f f' a d hν (hL := hL) (hL' := hL') h₁ h₁' hD₁ q₁ hq₁) V hl hl' :=
  isLatticeHom_of_fst (runSideHom f f' a d hν (hL := hL) (hL' := hL') h h' hD q hq)
    (runSideHom f f' a d hν (hL := hL) (hL' := hL') h₁ h₁' hD₁ q₁ hq₁) V
    (runComplementMap_ι d hcov) (runOffMap f f' a d hcov hν hD₀)
    (baseCutFst f (n.around L) rfl) (baseCutFst f' (n'.around L') rfl)
    (baseCutFst f (n₁.around L) rfl) (baseCutFst f' (n₁'.around L') rfl)
    (baseCutMap f f' a d.map hν hD rfl rfl) rfl (baseCutMap f f' a d.map hν hD₁ rfl rfl) rfl
    (runSide_e_fst f h) (runSide_e_fst f' h') (baseCutMap_fst f f' a d.map hν hD)
    (comp_eq_of_heq (runOffMap_restrict f f' a d hcov hν hD₀ (hL := hL) (hL' := hL') h h' hD)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)
    (runSide_e_fst f h₁) (runSide_e_fst f' h₁')
    (baseCutMap_fst f f' a d.map hν hD₁)
    (comp_eq_of_heq (runOffMap_restrict f f' a d hcov hν hD₀ (hL := hL) (hL' := hL') h₁ h₁' hD₁)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl) hl hl'
    (comap_pow_le (comap_graphsIdeal_le d) M)

variable {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
  (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D')

variable (f f') in
/-- The map of the disc squares of two runs. -/
abbrev runMap : DiscSquare.Hom (testHom (ChainPoint.Hom.map (ColourChain.Hom.chain g)))
    (runDiscSquare f D.labels D.before) (runDiscSquare f' D'.labels D'.before) :=
  runSquareHom f f' (pushDiscHom (ColourChain.Hom.chain g) hD.image_labels_subset) D.before
    D'.before

/-- The map of the sides before a step. -/
def beforeHom (h₀ : f.operation.lift (B.node D.before) ≤
    (f'.operation.lift (B'.node D'.before)).lift (GlobalChain.Hom.operation a)) :
    DiscSquare.Side.Hom (runMap f f' hD) (beforeSide f D) (beforeSide f' D') :=
  runSideHom f f' a _ (map_comp_pushDiscHom e hD.image_labels_subset) (agreesOff_refl _ _)
    (agreesOff_refl _ _) h₀ (pushTorsor (ColourChain.Hom.chain g) hD.before_le_lift)
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.before_le_lift h₀)

/-- The map of the sides after a step. -/
def afterHom (h₁ : f.operation.lift (B.node D.after) ≤
    (f'.operation.lift (B'.node D'.after)).lift (GlobalChain.Hom.operation a)) :
    DiscSquare.Side.Hom (runMap f f' hD) (afterSide f D) (afterSide f' D') :=
  runSideHom f f' a _ (map_comp_pushDiscHom e hD.image_labels_subset)
    (agreesOff_symm D.agreesOff_before_after) (agreesOff_symm D'.agreesOff_before_after) h₁
    (pushTorsor (ColourChain.Hom.chain g) hD.after_le_lift)
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.after_le_lift h₁)

variable {V : FDComod.{u, u} k H} {M M₁ M₂ : ℕ}
  (h₀ : f.operation.lift (B.node D.before) ≤
    (f'.operation.lift (B'.node D'.before)).lift (GlobalChain.Hom.operation a))
  (h₁ : f.operation.lift (B.node D.after) ≤
    (f'.operation.lift (B'.node D'.after)).lift (GlobalChain.Hom.operation a))

/-- The map before a step respects the multiples of the sections. -/
theorem isLatticeHom_beforeHom (hl : (beforeSide f D).IsLattice (beforeSide f D) V M M₁)
    (hl' : (beforeSide f' D').IsLattice (beforeSide f' D') V M M₂) :
    IsLatticeHom (beforeHom e hD h₀) (beforeHom e hD h₀) V hl hl' :=
  isLatticeHom_runSideHom f f' a V _ (map_comp_pushDiscHom e hD.image_labels_subset)
    (agreesOff_refl D.before D.labels) (agreesOff_refl D'.before D'.labels) h₀ _
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.before_le_lift h₀)
    (agreesOff_refl D.before D.labels) (agreesOff_refl D'.before D'.labels) h₀ _
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.before_le_lift h₀)
    (lift_le_lift e (offPoints_le_lift (m' := D.before) (n' := D'.before) (ColourChain.Hom.chain g)
      (labels_eq_image hD) hD.before_le_lift) D'.labels_nonempty)
    (testHom_comp_mem_points (ColourChain.Hom.chain g) (labels_eq_image hD)) hl hl'

/-- The maps before and after a step respect the lattice of the two sides. -/
theorem isLatticeHom_afterHom (hl : (beforeSide f D).IsLattice (afterSide f D) V M M₁)
    (hl' : (beforeSide f' D').IsLattice (afterSide f' D') V M M₂) :
    IsLatticeHom (beforeHom e hD h₀) (afterHom e hD h₁) V hl hl' :=
  isLatticeHom_runSideHom f f' a V _ (map_comp_pushDiscHom e hD.image_labels_subset)
    (agreesOff_refl D.before D.labels) (agreesOff_refl D'.before D'.labels) h₀ _
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.before_le_lift h₀)
    (agreesOff_symm D.agreesOff_before_after) (agreesOff_symm D'.agreesOff_before_after) h₁ _
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.after_le_lift h₁)
    (lift_le_lift e (offPoints_le_lift (m' := D.before) (n' := D'.before) (ColourChain.Hom.chain g)
      (labels_eq_image hD) hD.before_le_lift) D'.labels_nonempty)
    (testHom_comp_mem_points (ColourChain.Hom.chain g) (labels_eq_image hD)) hl hl'

variable {R : StackLine (bunStack X (hopfGroup k H))}
  {r : f.LineRatio R D.before D.after rfl rfl} {r' : f'.LineRatio R D'.before D'.after rfl rfl}
  {b : R.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
    R.module (baseCutPoint f D.after rfl)}
  {b' : R.module (baseCutPoint f' D'.before rfl) →ₗ[B'.chain.algebra]
    R.module (baseCutPoint f' D'.after rfl)}
  (hb : R.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) r b)
  (hb' : R.Carries (toBaseCut f' D'.before rfl) (toBaseCut f' D'.after rfl) r' b')
  (hr : R.Carries (cutHom f f' a h₀ rfl rfl) (cutHom f f' a h₁ rfl rfl) r r')

include hb hb' hr in
/-- The extensions of maps of values that go to each other do so. -/
theorem carries_afterHom :
    R.Carries (sideMap (beforeHom e hD h₀)) (sideMap (afterHom e hD h₁)) b b' :=
  carries_baseCutHom f f' a _ (map_comp_pushDiscHom e hD.image_labels_subset) h₀ h₁ hb hb' hr

variable [Algebra.FiniteType k H] {U₀ U₁ : X.left.affineOpens} {hcov : U₀.1 ⊔ U₁.1 = ⊤}
  {γ : Γ(X.left, U₀.1 ⊓ U₁.1)} {ev : TwistedEval V γ R}
  {T : DiscTwist (runDiscSquare f D.labels D.before) γ}
  {T' : DiscTwist (runDiscSquare f' D'.labels D'.before) γ} {M₁' M₂' p q : ℕ}
  {hF : (beforeSide f D).IsLattice (beforeSide f D) V M M₁}
  {hG : (beforeSide f D).IsLattice (afterSide f D) V M M₂}
  {hF' : (beforeSide f' D').IsLattice (beforeSide f' D') V M M₁'}
  {hG' : (beforeSide f' D').IsLattice (afterSide f' D') V M M₂'}
  {v : Fin p → SideSections (beforeSide f D) V} {u : Fin q → SideSections (afterSide f D) V}
  {v' : Fin p → SideSections (beforeSide f' D') V} {u' : Fin q → SideSections (afterSide f' D') V}
  {t : B.chain.algebra} {t' : B'.chain.algebra}

include hb hb' hr in
/-- **Scalars along a step go to scalars** in the images of the frames. -/
theorem IsFrameScalar.eq_of_runs (hT : T.IsPulledBack (runMap f f' hD) T')
    (hv : IsFrame (beforeSide f D) M v) (hu : IsFrame (beforeSide f D) M u)
    (hv' : IsFrame (beforeSide f' D') M v') (hu' : IsFrame (beforeSide f' D') M u')
    (hvv' : ∀ i, v' i = sideSections V (beforeHom e hD h₀) (v i))
    (huu' : ∀ i, u' i = sideSections V (afterHom e hD h₁) (u i))
    (hs : IsFrameScalar T hcov hF hG ev v u b t)
    (hs' : IsFrameScalar T' hcov hF' hG' ev v' u' b' t') :
    (ChainPoint.Hom.map (ColourChain.Hom.chain g)).hom t = t' :=
  hs.map_eq hT (isLatticeHom_beforeHom e hD h₀ hF hF') (isLatticeHom_afterHom e hD h₀ h₁ hG hG')
    hv hu hv' hu' hvv' huu' (carries_afterHom e hD h₀ h₁ hb hb' hr) hs'

end MainEquivalence.RootRatio
