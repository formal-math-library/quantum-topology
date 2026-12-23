import Canon.Lemmas.MainEquivalence.RootRatio.RunMaps
import Canon.Lemmas.MainEquivalence.RootRatio.StepScalar

/-!
# Sections at nodes along maps of runs

The map of the sections on the discs of the sides of two runs takes the sections at a node to their
images along the morphism of chains.  In these terms the scalars of maps between the values of a
line before and after a step go to scalars.

## Main results

* `MainEquivalence.RootRatio.sideSections_runSection`: sections at a node go to inverse images.
* `MainEquivalence.RootRatio.IsFrameScalar.eq_push`: scalars in terms of sections at the nodes.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint
open LanglandsSpectral LanglandsTheory LanglandsTheory.LoopFamilies SatakeTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

section Disc

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {H : Type u}
  [CommRing H] [HopfAlgebra k H] {V : FDComod.{u, u} k H}

/-- Restrictions of sections along equal maps of torsors agree. -/
theorem pullback_eq_pullback {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))} {g g' : D ⟶ D'}
    (hg : g = g') (e : MapOver (testHom (functionsFunctor.map g)) P' P)
    (e' : MapOver (testHom (functionsFunctor.map g')) P' P) (he : e.hom = e'.hom)
    (s : BundleSections V D P) :
    BundleSections.pullback g e s = BundleSections.pullback g' e' s := by
  subst hg
  obtain ⟨x, _, _⟩ := e
  obtain ⟨y, _, _⟩ := e'
  obtain rfl : x = y := he
  rfl

/-- Morphisms of chains map sections around some labels by restriction along the map of discs. -/
theorem bundlePush_eq {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {L : Set (Label A.operation)} {L' : Set (Label B.operation)} {n : ChainNode A.operation}
    {n' : ChainNode B.operation} (h : n.around L ≤ (n'.around L').lift f.operation)
    (s : NodeBundle A V (n.around L)) :
    bundlePush f h s = BundleSections.pullback (D := A.discOn L) (D' := B.discOn L')
      (P := A.torsor (n.around L)) (P' := B.torsor (n'.around L')) (pushDiscHom f h.1)
      (pushTorsor f h) s :=
  pullback_eq_pullback (D := A.discOn L) (D' := B.discOn L') (P := A.torsor (n.around L))
    (P' := B.torsor (n'.around L')) (g := imageHom f h) (g' := pushDiscHom f h.1)
    (PuncturedDiscData.Hom.ext (Category.id_comp _)) (imageOver f h) (pushTorsor f h) rfl s

/-- The map of sections on the discs of two sides is that of all sections. -/
theorem sideSections_eq {Y : Over (Spec (CommRingCat.of k))} {R R' : CommAlgCat.{u} k} {ν : R ⟶ R'}
    {c : DiscSquare H (Y ⊗ testScheme R)} {c' : DiscSquare H (Y ⊗ testScheme R')}
    {h : DiscSquare.Hom (testHom ν) c c'} {F : c.Side} {F' : c'.Side}
    (gF : DiscSquare.Side.Hom h F F') (x : Γ(F.Q.associatedBundle V, (⊤ : c.D.left.Opens))) :
    sideSections V gF x = comparisonHom gF.q V (le_top : (⊤ : c'.D.left.Opens) ≤ _) x :=
  rfl

end Disc

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  {V : FDComod.{u, u} k H}

/-- **Sections at a node go to their inverse images** along a map of sides. -/
theorem sideSections_runSection (f : CrossChain A B) (f' : CrossChain A' B') (a : A ⟶ A')
    {L : Set (Label B.chain.operation)} {L' : Set (Label B'.chain.operation)}
    (d : runDisc B.chain L ⟶ runDisc B'.chain L') {n n₀ : ChainNode B.chain.operation}
    {n' n₀' : ChainNode B'.chain.operation} (hν : f.map ≫ d.map = GlobalChain.Hom.map a ≫ f'.map)
    {hL : L.Nonempty} {hL' : L'.Nonempty} (h : ChainNode.AgreesOff n n₀ L)
    (h' : ChainNode.AgreesOff n' n₀' L') (hD : f.operation.lift (B.node (n.around L)) ≤
      (f'.operation.lift (B'.node (n'.around L'))).lift (GlobalChain.Hom.operation a))
    (q : MapOver (functionsTestHom X d) (B'.chain.torsor (n'.around L'))
      (B.chain.torsor (n.around L)))
    (hq : q.hom ≫ (f.restriction (n.around L)).torsor.hom =
      (f'.restriction (n'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor a _).hom ≫
        (A.restrict hD).hom)
    (s : BundleSections V (B.chain.discOn L) (B.chain.torsor (n.around L))) :
    sideSections V (runSideHom f f' a d hν (hL := hL) (hL' := hL') h h' hD q hq)
        (runSection f hL h s) = runSection f' hL' h' (BundleSections.pullback d q s) := by
  let gF := runSideHom f f' a d hν (hL := hL) (hL' := hL') (n₀ := n₀) (n₀' := n₀') h h' hD q hq
  have e₀ := globalSection_pullback (D := B.chain.discOn L) (D' := B'.chain.discOn L')
    (P := (runSide f hL h).Q) (P' := (runSide f' hL' h').Q) (g := d) gF.q s
  exact ((sideSections_eq gF (nodeGlobal f hL h s)).trans e₀.symm).trans
    (congrArg (nodeGlobal f' hL' h') (show BundleSections.pullback (D := B.chain.discOn L)
      (D' := B'.chain.discOn L') (P := B.chain.torsor (n.around L))
      (P' := B'.chain.torsor (n'.around L')) d gF.q s = BundleSections.pullback d q s from rfl))

variable {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'} {g : B ⟶ B'}
  (e : f.postcomp g = f'.precomp a) {D : RootSet B.chain.operation}
  {D' : RootSet B'.chain.operation}
  (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D')
  (h₀ : f.operation.lift (B.node D.before) ≤
    (f'.operation.lift (B'.node D'.before)).lift (GlobalChain.Hom.operation a))
  (h₁ : f.operation.lift (B.node D.after) ≤
    (f'.operation.lift (B'.node D'.after)).lift (GlobalChain.Hom.operation a))

/-- Sections before a step go to their images along the morphism of chains. -/
theorem sideSections_beforeSections (s : NodeBundle B.chain V (D.before.around D.labels)) :
    sideSections V (beforeHom e hD h₀)
        (runSection f D.labels_nonempty (agreesOff_refl D.before D.labels) s) =
      runSection f' D'.labels_nonempty (agreesOff_refl D'.before D'.labels)
        (bundlePush (ColourChain.Hom.chain g) hD.before_le_lift s) :=
  (sideSections_runSection f f' a _ (map_comp_pushDiscHom e hD.image_labels_subset)
    (agreesOff_refl D.before D.labels) (agreesOff_refl D'.before D'.labels) h₀
    (pushTorsor (ColourChain.Hom.chain g) hD.before_le_lift)
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.before_le_lift h₀) s).trans
    (congrArg (runSection f' D'.labels_nonempty (agreesOff_refl D'.before D'.labels))
      (bundlePush_eq (ColourChain.Hom.chain g) hD.before_le_lift s).symm)

/-- Sections after a step go to their images along the morphism of chains. -/
theorem sideSections_afterSections (s : NodeBundle B.chain V (D.after.around D.labels)) :
    sideSections V (afterHom e hD h₁)
        (runSection f D.labels_nonempty (agreesOff_symm D.agreesOff_before_after) s) =
      runSection f' D'.labels_nonempty (agreesOff_symm D'.agreesOff_before_after)
        (bundlePush (ColourChain.Hom.chain g) hD.after_le_lift s) :=
  (sideSections_runSection f f' a _ (map_comp_pushDiscHom e hD.image_labels_subset)
    (agreesOff_symm D.agreesOff_before_after) (agreesOff_symm D'.agreesOff_before_after) h₁
    (pushTorsor (ColourChain.Hom.chain g) hD.after_le_lift)
    (pushTorsor_comp_restriction e D'.labels_nonempty hD.after_le_lift h₁) s).trans
    (congrArg (runSection f' D'.labels_nonempty (agreesOff_symm D'.agreesOff_before_after))
      (bundlePush_eq (ColourChain.Hom.chain g) hD.after_le_lift s).symm)

variable [Algebra.FiniteType k H] {U₀ U₁ : X.left.affineOpens} {γ : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {R : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V γ R}
  {T : DiscTwist (runDiscSquare f D.labels D.before) γ}
  {T' : DiscTwist (runDiscSquare f' D'.labels D'.before) γ} {m M M' p q : ℕ}
  {v : Fin p → NodeBundle B.chain V (D.before.around D.labels)}
  {u : Fin q → NodeBundle B.chain V (D.after.around D.labels)}
  {v' : Fin p → NodeBundle B'.chain V (D'.before.around D'.labels)}
  {u' : Fin q → NodeBundle B'.chain V (D'.after.around D'.labels)}
  {hl : (beforeSide f D).IsLattice (afterSide f D) V m M}
  {hl' : (beforeSide f' D').IsLattice (afterSide f' D') V m M'}
  {r : f.LineRatio R D.before D.after rfl rfl} {r' : f'.LineRatio R D'.before D'.after rfl rfl}
  {b : R.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
    R.module (baseCutPoint f D.after rfl)}
  {b' : R.module (baseCutPoint f' D'.before rfl) →ₗ[B'.chain.algebra]
    R.module (baseCutPoint f' D'.after rfl)}
  {t : B.chain.algebra} {t' : B'.chain.algebra}

include e hD h₀ h₁ in
/-- **Scalars along a step go to those in the images of the frames** along the morphism of chains,
for generators of half forms that go to each other. -/
theorem IsFrameScalar.eq_push (hT : T.IsPulledBack (runMap f f' hD) T')
    (hb : R.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) r b)
    (hb' : R.Carries (toBaseCut f' D'.before rfl) (toBaseCut f' D'.after rfl) r' b')
    (hr : R.Carries (cutHom f f' a h₀ rfl rfl) (cutHom f f' a h₁ rfl rfl) r r')
    (hv : IsFrame (beforeSide f D) m (beforeSections f v))
    (hu : IsFrame (beforeSide f D) m (afterSections f u))
    (hv' : IsFrame (beforeSide f' D') m (beforeSections f' v'))
    (hu' : IsFrame (beforeSide f' D') m (afterSections f' u'))
    (hvv' : ∀ l, v' l = bundlePush (ColourChain.Hom.chain g) hD.before_le_lift (v l))
    (huu' : ∀ l, u' l = bundlePush (ColourChain.Hom.chain g) hD.after_le_lift (u l))
    (hs : IsFrameScalar T hcov (isLattice_self (beforeSide f D) V m) hl ev
      (beforeSections f v) (afterSections f u) b t)
    (hs' : IsFrameScalar T' hcov (isLattice_self (beforeSide f' D') V m) hl' ev
      (beforeSections f' v') (afterSections f' u') b' t') :
    (ChainPoint.Hom.map (ColourChain.Hom.chain g)).hom t = t' :=
  IsFrameScalar.eq_of_runs e hD h₀ h₁ hb hb' hr hT hv hu hv' hu'
    (fun l => (congrArg (runSection f' D'.labels_nonempty (agreesOff_refl D'.before D'.labels))
      (hvv' l)).trans (sideSections_beforeSections e hD h₀ (v l)).symm)
    (fun l => (congrArg (runSection f' D'.labels_nonempty
      (agreesOff_symm D'.agreesOff_before_after)) (huu' l)).trans
        (sideSections_afterSections e hD h₁ (u l)).symm) hs hs'

end MainEquivalence.RootRatio
