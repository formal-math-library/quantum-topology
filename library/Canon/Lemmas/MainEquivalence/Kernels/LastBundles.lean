import Canon.Lemmas.MainEquivalence.Kernels.ChainFrames

/-!
# The last bundles of chains on a curve

Let a chain on a curve have one modification, at a rational point, with the class of a loop, and let
its first bundle map to one with a frame on the disc there.  Then the bundle that the loop makes of
that one maps to the last bundle of the chain, and this map is natural.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsLastMap`: such a map is the given one off the point.
* `SatakeTheory.MainEquivalence.exists_isLastMap`: there is one.
* `SatakeTheory.MainEquivalence.IsLastMap.comp_eq`: they are natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.PointFibre
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Curve

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {Q : OffPoint (hopfGroup k H) (pointCover ht)} (G : Glueing Q)

/-- The map from a glued bundle on a curve to one with a frame. -/
theorem exists_hom_of_discFrame [Algebra.FiniteType k H] {A B : CommAlgCat.{u} k}
    {f : Q.algebra ⟶ B} {φ : Q.algebra ⟶ A} {ψ : B ⟶ A} (hφ : f ≫ ψ = φ)
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    (m : MapOver (offInclusion (pointCover ht) A)
      (Q.torsor.pullback ((pointCover ht).off.map φ.op)) E)
    {s : discOver k A ⟶ E.tot} (hs : s ≫ E.proj = discMapOver ht A)
    {p : puncturedDiscOver k A ⟶ (Q.torsor.pullback ((pointCover ht).off.map φ.op)).tot}
    (h₁ : p ≫ Q.torsor.pullbackFst ((pointCover ht).off.map φ.op) =
      puncturedDiscOverMap φ ≫ Q.point)
    (h₂ : p ≫ (Q.torsor.pullback ((pointCover ht).off.map φ.op)).proj =
      (pointCover ht).toOff.app (op A)) {g : LoopGroup k H B}
    {g' : puncturedDiscOver k A ⟶ hopfGroup k H}
    (h : (lift p g' ≫ (Q.torsor.pullback ((pointCover ht).off.map φ.op)).act) ≫ m.hom =
      puncturedDiscInclusion k A ≫ s) (hg : puncturedDiscOverMap ψ ≫ loopSection k H B g = g')
    (F : Glueing ((Q.push f).move (loopSection k H B g))) :
    ∃ u : F.toBun ⟶ (⟨A, E⟩ : BunPoint X (hopfGroup k H)), u.map = ψ ∧
      m.hom ≫ u.torsor.hom = (pullbackOff hφ).hom ≫ F.off.hom :=
  exists_hom_of_frame hφ m hs h₁ h₂ h hg F

variable {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}

section One

variable {N : GlobalNode A.operation}
  (hN : N.puncturedPoints A.points = {constantPoint x A.algebra}) {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ N) (h₁ : c₁.1 ≤ N) {φ : Q.algebra ⟶ A.algebra}
  (j : MapOver (X ◁ testHom φ) (cutWhole A c₀) G.torsor) {B : CommAlgCat.{u} k}
  {f : Q.algebra ⟶ B} (ψ : B ⟶ A.algebra) {g : LoopGroup k H B}
  {F : Glueing ((Q.push f).move (loopSection k H B g))}

/-- A map from a glued bundle to the last one of a chain is the given one off the point. -/
structure IsLastMap (hφ : f ≫ ψ = φ)
    (u : F.toBun ⟶ (⟨A.algebra, cutWhole A c₁⟩ : BunPoint X (hopfGroup k H))) : Prop where
  /-- The map of algebras. -/
  map_eq : u.map = ψ
  /-- The map off the point. -/
  off : (cutMapOver G.off hN h₀ h₁ j).hom ≫ u.torsor.hom = (pullbackOff hφ).hom ≫ F.off.hom

end One

section Two

variable {G} {q : A ⟶ A'} {N : GlobalNode A.operation} {N' : GlobalNode A'.operation}
  {hN : N.puncturedPoints A.points = {constantPoint x A.algebra}}
  {hN' : N'.puncturedPoints A'.points = {constantPoint x A'.algebra}}
  {c₀ c₁ : GlobalCut A.operation} {c₀' c₁' : GlobalCut A'.operation}
  {h₀ : c₀.1 ≤ N} {h₁ : c₁.1 ≤ N} {h₀' : c₀'.1 ≤ N'} {h₁' : c₁'.1 ≤ N'}
  {φ : Q.algebra ⟶ A.algebra} {φ' : Q.algebra ⟶ A'.algebra}
  {j : MapOver (X ◁ testHom φ) (cutWhole A c₀) G.torsor}
  {j' : MapOver (X ◁ testHom φ') (cutWhole A' c₀') G.torsor} {B : CommAlgCat.{u} k}
  {f : Q.algebra ⟶ B} {ψ : B ⟶ A.algebra} {ψ' : B ⟶ A'.algebra} {g : LoopGroup k H B}
  {F : Glueing ((Q.push f).move (loopSection k H B g))} {hφ : f ≫ ψ = φ} {hφ' : f ≫ ψ' = φ'}
  {u : F.toBun ⟶ (⟨A.algebra, cutWhole A c₁⟩ : BunPoint X (hopfGroup k H))}
  {u' : F.toBun ⟶ (⟨A'.algebra, cutWhole A' c₁'⟩ : BunPoint X (hopfGroup k H))}
  {l : (⟨A.algebra, cutWhole A c₁⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨A'.algebra, cutWhole A' c₁'⟩}

/-- **The maps to the last bundles are natural.** -/
theorem IsLastMap.comp_eq (hu : IsLastMap G hN h₀ h₁ j ψ hφ u)
    (hu' : IsLastMap G hN' h₀' h₁' j' ψ' hφ' u')
    (e₀ : c₀.1 ≤ c₀'.1.lift (GlobalChain.Hom.operation q))
    (e₁ : c₁.1 ≤ c₁'.1.lift (GlobalChain.Hom.operation q))
    (eN : N ≤ N'.lift (GlobalChain.Hom.operation q))
    (hj : (cutTorsor q e₀).hom ≫ j.hom = j'.hom) (hψ : ψ ≫ GlobalChain.Hom.map q = ψ')
    (hl : l.map = GlobalChain.Hom.map q) (hl' : l.torsor.hom = (cutTorsor q e₁).hom) :
    u ≫ l = u' := by
  have hq : φ ≫ GlobalChain.Hom.map q = φ' := by rw [← hφ, ← hφ', ← hψ, Category.assoc]
  exact comp_eq_of_off hφ hφ' (cutMapOver G.off hN' h₀' h₁' j') hu.map_eq hu'.map_eq hu.off
    hu'.off hl hl' hψ hq (cutMapOver_naturality G.off q hN hN' h₀ h₁ h₀' h₁' e₀ e₁ eN hj
      (pullbackOff hq) (pullbackOff_fst hq))

end Two

end Curve

section Chain

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} {ht : IsUniformizerAt (ratPoint x) t}
  {C : RootedGrassmannianPoint k H X 0} {hC : ∀ i, C.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k C.point.chain.algebra)) ≫ x}
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {τ : ColourOperation.{u + 1}}
  {e : C.point.chain.operation = ColourOperation.toFactorisation.obj τ}
  {y : CrossChain A ⟨τ, C.point.chain, e⟩} {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ (firstNode C)))
  (h₁ : c₁.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ (lastNode C)))
  (h₀' : c₀.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode))
  (h₁' : c₁.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode))
  (hN : (y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode)).puncturedPoints
    A.points = {constantPoint (ratPoint x) A.algebra})
  {Q : OffPoint (hopfGroup k H) (pointCover ht)} {G : Glueing Q} {φ : Q.algebra ⟶ A.algebra}
  {j : MapOver (X ◁ testHom φ) (cutWhole A c₀) G.torsor} {B : CommAlgCat.{u} k}
  {f : Q.algebra ⟶ B} {ψ : B ⟶ A.algebra} (hφ : f ≫ ψ = φ) {g : LoopGroup k H B}

include h₀ h₁ in
/-- **The last bundle of a chain** with the class of a loop is the one that the loop makes of a
glued bundle to which the first bundle maps. -/
theorem exists_isLastMap (hi : IsIso (toDiscAlgebra y))
    (hr : chartOn C ht hC ≫ C.frame ≫ (discToCut y (firstNode C) h₀).hom ≫ j.hom =
      discOverMap (φ ≫ toDiscAlgebra y) ≫ G.frame)
    (h : pointClass C ht hC = loopTorsorClass k H _
      ((loopGroupPresheaf k H).map (toDiscAlgebra y) ((loopGroupPresheaf k H).map ψ g)))
    (F : Glueing ((Q.push f).move (loopSection k H B g))) :
    ∃ u, IsLastMap (F := F) G hN h₀' h₁' j ψ hφ u := by
  have hP := Q.torsor.isPullback_pullbackFst ((pointCover ht).off.map φ.op)
  have w : (puncturedDiscOverMap φ ≫ Q.point) ≫ Q.torsor.proj =
      (pointCover ht).toOff.app (op A.algebra) ≫ (pointCover ht).off.map φ.op := by
    refine (Category.assoc _ _ _).trans
      ((congrArg (puncturedDiscOverMap φ ≫ ·) Q.point_proj).trans ?_)
    exact (pointCover ht).toOff.naturality φ.op
  have hs := exists_frame_of_pointClass ht hC y h₀ h₁ h₀' h₁' hN G.off j
    (r := G.frame) (p := Q.point) G.comm hr (hP.lift_fst _ _ w) (hP.lift_snd _ _ w)
    (puncturedDiscOverMap_inv_mul (toDiscAlgebra y) ((loopGroupPresheaf k H).map ψ g)) h
  obtain ⟨u, hu, hu'⟩ := exists_hom_of_discFrame hφ _ hs.choose_spec.1 (hP.lift_fst _ _ w)
    (hP.lift_snd _ _ w) hs.choose_spec.2 (puncturedDiscOverMap_loopSection k H ψ g) F
  exact ⟨u, hu, hu'⟩

end Chain

end SatakeTheory.MainEquivalence
