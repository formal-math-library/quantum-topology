import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.FramedRoots
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootProducts

/-!
# Products of canonical roots with ratios of a line exist

When the quotients of the values of a line are functions in the frames of the unipotent radical, the
products of the canonical roots of chains of `M`-bundles with these quotients are the canonical
roots of the induced chains.

## Main definitions

* `MainEquivalence.IsFramedRoot`: elements of the two roots that correspond to each other in a
  frame.

## Main results

* `MainEquivalence.nonempty_rootProduct`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open LanglandsStatement.FactorisationOperation (colour Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')] (hH : IsReductive k H)
  (hH' : IsReductive k H') {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {F' : AdjointForm k H'} (S : LieSplitting π F' F)
  {R : StackLine (bunStack X (hopfGroup k H'))}

section Chosen

variable {B B' : ColourChain.{u, w} X (hopfGroup k H')}
  (hB : hasSpinorCharts π 𝒜 F F' B.chain) (hB' : hasSpinorCharts π 𝒜 F F' B'.chain)

/-- The chosen chart of a chain. -/
theorem isSpinorChart_chosen : IsSpinorChart 𝒜 F' B.chain hB.1.choose :=
  hB.1.choose_spec

/-- The chosen chart of the induced chain. -/
theorem isSpinorChart_induced : IsSpinorChart 𝒜 F (induced π B.chain).chain hB.2.choose :=
  hB.2.choose_spec

variable [Subsingleton (Label B.chain.operation)] [Subsingleton (Label B'.chain.operation)]

/-- The canonical root in the chosen chart. -/
def chartedLineEquiv (D : RootSet B.chain.operation) : chartedLine hH' hB D ≃ₗ[B.chain.algebra]
    ((isSpinorChart_chosen hB).toSpinorSpace hH').line D :=
  LinearEquiv.refl B.chain.algebra (((isSpinorChart_chosen hB).toSpinorSpace hH').line D)

/-- The canonical root of the induced chain in the chosen chart. -/
def inducedLineEquiv (D : RootSet B.chain.operation) : inducedLine hH hB D ≃ₗ[B.chain.algebra]
    ((isSpinorChart_induced hB).toSpinorSpace hH).line D :=
  LinearEquiv.refl B.chain.algebra (((isSpinorChart_induced hB).toSpinorSpace hH).line D)

/-- Elements of the canonical roots of a chain and of the induced chain, in their chosen charts,
that correspond to each other in a frame. -/
def IsFramedRoot (D : RootSet B.chain.operation) (e : ℕ) {p q : ℕ}
    (v : Fin p → OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke)
    (u : Fin q → OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke)
    (x : chartedLine hH' hB D) (z : inducedLine hH hB D) : Prop :=
  S.IsMatchedRoot hH' hH (induced π B.chain) (isSpinorChart_chosen hB) (isSpinorChart_induced hB)
    (deepRange S.pos (isSpinorChart_chosen hB).isHecke D.before e) v u (chartedLineEquiv hH' hB D x)
      (inducedLineEquiv hH hB D z)

variable (h : B ⟶ B') {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
  (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') {e p q : ℕ}
  {v : Fin p → OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke}
  {u : Fin q → OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke}

theorem exists_framedRoot (h : IsStepFrame D e v u) :
    ∃ ψ : chartedLine hH' hB D ≃ₗ[B.chain.algebra] inducedLine hH hB D,
      ∀ x, IsFramedRoot hH hH' S hB D e v u x (ψ x) := by
  obtain ⟨ψ, hψ⟩ := S.exists_matchedRoot hH' hH (induced π B.chain) (isSpinorChart_chosen hB)
    (isSpinorChart_induced hB) h.before h.after le_rfl
  refine ⟨chartedLineEquiv hH' hB D ≪≫ₗ ψ ≪≫ₗ (inducedLineEquiv hH hB D).symm, fun x => ?_⟩
  rw [IsFramedRoot, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact hψ _

/-- Two frames give the same product. -/
theorem scalar_smul_framedRoot {A : GlobalChain.{u, w} X (hopfGroup k H')}
    (M : StepScalars.{u, w} 𝒜 S.pos R) (f : CrossChain A B) {e' p' q' : ℕ}
    {v' : Fin p' → OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke}
    {u' : Fin q' → OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke}
    (hv : IsStepFrame D e v u) (hv' : IsStepFrame D e' v' u') {x : chartedLine hH' hB D}
    {z z' : inducedLine hH hB D} (hz : IsFramedRoot hH hH' S hB D e v u x z)
    (hz' : IsFramedRoot hH hH' S hB D e' v' u' x z')
    (c : f.LineRatio R D.before D.after rfl rfl) :
    M.scalar f (isSpinorChart_chosen hB).mem hv c • z =
      M.scalar f (isSpinorChart_chosen hB).mem hv' c • z' := by
  refine (inducedLineEquiv hH hB D).injective ?_
  rw [map_smul, map_smul]
  exact scalar_smul_eq hH hH' S M f (induced π B.chain) (isSpinorChart_chosen hB)
    (isSpinorChart_induced hB) hv hv' hz hz' c

include hD in
/-- The bundles before and after a step along a morphism of chains. -/
theorem around_le_lift : D.before.around Set.univ ≤ (D'.before.around Set.univ).lift
      (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) ∧
    D.after.around Set.univ ≤ (D'.after.around Set.univ).lift
      (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) := by
  have h₀ : D.before.around D.labels ≤ (D'.before.around D'.labels).lift _ := hD.before_le_lift
  have h₁ : D.after.around D.labels ≤ (D'.after.around D'.labels).lift _ := hD.after_le_lift
  rw [D.labels_eq_univ, D'.labels_eq_univ] at h₀ h₁
  exact ⟨h₀, h₁⟩

/-- The vectors of a frame along a morphism of chains. -/
abbrev framePush : OuterBundle B.chain S.pos (isSpinorChart_chosen hB).isHecke →ₛₗ[
    (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom.toRingHom]
      OuterBundle B'.chain S.pos (isSpinorChart_chosen hB').isHecke :=
  S.posPush (isSpinorChart_chosen hB) (isSpinorChart_chosen hB') (ColourChain.Hom.chain h)

include hH hD in
/-- Frames along maps of chains. -/
theorem isStepFrame_framePush (hv : IsStepFrame D e v u) :
    IsStepFrame D' e (framePush S hB hB' h ∘ v) (framePush S hB hB' h ∘ u) := by
  have hn := around_le_lift h hD
  have h₁ := (isSpinorChart_induced hB).of_mem (isSpinorChart_chosen hB).mem
  have h₂ := (isSpinorChart_induced hB').of_mem (isSpinorChart_chosen hB').mem
  exact ⟨S.isBasisModulo_posPush hH (induced π B.chain) (induced π B'.chain) _ h₁ _ h₂ _ hn.1 hn.1
    hv.before, S.isBasisModulo_posPush hH (induced π B.chain) (induced π B'.chain) _ h₁ _ h₂ _ hn.2
      hn.1 hv.after⟩

theorem root_chartedColourMap (x : chartedLine hH' hB D) : chartedLineEquiv hH' hB' D'
    (RootedChainPoint.Hom.root (chartedColourMap hH' hB hB' h).point hD x) =
      ((isSpinorChart_chosen hB).toSpinorMap hH' (isSpinorChart_chosen hB')
        (ColourChain.Hom.chain h)).lineMap hD (chartedLineEquiv hH' hB D x) :=
  (rfl)

theorem root_inducedRootColourMap (x : inducedLine hH hB D) : inducedLineEquiv hH hB' D'
    (RootedChainPoint.Hom.root (inducedRootColourMap hH hB hB' h).point hD x) =
      ((isSpinorChart_induced hB).toSpinorMap hH (isSpinorChart_induced hB')
        (InducedBundles.map (induced π _) (induced π _) (ColourChain.Hom.chain h))).lineMap hD
          (inducedLineEquiv hH hB D x) :=
  (rfl)

/-- **Corresponding elements along maps of chains.** -/
theorem IsFramedRoot.map (hv : IsStepFrame D e v u) {x : chartedLine hH' hB D}
    {z : inducedLine hH hB D} (hx : IsFramedRoot hH hH' S hB D e v u x z) :
    IsFramedRoot hH hH' S hB' D' e (framePush S hB hB' h ∘ v) (framePush S hB hB' h ∘ u)
      (RootedChainPoint.Hom.root (chartedColourMap hH' hB hB' h).point hD x)
      (RootedChainPoint.Hom.root (inducedRootColourMap hH hB hB' h).point hD z) := by
  rw [IsFramedRoot, root_chartedColourMap hH' hB hB' h hD x,
    root_inducedRootColourMap hH hB hB' h hD z]
  exact LieSplitting.IsMatchedRoot.map S hH' hH (induced π B.chain) (induced π B'.chain)
    (isSpinorChart_chosen hB) (isSpinorChart_induced hB) (isSpinorChart_chosen hB')
    (isSpinorChart_induced hB') hD (around_le_lift h hD).1 hv.before hx

end Chosen

variable (M : StepScalars.{u, w} 𝒜 S.pos R)
  {P : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H'))}
  (hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B)

include S M in
/-- **Products of canonical roots with ratios of a line exist.** -/
theorem nonempty_rootProduct (hF : ∀ (B : ColourChain.{u, w} X (hopfGroup k H')) (hB : P B.chain)
    (D : RootSet B.chain.operation), ∃ (e p q : ℕ)
      (v : Fin p → OuterBundle B.chain S.pos (isSpinorChart_chosen (hP _ hB)).isHecke)
      (u : Fin q → OuterBundle B.chain S.pos (isSpinorChart_chosen (hP _ hB)).isHecke),
        IsStepFrame D e v u) : Nonempty (RootProduct hH hH' R hP) := by
  have hs (B : ColourChain.{u, w} X (hopfGroup k H')) (hB : P B.chain) :
    Subsingleton (Label B.chain.operation) := (isSpinorChart_chosen (hP _ hB)).subsingleton
  choose e p q v u h using hF
  choose ψ hψ using fun B hB D => have := hs B hB
    exists_framedRoot hH hH' S (hP _ hB) (h B hB D)
  refine ⟨⟨fun {A B} f hB D => have := hs B hB
    (LinearMap.toSpanSingleton B.chain.algebra
      (chartedLine hH' (hP _ hB) D →ₗ[B.chain.algebra] inducedLine hH (hP _ hB) D)
        (ψ B hB D).toLinearMap).comp (M.scalar f (isSpinorChart_chosen (hP _ hB)).mem (h B hB D)),
    ?_, ?_⟩⟩
  · intro A B f hB D
    have := hs B hB
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨x, rfl⟩ := (ψ B hB D).surjective z
    have h₁ : (1 : B.chain.algebra) ∈ Submodule.span B.chain.algebra (Set.range (M.scalar f
        (isSpinorChart_chosen (hP _ hB)).mem (h B hB D))) := (M.span_range f _ _).ge trivial
    have h₂ := Submodule.mem_map_of_mem (f := LinearMap.toSpanSingleton B.chain.algebra
      (inducedLine hH (hP _ hB) D) (ψ B hB D x)) h₁
    rw [LinearMap.toSpanSingleton_apply, one_smul, Submodule.map_span] at h₂
    refine Submodule.span_mono ?_ h₂
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨r, x, rfl⟩
  · intro A A' B B' f f' a l he hB hB' D D' hD l₀ l₁ r r' hr x
    have := hs B hB
    have := hs B' hB'
    have hv := isStepFrame_framePush hH S (hP _ hB) (hP _ hB') l hD (h B hB D)
    have h₁ := M.natural he hD l₀ l₁ (isSpinorChart_chosen (hP _ hB)).mem
      (isSpinorChart_chosen (hP _ hB')).mem (h B hB D) hv hr
    have h₂ := scalar_smul_framedRoot hH hH' S (hP _ hB') M f' hv (h B' hB' D')
      (IsFramedRoot.map hH hH' S (hP _ hB) (hP _ hB') l hD (h B hB D) (hψ B hB D x))
      (hψ B' hB' D' _) r'
    exact (map_smulₛₗ _ _ _).trans ((congrArg (fun c : B'.chain.algebra => c •
      (show inducedLine hH (hP _ hB') D' from RootedChainPoint.Hom.root
        (inducedRootColourMap hH (hP _ hB) (hP _ hB') l).point hD (ψ B hB D x))) h₁.symm).trans h₂)

end MainEquivalence
