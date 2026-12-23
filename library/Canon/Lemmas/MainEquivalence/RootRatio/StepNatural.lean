import Canon.Lemmas.MainEquivalence.RootRatio.ChangedCharts
import Canon.Lemmas.MainEquivalence.RootRatio.ChartAtlas
import Canon.Lemmas.MainEquivalence.RootRatio.RunSections

/-!
# Functions of maps of values along maps of runs

A morphism of chains on discs takes a frame along a step in one chart to one in another, multiplied
by the quotient of the generators of half forms.  The function of a map between the values of a line
before and after the step goes to that of a map of values over the image.

## Main results

* `MainEquivalence.RootRatio.IsStepScalar.natural`: functions of maps of values go to such ones.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.ChainPoint LanglandsSpectral LanglandsTheory SatakeTheory
open LanglandsTheory.Hecke (topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

/-- Frames multiplied by the quotient of two generators of half forms on the disc are frames. -/
theorem IsFrame.twist {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {R : CommAlgCat.{u} k}
    {c : DiscSquare H (X ⊗ testScheme R)} {E F : c.Side} {V : FDComod.{u, u} k H} {M M₁ p : ℕ}
    {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {T T' : DiscTwist c g}
    (hcov : U₀.1 ⊔ U₁.1 = ⊤) (hF : E.IsLattice F V M M₁) {v : Fin p → SideSections F V}
    {η : DiscFunctions c} (h : T.IsQuotient T' η) (hv : IsFrame E M v) :
    IsFrame E M fun i => η • v i := fun W => by
  obtain ⟨β, hβ⟩ := hv W
  obtain ⟨ε, -, hε⟩ := exists_twistEquiv W hcov hF h
  exact ⟨β.map ε, fun i => by rw [Module.Basis.map_apply, hβ, hε]⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The quotients of the generators of two charts are inverse to each other. -/
theorem outerChange_mul_outerChange (𝒜 : HalfFormAtlas X) {C : ChainPoint.{u, w} X (hopfGroup k H)}
    (hC : (colour C.operation).isHecke = true) {i j : 𝒜.Chart} (hi : 𝒜.mem i (OneLabel.wholeDisc C))
    (hj : 𝒜.mem j (OneLabel.wholeDisc C)) :
    outerChange 𝒜 C hC j i * outerChange 𝒜 C hC i j = 1 := by
  rw [outerChange, outerChange, ← map_mul, ← Units.val_mul, 𝒜.change_mul hj hi hj,
    𝒜.change_self hj, Units.val_one, map_one]

variable [IsAlgClosed k] {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H)} {V : FDComod.{u, u} k H}
  {hB : (colour B.chain.operation).isHecke = true} {θ : CanonicalSquareRoot X.hom} {l p q m : ℕ}
  {E : Fin l → HalfFormChart θ} {hE : ∀ x, ∃ i, x ∈ (E i).domain} {i j : Fin l}
  {U₀ U₁ : X.left.affineOpens} {γ : Γ(X.left, U₀.1 ⊓ U₁.1)} {hcov : U₀.1 ⊔ U₁.1 = ⊤}

section Chart

variable (f : CrossChain A B) {L : Set (Label B.chain.operation)} {hL : L.Nonempty}
  {n n₁ n₀ : ChainNode B.chain.operation}

include f in
/-- A section that is a multiple by the quotient of the generators of two charts, multiplied by the
inverse quotient. -/
theorem discChange_smul_eq (hL : L.Nonempty) (hLu : L = Set.univ)
    (hi : (E i).Mem (runDisc B.chain L)) (hj : (E j).Mem (runDisc B.chain L))
    {s t : NodeBundle B.chain V (n.around L)} (h : outerChange (halfFormAtlas E hE) B.chain hB i j •
      bundleRestrict (around_le_topNode hB hLu n) s =
        bundleRestrict (around_le_topNode hB hLu n) t) :
    ((E j).discChange (E i) (runDisc B.chain L) : functionsFunctor.obj (runDisc B.chain L)) • t =
      s := by
  subst hLu
  refine injective_bundleRestrict (hB := hB) f hL rfl ?_
  refine (bundleRestrict_change_smul (𝒜 := halfFormAtlas E hE) j i hB rfl t).trans ?_
  rw [← h, smul_smul, outerChange_mul_outerChange (halfFormAtlas E hE) hB hi hj, one_smul]

/-- In another chart the frames multiplied by the quotient of the generators are frames. -/
theorem IsFrame.change_chart {h₀ : ChainNode.AgreesOff n n₀ L} {h₁ : ChainNode.AgreesOff n₁ n₀ L}
    {M M₁ : ℕ} (hcov : U₀.1 ⊔ U₁.1 = ⊤)
    (hF : (runSide f hL h₀).IsLattice (runSide f hL h₁) V M M₁) {l₀ : Γ(θ.lineBundle.obj, U₀.1)}
    {l₁ : Γ(θ.lineBundle.obj, U₁.1)} (hl₀ : IsGenerator θ.lineBundle.obj l₀)
    (hl₁ : IsGenerator θ.lineBundle.obj l₁)
    (hγ : θ.lineBundle.obj.res inf_le_right l₁ = γ • θ.lineBundle.obj.res inf_le_left l₀)
    {C C' : HalfFormChart θ} (h : C.Mem (runDisc B.chain L)) (h' : C'.Mem (runDisc B.chain L))
    {v : Fin p → NodeBundle B.chain V (n₁.around L)}
    (hv : IsFrame (runSide f hL h₀) M fun i => runSection f hL h₁ (v i)) :
    IsFrame (runSide f hL h₀) M fun i => runSection f hL h₁ ((C.discChange C' (runDisc B.chain L) :
      functionsFunctor.obj (runDisc B.chain L)) • v i) :=
  (congrArg (IsFrame (runSide f hL h₀) M) (funext fun l => (nodeGlobal_smul f h₁ _ (v l)).symm)).mp
    (hv.twist hcov hF (isQuotient_chartTwist_run f hl₀ hl₁ hγ h h'))

end Chart

variable [Algebra.FiniteType k H] {f : CrossChain A B} {f' : CrossChain A' B'} {a : A ⟶ A'}
  {g : B ⟶ B'} {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
  {hB' : (colour B'.chain.operation).isHecke = true} {R : StackLine (bunStack X (hopfGroup k H))}
  {ev : TwistedEval V γ R} {hL : D.labels = Set.univ} {hL' : D'.labels = Set.univ}
  {v : Fin p → OuterBundle B.chain V hB} {u : Fin q → OuterBundle B.chain V hB}
  {r : f.LineRatio R D.before D.after rfl rfl} {r' : f'.LineRatio R D'.before D'.after rfl rfl}
  {t : B.chain.algebra} {t' : B'.chain.algebra} {l₀ : Γ(θ.lineBundle.obj, U₀.1)}
  {l₁ : Γ(θ.lineBundle.obj, U₁.1)} {hl₀ : IsGenerator θ.lineBundle.obj l₀}
  {hl₁ : IsGenerator θ.lineBundle.obj l₁}
  {hγ : θ.lineBundle.obj.res inf_le_right l₁ = γ • θ.lineBundle.obj.res inf_le_left l₀}

/-- **The function of a map of values goes to that of its image** along maps of runs, in any two
charts. -/
theorem IsStepScalar.natural (e : f.postcomp g = f'.precomp a)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D')
    (h₀ : (f.cut D.before rfl).1 ≤ (f'.cut D'.before rfl).1.lift (GlobalChain.Hom.operation a))
    (h₁ : (f.cut D.after rfl).1 ≤ (f'.cut D'.after rfl).1.lift (GlobalChain.Hom.operation a))
    (hg : topNode hB ≤ (topNode hB').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain g)))
    (hi : (E i).Mem (runDisc B.chain D.labels)) (hj : (E j).Mem (runDisc B'.chain D'.labels))
    (h : IsStepFrame D m v u) (h' : IsStepFrame D' m
      (bundleChartPush (𝒜 := halfFormAtlas E hE) (ColourChain.Hom.chain g) hg i j ∘ v)
      (bundleChartPush (𝒜 := halfFormAtlas E hE) (ColourChain.Hom.chain g) hg i j ∘ u))
    (hr : R.Carries (GlobalChain.cutMap a h₀) (GlobalChain.cutMap a h₁) r r')
    (hs : IsStepScalar f hcov ev hL
      (chartTwist (E i) hl₀ hl₁ hγ (le_discOver_runDiscSquare f hi)) m v u r t)
    (hs' : IsStepScalar f' hcov ev hL'
      (chartTwist (E j) hl₀ hl₁ hγ (le_discOver_runDiscSquare f' hj)) m
      (bundleChartPush (𝒜 := halfFormAtlas E hE) (ColourChain.Hom.chain g) hg i j ∘ v)
      (bundleChartPush (𝒜 := halfFormAtlas E hE) (ColourChain.Hom.chain g) hg i j ∘ u) r' t') :
    t' = (ChainPoint.Hom.map (ColourChain.Hom.chain g)).hom t := by
  have hi' : (E i).Mem (runDisc B'.chain D'.labels) :=
    hi.of_hom (pushDiscHom (ColourChain.Hom.chain g) hD.image_labels_subset)
  obtain ⟨v₀, u₀, b, M, hl, rfl, rfl, hb, hs⟩ := hs
  obtain ⟨v₁, u₁, b', M', hl', hv, hu, hb', hs'⟩ := hs'
  have hv₁ := isFrame_beforeSections (f := f') hL' (hv ▸ h'.before)
  have hu₁ := isFrame_afterSections (f := f') hL' hl' (hu ▸ h'.after)
  refine (IsFrameScalar.eq_push e hD h₀ h₁ (isPulledBack_chartTwist (E i) hl₀ hl₁ hγ
      (le_discOver_runDiscSquare f hi) (runMap f f' hD) (le_discOver_runDiscSquare f' hi')) hb hb'
      hr (isFrame_beforeSections hL h.before) (isFrame_afterSections hL hl h.after)
      (hv₁.change_chart f' hcov (isLattice_self (beforeSide f' D') V m) hl₀ hl₁ hγ hj hi')
      (hu₁.change_chart f' hcov hl' hl₀ hl₁ hγ hj hi') (fun l => ?_) (fun l => ?_) hs
      (IsFrameScalar.change_chart f' hj hi' hv₁ hu₁ hs')).symm
  · exact discChange_smul_eq (hE := hE) (hB := hB') f' D'.labels_nonempty hL' hi' hj
      ((congrArg (outerChange (halfFormAtlas E hE) B'.chain hB' i j • ·)
        (bundlePush_bundleRestrict _ _ _ _ _ _).symm).trans (congrFun hv l))
  · exact discChange_smul_eq (hE := hE) (hB := hB') f' D'.labels_nonempty hL' hi' hj
      ((congrArg (outerChange (halfFormAtlas E hE) B'.chain hB' i j • ·)
        (bundlePush_bundleRestrict _ _ _ _ _ _).symm).trans (congrFun hu l))

end MainEquivalence.RootRatio
