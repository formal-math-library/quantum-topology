import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.LowerOrNull
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Leading
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.LowerOrSectioned
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetInjective
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Demotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodStepPredicate
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.NullClassCases
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ProductSheetRank

/-!
# Induction over the stages of a taut piece

Along a hierarchy of a taut piece in the three-sphere with connected edge the measure of frames
falls. A good sheet of a class that is not zero is swapped until the children are lower by their
labels or each core is met in cross-sections. Then the piece has a lower frame, or the children
are lower, or they are no higher and the class dies off the discs of index zero. In that case a
cancellation is lower, and a product disc or the annulus of a cycle of bands is a good sheet whose
children are lower by the two ranks of classes.

## Main definitions

* `Canon.Sutured.IsSwapClosed`, `Canon.Sutured.IsCutting`

## Main results

* `Canon.Sutured.property_of_stages`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {O : Set SphereThree} {P₀ P P' : Piece SphereThree} {φ φ' : SphereThree → ℂ}

/-- A set of maps closed under swaps in the interior: changes off the edge of the same class that
make no sphere and lose no Euler characteristic. -/
def IsSwapClosed (P : Piece SphereThree) (G : (SphereThree → ℂ) → Prop) : Prop :=
  ∀ φ φ', G φ → P.IsSheet φ' → P.MeetsEdge φ' → EqOn φ' φ P.edge →
    (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) →
    (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
    eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') → G φ'

/-- A sheet along which the piece may be cut: it meets the edge in a normal rim, its children are
taut and have sutures, and it is incompressible. -/
def IsCutting (P : Piece SphereThree) (φ : SphereThree → ℂ) : Prop :=
  P.IsSheet φ ∧ P.MeetsEdge φ ∧ P.HasNormalRim φ ∧ (∀ Q, P.IsChild φ Q → Q.IsTaut) ∧
    (∀ Q, P.IsChild φ Q → Q.sutures.Nonempty) ∧
    ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)

/-- A good sheet of a taut piece with sutures is cutting. -/
theorem IsGoodSheet.isCutting (hP : P.IsTaut) (hE : IsConnected P.edge) (hs : P.sutures.Nonempty)
    (h : IsGoodSheet P φ) : IsCutting P φ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hct := fun Q (hQ : P.IsChild φ Q) => h.isTaut_child (ManifoldOrientation.sphere 3) hP hE hQ
  have hcs := fun Q (hQ : P.IsChild φ Q) =>
    h.sutures_nonempty_child (ManifoldOrientation.sphere 3) hP hE hQ
  exact ⟨h.1, h.2.1, h.2.2.1, hct, hcs,
    h.1.injective_fundamentalGroup_sheet hN hP hs h.2.2.1 hct hcs⟩

/-- A lower frame, lower children, or children no higher and a frame where the class
dies. -/
theorem Frame.exists_lower_or_null {G : (SphereThree → ℂ) → Prop} (hswap : IsSwapClosed P G)
    (hG : ∀ ψ, G ψ → IsCutting P ψ) (ht : P.IsTaut) (hE : IsConnected P.edge)
    (hs : P.sutures.Nonempty) (F : Frame O P) (hφ : G φ) (hne : ¬ IsNullSheet P φ) :
    (∃ F' : Frame O P, Frame.MeasureLT O F'.measure F.measure) ∨
    ∃ φ' ε, G φ' ∧ P.IsAdmissibleWidth φ' ε ∧
      ((∀ P', P.IsChildOfWidth φ' ε P' →
          ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) ∨
        ¬ IsNullSheet P φ' ∧ (∀ P', P.IsChildOfWidth φ' ε P' → ∃ F' : Frame O P',
          Relation.ReflGen (Frame.LeadingLT O) F'.leading F.leading) ∧
        ∃ F' : Frame O P, F'.measure = F.measure ∧ F'.IsNullOffBands φ') := by
  obtain ⟨φ₁, hφ₁, hne₁, h⟩ := F.exists_lower_or_sectioned hswap
    (fun ψ h => ⟨(hG ψ h).1, (hG ψ h).2.1, (hG ψ h).2.2.2⟩) hE hφ hne
  rcases h with ⟨ε, hε, h⟩ | ⟨F₁, hF₁, hsec⟩
  · exact .inr ⟨φ₁, ε, hφ₁, hε, .inl h⟩
  have hlead : F₁.leading = F.leading := by
    simp only [Frame.measure, Prod.mk.injEq] at hF₁
    simp only [Frame.leading, Prod.mk.injEq]
    exact ⟨hF₁.1, hF₁.2.1, hF₁.2.2.1, hF₁.2.2.2.1, hF₁.2.2.2.2.1⟩
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨h₁, hm₁, hn₁, -⟩ := hG _ hφ₁
  rcases Frame.exists_lower_or_null_crossed
      (isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)) h₁ hm₁ hn₁ ht hs
      hE hsec fun ψ h1 h2 h3 h4 h5 h6 =>
        have h := hG _ (hswap _ _ hφ₁ h1 h2 h3 h4 h5 h6)
        ⟨fun Q hQ => ⟨h.2.2.2.1 Q hQ, h.2.2.2.2.1 Q hQ⟩, h.2.2.2.2.2⟩ with
    ⟨F', hF'⟩ | ⟨φ', hs', hm', he, hcl, hfree, hchi, ε, hε, h⟩
  · exact .inl ⟨F', hF₁ ▸ Frame.measureLT_of_leadingLT hF'⟩
  refine .inr ⟨φ', ε, hswap _ _ hφ₁ hs' hm' he hcl hfree hchi, hε, ?_⟩
  rcases h with h | ⟨hle, F', hF', hnull⟩
  · exact .inl (hF₁ ▸ h)
  · exact .inr ⟨fun h => hne₁ (h.of_class hcl), hlead ▸ hle, F', hF'.trans hF₁, hnull⟩

/-- A product sheet that is good lets the recursion go down. -/
theorem Frame.property_of_productSheet {C : Piece SphereThree → Prop} (hP : IsStage P₀ P)
    (ht : P.IsTaut) (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (F : Frame O P)
    (hφ : IsProductSheet P φ) (hb : P.HasBandRim φ)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hcut : ∀ P φ ε, IsStage P₀ P → IsGoodSheet P φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P) : C P := by
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hswap : IsSwapClosed P fun ψ => IsGoodSheet P ψ ∧ IsProductSheet P ψ :=
    fun ψ ψ' h h1 h2 h3 h4 h5 h6 => ⟨h.1.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6,
      h.2.swap hN h1 h2 h3 h4 h6⟩
  have hne : ¬ IsNullSheet P φ := by
    rcases hφ.2 with h | h
    exacts [h.2.2.1, h.2.2.1]
  rcases F.exists_lower_or_null hswap (fun ψ hψ => hψ.1.isCutting ht hE hs) ht hE hs
    (show IsGoodSheet P φ ∧ IsProductSheet P φ from
      ⟨⟨hφ.isSheet, hφ.meetsEdge, hφ.1, hb, .inr hφ⟩, hφ⟩) hne with
    hdown | ⟨φ', ε, ⟨hg, hp⟩, hε, h⟩
  · exact hlow P hP ht hdown
  have hc := hg.isCutting ht hE hs
  refine hcut P φ' ε hP hg hε fun P' hP' => hlow P'
    (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ⟨ε, hP'⟩)
    (hc.2.2.2.1 P' ⟨ε, hP'⟩) ?_
  rcases h with h | ⟨-, hle, -⟩
  · exact h P' hP'
  · obtain ⟨F', hF'⟩ := hle P' hP'
    exact ⟨F', Frame.measureLT_of_classRank hF' (hp.classRank_child hP')⟩

/-- If the class of a good sheet dies off the discs of index zero, the recursion goes
down along a cancellation, a product disc or the annulus of a cycle of bands. -/
theorem Frame.property_of_nullOffBands {C : Piece SphereThree → Prop} (hP : IsStage P₀ P)
    (ht : P.IsTaut) (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (F : Frame O P)
    (hφ : IsGoodSheet P φ) (hne : ¬ IsNullSheet P φ) (hns : ¬ IsExcepted P)
    (hnull : F.IsNullOffBands φ)
    (hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
      (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P')
    (hcut : ∀ P φ ε, IsStage P₀ P → IsGoodSheet P φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P)
    (hcancel : ∀ P P', IsStage P₀ P → IsCancellation P P' → C P' → C P) : C P := by
  rcases hnull.exists_cancellation_or_productSheet hφ.1 hφ.2.2.2.1 hne ht hs
      fun ψ hψ h => hns (.inr ⟨ψ, hψ, h⟩) with ⟨P', hc, hF'⟩ | ⟨ψ, hψ, hb⟩
  · exact hcancel P P' hP hc (hlow P' (hP.demote hc.1) (hc.1.isTaut ht) hF')
  · exact F.property_of_productSheet hP ht hE hs hψ hb hlow hcut

/-- **Induction over stages.** A property of pieces that passes from the children along good sheets
and back along cancellations, and holds where the recursion stops, holds of a taut piece with
connected edge. -/
theorem property_of_stages {C : Piece SphereThree → Prop} (h₀ : P₀.IsTaut)
    (hE₀ : IsConnected P₀.edge)
    (hcut : ∀ P φ ε, IsStage P₀ P → IsGoodSheet P φ → P.IsAdmissibleWidth φ ε →
      (∀ P', P.IsChildOfWidth φ ε P' → C P') → C P)
    (hcancel : ∀ P P', IsStage P₀ P → IsCancellation P P' → C P' → C P)
    (hplain : ∀ P, IsStage P₀ P → P.IsTaut → P.filled = ∅ → C P)
    (hsphere : ∀ P, IsStage P₀ P → HasClassOffFilled P → IsExcepted P → C P)
    (hbase : ∀ P, IsStage P₀ P → ¬ HasClassOffFilled P → (∀ P', IsDemotion P P' → C P') → C P) :
    C P₀ := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  rcases P₀.filled.eq_empty_or_nonempty with hempty | hfilled₀
  · exact hplain P₀ .refl h₀ hempty
  have hS := isStepPredicate_isGoodSheet h₀ hE₀
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  obtain ⟨O, hchain, ⟨F₀⟩⟩ := exists_frame h₀ hE₀ (hfilled₀.mono P₀.filled_subset)
  have hwf := Frame.wellFounded_measureLT hchain
  suffices h : ∀ m, ∀ P, IsStage P₀ P → P.IsTaut → ∀ F : Frame O P, F.measure = m → C P from
    h _ P₀ .refl h₀ F₀ rfl
  intro m
  induction m using hwf.induction with
  | _ m ih =>
    rintro P hP ht F rfl
    have hlow : ∀ P', IsStage P₀ P' → P'.IsTaut →
        (∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) → C P' :=
      fun P' hP' ht' ⟨F', hF'⟩ => ih _ hF' P' hP' ht' F' rfl
    rcases P.filled.eq_empty_or_nonempty with hempty | hfilled
    · exact hplain P hP ht hempty
    have hE := hP.isConnected_edge hE₀
    have hs := hfilled.mono P.filled_subset
    by_cases hc : HasClassOffFilled P
    swap
    · exact hbase P hP hc fun P' hP' =>
        hlow P' (hP.demote hP') (hP'.isTaut ht) (hP'.exists_frame_measureLT F)
    by_cases hns : IsExcepted P
    · exact hsphere P hP hc hns
    obtain ⟨φ, hφ, hne⟩ := hS.exists_good P hP ht hE hfilled hc hns
    rcases F.exists_lower_or_null (G := IsGoodSheet P)
      (fun ψ ψ' hψ h1 h2 h3 h4 h5 h6 => hψ.swap hN hE.isPreconnected h1 h2 h3 h4 h5 h6)
      (fun ψ hψ => hψ.isCutting ht hE hs) ht hE hs hφ hne with hdown | ⟨φ', ε, hg, hε, h⟩
    · exact hlow P hP ht hdown
    have hcutting := hg.isCutting ht hE hs
    rcases h with h | ⟨hne', -, F', hF', hnull⟩
    · exact hcut P φ' ε hP hg hε fun P' hP' => hlow P'
        (hP.child hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hcutting.2.2.2.1 hcutting.2.2.2.2.1 ⟨ε, hP'⟩)
        (hcutting.2.2.2.1 P' ⟨ε, hP'⟩) (h P' hP')
    · exact F'.property_of_nullOffBands hP ht hE hs hg hne' hns hnull
        (fun P' hP' ht' hlt => hlow P' hP' ht' (hF' ▸ hlt)) hcut hcancel

end Canon.Sutured

end
