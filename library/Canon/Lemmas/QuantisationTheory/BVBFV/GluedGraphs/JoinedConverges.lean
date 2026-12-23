/-
The state of the joined forms converges.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedParts
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedTerm
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SplitData

/-!
# Convergence of the state of the joined forms

The integrand of a graph for forms joined from those of two pieces is almost everywhere the sum
over the divisions of its vertices between the pieces.  A part that is not crossed vanishes; a
crossed one is, almost everywhere, an integral over seam points of an integrable product of the
forms of the pieces, or zero if the degrees are out of balance.

## Main results

* `QuantisationTheory.BVBFV.feynmanStateConverges_joinedData`: **the integrals converge absolutely.**
-/

open MeasureTheory Function Set
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The zero integrand is integrable. -/
theorem isConfigurationIntegrable_zero_fun {n : ℕ} {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
    [CompactSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N) (k m : ℕ) :
    IsConfigurationIntegrable oM oN (k := k) (m := m) fun _ _ _ => 0 := by
  have h : ∀ (c : Fin k → M) (e : Fin m → N),
      IntegrableOn (configurationIntegrand oM oN (fun _ _ _ => 0) c e)
        (configurationTarget c e) := fun c e =>
    integrableOn_zero.congr_fun (fun u _ => by simp [configurationIntegrand]) measurableSet_target
  first
    | exact h
    | exact ⟨fun x y => by intros; exact ⟨0, fun _ => rfl⟩, h⟩

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point}

/-- **A crossed graph is integrable on the configurations of its parts.** -/
theorem isConfigurationIntegrable_partIntegrand_joined (hn : 1 ≤ n)
    (S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c)
    (hm : IsMatchedSplit S) (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl)
    (hsnd : S.resSnd = Sum.inr) (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hfield₁ : ∀ b s, (boundaryForm (G := c₁.gaugeData)
      ((boundaryPositions c₁.gaugeData a).get b) (Gl.seam₁ s)).2 = 0)
    (hfield₂ : ∀ b s, (boundaryForm (G := c₂.gaugeData)
      ((boundaryPositions c₂.gaugeData c).get b) (Gl.seam₂ s)).2 = 0)
    (Γ : {Γ // IsGraph V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ})
    (hΓ : IsCrossedPairing Sum.isRight S.part (graphPairing Γ)) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (partIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl) (joinedBdry Gl)
        S.part Γ.1) := by
  classical
  have hp := (S.isCrossedPairing_iff (S.endEquiv.symm ∘ graphPairing Γ ∘ S.endEquiv)).1 (by
    convert hΓ using 1
    funext z
    simp)
  obtain ⟨k, ⟨σ⟩⟩ : ∃ k, Nonempty (Fin k ≃
      CrossingEnd (S.endEquiv.symm ∘ graphPairing Γ ∘ S.endEquiv)) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨D, hD, -⟩ := exists_seamPairings (f₁ := endField) (f₂ := endField) (ok₁ := endOk)
    (ok₂ := endOk) ⟨⟨_, hp⟩, σ⟩
  have hjoin : joinedPairing S D = graphPairing Γ := by
    funext z
    simp [joinedPairing, hD]
  rw [← crossedIntegrand_graphPairing Sum.isRight S.part Γ, ← hjoin]
  -- no two residual coordinates meet at the seam
  have hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' → False := by
    intro r j j' e₂ e₁
    have hj := congrFun hjoin (S.endEquiv (Sum.inr (D.end₂ r)))
    have h₂ : D.joined (Sum.inr (D.end₂ r)) = Sum.inl (D.end₁ r) := by
      simp [SeamPairings.joined, seamPairings_apply_end₂]
    change S.endEquiv (D.joined (S.endEquiv.symm (S.endEquiv (Sum.inr (D.end₂ r))))) = _ at hj
    rw [Equiv.symm_apply_apply, h₂, e₂, e₁,
      S.endEquiv_residual_snd, S.endEquiv_residual_fst] at hj
    simp [graphPairing] at hj
  by_cases hbal : (c₁.gaugeData.variables ι).listDegree a +
        (c₂.gaugeData.variables ι).listDegree c ≠ 0 ∨
      (k : ℤ) < (c₁.gaugeData.variables ι).listDegree a ∨
      (k : ℤ) * ((n : ℤ) - 1) < (c₂.gaugeData.variables ι).listDegree c
  · rw [crossedIntegrand_eq_zero_of_unbalanced Gl c₁ c₂ S D hfst hsnd hJ
      (fun r j j' e₂ e₁ => (hLL r j j' e₂ e₁).elim) hbal]
    exact isConfigurationIntegrable_zero_fun _ _ _ _
  push Not at hbal
  obtain ⟨hT, hT₁, hT₂⟩ := hbal
  obtain ⟨-, hDD, hD₁, hD₂⟩ := frontDegree_of_balanced c₁ c₂ D hT hT₁ hT₂
  obtain ⟨hint, hfib₁, hfib₂⟩ := integrable_frontFactors_graphs Gl c₁ c₂ D hn
  refine (isConfigurationIntegrable_and_integral_crossedIntegrand Gl c₁ c₂ S D hn hm h hfst hsnd
    hJ (fun r j j' e₂ e₁ => (hLL r j j' e₂ e₁).elim) hfield₁ hfield₂ hDD hD₁ hD₂ hint
    (hfib₁ _) (hfib₂ _)).1 (Finset.prod_ne_zero_iff.2 fun r _ => ?_)
  rcases e₂ : D.end₂ r with g | j <;> rcases e₁ : D.end₁ r with g' | j' <;>
    first
      | exact (hLL r j j' e₂ e₁).elim
      | simp [crossValue, e₂, e₁]

/-- **The Feynman state of the joined forms converges absolutely.** -/
theorem feynmanStateConverges_joinedData (hn : 1 ≤ n) (W : GluedInteraction Gl V V₁ V₂)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta) :
    FeynmanStateConverges V (joinedData c₁ c₂ Gl chi chiDual eta) P.orientation
      P.boundaryOrientation := by
  classical
  intro K τ l Γ hΓ
  have hi : ∀ part, IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (partIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl) (joinedBdry Gl)
        part Γ) := by
    intro part
    by_cases hc : IsCrossedPairing Sum.isRight part (graphPairing
        (⟨Γ, hΓ⟩ : {Γ // IsGraph V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ}))
    swap
    · rw [partIntegrand_eq_zero Gl c₁ c₂ hJ ⟨Γ, hΓ⟩ part hc]
      exact isConfigurationIntegrable_zero_fun _ _ _ _
    -- the division of the variables
    set pos := (boundaryPositions (joinedData c₁ c₂ Gl chi chiDual eta) l).get with hpos
    have hinj : Injective pos :=
      (strictMono_boundaryPositions (joinedData c₁ c₂ Gl chi chiDual eta) l).injective
    let f : Fin l.length → Bool :=
      extend pos (part ∘ Sum.inr) fun p =>
        variablePart (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight (l.get p).1
    have hf : IsSidedParts Gl c₁ c₂ l f :=
      (isSidedParts_iff Gl c₁ c₂ l f (chi := chi) (chiDual := chiDual) (eta := eta)).2 fun p hp =>
        extend_apply' _ _ p fun ⟨b, hb⟩ =>
          Option.isSome_iff_ne_none.1 (isSome_block_boundaryPositions
            (G := joinedData c₁ c₂ Gl chi chiDual eta) (l := l) b)
              (by rw [← hb] at hp; exact hp)
    obtain ⟨S, hfst, hsnd, hm, hglue, hpart, -, h₁, h₂⟩ := exists_partSplit
      (chi := chi) (chiDual := chiDual) (eta := eta) Gl c₁ c₂ l f W hf τ (part ∘ Sum.inl)
    have hpart' : S.part = part := hpart.trans (funext fun u => by
      rcases u with v | b
      · rfl
      · simp only [Sum.elim_inr, f]
        exact hinj.extend_apply _ _ b)
    rw [← hpart'] at hc ⊢
    exact isConfigurationIntegrable_partIntegrand_joined Gl c₁ c₂ hn S hm hglue hfst hsnd hJ
      h₁ h₂ ⟨Γ, hΓ⟩ hc
  have hi' : ∀ part c e, IntegrableOn (configurationIntegrand P.orientation P.boundaryOrientation
      (partIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l (joinedBulk Gl) (joinedBdry Gl)
        part Γ) c e) (configurationTarget c e) := fun part => by
    first
      | exact hi part
      | exact (hi part).2
  have hint : ∀ c e, IntegrableOn (configurationIntegrand P.orientation P.boundaryOrientation
      (graphIntegrand V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ) c e)
        (configurationTarget c e) := by
    intro c e
    refine IntegrableOn.congr_fun_ae ?_ (ae_configurationIntegrand_eq_sum_parts Gl Γ c e).symm
    refine IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun part _ => hi' part c e)
      (fun u _ => ?_) measurableSet_target
    simp only [configurationIntegrand, Finset.mul_sum]
  first
    | exact hint
    | refine ⟨?_, hint⟩
      intro x y
      intros
      -- a product of forms is alternating
      have hc : ∀ s : ℂ, ∃ A : AlternatingMap ℝ _ ℂ
          (Fin (K * (n + 1) + boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l * n)),
          ∀ w, s * ((wedgeValue (List.map Prod.fst
            (graphFactors V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ x y)) w : ℝ) : ℂ) =
              A w := by
        intro s
        generalize List.map Prod.fst
          (graphFactors V (joinedData c₁ c₂ Gl chi chiDual eta) τ l Γ x y) = L
        generalize K * (n + 1) +
          boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l * n = N
        obtain ⟨B, hB⟩ : ∃ B : AlternatingMap ℝ _ ℝ (Fin N), ∀ w, wedgeValue L w = B w := by
          refine ⟨{ toFun := fun w => wedgeValue L w
                    map_update_add' := ?_
                    map_update_smul' := ?_
                    map_eq_zero_of_eq' := ?_ }, fun w => rfl⟩
          · intro _ v i p q
            unfold wedgeValue
            split_ifs with h
            · subst h
              exact ContinuousAlternatingMap.map_update_add _ v i p q
            · simp
          · intro _ v i t p
            unfold wedgeValue
            split_ifs with h
            · subst h
              exact ContinuousAlternatingMap.map_update_smul _ v i t p
            · simp
          · intro v i j hv hij
            unfold wedgeValue
            split_ifs with h
            · subst h
              exact ContinuousAlternatingMap.map_eq_zero_of_eq _ v hv hij
            · rfl
        exact ⟨s • (Algebra.linearMap ℝ ℂ).compAlternatingMap B, fun w => by simp [hB]⟩
      exact hc _

end QuantisationTheory.BVBFV
