/-
Configuration integrals of graphs on a disjoint union.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.CrossVanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitIntegrand
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnitsSplitSign

/-!
# Configuration integrals on a disjoint union

With the bulk points assigned to the two pieces and the variables split between them, a graph
that crosses between the pieces integrates to zero and two graphs side by side to the product of
the integrals over the pieces of the pulled-back integrands.

## Main definitions

* `QuantisationTheory.BVBFV.Union.IsOverPattern`: configurations with assigned points.

## Main results

* `QuantisationTheory.BVBFV.Union.graphIntegrand_eq_zero_of_crossing`
* `QuantisationTheory.BVBFV.Union.configurationIntegral_splitGraph`: **the product.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV.ProductValue

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {ι : Type} {P₁ P₂ P : PolarisedManifold n}

/-- The points numbered by the first summand lie in the second piece, those numbered by the second
summand in the first piece. -/
def IsOverPattern (G : BoundaryGluing P₁ P₂ P) {a o K : ℕ} (e : Fin a ⊕ Fin o ≃ Fin K)
    (x : Fin K → P.M) : Prop :=
  (∀ i, x (e (Sum.inr i)) ∈ range (G.fold ∘ Sum.inl)) ∧
    ∀ i, x (e (Sum.inl i)) ∈ range (G.fold ∘ Sum.inr)

variable {G : BoundaryGluing P₁ P₂ P} [IsEmpty G.S] {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂}
  {W : ResidualSpace P} {r : W.Res ≃ W₁.Res ⊕ W₂.Res} {V : Interaction n P.M ι}
  {S R l : List (W.gaugeData.variables ι).Point} (L : ListSplit S R l) {a o K : ℕ}
  (e : Fin a ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  (hR : ∀ x ∈ R, IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G x)
  (hS : ∀ x ∈ S, IsOfPiece Sum.isRight (fun s => (r s).isRight) G x)

include L hR hS in
/-- Where the integrand of some graph is not zero the boundary points lie on their sides. -/
theorem boundary_sides {P' : HalfEdge V W.gaugeData τ l → HalfEdge V W.gaugeData τ l ⊕ Fin l.length}
    {x : Fin K → P.M} {y : Fin (boundaryCount W.gaugeData l) → P.N}
    {w : Fin (K * (n + 1) + boundaryCount W.gaugeData l * n) →
      ConfigurationVector n K (boundaryCount W.gaugeData l)}
    (hne : graphIntegrand V W.gaugeData τ l P' x y w ≠ 0) :
    (∀ b, ∃ y', boundaryLeft G y' = y (L.outer.vertex b)) ∧
      ∀ b, ∃ y', boundaryRight G y' = y (L.inner.vertex b) := by
  refine ⟨fun b => (boundaryLeft_or_boundaryRight G _).resolve_right ?_,
    fun b => (boundaryLeft_or_boundaryRight G _).resolve_left ?_⟩
  · rintro ⟨y', hy'⟩
    refine hne (graphIntegrand_eq_zero_of_vertex (b := L.outer.vertex b) ?_ w)
    rw [← hy']
    refine boundaryForm_eq_zero_right (r := r) _ ?_ y'
    rw [L.outer.get_vertex, L.outer.get_position]
    exact hR _ (List.get_mem _ _)
  · rintro ⟨y', hy'⟩
    refine hne (graphIntegrand_eq_zero_of_vertex (b := L.inner.vertex b) ?_ w)
    rw [← hy']
    refine boundaryForm_eq_zero_left (r := r) _ ?_ y'
    rw [L.inner.get_vertex, L.inner.get_position]
    exact hS _ (List.get_mem _ _)

include hR hS in
/-- **A graph that crosses has the integrand zero** over the pattern. -/
theorem graphIntegrand_eq_zero_of_crossing (hW : IsUnionSpace G W₁ W₂ W r)
    {P' : HalfEdge V W.gaugeData τ l → HalfEdge V W.gaugeData τ l ⊕ Fin l.length}
    (hP : IsGraph V W.gaugeData τ l P') (hsplit : ¬∃ Q₁ Q₂, P' = splitGraph L e Q₁ Q₂)
    {x : Fin K → P.M} (hx : IsOverPattern G e x) (y : Fin (boundaryCount W.gaugeData l) → P.N)
    (w : Fin (K * (n + 1) + boundaryCount W.gaugeData l * n) →
      ConfigurationVector n K (boundaryCount W.gaugeData l)) :
    graphIntegrand V W.gaugeData τ l P' x y w = 0 := by
  by_contra hne
  obtain ⟨hy₁, hy₂⟩ := boundary_sides L hR hS hne
  have hp₁ : ∀ g, ∃ a', (G.fold ∘ Sum.inl) a' = (L.outerInsertion e (τ := τ) g).point x y := by
    rintro (⟨v, p⟩ | ⟨b, p⟩)
    · exact hx.1 v
    · obtain ⟨y', hy'⟩ := hy₁ b
      refine ⟨P₁.incl y', ?_⟩
      show G.fold (Sum.inl (P₁.incl y')) = P.incl (y (L.outer.vertex b))
      rw [← hy', incl_boundaryLeft]
  have hp₂ : ∀ g, ∃ a', (G.fold ∘ Sum.inr) a' = (L.innerInsertion e (τ := τ) g).point x y := by
    rintro (⟨v, p⟩ | ⟨b, p⟩)
    · exact hx.2 v
    · obtain ⟨y', hy'⟩ := hy₂ b
      refine ⟨P₂.incl y', ?_⟩
      show G.fold (Sum.inr (P₂.incl y')) = P.incl (y (L.inner.vertex b))
      rw [← hy', incl_boundaryRight]
  refine hsplit (exists_eq_splitGraph L e hP (fun g g' he => hne ?_) (fun g i he => hne ?_)
    fun g i he => hne ?_)
  · obtain ⟨b, hb⟩ := hp₂ g
    obtain ⟨a', ha⟩ := hp₁ g'
    refine graphIntegrand_eq_zero_of_edge hP he ?_ ?_ w
    · rw [← hb, ← ha]
      exact propagator_right_left hW a' b
    · rw [← hb, ← ha]
      exact propagator_left_right hW a' b
  · obtain ⟨b, hb⟩ := hp₂ g
    refine graphIntegrand_eq_zero_of_leaf he ?_ w
    rw [← hb]
    refine residualForm_eq_zero_right hW _ ?_ b
    rw [L.outer.get_position]
    exact hR _ (List.get_mem _ _)
  · obtain ⟨b, hb⟩ := hp₁ g
    refine graphIntegrand_eq_zero_of_leaf he ?_ w
    rw [← hb]
    refine residualForm_eq_zero_left hW _ ?_ b
    rw [L.inner.get_position]
    exact hS _ (List.get_mem _ _)

/-- The inclusion of the first boundary after the map of the boundaries. -/
theorem mfderiv_boundaryLeft_outer {z : P.N} {y : P₁.N} (h : G.outer z = Sum.inl y)
    (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (boundaryLeft G) y (mfderiv (𝓡 n) (𝓡 n) G.outer z v) = v := by
  set Φ := outerDiffeomorph G
  have e₁ : ∀ u : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) (boundaryLeft G) y u = mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ z) u := fun u => by
    rw [show boundaryLeft G = Φ.symm ∘ Sum.inl from rfl, mfderiv_comp y
      (Φ.symm.mdifferentiable (by simp) _) (ContMDiff.inl.mdifferentiable (n := ∞) (by simp) _),
      show Φ z = Sum.inl y from h]
    exact congrArg _ (DFunLike.congr_fun
      (mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (p := Sum.inl y)) u)
  refine (e₁ _).trans ?_
  have e₂ := DFunLike.congr_fun (mfderiv_comp z (Φ.symm.mdifferentiable (by simp) (Φ z))
    (Φ.mdifferentiable (by simp) z)) v
  rw [show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at e₂
  exact e₂.symm

/-- The inclusion of the second boundary after the map of the boundaries. -/
theorem mfderiv_boundaryRight_outer {z : P.N} {y : P₂.N} (h : G.outer z = Sum.inr y)
    (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (boundaryRight G) y (mfderiv (𝓡 n) (𝓡 n) G.outer z v) = v := by
  set Φ := outerDiffeomorph G
  have e₁ : ∀ u : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) (𝓡 n) (boundaryRight G) y u = mfderiv (𝓡 n) (𝓡 n) Φ.symm (Φ z) u := fun u => by
    rw [show boundaryRight G = Φ.symm ∘ Sum.inr from rfl, mfderiv_comp y
      (Φ.symm.mdifferentiable (by simp) _) (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) _),
      show Φ z = Sum.inr y from h]
    exact congrArg _ (DFunLike.congr_fun
      (mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (q' := y)) u)
  refine (e₁ _).trans ?_
  have e₂ := DFunLike.congr_fun (mfderiv_comp z (Φ.symm.mdifferentiable (by simp) (Φ z))
    (Φ.mdifferentiable (by simp) z)) v
  rw [show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at e₂
  exact e₂.symm

variable {Q₁ : L.OuterEdge e τ → L.OuterEdge e τ ⊕ Fin R.length}
  {Q₂ : L.InnerEdge e τ → L.InnerEdge e τ ⊕ Fin S.length}

open Classical in
include hR hS in
/-- **Two graphs side by side integrate to the product of the integrals over the pieces.** -/
theorem configurationIntegral_splitGraph (hfirst : ∀ i, (L.outer.position i).1 = i.1)
    (hsecond : ∀ j, (L.inner.position j).1 = R.length + j.1)
    (h₁ : IsGraph V W.gaugeData _ R Q₁) (h₂ : IsGraph V W.gaugeData _ S Q₂)
    (hi₁ : IsConfigurationIntegrable P₁.orientation P₁.boundaryOrientation
      (piecePullback (G.fold ∘ Sum.inl) (boundaryLeft G) (graphIntegrand V W.gaugeData _ R Q₁)))
    (hi₂ : IsConfigurationIntegrable P₂.orientation P₂.boundaryOrientation
      (piecePullback (G.fold ∘ Sum.inr) (boundaryRight G)
        (graphIntegrand V W.gaugeData _ S Q₂))) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
        if IsOverPattern G e x then
          graphIntegrand V W.gaugeData τ l (splitGraph L e Q₁ Q₂) x y w else 0) ∧
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        if IsOverPattern G e x then
          graphIntegrand V W.gaugeData τ l (splitGraph L e Q₁ Q₂) x y w else 0) =
      configurationIntegral P₁.orientation P₁.boundaryOrientation
          (piecePullback (G.fold ∘ Sum.inl) (boundaryLeft G)
            (graphIntegrand V W.gaugeData _ R Q₁)) *
        configurationIntegral P₂.orientation P₂.boundaryOrientation
          (piecePullback (G.fold ∘ Sum.inr) (boundaryRight G)
            (graphIntegrand V W.gaugeData _ S Q₂)) := by
  set σ : Fin o ⊕ Fin a ≃ Fin K := (Equiv.sumComm _ _).trans e
  set ρ : Fin (boundaryCount W.gaugeData R) ⊕ Fin (boundaryCount W.gaugeData S) ≃
    Fin (boundaryCount W.gaugeData l) := (Equiv.sumComm _ _).trans L.vertexEquiv
  set c : ℂ := ((L.unitsSign e : ℤ) : ℂ)
  have hc : (splitSign n σ ρ : ℂ) = c := by
    rw [splitSign_eq_unitsSign, signValue]
    exact Complex.ofReal_intCast _
  have hcc : c * c = 1 := by
    simp only [c, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have htop : ∀ {k : ℕ} {Q : PolarisedManifold n} {f : Q.M → P.M} {g : Q.N → P.N}
      {τ' : Fin k → V.Monomial} {X : List (W.gaugeData.variables ι).Point}
      {Q' : HalfEdge V W.gaugeData τ' X → HalfEdge V W.gaugeData τ' X ⊕ Fin X.length},
      IsTopForm (piecePullback f g (graphIntegrand V W.gaugeData τ' X Q')) :=
    isTopForm_piecePullback _ _ isTopForm_graphIntegrand
  set F₁ := piecePullback (K := o) (G.fold ∘ Sum.inl) (boundaryLeft G)
    (graphIntegrand V W.gaugeData _ R Q₁)
  set F₂ := piecePullback (K := a) (G.fold ∘ Sum.inr) (boundaryRight G)
    (graphIntegrand V W.gaugeData _ S Q₂)
  set H := fun (x : Fin K → P.M) (y : Fin (boundaryCount W.gaugeData l) → P.N) w =>
    if IsOverPattern G e x then
      graphIntegrand V W.gaugeData τ l (splitGraph L e Q₁ Q₂) x y w else 0
  have hH : IsTopForm H := fun x y => by
    obtain ⟨Ω, hΩ⟩ := isTopForm_graphIntegrand (P := splitGraph L e Q₁ Q₂) x y
    by_cases h : IsOverPattern G e x
    · exact ⟨Ω, fun w => by simp only [H, if_pos h, hΩ]⟩
    · exact ⟨0, fun w => by simp only [H, if_neg h]; rfl⟩
  have hval : ∀ x y w, H x y w ≠ 0 → IsOverPattern G e x ∧
      graphIntegrand V W.gaugeData τ l (splitGraph L e Q₁ Q₂) x y w ≠ 0 := fun x y w h => by
    by_cases hp : IsOverPattern G e x
    · exact ⟨hp, by simpa only [H, if_pos hp] using h⟩
    · exact absurd (if_neg hp) h
  obtain ⟨hint, heq⟩ := configurationIntegral_gluing G σ ρ (F := fun x y w => c * H x y w)
    (F₁ := F₁) (F₂ := F₂)
    (fun x y => by
      obtain ⟨Ω, hΩ⟩ := hH x y
      exact ⟨c • Ω, fun w => congrArg (c * ·) (hΩ w)⟩) htop htop hi₁ hi₂
    (fun _ _ _ _ _ _ _ v => by rintro ⟨s, -⟩; exact isEmptyElim s)
    (fun _ _ _ _ _ _ _ v => by rintro ⟨s, -⟩; exact isEmptyElim s)
    (fun x y w _ _ hint hne => by
      obtain ⟨hp, hne'⟩ := hval x y w (right_ne_zero_of_mul hne)
      obtain ⟨hy₁, hy₂⟩ := boundary_sides L hR hS hne'
      refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j => ?_, fun j => ?_⟩
      · obtain ⟨p, hp'⟩ := hp.1 j
        refine ⟨p, ?_, hp'⟩
        have h' := hint (e (Sum.inr j))
        rw [← hp'] at h'
        exact ((isLocalDiffeomorph_left G p).isInteriorPoint_iff (by simp)).2 h'
      · obtain ⟨p, hp'⟩ := hp.2 j
        refine ⟨p, ?_, hp'⟩
        have h' := hint (e (Sum.inl j))
        rw [← hp'] at h'
        exact ((isLocalDiffeomorph_right G p).isInteriorPoint_iff (by simp)).2 h'
      · obtain ⟨y', hy'⟩ := hy₁ j
        exact ⟨y', by rw [show y (ρ (Sum.inl j)) = y (L.outer.vertex j) from rfl, ← hy',
          outer_boundaryLeft]⟩
      · obtain ⟨y', hy'⟩ := hy₂ j
        exact ⟨y', by rw [show y (ρ (Sum.inr j)) = y (L.inner.vertex j) from rfl, ← hy',
          outer_boundaryRight]⟩)
    (fun x₁ z₁ y₁ x₂ z₂ y₂ _ _ _ _ _ _ hz₁ hz₂ w₁ w₂ => by
      have hzl : z₁ = boundaryLeft G ∘ y₁ := funext fun v =>
        G.outer_spec.2.1 ((hz₁ v).trans (outer_boundaryLeft G _).symm)
      have hzr : z₂ = boundaryRight G ∘ y₂ := funext fun v =>
        G.outer_spec.2.1 ((hz₂ v).trans (outer_boundaryRight G _).symm)
      set X := splitFamily σ (G.fold ∘ Sum.inl ∘ x₁) (G.fold ∘ Sum.inr ∘ x₂)
      set Y := splitFamily ρ z₁ z₂
      have hXr : X ∘ e ∘ Sum.inr = G.fold ∘ Sum.inl ∘ x₁ := funext fun i => splitFamily_inl σ _ _ i
      have hXl : X ∘ e ∘ Sum.inl = G.fold ∘ Sum.inr ∘ x₂ := funext fun i => splitFamily_inr σ _ _ i
      have hYr : Y ∘ L.outer.vertex = boundaryLeft G ∘ y₁ :=
        hzl ▸ funext fun i => splitFamily_inl ρ _ _ i
      have hYl : Y ∘ L.inner.vertex = boundaryRight G ∘ y₂ :=
        hzr ▸ funext fun i => splitFamily_inr ρ _ _ i
      have hp : IsOverPattern G e X :=
        ⟨fun i => ⟨x₁ i, (congrFun hXr i).symm⟩, fun i => ⟨x₂ i, (congrFun hXl i).symm⟩⟩
      have hA₁ : pointsTangent (G.fold ∘ Sum.inl) id x₁ z₁ ∘ w₁ =
          pointsTangent (G.fold ∘ Sum.inl) (boundaryLeft G) x₁ y₁ ∘
            (pointsTangent id G.outer x₁ z₁ ∘ w₁) := funext fun i => by
        refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
        · simp [pointsTangent, mfderiv_id]
          rfl
        · simp only [pointsTangent, comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.coe_pi', mfderiv_id]
          exact (mfderiv_boundaryLeft_outer (hz₁ v) _).symm
      have hA₂ : pointsTangent (G.fold ∘ Sum.inr) id x₂ z₂ ∘ w₂ =
          pointsTangent (G.fold ∘ Sum.inr) (boundaryRight G) x₂ y₂ ∘
            (pointsTangent id G.outer x₂ z₂ ∘ w₂) := funext fun i => by
        refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
        · simp [pointsTangent, mfderiv_id]
          rfl
        · simp only [pointsTangent, comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.coe_pi', mfderiv_id]
          exact (mfderiv_boundaryRight_outer (hz₂ v) _).symm
      simp only [H, if_pos hp]
      rw [graphIntegrand_splitGraph (G := W.gaugeData) L e W.deg_le hfirst hsecond h₁ h₂ X Y
        (w₁ := pointsTangent (G.fold ∘ Sum.inl) id x₁ z₁ ∘ w₁)
        (w₂ := pointsTangent (G.fold ∘ Sum.inr) id x₂ z₂ ∘ w₂)
        (fun i => Prod.ext (funext fun v => ?_) (funext fun v => ?_))
        (fun i => Prod.ext (funext fun v => ?_) (funext fun v => ?_)), hXr, hXl, hYr, hYl, hA₁,
        hA₂, ← mul_assoc, hcc, one_mul]
      · rfl
      all_goals
        generalize hu : pointsTangent (G.fold ∘ Sum.inl) id x₁ z₁ ∘ w₁ = u₁
        generalize hu' : pointsTangent (G.fold ∘ Sum.inr) id x₂ z₂ ∘ w₂ = u₂
        simp only [comp_apply, pairedFrame, splitVector_apply, VariableEmbedding.restrict,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi',
          ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast (dimension_split L e) i) <;>
          simp only [Fin.append_left, Fin.append_right]
        all_goals first
          | exact splitFamily_inl σ _ _ v
          | exact splitFamily_inr σ _ _ v
          | exact splitFamily_inl ρ _ _ v
          | exact splitFamily_inr ρ _ _ v)
  have hlin : (fun x y w => c * (c * H x y w)) = H := by
    funext x y w
    rw [← mul_assoc, hcc, one_mul]
  refine ⟨hlin ▸ hint.mul_left c, ?_⟩
  rw [← hlin, configurationIntegral_mul_left, heq, hc, ← mul_assoc, hcc, one_mul]

end QuantisationTheory.BVBFV.Union
