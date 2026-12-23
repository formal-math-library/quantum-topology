/-
The graph sum of a piece read on the manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.PatternSum
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnionPiece

/-!
# The graph sum of a piece

On a list of variables whose forms pull back to those of a list of the piece, the graph sum of
the pulled-back integrands is the graph sum of the piece, as long as the propagators agree at
distinct points: at configurations of distinct interior points no edge has both ends at one point.

## Main results

* `QuantisationTheory.BVBFV.Union.HavePulledForms.configurationIntegral_joins`
* `QuantisationTheory.BVBFV.Union.HavePulledForms.pieceCoefficient_eq`: **it is that of the piece.**
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {ι : Type} {Q P : PolarisedManifold n}

/-- **An edge has its ends at two points**, at a configuration of distinct interior points. -/
theorem point_ne_of_edge {W : ResidualSpace Q} {V : Interaction n Q.M ι} {k : ℕ}
    {τ : Fin k → V.Monomial} {X : List (W.gaugeData.variables ι).Point}
    {Γ : HalfEdge V W.gaugeData τ X → HalfEdge V W.gaugeData τ X ⊕ Fin X.length}
    (hΓ : IsGraph V W.gaugeData τ X Γ) {g u : HalfEdge V W.gaugeData τ X}
    (he : Γ g = Sum.inl u) {x : Fin k → Q.M} {y : Fin (boundaryCount W.gaugeData X) → Q.N}
    (hx : Injective x) (hy : Injective y) (hint : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) :
    g.point x y ≠ u.point x y := by
  have hb : ∀ v z, x v ≠ Q.incl z := fun v z h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint v)
      (h ▸ isBoundaryPoint_incl Q z)
  obtain ⟨hfield, hne⟩ := (hΓ.1 g u he).2
  rcases g with ⟨v, p⟩ | ⟨b, p⟩ <;> rcases u with ⟨v', p'⟩ | ⟨b', p'⟩
  · exact fun h => hne _ _ rfl rfl (hx h)
  · exact hb v _
  · exact fun h => hb v' _ h.symm
  · intro h
    obtain rfl : b = b' := hy (injective_incl Q h)
    simp only [HalfEdge.field] at hfield
    cases hc : (blockAt W.gaugeData X b).1 <;> simp [hc] at hfield

variable {W : ResidualSpace P} {V : Interaction n P.M ι} {W₁ : ResidualSpace Q}
  {V₁ : Interaction n Q.M ι} {φ : PieceMap V₁ W₁.gaugeData V W.gaugeData} {f : Q.M → P.M}
  {g : Q.N → P.N} {X₁ : List (W₁.gaugeData.variables ι).Point}
  {X : List (W.gaugeData.variables ι).Point} (h : HavePulledForms φ X₁ X)
  (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (hφf : φ.bulk = f) (hφg : φ.bdry = g)
  (hφf' : φ.bulkDeriv = fun x => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x)
  (hφg' : φ.bdryDeriv = fun y => mfderiv (𝓡 n) (𝓡 n) g y)
  (hη : ∀ x : Q.M × Q.M, x.1 ≠ x.2 →
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map f f) W.propagator x = W₁.propagator x)
  {k : ℕ} {τ : Fin k → V₁.Monomial}
  {Γ : HalfEdge V₁ W₁.gaugeData τ X₁ → HalfEdge V₁ W₁.gaugeData τ X₁ ⊕ Fin X₁.length}

/-- A change of the number of boundary vertices. -/
theorem configurationIntegral_castCount {m m₁ : ℕ} (e : m = m₁)
    (F : (Fin k → Q.M) → (Fin m₁ → Q.N) →
      (Fin (k * (n + 1) + m₁ * n) → ConfigurationVector n k m₁) → ℂ)
    (F' : (Fin k → Q.M) → (Fin m → Q.N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hF : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      ∀ w, F' x (y ∘ Fin.cast e)
        (fun i => ((w (Fin.cast (by rw [e]) i)).1, (w (Fin.cast (by rw [e]) i)).2 ∘ Fin.cast e)) =
          F x y w) :
    (IsConfigurationIntegrable Q.orientation Q.boundaryOrientation F' ↔
        IsConfigurationIntegrable Q.orientation Q.boundaryOrientation F) ∧
      configurationIntegral Q.orientation Q.boundaryOrientation F' =
        configurationIntegral Q.orientation Q.boundaryOrientation F := by
  subst e
  exact configurationIntegral_congr hF

include h hf hφf hφg hφf' hφg' hη

/-- **The pulled-back integrand of the corresponding graph** has the integral of the piece. -/
theorem HavePulledForms.configurationIntegral_joins (hΓ : IsGraph V₁ W₁.gaugeData τ X₁ Γ) :
    (IsConfigurationIntegrable Q.orientation Q.boundaryOrientation (piecePullback f g
        (graphIntegrand V W.gaugeData (fun v => φ.monomial (τ v)) X (h.joins τ Γ))) ↔
      IsConfigurationIntegrable Q.orientation Q.boundaryOrientation
        (graphIntegrand V₁ W₁.gaugeData τ X₁ Γ)) ∧
    configurationIntegral Q.orientation Q.boundaryOrientation (piecePullback f g
        (graphIntegrand V W.gaugeData (fun v => φ.monomial (τ v)) X (h.joins τ Γ))) =
      configurationIntegral Q.orientation Q.boundaryOrientation
        (graphIntegrand V₁ W₁.gaugeData τ X₁ Γ) := by
  refine configurationIntegral_castCount (n := n) h.boundaryCount_eq _ _
    fun x y hx hy hint w => ?_
  rw [← h.graphIntegrand_eq Γ x y (fun u u' he => ?_) w]
  · show graphIntegrand V W.gaugeData _ X _ (f ∘ x) (g ∘ y ∘ Fin.cast h.boundaryCount_eq) _ = _
    rw [← hφf, ← hφg]
    refine congrArg (graphIntegrand V W.gaugeData _ X _ _ _) (funext fun i => ?_)
    refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
    · simp only [pieceDeriv, hφf', hφf]
      rfl
    · simp only [pieceDeriv, hφg', hφg]
      rfl
  · rw [hφf, hφf']
    exact (eta_compContinuousLinearMap hf hf W.propagator (u.point x y) (u'.point x y)).trans
      (hη (u.point x y, u'.point x y) (point_ne_of_edge hΓ he hx hy hint))

/-- The graphs of the list have integrable pull-backs. -/
theorem HavePulledForms.isConfigurationIntegrable_pullback (hmon : Bijective φ.monomial)
    (hconv : FeynmanStateConverges V₁ W₁.gaugeData Q.orientation Q.boundaryOrientation)
    {τ' : Fin k → V.Monomial}
    {Γ' : HalfEdge V W.gaugeData τ' X → HalfEdge V W.gaugeData τ' X ⊕ Fin X.length}
    (hΓ' : IsGraph V W.gaugeData τ' X Γ') :
    IsConfigurationIntegrable Q.orientation Q.boundaryOrientation
      (piecePullback f g (graphIntegrand V W.gaugeData τ' X Γ')) := by
  choose τ hτ using fun v => hmon.2 (τ' v)
  obtain rfl : τ' = fun v => φ.monomial (τ v) := funext fun v => (hτ v).symm
  obtain ⟨Γ, rfl⟩ := (h.joins τ).surjective Γ'
  have hΓ := (h.isGraph_joins Γ).1 hΓ'
  exact (h.configurationIntegral_joins hf hφf hφg hφf' hφg' hη hΓ).1.2 (hconv k τ X₁ Γ hΓ)

open Classical in
/-- **The graph sum of the piece read on the manifold is that of the piece.** -/
theorem HavePulledForms.pieceCoefficient_eq (hmon : Bijective φ.monomial) (k : ℕ) :
    pieceCoefficient W V f g k X =
      ∑ τ : Fin k → V₁.Monomial, ∑ Γ ∈ Finset.univ.filter (IsGraph V₁ W₁.gaugeData τ X₁),
        graphWeight V₁ W₁.gaugeData Q.orientation Q.boundaryOrientation τ X₁ Γ := by
  have hb : (∏ b, blockConstant n (blockAt W.gaugeData X b).1
      (blockAt W.gaugeData X b).2.length) =
      ∏ b, blockConstant n (blockAt W₁.gaugeData X₁ b).1 (blockAt W₁.gaugeData X₁ b).2.length ∧
      (∑ b, ((blockAt W.gaugeData X b).2.length : ℤ)) =
        ∑ b, ((blockAt W₁.gaugeData X₁ b).2.length : ℤ) := by
    constructor
    · refine (Fintype.prod_equiv (finCongr h.boundaryCount_eq.symm) _ _ fun b => ?_).symm
      rw [finCongr_apply, h.blockAt_eq]
    · refine (Fintype.sum_equiv (finCongr h.boundaryCount_eq.symm) _ _ fun b => ?_).symm
      rw [finCongr_apply, h.blockAt_eq]
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.ofBijective _ hmon)) _ _
    fun τ => ?_).symm
  refine Finset.sum_equiv (h.joins τ) (fun Γ => ?_) fun Γ hΓ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h.isGraph_joins Γ).symm
  · have hΓ' := (Finset.mem_filter.1 hΓ).2
    rw [graphWeight_eq]
    refine congrArg₂ hbarMonomial (congrArg₂ (· * ·) ?_
      (h.configurationIntegral_joins hf hφf hφg hφf' hφg' hη hΓ').2.symm) ?_
    · show _ = Complex.I ^ k * _ * _ ^ edgeCount V W.gaugeData (fun v => φ.monomial (τ v)) X
        (h.joins τ Γ)
      rw [h.edgeCount_joins, hb.1]
      rfl
    · show _ = (edgeCount V W.gaugeData (fun v => φ.monomial (τ v)) X (h.joins τ Γ) : ℤ) - k - _
      rw [h.edgeCount_joins, hb.2]
      rfl

end QuantisationTheory.BVBFV.Union
