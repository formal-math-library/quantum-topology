/-
The exchange of two copies of the plug with different data, if the copies change places.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueExchange

/-!
# Two copies of the plug change places

Two copies of the plug with different data are exchanged by a complex structure. If the copies
change places, then they are exchanged by the opposite one.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.exists_swap`: **the complex structure and its
  commutator.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped ContDiff Matrix
open private HasCommutator.carried from Canon.Lemmas.SeibergWitten.VortexSurface.SwappedSides
open private isThick from Canon.Lemmas.SeibergWitten.HeegaardPlug.UniqueExchange

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section

variable {H S S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S]

private theorem neg_blockTerm (w : H →L[ℝ] H) (k : S →L[ℝ] S) :
    -blockTerm w 0 0 k = blockTerm (-w) 0 0 (-k) := by
  refine ContinuousLinearMap.ext fun p => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change -(w p.fst + 0) = -w p.fst + 0
    rw [add_zero, add_zero]
  · change -(0 + k p.snd) = 0 + -k p.snd
    rw [zero_add, zero_add]

variable [CompleteSpace H] [CompleteSpace S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S']

private theorem arrowCongr_copiesExchange {w w₁ a a₁ : H →L[ℝ] H} {k k₁' : S →L[ℝ] S}
    {k' k₁ : S' →L[ℝ] S'} {e : S →L[ℝ] S'} {e₁ : S' →L[ℝ] S} (hw : w = w₁) (ha : adjoint a = a₁)
    (hk : k' = -k₁) (hk' : k = -k₁') (he : adjoint e = e₁) :
    (swapCopies (WithLp 2 (H × S)) (WithLp 2 (H × S'))).arrowCongr
      (swapCopies (WithLp 2 (H × S)) (WithLp 2 (H × S'))) (copiesExchange w (-w) a k k' e) =
        -copiesExchange w₁ (-w₁) a₁ k₁ k₁' e₁ := by
  subst hw ha hk hk' he
  rw [copiesExchange, arrowCongr_swapCopies_exchange, copiesExchange, adjoint_blockTerm, map_zero,
    map_zero, neg_blockTerm, neg_blockTerm, neg_neg, neg_neg, neg_neg]

end

/-- The commutator, if the copies change places. -/
private theorem arrowCongr_commutator {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
    {J C J' C'} (h : HasCommutator (greenSum R R') (greenSum R R') J C)
    (h' : HasCommutator (greenSum R' R) (greenSum R' R) J' C')
    (hR : Function.Injective (greenSum R' R)) (hR' : DenseRange (greenSum R' R))
    (hJ : (swapCopies H H').arrowCongr (swapCopies H H') J = -J') :
    (swapCopies H H').arrowCongr (swapCopies H H') C = -C' := by
  have h1 := HasCommutator.carried (swapCopies H H') h
  rw [operatorEquiv_swapCopies, hJ] at h1
  exact h1.eq hR' hR h'.neg

section

variable {d : ℕ} {K K' α β : ℝ} {p : Fin d → Bool → ℝ} {B B' : Bool → Matrix (Fin d) (Fin d) ℝ}
  {υ υ' : ℂ} {c c' s s' : ℝ → ℝ}

private theorem strip_congr (h : IsStripExchange K p B υ c s)
    (h' : IsStripExchange K' p B' υ' c' s') (hB : B' = fun i => (B i)ᵀ) (hυ : υ' = υ) (hc : c' = c)
    (hs : s' = s) :
    h.turnTerm α β = h'.turnTerm α β ∧ adjoint (h.mixTerm α β) = h'.mixTerm α β := by
  subst hB hυ hc hs
  exact ⟨rfl, h.adjoint_mixTerm⟩

end

variable {D D' : SliceDatum}

private theorem core_congr {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {H H₁ : ι → OpenPartialHomeomorph X D.Slice} {H' H₁' : ι → OpenPartialHomeomorph X D'.Slice}
    {B B' : Matrix ι ι ℝ} {χ χ₁ : D.Slice → ℝ} {χ' χ₁' : D'.Slice → ℝ}
    (h : D.AreCores D' H H' B χ χ') (h' : D'.AreCores D H₁' H₁ B' χ₁' χ₁) (hH : H₁ = H)
    (hH' : H₁' = H') (hB : B' = Bᵀ) (hχ : χ₁ = χ) (hχ' : χ₁' = χ') :
    adjoint h.coreTerm = h'.coreTerm := by
  subst hH hH' hB hχ hχ'
  exact h.adjoint_coreTerm

variable {g : ℕ} {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}

private theorem fieldTerm_turn {E E₁ : ExchangeSide D.Slice g} (h : E.IsSmooth) (h₁ : E₁.IsSmooth)
    (hs : E₁.sine = -E.sine) (hv : E₁.v = E.v) : D.fieldTerm h.turn = -D.fieldTerm h₁.turn := by
  rw [← map_neg]
  refine congrArg _ (ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p => ?_)
  refine (turnField_apply _ _ _ _ p).trans (Eq.trans ?_ (congrArg Neg.neg
    (turnField_apply _ _ _ _ p)).symm)
  rw [hs, hv, Pi.neg_apply, neg_smul, neg_neg]

private theorem isSmooth_of_neg {E E₁ : ExchangeSide D.Slice g} (h : E.IsSmooth)
    (hc : E₁.cosine = -E.cosine) (hs : E₁.sine = -E.sine) (hv : E₁.v = E.v) : E₁.IsSmooth where
  contMDiff_sine := hs ▸ h.contMDiff_sine.neg
  contMDiff_unitField := hv ▸ h.contMDiff_unitField
  sq_add_sq y := by rw [hc, hs, Pi.neg_apply, Pi.neg_apply, neg_sq, neg_sq, h.sq_add_sq]
  dotProduct_self {y} hy := by
    rw [hs, Pi.neg_apply, neg_ne_zero] at hy
    rw [hv, h.dotProduct_self hy]

/-- **The sides of two copies**, if they change places. -/
private theorem exists_areSides {E E₁' : ExchangeSide D.Slice g} {E' E₁ : ExchangeSide D'.Slice g}
    (h : ExchangeSide.AreSides D D' Z B E E') (hE : E₁.handle = E'.handle)
    (hE' : E₁'.handle = E.handle) (hc : E₁.cosine = -E'.cosine) (hc' : E₁'.cosine = -E.cosine)
    (hs : E₁.sine = -E'.sine) (hs' : E₁'.sine = -E.sine) (hv : E₁.v = E'.v) (hv' : E₁'.v = E.v)
    (hu : E₁.unit = E.unit) (hc₁ : E₁.cosine₁ = E.cosine₁) (hs₁ : E₁.sine₁ = E.sine₁) :
    ∃ h' : ExchangeSide.AreSides D' D Z (fun e => (B e)ᵀ) E₁ E₁',
      (swapCopies _ _).arrowCongr (swapCopies _ _) h.exchange = -h'.exchange := by
  have h' : ExchangeSide.AreSides D' D Z (fun e => (B e)ᵀ) E₁ E₁' :=
    { exists_isStripExchange := by
        rw [hu, hc₁, hs₁]
        exact h.exists_isStripExchange.imp fun _ h => h.transpose
      lt := h.lt
      sine₁_eq_zero := hs₁ ▸ h.sine₁_eq_zero
      areCores := by
        have h1 := h.areCores.symm
        rw [Matrix.blockDiagonal_transpose] at h1
        rwa [hE, hE', hc, hc', neg_neg]
      isSmooth := isSmooth_of_neg h.isSmooth' hc hs hv
      isSmooth' := isSmooth_of_neg h.isSmooth hc' hs' hv'
      eq {i j k} hB x hx h0 := by
        have h1 := h.areCores.source_eq (j, i) (k, i)
        rw [hE] at hx h0
        rw [hc] at h0
        have h2 := h.areCores.apply_eq (h := (j, i)) (i := (k, i))
          (by rwa [Matrix.blockDiagonal_apply_eq]) (h1 ▸ hx)
        obtain ⟨h3, h4, h5⟩ := h.eq hB (h1 ▸ hx) fun h6 => h0 (h2.trans h6)
        rw [hE, hE', hs, hs', hv, hv']
        exact ⟨by rw [Pi.neg_apply, Pi.neg_apply, neg_neg, h3], h4.symm, h5.symm⟩ }
  have h1 := strip_congr h.isStripExchange h'.isStripExchange (α := Z.α) (β := Z.β) rfl hu hc₁ hs₁
  exact ⟨h', arrowCongr_copiesExchange h1.1 h1.2 (fieldTerm_turn h.isSmooth' h'.isSmooth hs hv)
    (fieldTerm_turn h.isSmooth h'.isSmooth' hs' hv') (core_congr h.areCores h'.areCores
      (by rw [hE']) (by rw [hE]) (Matrix.blockDiagonal_transpose _).symm (by rw [hc', neg_neg]) hc)⟩

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

open VortexSurface

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {Z : StripSize g} {G G' : ExactField o}
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {V V' : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Q : DataPath M V}
  {Q' : DataPath M V'} {v : V} {v' : V'}

/-- The sides of the copies of the plug. -/
private theorem exists_sides
    (h : ExchangeSide.AreSides (Q.datum v) (Q'.datum v') Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e)) (N.exchangeSide s m (-1) G 0 0)
        (N.exchangeSide s m 1 G' 0 0)) :
    ∃ h' : ExchangeSide.AreSides (Q'.datum v') (Q.datum v) Z
      (fun e i j => mᵀ (edgeHandle i e) (edgeHandle j e)) (N.exchangeSide s mᵀ (-1) G' 0 0)
        (N.exchangeSide s mᵀ 1 G 0 0), (swapCopies _ _).arrowCongr (swapCopies _ _) h.exchange =
          -h'.exchange := by
  have h1 (f : M → ℝ) : (fun y => -1 * f y) = -fun y => 1 * f y := funext fun y => by
    rw [Pi.neg_apply, neg_one_mul, one_mul]
  have h2 (f : M → ℝ) : (fun y => 1 * f y) = -fun y => -1 * f y := by rw [h1, neg_neg]
  exact exists_areSides h rfl rfl (h1 _) (h2 _) (h1 _) (h2 _) rfl rfl rfl rfl rfl

/-- **Two copies of the plug change places**, and the complex structure becomes the opposite one. -/
theorem AlignedField.IsExchange.exists_swap {J C}
    (h : N.IsExchange s Z G G' m (Q.datum v).massTerm (Q'.datum v').massTerm J C) :
    ∃ J' C', N.IsExchange s Z G' G mᵀ (Q'.datum v').massTerm (Q.datum v).massTerm J' C' ∧
      (swapCopies _ _).arrowCongr (swapCopies _ _) J = -J' ∧
        (swapCopies _ _).arrowCongr (swapCopies _ _) C = -C' := by
  obtain ⟨h, rfl, hC⟩ := h
  refine (exists_sides h).elim fun h' h3 => ?_
  refine (h'.exists_isCopiesStructure (Q'.isInvertible_massTerm v')
    (Q.isInvertible_massTerm v)).elim fun C' hC' => ⟨h'.exchange, C', ⟨h', rfl, hC'⟩, h3, ?_⟩
  have h4 := isThick h.lt Q v
  have h5 := isThick h.lt Q' v'
  exact arrowCongr_commutator hC.hasCommutator hC'.hasCommutator
    (injective_greenSum h5.1 h4.1) (denseRange_greenSum h5.2 h4.2) h3

end SeibergWitten.HeegaardPlug
