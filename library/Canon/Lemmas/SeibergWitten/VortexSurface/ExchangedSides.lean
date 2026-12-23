/-
The complex structure which exchanges two copies of a three-manifold and of a wide strip.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ExchangeFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StripExchanges
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnField
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The exchange of two copies

Two copies of a three-manifold, and of a wide strip, have a complex structure which exchanges the
fields in the cores, and turns them elsewhere. We define it for square integrable fields over the
slices. If the metrics of both copies move together, then it stays the same, and it commutes with
the equations up to a term which depends continuously on the metrics.

## Main definitions

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides`: the sides of two copies fit.
* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.exchange`: **the complex structure.**

## Main results

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.exists_isCopiesStructure`: **its commutator.**
* `SeibergWitten.VortexSurface.ExchangeSide.exists_areCopiesStructures`: families of metrics.
* `SeibergWitten.VortexSurface.ExchangeSide.exists_areCopiesStructures_of_isMoving`: **families of
  metrics and of sides.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open UniformSpace
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000

namespace SeibergWitten.VortexSurface

section Abstract

variable {H S H' S' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] {w : H →L[ℝ] H} {w' : H' →L[ℝ] H'} {a : H →L[ℝ] H'} {k : S →L[ℝ] S}
  {k' : S' →L[ℝ] S'} {e : S →L[ℝ] S'} {R : PathOperator H} {R' : PathOperator H'}
  {G : PathOperator S} {G' : PathOperator S'}

/-- The exchange of two copies is a complex structure if its parts have commutators. -/
private theorem exists_structure (hw : IsExchange w w' a) (hk : IsExchange k k' e)
    (hw₀ : ∃ X, HasCommutator R R w X) (hw₀' : ∃ X, HasCommutator R' R' w' X)
    (ha₀ : ∃ X, HasCommutator R R' a X) (ha₀' : ∃ X, HasCommutator R' R (adjoint a) X)
    (hk₀ : ∃ X, HasCommutator G G k X) (hk₀' : ∃ X, HasCommutator G' G' k' X)
    (he₀ : ∃ X, HasCommutator G G' e X) (he₀' : ∃ X, HasCommutator G' G (adjoint e) X) :
    ∃ C, IsCopiesStructure R (-G) R' (-G') (copiesExchange w w' a k k' e) C :=
  ⟨_, isCopiesStructure_copiesExchange hw hk hw₀.choose_spec hw₀'.choose_spec ha₀.choose_spec
    ha₀'.choose_spec hk₀.choose_spec.neg_left hk₀'.choose_spec.neg_left he₀.choose_spec.neg_left
      he₀'.choose_spec.neg_left⟩

private theorem copiesExchange_congr {w₁ w₂ a₁ a₂ : H →L[ℝ] H} {k₁ : S →L[ℝ] S}
    {k₁' : S' →L[ℝ] S'} {e₁ : S →L[ℝ] S'} (hw : w₁ = w₂) (ha : a₁ = a₂) (hk : k₁ = k)
    (hk' : k₁' = k') (he : e₁ = e) :
    copiesExchange w₁ (-w₁) a₁ k₁ k₁' e₁ = copiesExchange w₂ (-w₂) a₂ k k' e := by
  subst hw ha hk hk' he
  rfl

end Abstract

/-- One side of an exchange turns its own fields smoothly: their factor `sine` and the static unit
field are smooth, and where `sine` does not vanish, the unit field has the length one. Of the factor
`cosine` this only says that the squares of both factors have the sum one, so it may jump where
`sine` vanishes; `AreSides` says that it is smooth. -/
structure ExchangeSide.IsSmooth {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {g : ℕ} (E : ExchangeSide Y g) : Prop where
  contMDiff_sine : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ E.sine
  contMDiff_unitField : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ E.v
  sq_add_sq (y : Y) : E.cosine y ^ 2 + E.sine y ^ 2 = 1
  dotProduct_self {y : Y} (hy : E.sine y ≠ 0) : E.v y ⬝ᵥ E.v y = 1

variable {D D' : SliceDatum} {g : ℕ}

/-- **The sides `E` and `E'` of an exchange** of the slices of `D` and `D'`, and of two copies of
the strip `Z`. The matrices `B` mix the cores. -/
structure ExchangeSide.AreSides (D D' : SliceDatum) (Z : StripSize g)
    (B : Bool → Matrix (Fin g) (Fin g) ℝ) (E : ExchangeSide D.Slice g)
    (E' : ExchangeSide D'.Slice g) : Prop where
  exists_isStripExchange : ∃ K, IsStripExchange K Z.p₁ (fun s => (B s)ᵀ) E.unit E.cosine₁ E.sine₁
  lt : Z.α < Z.β
  sine₁_eq_zero (j : Fin g) : E.sine₁ Z.α = 0 ∧ E.sine₁ Z.β = 0
  areCores : D.AreCores D' (fun i : Fin g × Bool => E.handle i.1 i.2)
    (fun i : Fin g × Bool => E'.handle i.1 i.2) (Matrix.blockDiagonal fun s => (B s)ᵀ) E.cosine
      (-E'.cosine)
  isSmooth : E.IsSmooth
  isSmooth' : E'.IsSmooth
  eq {s : Bool} {i j : Fin g} (h : B s i j ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (E.handle i s).source) (h0 : E.cosine (E.handle i s x) ≠ 0) :
    let y := E.handle i s x
    let y' := E'.handle j s x
    E'.sine y' = -E.sine y ∧ E'.v y' = E.v y ∧
      direction D'.isLocalFrameOn D'.field y' = direction D.isLocalFrameOn D.field y

section Turn

variable {E : ExchangeSide D.Slice g} (h : E.IsSmooth)

/-- The own fields are turned by the static unit field. -/
def ExchangeSide.IsSmooth.turn : C(D.Slice, SpinorPair →L[ℝ] SpinorPair) :=
  turnField h.contMDiff_sine h.contMDiff_unitField
    (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)

private theorem ExchangeSide.IsSmooth.contMDiff_turn :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ h.turn := contMDiff_turnField _ _ _

private theorem ExchangeSide.IsSmooth.turn_sliceSymbol (i : Fin 3) (y : D.Slice) (p : SpinorPair) :
    h.turn y (FurtherProofs.MonopoleKnot.sliceSymbol i p) =
      FurtherProofs.MonopoleKnot.sliceSymbol i (h.turn y p) :=
  turnField_sliceSymbol _ _ _ i y p

private theorem ExchangeSide.IsSmooth.inner_turn (y : D.Slice) (p q : SpinorPair) :
    ⟪h.turn y p, q⟫ = -⟪p, h.turn y q⟫ := inner_turnField _ _ _ y p q

private theorem ExchangeSide.IsSmooth.turn_turn (y : D.Slice) (p : SpinorPair) :
    h.turn y (h.turn y p) = (E.cosine y ^ 2 - 1) • p :=
  turnField_turnField _ _ _ (fun y => (add_comm _ _).trans (h.sq_add_sq y)) (fun y hy =>
    ⟨h.dotProduct_self hy, dotProduct_direction_self D.isLocalFrameOn D.field (D.field_ne_zero y)⟩)
      y p

/-- The commutator of the own fields. -/
private theorem ExchangeSide.IsSmooth.exists_hasCommutator {β : D.ZeroTerm}
    (hi : (D.line (.const ℝ β)).IsInvertible) :
    ∃ X, HasCommutator (D.green β) (D.green β) (D.fieldTerm h.turn) X := by
  have h1 : IsFrameIdentification D.frame D.frame (.refl D.Slice) := by
    have h := IsFrameIdentification.ofSet (I := 𝓡 3) (e := D.frame) isOpen_univ
    rwa [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h
  have h2 := SliceDatum.contMDiff_carriedDefect h1 h.contMDiff_turn (Set.subset_univ _)
  exact ⟨_, SliceDatum.hasCommutator_fieldTerm (K₀ := ⟨_, h2.continuous⟩) h.contMDiff_turn
    h.turn_sliceSymbol (fun _ => rfl) hi⟩

end Turn

namespace ExchangeSide.AreSides

variable {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ} {E : ExchangeSide D.Slice g}
  {E' : ExchangeSide D'.Slice g} (h : AreSides D D' Z B E E')

theorem isStripExchange : IsStripExchange h.exists_isStripExchange.choose Z.p₁ (fun s => (B s)ᵀ)
    E.unit E.cosine₁ E.sine₁ := h.exists_isStripExchange.choose_spec

/-- **The complex structure** which exchanges the two copies. -/
def exchange : Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))
    (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D'.pairs)) →L[ℝ]
      Copies (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))
        (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D'.pairs)) :=
  copiesExchange (h.isStripExchange.turnTerm Z.α Z.β) (-h.isStripExchange.turnTerm Z.α Z.β)
    (h.isStripExchange.mixTerm Z.α Z.β) (D.fieldTerm h.isSmooth.turn)
    (D'.fieldTerm h.isSmooth'.turn) h.areCores.coreTerm

include h

/-- The matrix of all cores is orthogonal. -/
private theorem blockDiagonal_mem : (Matrix.blockDiagonal fun s => (B s)ᵀ) ∈
    Matrix.orthogonalGroup (Fin g × Bool) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_one]
  exact congrArg _ (funext fun s =>
    (Matrix.mem_orthogonalGroup_iff _ _).1 (h.isStripExchange.mem_orthogonalGroup s))

/-- The own fields of both copies belong together in the cores. -/
private theorem turn_eq {k i : Fin g × Bool}
    (hB : (Matrix.blockDiagonal fun s => (B s)ᵀ) k i ≠ 0) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ (E.handle i.1 i.2).source) (h0 : E.cosine (E.handle i.1 i.2 x) ≠ 0) :
    h.isSmooth'.turn (E'.handle k.1 k.2 x) = -h.isSmooth.turn (E.handle i.1 i.2 x) := by
  obtain ⟨k, s⟩ := k
  obtain ⟨i, s'⟩ := i
  rw [Matrix.blockDiagonal_apply] at hB
  obtain ⟨rfl, hB⟩ := ite_ne_right_iff.1 hB
  obtain ⟨h1, h2, h3⟩ := h.eq hB hx h0
  refine ContinuousLinearMap.ext fun p => ?_
  refine (turnField_apply _ _ _ _ p).trans (Eq.trans ?_ (congrArg Neg.neg
    (turnField_apply _ _ _ _ p)).symm)
  rw [h1, h2, h3, neg_smul]

/-- The commutators on the strip. -/
private theorem exists_hasCommutator_strip :
    (∃ X, HasCommutator Z.green Z.green (h.isStripExchange.turnTerm Z.α Z.β) X) ∧
    (∃ X, HasCommutator Z.green Z.green (h.isStripExchange.mixTerm Z.α Z.β) X) ∧
    ∃ X, HasCommutator Z.green Z.green (adjoint (h.isStripExchange.mixTerm Z.α Z.β)) X := by
  refine ⟨?_, ?_, ?_⟩
  · obtain h0 | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin g)
    · have h1 : Subsingleton (IntervalFunctions g Z.α Z.β) :=
        ⟨fun x y => Lp.ext (.of_forall fun _ => Subsingleton.elim _ _)⟩
      exact ⟨0, fun f => Lp.ext (.of_forall fun _ => Subsingleton.elim _ _)⟩
    · obtain ⟨X, hX⟩ := h.isStripExchange.exists_hasCommutator_turnTerm h.lt (h.sine₁_eq_zero j).1
        (h.sine₁_eq_zero j).2
      exact ⟨X, hX.dilated Z.c_pos⟩
  · obtain ⟨X, hX⟩ := h.isStripExchange.exists_hasCommutator_mixTerm h.lt
    exact ⟨X, hX.dilated Z.c_pos⟩
  · obtain ⟨X, hX⟩ := h.isStripExchange.transpose.exists_hasCommutator_mixTerm h.lt
    rw [h.isStripExchange.adjoint_mixTerm]
    exact ⟨X, hX.dilated Z.c_pos⟩

/-- **The exchange** commutes with the equations up to a term. -/
theorem exists_isCopiesStructure {β : D.ZeroTerm} {β' : D'.ZeroTerm}
    (hi : (D.line (.const ℝ β)).IsInvertible) (hi' : (D'.line (.const ℝ β')).IsInvertible) :
    ∃ C, IsCopiesStructure Z.green (-D.green β) Z.green (-D'.green β') h.exchange C := by
  have h0 := h.exists_hasCommutator_strip
  have h1 : IsExchange (D.fieldTerm h.isSmooth.turn) (D'.fieldTerm h.isSmooth'.turn)
      h.areCores.coreTerm := h.areCores.isExchange h.blockDiagonal_mem h.isSmooth.contMDiff_turn
    h.isSmooth'.contMDiff_turn h.isSmooth.turn_turn (fun y p => (h.isSmooth'.turn_turn y p).trans
      (by rw [Pi.neg_apply, neg_sq])) h.isSmooth.inner_turn h.isSmooth'.inner_turn h.turn_eq
  have h2 : ∃ X, HasCommutator (D'.green β') (D.green β) (adjoint h.areCores.coreTerm) X := by
    rw [h.areCores.adjoint_coreTerm]
    exact ⟨_, h.areCores.symm.hasCommutator_coreTerm hi' hi⟩
  exact exists_structure h.isStripExchange.isExchange h1 h0.1
    (h0.1.imp' _ fun _ => HasCommutator.neg) h0.2.1 h0.2.2 (h.isSmooth.exists_hasCommutator hi)
    (h.isSmooth'.exists_hasCommutator hi') ⟨_, h.areCores.hasCommutator_coreTerm hi hi'⟩ h2

end ExchangeSide.AreSides

namespace ExchangeSide

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P P' : DataPath Y V) {W : Type*} [TopologicalSpace W]
  {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ} {E E' : ExchangeSide Y g}

/-- The sides `E v` have the same cores, and the same functions on the strip. Their factors and
their unit fields depend smoothly on `v`. -/
structure IsMoving (E : V → ExchangeSide Y g) : Prop where
  handle_eq (v w : V) : (E v).handle = (E w).handle
  unit_eq (v w : V) : (E v).unit = (E w).unit
  cosine₁_eq (v w : V) : (E v).cosine₁ = (E w).cosine₁
  sine₁_eq (v w : V) : (E v).sine₁ = (E w).sine₁
  contMDiff_cosine : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × Y => (E p.1).cosine p.2
  contMDiff_sine : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × Y => (E p.1).sine p.2
  contMDiff_unitField : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y =>
    (E p.1).v p.2

/-- The own fields are turned in the same way for all metrics. -/
theorem exists_turn {E : V → ExchangeSide Y g} (hE : IsMoving E) :
    ∃ K : V → C(Y, SpinorPair →L[ℝ] SpinorPair),
      (∀ t v (h : (E v).IsSmooth), h.turn (D := P.datum t) = K v) ∧
      ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (fun p : V × Y =>
        K p.1 p.2) ∧
      (∀ v i y p, K v y (FurtherProofs.MonopoleKnot.sliceSymbol i p) =
        FurtherProofs.MonopoleKnot.sliceSymbol i (K v y p)) ∧
      (∀ v y p q, ⟪K v y p, q⟫ = -⟪p, K v y q⟫) ∧
      ∀ v, (E v).IsSmooth → ∀ y p, K v y (K v y p) = ((E v).cosine y ^ 2 - 1) • p := by
  have h1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → Y → F}
      (hf : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : V × Y => f p.1 p.2) (v : V) :
      ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ (f v) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hn := contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).contMDiff_field
    (P.datum 0).field_ne_zero
  let R : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  have h2 {f : V × Y → Fin 3 → ℝ} (hf : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ f) :
      ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun p => R (imQ (f p)) :=
    (R ∘L imQCLM).contMDiff.comp hf
  refine ⟨fun v => turnField (h1 (f := fun v => (E v).sine) hE.contMDiff_sine v)
      (h1 (f := fun v => (E v).v) hE.contMDiff_unitField v) hn,
    fun t v h => ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p =>
      congrArg (fun n => (E v).sine y • turnPair ((E v).v y) n p)
        ((P.direction_datum t y).trans (P.direction_datum 0 y).symm), ?_,
    fun v => turnField_sliceSymbol _ _ _, fun v => inner_turnField _ _ _,
    fun v h => h.turn_turn (D := P.datum 0)⟩
  exact hE.contMDiff_sine.smul (contMDiff_const.clm_comp (((h2 hE.contMDiff_unitField).clm_prodMap
    (h2 (hn.comp contMDiff_snd))).clm_comp contMDiff_const))

private theorem coreTerm_congr {ι X : Type*} [TopologicalSpace X] [Fintype ι]
    {c₁ c₂ : ι → OpenPartialHomeomorph X D.Slice} {c₁' c₂' : ι → OpenPartialHomeomorph X D'.Slice}
    {B : Matrix ι ι ℝ} {χ : D.Slice → ℝ} {χ' : D'.Slice → ℝ} (h : D.AreCores D' c₁ c₁' B χ χ')
    (h' : D.AreCores D' c₂ c₂' B χ χ') (hc : c₁ = c₂) (hc' : c₁' = c₂') :
    h.coreTerm = h'.coreTerm := by
  subst hc hc'
  rfl

private theorem strip_congr {K K' : ℝ} {υ υ' : ℂ} {c c' s s' : ℝ → ℝ} {p : Fin g → Bool → ℝ}
    (h : IsStripExchange K p B υ c s) (h' : IsStripExchange K' p B υ' c' s') (hυ : υ = υ')
    (hc : c = c') (hs : s = s') {α β : ℝ} :
    h.turnTerm α β = h'.turnTerm α β ∧ h.mixTerm α β = h'.mixTerm α β := by
  subst hυ hc hs
  exact ⟨rfl, rfl⟩

/-- **The exchange of two copies** over families of data, whose sides move. -/
theorem exists_areCopiesStructures_of_isMoving [Nonempty W] {s : W → V} (hs : Continuous s) (t : V)
    {E E' : V → ExchangeSide Y g} (hE : IsMoving E) (hE' : IsMoving E')
    (h : ∀ v, AreSides (P.datum (s v)) (P'.datum (s v)) Z B (E (s v)) (E' (s v)))
    {β : ∀ v, (P.datum (s v)).ZeroTerm} {β' : ∀ v, (P'.datum (s v)).ZeroTerm}
    (hβ : Continuous fun v => (P.sliceChange (s v) t).arrowCongr (P.sliceChange (s v) t) (β v))
    (hβ' : Continuous fun v => (P'.sliceChange (s v) t).arrowCongr (P'.sliceChange (s v) t) (β' v))
    (hi : ∀ v, ((P.datum (s v)).line (.const ℝ (β v))).IsInvertible)
    (hi' : ∀ v, ((P'.datum (s v)).line (.const ℝ (β' v))).IsInvertible) :
    ∃ C, AreCopiesStructures (fun v => P.sliceChange (s v) t) (fun v => P'.sliceChange (s v) t)
      Z.green (fun v => -(P.datum (s v)).green (β v)) Z.green
        (fun v => -(P'.datum (s v)).green (β' v)) (fun v => (h v).exchange) C := by
  let v₀ : W := Classical.arbitrary W
  have h1 := (h v₀).exists_hasCommutator_strip
  have hK := (exists_turn P hE).choose_spec
  have hK' := (exists_turn P' hE').choose_spec
  have h2 (v) : SliceDatum.AreCores (P.datum (s v)) (P'.datum (s v))
      (fun i : Fin g × Bool => (E t).handle i.1 i.2) (fun i => (E' t).handle i.1 i.2)
        (Matrix.blockDiagonal fun s => (B s)ᵀ) (E (s v)).cosine (-(E' (s v)).cosine) := by
    rw [hE.handle_eq t (s v), hE'.handle_eq t (s v)]
    exact (h v).areCores
  have h3 := P.exists_areCopiesStructures P' (χ := fun v => (E v).cosine)
    (χ' := fun v => -(E' v).cosine) hs t h2 hE.contMDiff_cosine hE'.contMDiff_cosine.neg
    (h v₀).blockDiagonal_mem hK.2.1 hK'.2.1 hK.2.2.1 hK'.2.2.1
    (fun v => hK.2.2.2.2 (s v) (h v).isSmooth)
    (fun v y p => (hK'.2.2.2.2 (s v) (h v).isSmooth' y p).trans (by rw [Pi.neg_apply, neg_sq]))
    hK.2.2.2.1 hK'.2.2.2.1
    (fun v k i hB p hp h0 => by
      rw [← hK.1 (s v) (s v) (h v).isSmooth, ← hK'.1 (s v) (s v) (h v).isSmooth']
      rw [hE.handle_eq t (s v)] at hp h0 ⊢
      rw [hE'.handle_eq t (s v)]
      exact (h v).turn_eq hB p hp h0)
    (h v₀).isStripExchange.isExchange h1.1.choose_spec h1.1.choose_spec.neg h1.2.1.choose_spec
    h1.2.2.choose_spec hβ hβ' hi hi'
  have h4 (v : W) := copiesExchange_congr
    (strip_congr (h v₀).isStripExchange (h v).isStripExchange (α := Z.α) (β := Z.β)
      (hE.unit_eq _ _) (hE.cosine₁_eq _ _) (hE.sine₁_eq _ _)).1
    (strip_congr (h v₀).isStripExchange (h v).isStripExchange (α := Z.α) (β := Z.β)
      (hE.unit_eq _ _) (hE.cosine₁_eq _ _) (hE.sine₁_eq _ _)).2
    (congrArg (P.datum (s v)).fieldTerm (hK.1 (s v) (s v) (h v).isSmooth)).symm
    (congrArg (P'.datum (s v)).fieldTerm (hK'.1 (s v) (s v) (h v).isSmooth')).symm
    (coreTerm_congr (h2 v) (h v).areCores (by rw [hE.handle_eq t (s v)])
      (by rw [hE'.handle_eq t (s v)]))
  obtain ⟨C, hC⟩ := h3
  have h5 : _ = fun v => (h v).exchange := funext h4
  exact ⟨C, h5 ▸ hC⟩

/-- **The exchange of two copies** over families of data. -/
theorem exists_areCopiesStructures [Nonempty W] {E E' : ExchangeSide Y g} {s : W → V}
    (hs : Continuous s) (t : V) (h : ∀ v, AreSides (P.datum (s v)) (P'.datum (s v)) Z B E E')
    {β : ∀ v, (P.datum (s v)).ZeroTerm} {β' : ∀ v, (P'.datum (s v)).ZeroTerm}
    (hβ : Continuous fun v => (P.sliceChange (s v) t).arrowCongr (P.sliceChange (s v) t) (β v))
    (hβ' : Continuous fun v => (P'.sliceChange (s v) t).arrowCongr (P'.sliceChange (s v) t) (β' v))
    (hi : ∀ v, ((P.datum (s v)).line (.const ℝ (β v))).IsInvertible)
    (hi' : ∀ v, ((P'.datum (s v)).line (.const ℝ (β' v))).IsInvertible) :
    ∃ C, AreCopiesStructures (fun v => P.sliceChange (s v) t) (fun v => P'.sliceChange (s v) t)
      Z.green (fun v => -(P.datum (s v)).green (β v)) Z.green
        (fun v => -(P'.datum (s v)).green (β' v)) (fun v => (h v).exchange) C := by
  have h0 := h (Classical.arbitrary W)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ E'.cosine :=
    h0.areCores.contMDiff'.neg.congr fun _ => (neg_neg _).symm
  exact exists_areCopiesStructures_of_isMoving P P' hs t (E := fun _ => E) (E' := fun _ => E')
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      h0.areCores.contMDiff.comp contMDiff_snd, h0.isSmooth.contMDiff_sine.comp contMDiff_snd,
      h0.isSmooth.contMDiff_unitField.comp contMDiff_snd⟩
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      h1.comp contMDiff_snd, h0.isSmooth'.contMDiff_sine.comp contMDiff_snd,
      h0.isSmooth'.contMDiff_unitField.comp contMDiff_snd⟩ h hβ hβ' hi hi'

end ExchangeSide

end SeibergWitten.VortexSurface
