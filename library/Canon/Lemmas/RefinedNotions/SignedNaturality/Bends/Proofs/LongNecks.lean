/-
Long necks of triples of families, as one relation.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CentredNecks

/-!
# Long necks

At almost every point a triple of families has long necks with the circles of a thin triple, whose
discs and triangles of low index are pairs.  For each two of the families, in any order, they are
short necks.

## Main definitions

* `RefinedNotions.SignedNaturality.IsLongNeck`: the model of a long neck.
* `RefinedNotions.SignedNaturality.orderedPath`: the path of two families, in any order.

## Main results

* `RefinedNotions.SignedNaturality.exists_finite_longNecks`: they exist off a finite set.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles FurtherProofs.FloerNaturality
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The path of the families `i` and `j`, in any order. -/
def orderedPath {n : ℕ} {D : MultiDiagram n} (J : Fin n → Fin n → D.PathOn) (i j : Fin n) :
    D.PathOn :=
  if i < j then J i j else fun s => J j i (1 - s)

variable {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)}

/-- The multi-diagram with the given data, paths and generators over those of `D` is the model of a
long neck with the circles of a thin triple, and its discs and triangles of low index are pairs. -/
inductive IsLongNeck (V : ∀ i j, Set (D.Generator i j)) (Δ : MultiAnalyticData D) :
    ∀ (_ : Fin 3 → Fin 3 → D.PathOn) (_ : D.FamilyOn) (δ : Fin 3 → Circle → AngleTorus)
      (W : MultiDiagram 3) (_ : MultiAnalyticData W) (_ : Fin 3 → Fin 3 → W.PathOn)
      (_ : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j), Prop
  /-- The models of the thin triple `T`. -/
  | mk {T : MarkedCircles} (hT : T.IsThinTriple) {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
      {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
      {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
      {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = Metric.ball 0 4}
      {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
      {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
      {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
      {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
      {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
      (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
      (hs : HasSplitTriangles S hc hdis K' Θ) (hρ : ρ < 2 * T.radius) :
      IsLongNeck V Δ J K T.circle (modelMultiDiagram D c hc hdis T.isTorusSystem) Δ' J'
        fun _ _ x _ hp => overGenerator hc hdis T.isTorusSystem x hp

/-- Long necks on equal multi-diagrams. -/
theorem IsLongNeck.of_eq {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
    {δ : Fin 3 → Circle → AngleTorus} {W W' : MultiDiagram 3} {Δ₁ : MultiAnalyticData W}
    {J₁ : Fin 3 → Fin 3 → W.PathOn}
    {o : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}
    (h : IsLongNeck V Δ J K δ W Δ₁ J₁ o) (e : W' = W) {Δ₁' : MultiAnalyticData W'}
    (hΔ : HEq Δ₁' Δ₁) {J₁' : Fin 3 → Fin 3 → W'.PathOn} (hJ : ∀ i j, HEq (J₁' i j) (J₁ i j))
    {o' : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W'.Generator i j}
    (ho : ∀ i j x p hp, HEq (o i j x p hp).1 (o' i j x p hp).1) :
    IsLongNeck V Δ J K δ W' Δ₁' J₁' o' := by
  subst e
  obtain rfl := eq_of_heq hΔ
  obtain rfl : J₁' = J₁ := funext fun i => funext fun j => eq_of_heq (hJ i j)
  obtain rfl : o' = o := funext fun i => funext fun j => funext fun x => funext fun p =>
    funext fun hp => Subtype.ext (eq_of_heq (ho i j x p hp)).symm
  exact h

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {P Q : D.PathOn}

/-- **Long necks off a finite set**: for all small sizes `b` they are short necks for two pairs of
the families in any order, with the circles of the torus carried to the coordinate circles. -/
theorem exists_finite_longNecks (hk : D.k = 1) {n : ℕ} (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hP : Δ.IsRegularPath 3 1 2 (by decide) P) (hQ : Δ.IsRegularPath 3 0 2 (by decide) Q) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ N : MultiPlace D,
      (N.pair (show (0 : Fin 3) ≠ 1 by decide)).IsQuiet (Δ.pairData 0 1 (by decide)) →
      N.coord.point 0 ∉ F → ∃ (T : MarkedCircles) (N₁ : MultiPlace D)
        (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn), T.IsThinTriple ∧
        (∃ r ∈ Ioc (0 : ℝ) 1, IsShrunkCoordinate N₁.coord N.coord r) ∧ J 1 2 = P ∧ J 0 2 = Q ∧
        ∀ Δ₂ : MultiAnalyticData D, IsSameOff Δ Δ₂ → ∀ (u v : Fin 2 → Fin 3) (huv : ∀ k, u k ≠ v k)
          (σ : Fin 2 → AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
          (hσ : ∀ k, ∀ y ∈ (torusCoordinates.coord 0).source, σ k y = y),
          (∀ k, σ k '' range torusLower = range (T.circle (u k))) →
          (∀ k, σ k '' range torusUpper = range (T.circle (v k))) →
          ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ C : ℝ≥0, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ l ≤ b,
            ∃ (c : BoundaryCoordinates D.Surface 1) (hc : IsShrunkCoordinate c N₁.coord l)
              (Δ' : MultiAnalyticData (N₁.model hc T.isTorusSystem))
              (J' : Fin 3 → Fin 3 → (N₁.model hc T.isTorusSystem).PathOn),
              (∀ k, ∃ A', IsShortNeck (N₁.pair (huv k)) hc (Δ₂.pairData _ _ (huv k))
                (orderedPath J (u k) (v k)) U C b (pulledStructure (σ k))
                (torusMarking (D := D.pair _ _ (huv k)) hc.target (hσ k)) A'
                (orderedPath J' (u k) (v k))) ∧
              (∀ i j (hij : i < j), (Δ'.pairData i j hij.ne).IsPath (J' i j)) ∧
              IsLongNeck V Δ₂ J K T.circle (N₁.model hc T.isTorusSystem) Δ' J' fun _ _ x _ hp =>
                overGenerator hc.target (disjoint_source_of_shrunk hc N₁.disjoint) T.isTorusSystem x
                  hp := by
  obtain ⟨F, hF, h⟩ := exists_finite_splitNecks hk hn hn' hP hQ
  refine ⟨F, hF, fun N hN hNF => ?_⟩
  obtain ⟨T, N₁, J, K, hT, hr, hJP, hJQ, hS⟩ := h N hN hNF
  refine ⟨T, N₁, J, K, hT, hr, hJP, hJQ, fun Δ₂ hΔ u v huv σ hσ hl hu => ?_⟩
  obtain ⟨S, hNS, B, C, O, hev⟩ := hS Δ₂ hΔ
  choose U hU C' hC' using fun k => exists_isShortNeck_of_isNeckTriple S hT.range_circle_subset
    (huv k) (hσ k) (hl k) (hu k) (N₁.pair (huv k)) hNS
  obtain ⟨ρ, hev⟩ := hev.exists
  refine ⟨U 0 ∩ U 1, inter_mem (hU 0) (hU 1), max (C' 0) (C' 1), ?_⟩
  have hlim : Tendsto (fun b : ℝ => √√b) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((Real.continuous_sqrt.comp Real.continuous_sqrt).tendsto' 0 0 (by simp)),
      eventually_mem_nhdsWithin.mono fun b hb => Real.sqrt_pos.2 (Real.sqrt_pos.2 hb)⟩
  filter_upwards [hlim.eventually hev, self_mem_nhdsWithin] with b
    ⟨hρ, χ, c, hc, hdis, β, Δ', J', K', Θ, hneck, hd, hsp⟩ hb
  have hb4 : √√b ^ 4 = b := by
    rw [show √√b ^ 4 = (√√b ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]
  have hs : IsShrunkCoordinate c N₁.coord (√√b ^ 20) := hNS ▸ hneck.shrunk
  refine ⟨√√b ^ 20, (pow_le_pow_of_le_one hneck.pos.le (hneck.lt_half.le.trans (by norm_num))
    (by norm_num : 4 ≤ 20)).trans hb4.le, c, hs, Δ', J', fun k => ?_, hneck.path,
    .mk hT hneck hd hsp hρ⟩
  obtain ⟨A, hA, hA'⟩ := hC' k B C O ρ _ χ c hc hdis β Δ' J' K' Θ hρ.le hneck hs
  rw [hb4] at hA hA'
  have hUk : U 0 ∩ U 1 ⊆ U k := by
    fin_cases k
    exacts [inter_subset_left, inter_subset_right]
  have hCk : C' k ≤ max (C' 0) (C' 1) := by
    fin_cases k
    exacts [le_max_left _ _, le_max_right _ _]
  have key {R R'} (H : IsShortNeck (N₁.pair (huv k)) hs (Δ₂.pairData _ _ (huv k)) R (U k) (C' k) b
      (pulledStructure (σ k)) (torusMarking (D := D.pair _ _ (huv k)) hs.target (hσ k)) A R') :
      IsShortNeck (N₁.pair (huv k)) hs (Δ₂.pairData _ _ (huv k)) R (U 0 ∩ U 1)
        (max (C' 0) (C' 1)) b (pulledStructure (σ k))
        (torusMarking (D := D.pair _ _ (huv k)) hs.target (hσ k)) A R' :=
    { H.mono hUk with toIsNeckData := H.toIsNeckData.mono hCk }
  refine ⟨A, ?_⟩
  unfold orderedPath
  rcases (huv k).lt_or_gt with h | h
  · rw [if_pos h, if_pos h]
    exact key (hA h)
  · rw [if_neg h.not_gt, if_neg h.not_gt]
    exact key (hA' h)

end RefinedNotions.SignedNaturality
