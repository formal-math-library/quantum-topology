/-
Positive operators on space-time, in the charts of a manifold.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Surgery.Harnack.Invariance
import Canon.Lemmas.Riemannian.Surgery.Harnack.Touching

/-!
# Positivity of the Harnack tensor on a manifold

* `TensorCalc.IsPosOperator`: a positive curvature operator, with
  `eventually_isPosOperator` and `isNonnegOperator_of_tendsto`.
* `Riemannian.Coord.harnackAdd`: the Harnack tensor plus a multiple of `k ∧ k`.
* `Riemannian.Global.harnackAdd`: the same in the preferred chart of a point, with
  `Global.isPosOperator_harnackAdd_iff` for any other chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace TensorCalc

variable {κ : Type*} [Fintype κ]

/-- A positive curvature operator. -/
structure IsPosOperator (T : κ → κ → κ → κ → ℝ) : Prop extends IsOperator T where
  pos : ∀ U : κ → κ → ℝ, (∀ b c, U b c = -U c b) → (¬∀ b c, U b c = 0) → 0 < quadForm T U

theorem IsPosOperator.isNonnegOperator {T : κ → κ → κ → κ → ℝ} (hT : IsPosOperator T) :
    IsNonnegOperator T where
  toIsOperator := hT.toIsOperator
  nonneg U hU := by
    by_cases h : ∀ b c, U b c = 0
    · simp [quadForm, h]
    · exact (hT.pos U hU h).le

/-- A nonnegative operator that is not positive has a null matrix. -/
theorem IsNonnegOperator.exists_null {T : κ → κ → κ → κ → ℝ} (hT : IsNonnegOperator T)
    (h : ¬IsPosOperator T) : ∃ U : κ → κ → ℝ, (∀ b c, U b c = -U c b) ∧ (¬∀ b c, U b c = 0) ∧
      quadForm T U = 0 := by
  by_contra hc
  push Not at hc
  exact h ⟨hT.toIsOperator, fun U hU hne => lt_of_le_of_ne (hT.nonneg U hU) fun e =>
    hc U hU (by simpa [not_forall] using hne) e.symm⟩

theorem quadForm_smul_matrix (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) (r : ℝ) :
    quadForm T (fun b c => r * U b c) = r ^ 2 * quadForm T U := by
  simp only [quadForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Positivity is an open condition. -/
theorem eventually_isPosOperator {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    {F : X → κ → κ → κ → κ → ℝ} (hF : ∀ b c p q, ContinuousOn (fun z => F z b c p q) S)
    (hop : ∀ z ∈ S, IsOperator (F z)) (hx : x ∈ S) (hpos : IsPosOperator (F x)) :
    ∀ᶠ z in 𝓝[S] x, IsPosOperator (F z) := by
  let K : Set (κ → κ → ℝ) :=
    {U | (∀ b c, U b c = -U c b) ∧ ∑ b, ∑ c, U b c ^ 2 = 1}
  have hKc : IsClosed K := by
    have h1 : IsClosed {U : κ → κ → ℝ | ∀ b c, U b c = -U c b} := by
      rw [show {U : κ → κ → ℝ | ∀ b c, U b c = -U c b} = ⋂ b, ⋂ c, {U | U b c = -U c b} by
        ext; simp]
      exact isClosed_iInter fun b => isClosed_iInter fun c =>
        isClosed_eq (by fun_prop) (by fun_prop)
    exact h1.inter (isClosed_eq (by fun_prop) continuous_const)
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hKc fun U hU b _ c _ => ?_
    have h1 : U b c ^ 2 ≤ 1 := by
      rw [← hU.2]
      exact le_trans (Finset.single_le_sum (f := fun c => U b c ^ 2) (fun c _ => sq_nonneg _)
        (Finset.mem_univ c)) (Finset.single_le_sum (f := fun b => ∑ c, U b c ^ 2)
          (fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ b))
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h1))
  have hev : ∀ᶠ z in 𝓝[S] x, ∀ U ∈ K, 0 < quadForm (F z) U := by
    rw [eventually_nhdsWithin_iff]
    suffices h : ∀ᶠ z in 𝓝 x, ∀ U ∈ K, z ∈ S → 0 < quadForm (F z) U from
      h.mono fun z hz hzS U hU => hz U hU hzS
    refine hK.eventually_forall_of_forall_eventually fun U hU => ?_
    have hne : ¬∀ b c, U b c = 0 := fun h => by simpa [h] using hU.2
    have hc : ContinuousWithinAt (fun z : X × (κ → κ → ℝ) => quadForm (F z.1) z.2)
        (S ×ˢ univ) (x, U) := by
      refine ContinuousOn.continuousWithinAt ?_ ⟨hx, mem_univ _⟩
      simp only [quadForm]
      exact continuousOn_finsetSum _ fun b _ => continuousOn_finsetSum _ fun c _ =>
        continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
          (((hF b c p q).comp continuousOn_fst fun z hz => hz.1).mul
            ((continuous_apply c).comp ((continuous_apply b).comp continuous_snd)).continuousOn).mul
              ((continuous_apply p).comp ((continuous_apply q).comp continuous_snd)).continuousOn
    have h := hc.eventually (lt_mem_nhds (hpos.pos U hU.1 hne))
    exact (eventually_nhdsWithin_iff.1 h).mono fun z hz hzS => hz ⟨hzS, mem_univ _⟩
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hzS
  refine ⟨hop z hzS, fun U hU hne => ?_⟩
  set N := ∑ b, ∑ c, U b c ^ 2
  have hN : 0 < N := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
      fun h => hne fun b c => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg (U b c)).1 h.symm b (Finset.mem_univ b)
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (U b c)).1 h1 c (Finset.mem_univ c))
  have h := hz (fun b c => (√N)⁻¹ * U b c) ⟨fun b c => by simp only; rw [hU b c]; ring, by
    simp only [mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt hN.le]
    exact inv_mul_cancel₀ hN.ne'⟩
  rw [quadForm_smul_matrix] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

/-- Nonnegativity passes to limits. -/
theorem isNonnegOperator_of_tendsto {X : Type*} {l : Filter X} [l.NeBot]
    {F : X → κ → κ → κ → κ → ℝ} {T : κ → κ → κ → κ → ℝ}
    (hF : ∀ b c p q, Tendsto (fun z => F z b c p q) l (𝓝 (T b c p q))) (hop : IsOperator T)
    (h : ∀ᶠ z in l, IsNonnegOperator (F z)) : IsNonnegOperator T where
  toIsOperator := hop
  nonneg U hU := by
    refine ge_of_tendsto (b := (0 : ℝ)) (f := fun z => quadForm (F z) U) ?_
      (h.mono fun z hz => hz.nonneg U hU)
    exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun c _ => tendsto_finsetSum _
      fun p _ => tendsto_finsetSum _ fun q _ => ((hF b c p q).mul_const _).mul_const _

theorem IsOperator.pullQuad {T : κ → κ → κ → κ → ℝ} (hT : IsOperator T) (J : κ → κ → ℝ) :
    IsOperator (pullQuad J T) where
  antisymm i j k l := by
    simp only [TensorCalc.pullQuad, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hT.antisymm b a]; ring
  antisymm_right i j k l := by
    simp only [TensorCalc.pullQuad, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [hT.antisymm_right a b d c]; ring
  pair i j k l := by
    simp only [TensorCalc.pullQuad]
    refine ((Finset.sum_congr rfl fun a _ => (Finset.sum_comm).trans
      (Finset.sum_congr rfl fun c _ => Finset.sum_comm)).trans <| Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hT.pair a b c d]; ring

variable [DecidableEq κ] {T T' : κ → κ → κ → κ → ℝ} {J K : κ → κ → ℝ}

/-- Positivity does not depend on the basis. -/
theorem isPosOperator_iff_of_pullback (h : ∀ b c p q, T b c p q = pullQuad J T' b c p q)
    (hT : IsOperator T) (hT' : IsOperator T')
    (hJK : ∀ a c, ∑ b, J a b * K b c = if a = c then 1 else 0) :
    (IsPosOperator T ↔ IsPosOperator T') ∧ (IsNonnegOperator T ↔ IsNonnegOperator T') := by
  have e : ∀ U, quadForm T U = quadForm T' (pushMat J U) := fun U => by
    rw [← quadForm_pullQuad]
    simp only [quadForm, h]
  have hKJ : ∀ a c, ∑ b, K a b * J b c = if a = c then 1 else 0 := by
    have h1 : Matrix.of J * Matrix.of K = 1 := by
      ext a c
      simp [Matrix.mul_apply, hJK, Matrix.one_apply]
    have h2 := mul_eq_one_comm.1 h1
    intro a c
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h2 a) c
  have hinj : ∀ U, (∀ b c, pushMat J U b c = 0) → ∀ b c, U b c = 0 := fun U hz => by
    intro a c
    calc U a c = ∑ x : κ × κ, (if a = x.1 then 1 else 0) * (if c = x.2 then 1 else 0) * U x.1 x.2 := by
          simp [Fintype.sum_prod_type]
      _ = ∑ x : κ × κ, ∑ y : κ × κ, K a y.1 * K c y.2 * (J y.1 x.1 * J y.2 x.2 * U x.1 x.2) := by
          simp only [← hKJ, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c' _ =>
            Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
              ring)
      _ = ∑ y : κ × κ, K a y.1 * K c y.2 *
            ∑ x : κ × κ, J y.1 x.1 * J y.2 x.2 * U x.1 x.2 := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = 0 := by
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
            mul_eq_zero_of_right _ (hz i j)
  constructor <;> constructor
  · intro hp
    refine ⟨hT', fun V hV hne => ?_⟩
    obtain ⟨U, hU, rfl⟩ := exists_pushMat_eq hJK hV
    rw [← e]
    exact hp.pos U hU fun hz => hne fun b c => by simp [pushMat, hz]
  · intro hp
    exact ⟨hT, fun U hU hne => e U ▸ hp.pos _ (pushMat_antisymm J hU) fun hz => hne (hinj U hz)⟩
  · intro hp
    refine ⟨hT', fun V hV => ?_⟩
    obtain ⟨U, hU, rfl⟩ := exists_pushMat_eq hJK hV
    rw [← e]
    exact hp.nonneg U hU
  · intro hp
    exact ⟨hT, fun U hU => e U ▸ hp.nonneg _ (pushMat_antisymm J hU)⟩

end TensorCalc

open TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {V : Set (Space n)}
  {t : ℝ} {y : Space n}

/-- The Harnack tensor plus `r (k ∧ k)`. -/
noncomputable def harnackAdd (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ) (r : ℝ)
    (t : ℝ) (y : Space n) (b c p q : Option (Fin n)) : ℝ :=
  harnack G I t y b c p q + r * wedge (spaceTimeForm (G t) y) (spaceTimeForm (G t) y) b c p q

theorem spaceTimeForm_symm {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} (hg : IsMetricOn g V)
    (y : Space n) (a b : Option (Fin n)) : spaceTimeForm g y a b = spaceTimeForm g y b a := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [spaceTimeForm]
  exact gram_symm hg y a b

theorem isPosOperator_wedge_spaceTimeForm {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hg : IsMetricOn g V) (hy : y ∈ V) :
    IsPosOperator (wedge (spaceTimeForm g y) (spaceTimeForm g y)) := by
  have hk : IsGram (spaceTimeForm g y) := isGram_option
    (isGram_of_posSemidef (G := fun i j => gram g y i j) (posDef_gram hg hy).posSemidef) zero_le_one
    (fun _ _ => rfl) rfl (fun _ => rfl) fun _ => rfl
  refine ⟨isOperator_wedge (spaceTimeForm_symm hg y), fun U hU hne => ?_⟩
  rw [quadForm_wedge hU]
  refine mul_pos two_pos ((pairForm_nonneg hk hk).lt_of_ne fun h => hne ?_)
  let ki : Option (Fin n) → Option (Fin n) → ℝ := fun i j => match i, j with
    | some i, some j => ginv g i j y
    | none, none => 1
    | _, _ => 0
  refine eq_zero_of_pairForm_eq_zero hk (kinv := ki) ?_ h.symm
  rintro (_ | a) (_ | c) <;> simp [Fintype.sum_option, ki, spaceTimeForm]
  calc _ = ∑ b, gram g y c b * ginv g b a y := Finset.sum_congr rfl fun b _ => by
        rw [ginv_symm hg y b a, gram_symm hg y c b, mul_comm]
    _ = _ := by rw [sum_gram_mul_ginv hg hy]; simp [eq_comm]

variable (hG : IsFlowOn G I V) (hI : I.OrdConnected) (hI' : I.Nontrivial)

include hG hI hI' in
theorem contDiffOn_harnack (b c p q : Option (Fin n)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space n => harnack G I z.1 z.2 b c p q) (I ×ˢ V) :=
  let α : FlowData n := ⟨G, I, V, hI, hI', hG⟩
  (contDiffOn_extendZero (α.leviCivita.harnackTensor α.timeDeriv α.time b c p q)).congr fun z hz =>
    ((extendZero_of_mem _ hz).trans (α.evalAt_harnackTensor ⟨z, hz⟩ b c p q)).symm

include hG hI hI' in
theorem contDiffOn_spaceTimeForm (a b : Option (Fin n)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space n => spaceTimeForm (G z.1) z.2 a b) (I ×ˢ V) := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [spaceTimeForm]
  iterate 3 exact contDiffOn_const
  exact (hG.isMetricFamilyOn hI hI').contDiffOn_gram a b

include hG hI hI' in
theorem isOperator_harnack (ht : t ∈ I) (hy : y ∈ V) : IsOperator (harnack G I t y) := by
  let α : FlowData n := ⟨G, I, V, hI, hI', hG⟩
  have e : harnack G I t y = fun b c p q =>
      evalAt (⟨(t, y), ht, hy⟩ : α.dom) (α.leviCivita.harnackTensor α.timeDeriv α.time b c p q) :=
    funext fun b => funext fun c => funext fun p => funext fun q =>
      (α.evalAt_harnackTensor ⟨(t, y), ht, hy⟩ b c p q).symm
  rw [e]
  exact ⟨fun i j k l => by rw [LeviCivita.harnackTensor_antisymm, map_neg],
    fun i j k l => by rw [LeviCivita.harnackTensor_antisymm_right, map_neg],
    fun i j k l => by rw [LeviCivita.harnackTensor_pair]⟩

include hG hI hI' in
theorem isOperator_harnackAdd (ht : t ∈ I) (hy : y ∈ V) (r : ℝ) :
    IsOperator (harnackAdd G I r t y) :=
  (isOperator_harnack hG hI hI' ht hy).add
    ((isOperator_wedge (spaceTimeForm_symm (hG.isMetricOn t) y)).smul r)

include hG hI hI' in
theorem continuousOn_harnackAdd {μ : ℝ → Space n → ℝ}
    (hμ : ContinuousOn (fun z : ℝ × Space n => μ z.1 z.2) (I ×ˢ V)) (b c p q : Option (Fin n)) :
    ContinuousOn (fun z : ℝ × Space n => harnackAdd G I (μ z.1 z.2) z.1 z.2 b c p q) (I ×ˢ V) :=
  (contDiffOn_harnack hG hI hI' b c p q).continuousOn.add (hμ.mul
    (((contDiffOn_spaceTimeForm hG hI hI' b q).continuousOn.mul
      (contDiffOn_spaceTimeForm hG hI hI' c p).continuousOn).sub
      ((contDiffOn_spaceTimeForm hG hI hI' b p).continuousOn.mul
        (contDiffOn_spaceTimeForm hG hI hI' c q).continuousOn)))

/-- Only the set of times near a time matters. -/
theorem harnackAdd_congr_set {J : Set ℝ} (h : J =ᶠ[𝓝 t] I) (r : ℝ) (y : Space n) :
    harnackAdd G J r t y = harnackAdd G I r t y := by
  funext b c p q
  have e : ∀ i j, harnackTimeBlock G J t i j y = harnackTimeBlock G I t i j y := fun i j => by
    rw [harnackTimeBlock, harnackTimeBlock, derivWithin_congr_set h]
  simp only [harnackAdd]
  congr 1
  rcases b with _ | b <;> rcases c with _ | c <;> rcases p with _ | p <;> rcases q with _ | q <;>
    simp only [harnack, e]

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {I : Set ℝ} {t r : ℝ} {x : M}

/-- The Harnack tensor plus `r (k ∧ k)` in the preferred chart at a point. -/
noncomputable def harnackAdd (g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (I : Set ℝ) (r t : ℝ) (x : M) :
    Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ :=
  Coord.harnackAdd (fun s => chartG (g s) x) I r t (chartPt x)

/-- The Harnack tensor in the preferred chart is pulled back from any chart of the atlas by an
invertible matrix, whatever the multiple of `k ∧ k`. -/
theorem exists_harnackAdd_eq_pullQuad (hg : IsRicciFlowOn g I)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) (ht : t ∈ I) :
    ∃ J K : Option (Fin n) → Option (Fin n) → ℝ,
      (∀ a c, ∑ b, J a b * K b c = if a = c then 1 else 0) ∧ ∀ r b c p q,
        harnackAdd g I r t x b c p q =
          pullQuad J (Coord.harnackAdd (fun s => chartMetric (g s).inner e) I r t (e x)) b c p q := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  obtain ⟨hm, hm', hy, h0, hτ, -⟩ := transition_data (g t) he hx
  have hp : ∀ s ∈ I, PullsBackNear (chartG (g s) x) (chartMetric (g s).inner e) (e ∘ c.symm)
      (chartPt x) := fun s _ => (transition_data (g s) he hx).2.2.2.2.2
  have hG : Coord.IsFlowOn (fun s => chartG (g s) x) I c.target := hg.isFlowOn_chart hc
  have hG' := hg.isFlowOn_chart he
  have hy' : (e ∘ c.symm) (chartPt x) ∈ e.target := h0 ▸ e.map_source hx
  obtain ⟨K, hK⟩ := Coord.exists_inverse_spaceTimeJac hm hy (hp t ht)
  refine ⟨Coord.spaceTimeJac (e ∘ c.symm) (chartPt x), K, hK, fun r b c' p q => ?_⟩
  rw [← h0]
  show Coord.harnackAdd (fun s => chartG (g s) x) I r t (chartPt x) b c' p q = _
  rw [Coord.harnackAdd, Coord.harnack_pullback hG hG' hg.ordConnected hg.nontrivial ht hy hy'
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp,
    wedge_pullback (Coord.spaceTimeJac (e ∘ c.symm) (chartPt x))
      (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
      (Coord.spaceTimeForm (chartMetric (g t).inner e) ((e ∘ c.symm) (chartPt x)))
      fun b c => Coord.spaceTimeForm_pullback (hp t ht) b c]
  simp only [pullQuad, Coord.harnackAdd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **Positivity and nonnegativity may be tested in any chart of the atlas.** -/
theorem isPosOperator_harnackAdd_iff (hg : IsRicciFlowOn g I)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) (ht : t ∈ I) :
    (IsPosOperator (harnackAdd g I r t x) ↔
        IsPosOperator (Coord.harnackAdd (fun s => chartMetric (g s).inner e) I r t (e x))) ∧
      (IsNonnegOperator (harnackAdd g I r t x) ↔
        IsNonnegOperator (Coord.harnackAdd (fun s => chartMetric (g s).inner e) I r t (e x))) :=
  let ⟨_, _, hK, h⟩ := exists_harnackAdd_eq_pullQuad hg he hx ht
  isPosOperator_iff_of_pullback (h r)
    (Coord.isOperator_harnackAdd (hg.isFlowOn_chart (chart_mem_atlas _ x)) hg.ordConnected
      hg.nontrivial ht (chartPt_mem x) r)
    (Coord.isOperator_harnackAdd (hg.isFlowOn_chart he) hg.ordConnected hg.nontrivial ht
      (e.map_source hx) r) hK

end Global

end Riemannian
