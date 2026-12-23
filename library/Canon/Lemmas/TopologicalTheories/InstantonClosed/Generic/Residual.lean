/-
Perturbations with regular trajectories are generic.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FiniteSard
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.GDelta.Basic

/-!
# Regular parameters form a residual set

Let the solutions over an open set `G` of a Banach space of parameters be covered by countably
many pieces which are sequentially compact, after a map `cls` to a space of classes, over
convergent parameters, and let every solution in a piece have a local model: a smooth equation
`F = 0` between Banach spaces, Fredholm in the unknown and with dense range together with the
directions of perturbation, whose zeros see the nearby solutions in the piece and their
regularity.  Then the parameters in `G` at which all solutions in all pieces are regular form a
residual set.  For perturbations of the Chern-Simons functional this gives an admissible one.

## Main results

* `FarTopology.InstantonClosed.eventually_residual_regular`: the residual set.
* `FarTopology.InstantonClosed.exists_isAdmissible_of_pieces`: an admissible perturbation exists.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped ContDiff Manifold

noncomputable section

namespace FarTopology.InstantonClosed

section Abstract

variable {E S X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- Near the solution `u` at the parameter `p` the piece is seen by a smooth equation which is
Fredholm in the unknown and has dense range together with the directions: nearby solutions are
zeros nearby and are regular where the equation is, and they all are if `u` is. -/
def HasRegularityModel (piece : E → Set S) (Reg : E → S → Prop) (cls : S → X) (dirs : Set E)
    (p : E) (u : S) : Prop :=
  ∃ (W L : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
    (_ : NormedAddCommGroup L) (_ : NormedSpace ℝ L) (_ : CompleteSpace L)
    (U : Set (E × W)) (F : E × W → L) (w : W),
    IsOpen U ∧ (p, w) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ F (p, w) = 0 ∧
    FiniteDimensional ℝ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).ker ∧
    IsClosed (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range : Set L) ∧
    FiniteDimensional ℝ
      (L ⧸ ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range) ∧
    (((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inr ℝ E W)).range ⊔
      (Submodule.span ℝ dirs).map ((fderiv ℝ F (p, w)).comp (ContinuousLinearMap.inl ℝ E W) :
        E →ₗ[ℝ] L)).topologicalClosure = ⊤ ∧
    (Reg p u → ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N → Reg q v) ∧
    ∀ O ∈ 𝓝 (p, w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N →
      ∃ w', (q, w') ∈ O ∧ F (q, w') = 0 ∧
        (Function.Surjective ((fderiv ℝ F (q, w')).comp (ContinuousLinearMap.inr ℝ E W)) →
          Reg q v)

variable [CompleteSpace E] [SecondCountableTopology X] [RegularSpace X] [T0Space X]
  {Reg : E → S → Prop} {cls : S → X} {dirs : Set E} {G : Set E}

omit [CompleteSpace E] in
/-- **Regular parameters are residual.**  Countably many pieces which are sequentially compact
over convergent parameters in the open set `G`, with a regularity model at each solution, give a
residual set of parameters in `G` at which every solution in every piece is regular. -/
theorem eventually_residual_regular (hG : IsOpen G) (pieces : ℕ → E → Set S)
    (hcpt : ∀ k (q : ℕ → E), (∀ n, q n ∈ G) → ∀ p ∈ G, Tendsto q atTop (𝓝 p) →
      ∀ v : ℕ → S, (∀ n, v n ∈ pieces k (q n)) → ∃ (φ : ℕ → ℕ) (v₀ : S), StrictMono φ ∧
        v₀ ∈ pieces k p ∧ Tendsto (fun n => cls (v (φ n))) atTop (𝓝 (cls v₀)))
    (hmodel : ∀ k, ∀ p ∈ G, ∀ u ∈ pieces k p,
      HasRegularityModel (pieces k) Reg cls dirs p u) :
    ∀ᶠ p : G in residual G, ∀ k, ∀ u ∈ pieces k p.1, Reg p.1 u := by
  classical
  rw [eventually_countable_forall]
  intro k
  set piece : G → Set X := fun p => cls '' pieces k p.1
  set good : G → X → Prop := fun p x => ∀ v ∈ pieces k p.1, cls v = x → Reg p.1 v
  have hseq : FloerAnalysis.TR.IsSeqCompactFamily piece := by
    intro q p hq x hx
    choose v hv hvx using hx
    obtain ⟨φ, v₀, hφ, hv₀, hlim⟩ := hcpt k (fun n => (q n).1) (fun n => (q n).2) p.1 p.2
      ((continuous_subtype_val.tendsto p).comp hq) v hv
    refine ⟨φ, cls v₀, hφ, ⟨v₀, hv₀, rfl⟩, hlim.congr fun n => ?_⟩
    exact hvx (φ n)
  have hopen : FloerAnalysis.TR.IsRegularityOpen piece good := by
    rintro q p hq x _ - ⟨u, hu, rfl⟩ hlim hreg
    obtain ⟨W, L, _, _, _, _, _, _, U, F, w, -, -, -, -, -, -, -, -, hstable, -⟩ :=
      hmodel k p.1 p.2 u hu
    obtain ⟨N, hN, hq'⟩ := hstable (hreg u hu rfl)
    filter_upwards [((continuous_subtype_val.tendsto p).comp hq).eventually hq',
      hlim.eventually hN] with n h1 h2 v hv hvx
    exact h1 v hv (hvx ▸ h2)
  let family : G → ∀ {m : ℕ}, (Fin m → E) → EuclideanSpace ℝ (Fin m) → G :=
    fun p {_} y c => if h : p.1 + directionMap y c ∈ G then ⟨_, h⟩ else p
  have hval : ∀ (p : G) {m : ℕ} (y : Fin m → E),
      ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)),
        (family p y c).1 = p.1 + directionMap y c := fun p m y => by
    have hc : Continuous fun c => p.1 + directionMap y c :=
      continuous_const.add (directionMap y).continuous
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (hG.mem_nhds (show p.1 + directionMap y 0 ∈ G by simp))] with c hc'
    simp only [family]
    rw [dif_pos (show p.1 + directionMap y c ∈ G from hc')]
  have hzero : ∀ (p : G) {m : ℕ} (y : Fin m → E), family p y 0 = p := fun p m y =>
    Subtype.ext ((hval p y).self_of_nhds.trans (by simp))
  have hcont : ∀ (p : G) {m : ℕ} (y : Fin m → E), ContinuousAt (family p y) 0 := fun p m y =>
    Topology.IsInducing.subtypeVal.continuousAt_iff.2
      ((continuous_const.add (directionMap y).continuous).continuousAt.congr (by
        filter_upwards [hval p y] with c hc using hc.symm))
  have hpert : ∀ p, ∀ x ∈ piece p, ∃ Ys : Finset E, ∃ N ∈ 𝓝 x, ∀ {m : ℕ} (y : Fin m → E),
      ↑Ys ⊆ range y → ∀ z ∈ piece p ∩ N,
        FloerAnalysis.TR.IsNullSingularAt piece good (family p y) z := by
    rintro p _ ⟨u, hu, rfl⟩
    obtain ⟨W, L, _, _, _, _, _, _, U, F, w, hU, hw, hF, h0, hker, hcl, hcok, hdense, -,
      hsec⟩ := hmodel k p.1 p.2 u hu
    obtain ⟨Y, -, O, hO, -, hnull⟩ := exists_nhds_null_singular hU hF hw hcl h0 hdense
    obtain ⟨N, hN, hq⟩ := hsec O hO
    refine ⟨Y, interior N, interior_mem_nhds.2 hN, fun {m} y hy z hz =>
      ⟨interior N, isOpen_interior.mem_nhds hz.2, ?_⟩⟩
    obtain ⟨δ, hδ, hvol⟩ := hnull y hy
    have hc : Tendsto (fun c => p.1 + directionMap y c) (𝓝 0) (𝓝 p.1) := by
      simpa using ((directionMap y).continuous.const_add p.1).tendsto
        (0 : EuclideanSpace ℝ (Fin m))
    obtain ⟨δ', hδ', hball⟩ :=
      Metric.eventually_nhds_iff.1 ((hval p y).and (hc.eventually hq))
    refine ⟨min δ δ', lt_min hδ hδ', MeasureTheory.measure_mono_null ?_ hvol⟩
    rintro c ⟨hcn, x, ⟨-, hx⟩, hbad⟩
    obtain ⟨hce, hcq⟩ := hball (show dist c 0 < δ' by
      simpa using hcn.trans_le (min_le_right _ _))
    simp only [good, hce, not_forall] at hbad
    obtain ⟨v, hv, hvx, hnreg⟩ := hbad
    obtain ⟨w', hmem, hzero', himp⟩ := hcq v hv (hvx ▸ interior_subset hx)
    exact ⟨hcn.trans_le (min_le_left _ _), w', hmem, hzero', fun h => hnreg (himp h)⟩
  filter_upwards [residual_of_dense_open
    (FloerAnalysis.TR.isOpen_setOf_forall_regular hseq hopen)
    (FloerAnalysis.TR.dense_setOf_forall_regular hseq family hzero hcont hpert)] with p hp u hu
  exact hp (cls u) ⟨u, hu, rfl⟩ u hu rfl

/-- Some parameter in a nonempty open set is regular in all pieces. -/
theorem exists_mem_regular (hG : IsOpen G) (hne : G.Nonempty) (pieces : ℕ → E → Set S)
    (hcpt : ∀ k (q : ℕ → E), (∀ n, q n ∈ G) → ∀ p ∈ G, Tendsto q atTop (𝓝 p) →
      ∀ v : ℕ → S, (∀ n, v n ∈ pieces k (q n)) → ∃ (φ : ℕ → ℕ) (v₀ : S), StrictMono φ ∧
        v₀ ∈ pieces k p ∧ Tendsto (fun n => cls (v (φ n))) atTop (𝓝 (cls v₀)))
    (hmodel : ∀ k, ∀ p ∈ G, ∀ u ∈ pieces k p,
      HasRegularityModel (pieces k) Reg cls dirs p u) :
    ∃ p ∈ G, ∀ k, ∀ u ∈ pieces k p, Reg p u := by
  have := hG.baireSpace
  have := hne.to_subtype
  obtain ⟨p, hp⟩ :=
    (dense_of_mem_residual (eventually_residual_regular hG pieces hcpt hmodel)).nonempty
  exact ⟨p.1, p.2, hp⟩

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **An admissible perturbation exists**, given an open set `G` of perturbations that has zero in
its closure and whose critical points are non-degenerate, and countably many pieces of paths
which, over the small perturbations in `G`, are compact on classes, have regularity models and
decide the regularity of every trajectory. -/
theorem exists_isAdmissible_of_pieces [T2Space M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationFamily e)
    {G : Set P.Element} (hG : IsOpen G) (hG0 : (0 : P.Element) ∈ closure G)
    (hnd : ∀ π ∈ G, IsSmall P π → ∀ A ∈ criticalSet P π, IsNondegenerate P π A)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X] [T0Space X]
    (cls : (ℝ → Form M) → X) (pieces : ℕ → P.Element → Set (ℝ → Form M))
    (dirs : Set P.Element)
    (hcover : ∀ π ∈ G, IsSmall P π → ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P π, ∀ A,
      IsFlowLine P π α β A →
        IsRegular P π A ∨ ∃ k, ∃ B ∈ pieces k π, IsRegular P π B → IsRegular P π A)
    (hcpt : ∀ k (q : ℕ → P.Element), (∀ n, q n ∈ G ∧ IsSmall P (q n)) → ∀ π ∈ G, IsSmall P π →
      Tendsto q atTop (𝓝 π) → ∀ B : ℕ → ℝ → Form M, (∀ n, B n ∈ pieces k (q n)) →
        ∃ (φ : ℕ → ℕ) (B₀ : ℝ → Form M), StrictMono φ ∧ B₀ ∈ pieces k π ∧
          Tendsto (fun n => cls (B (φ n))) atTop (𝓝 (cls B₀)))
    (hmodel : ∀ k, ∀ π ∈ G, IsSmall P π → ∀ B ∈ pieces k π,
      HasRegularityModel (pieces k) (IsRegular P) cls dirs π B) :
    ∃ π : P.Element, IsAdmissible P π := by
  have := P.completeSpace_element
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨r, hr, hsmall⟩ := exists_pos_isSmall hM (P := P)
  have hball : ∀ π ∈ Metric.ball (0 : P.Element) r, IsSmall P π := fun π hπ =>
    hsmall π (mem_ball_zero_iff.1 hπ)
  have hne : (Metric.ball (0 : P.Element) r ∩ G).Nonempty :=
    mem_closure_iff.1 hG0 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  obtain ⟨π, ⟨hπr, hπG⟩, hπ⟩ := exists_mem_regular
    (Reg := IsRegular P) (cls := cls) (dirs := dirs) (Metric.isOpen_ball.inter hG) hne pieces
    (fun k q hq π hπ hlim B hB => hcpt k q (fun n => ⟨(hq n).2, hball _ (hq n).1⟩) π hπ.2
      (hball π hπ.1) hlim B hB)
    (fun k π hπ B hB => hmodel k π hπ.2 (hball π hπ.1) B hB)
  refine ⟨π, hball π hπr, hnd π hπG (hball π hπr), fun α hα β hβ A hA => ?_⟩
  obtain hreg | ⟨k, B, hB, hBA⟩ := hcover π hπG (hball π hπr) α hα β hβ A hA
  · exact hreg
  · exact hBA (hπ k B hB)

end FarTopology.InstantonClosed
