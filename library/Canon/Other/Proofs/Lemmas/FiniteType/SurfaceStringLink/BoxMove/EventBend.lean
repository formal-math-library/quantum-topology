import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventExtend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Parameters

/-!
# A bar bent to the side of a component it meets

On either side of a transverse meeting a move in a thin box is isotopic to one in a thin box about
the bar at the time of the meeting, bent to one side of the component, the sides being opposite.

## Main definitions

* `Canon.SlabTangle.barBend`: the bend of the bar by a profile;
* `Canon.SlabTangle.Transfers`: moves in thin boxes of one chart are isotopic to moves in those of
  another;
* `Canon.SlabTangle.BarFamily.along`: a motion of a bar read along other times and charts.

## Main results

* `Canon.SlabTangle.BarFamily.transfers`
* `Canon.SlabTangle.BarFamily.exists_bent_transfers`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- The bend of the bar by the profile `P`. -/
def barBend (P : ℝ → ℝ) : V → V := barShift (fun _ _ => 0) fun x _ => P x

theorem barBend_apply (P : ℝ → ℝ) (x : V) : barBend P x = !₂[x 0, x 1 + P (x 0), x 2] := by
  ext i
  fin_cases i <;> simp [barBend, barShift]

theorem contDiff_barBend {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (barBend P) :=
  contDiff_barShift contDiff_const (hP.comp contDiff_fst)

/-- A bend that vanishes far out keeps an embedding positive. -/
theorem isPositiveEmbedding_comp_barBend {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hP0 : ∀ᶠ x in atTop, P x = 0) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ barBend P) := by
  obtain ⟨hi, hd⟩ := barShift_injective (A := fun _ _ => (0 : ℝ)) (B := fun x _ => P x)
    contDiff_const (hP.comp contDiff_fst) fun z x => by simp
  obtain ⟨R, hR⟩ := eventually_atTop.1 hP0
  refine isPositiveEmbedding_comp_of_eq_self he (contDiff_barBend hP) hi hd
    (y₀ := !₂[R + 1, 0, 0]) (Filter.eventually_of_mem ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun v : V => v 0)).mem_nhds
        (show R < (!₂[R + 1, 0, 0] : V) 0 by simp)) fun v hv => ?_)
  simp only [barBend, id]
  exact barShift_of_eq_zero rfl (hR _ (le_of_lt hv))

/-- Moves with the insertion `X` in thin boxes of the chart `e` on `γ` are isotopic to moves with
it in those of the chart `e'` on `γ'`. -/
def Transfers (obst : Finset (Fin (N + 2))) (X : Fin (N + 2) → Set V) (e : V → V)
    (γ : SlabTangle n h) (e' : V → V) (γ' : SlabTangle n h) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, IsInserted (e ∘ barShrink δ) obst X γ x →
    ∃ y, IsInserted (e' ∘ barShrink δ) obst X γ' y ∧ x.IsIsotopic y

theorem Transfers.trans {obst : Finset (Fin (N + 2))} {X : Fin (N + 2) → Set V}
    {e e' e'' : V → V} {γ γ' γ'' : SlabTangle n h} (h₁ : Transfers obst X e γ e' γ')
    (h₂ : Transfers obst X e' γ' e'' γ'') : Transfers obst X e γ e'' γ'' := by
  filter_upwards [h₁, h₂] with δ h₁ h₂ x hx
  obtain ⟨y, hy, hxy⟩ := h₁ x hx
  obtain ⟨z, hz, hyz⟩ := h₂ y hy
  exact ⟨z, hz, .trans _ _ _ hxy hyz⟩

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d)

/-- While a bar has no meetings the moves with one insertion transfer along it. -/
theorem transfers {g : BraidGroup (N + 2)} (hg : BraidGroup.toPerm g = 1)
    {X : Fin (N + 2) → Set V} (hX : IsInsertion d.obstacles g X) {a b : ℝ}
    (hm : ∀ q ∈ F.meetings, q.1 ∉ uIcc a b) :
    Transfers d.obstacles X (F.chart a) (F.tangle a) (F.chart b) (F.tangle b) := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hm
    filter_upwards [F.eventually_exists_insertions hab hm] with δ hex x hx
    obtain ⟨x', y', hx', hy', hxy⟩ := hex g hg X hX
    exact ⟨y', hy', .trans _ _ _ (hx.isIsotopic hg hX hx') hxy⟩
  · rw [uIcc_of_ge hab] at hm
    filter_upwards [F.eventually_exists_insertions hab hm] with δ hex x hx
    obtain ⟨x', y', hx', hy', hxy⟩ := hex g hg X hX
    exact ⟨x', hx', .trans _ _ _ (hx.isIsotopic hg hX hy') (.symm _ _ hxy)⟩

/-- A motion of a bar read along the times `α` in the charts changed by `Θ`, which keeps the
vertical lines over the slots. -/
def along (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (Θ : ℝ → V → V) (hΘ : ContDiff ℝ ∞ (uncurry Θ))
    (hpos : ∀ u, Skein.IsPositiveEmbedding (standardOrientation 3) (F.chart (α u) ∘ Θ u))
    (hslot : ∀ u (p : Fin (N + 2)) z,
      Θ u !₂[((p : ℕ) : ℝ) + 1, 0, z] = !₂[((p : ℕ) : ℝ) + 1, 0, z])
    (hslab : ∀ u, ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1),
      F.chart (α u) (Θ u (barPoint x)) 2 ∈ Ioo (0 : ℝ) 1) : BarFamily d where
  tangle u := F.tangle (α u)
  chart u := F.chart (α u) ∘ Θ u
  root p u := F.root p (α u)
  smooth_tangle i := (F.smooth_tangle i).comp ((hα.comp contDiff_fst).prodMk contDiff_snd)
  vertical := let ⟨δ, hδ, hv⟩ := F.vertical; ⟨δ, hδ, fun u => hv (α u)⟩
  smooth_chart := F.smooth_chart.comp ((hα.comp contDiff_fst).prodMk hΘ)
  smooth_root p := (F.smooth_root p).comp hα
  isPositiveEmbedding := hpos
  mem_slab := hslab
  root_mem p u := F.root_mem p (α u)
  root_eq p u := (F.root_eq p (α u)).trans (congrArg (F.chart (α u)) (hslot u p (1 / 2)).symm)
  straight :=
    let ⟨ε, hε, hstr⟩ := F.straight
    ⟨ε, hε, fun p u z hz => by
      obtain ⟨t, ht, he⟩ := hstr p (α u) z hz
      exact ⟨t, ht, by rw [comp_apply, hslot, he]⟩⟩

variable {g : BraidGroup (N + 2)} {X : Fin (N + 2) → Set V} {a b : ℝ}
  {q : ℝ × ℝ × (Fin n ⊕ Fin h) × ℝ}

/-- At an upright meeting the zeros of the gap between a slightly bent bar at a nearby time and
the components lie, to first order, on one line of times and bends. -/
theorem exists_firstOrder (hab : q.1 ∈ Ioo a b)
    (honly : {r ∈ F.meetings | r.1 ∈ Icc a b} = {q}) (htr : F.IsTransverse q)
    (hup : ∃ ε > (0 : ℝ), ∀ z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
      (F.tangle q.1).component q.2.2.1 t = F.chart q.1 !₂[q.2.1, 0, z])
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ₀ : ∀ᶠ x in 𝓝 q.2.1, β x = 1)
    (hβp : ∀ p : Fin (N + 2), ∀ᶠ x in 𝓝 (((p : ℕ) : ℝ) + 1), β x = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ μ > (0 : ℝ), ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1),
      F.chart (q.1 + w.1) (barBend (fun x => w.2 * β x) (barPoint x)) 2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, F.chart (q.1 + w.1) (barBend (fun x => w.2 * β x) (barPoint x)) =
        (F.tangle (q.1 + w.1)).component k t →
        (∃ p : Fin (N + 2), x = (p : ℕ) + 1) ∨ |w.1 + c * w.2| ≤ μ * (|w.1| + |w.2|) := by
  obtain ⟨s₀, x₀, k₀, t₀⟩ := q
  simp only at hab honly hup hβ₀ ⊢
  have hqm : (s₀, x₀, k₀, t₀) ∈ F.meetings := (honly.symm ▸ rfl :
    (s₀, x₀, k₀, t₀) ∈ {r ∈ F.meetings | r.1 ∈ Icc a b}).1
  obtain ⟨hx₀, ht₀, hxp, he₀⟩ := id hqm
  simp only at hxp he₀
  -- the gap near the meeting, and its derivative
  set G : ℝ × ℝ × ℝ × ℝ → V := fun v => F.chart (s₀ + v.1) !₂[v.2.2.1, v.2.1, 1 / 2] -
    (F.tangle (s₀ + v.1)).component k₀ v.2.2.2
  have hmk : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => (!₂[v.2.2.1, v.2.1, 1 / 2] : V) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hs : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ => s₀ + v.1 := by fun_prop
  have hG : ContDiff ℝ ∞ G := (F.smooth_chart.comp (hs.prodMk hmk)).sub
    ((F.contDiff_component_uncurry k₀).comp (f := fun v : ℝ × ℝ × ℝ × ℝ => (s₀ + v.1, v.2.2.2))
      (hs.prodMk (by fun_prop)))
  set v₀ : ℝ × ℝ × ℝ × ℝ := (0, 0, x₀, t₀)
  set M := fderiv ℝ G v₀
  have hM : HasFDerivAt G M v₀ := (hG.differentiable (by simp) v₀).hasFDerivAt
  set L := fderiv ℝ (F.gap k₀) (s₀, x₀, t₀)
  have hL : Injective L := htr
  have hMem : M ∘ (fun u : ℝ × ℝ × ℝ => (u.1, 0, u.2.1, u.2.2)) = L := by
    set ι : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have h₁ : HasFDerivAt (fun u : ℝ × ℝ × ℝ => ι u + ((-s₀ : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))) ι
        (s₀, x₀, t₀) := ι.hasFDerivAt.add_const _
    have h₂ : (fun u : ℝ × ℝ × ℝ => G (ι u + ((-s₀ : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)))) =
        F.gap k₀ := funext fun u => by simp [G, ι, gap, barPoint]
    have h₀ : ι (s₀, x₀, t₀) + ((-s₀ : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) = v₀ := by simp [v₀, ι]
    have hM₀ : HasFDerivAt G M (ι (s₀, x₀, t₀) + ((-s₀ : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ))) := by
      rw [h₀]; exact hM
    have h₃ : HasFDerivAt (F.gap k₀) (M.comp ι) (s₀, x₀, t₀) := by
      rw [← h₂]
      exact hM₀.comp (f := fun u : ℝ × ℝ × ℝ => ι u + ((-s₀ : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)))
        (s₀, x₀, t₀) h₁
    exact funext fun u => (DFunLike.congr_fun
      (h₃.unique ((F.contDiff_gap k₀).differentiable (by simp) _).hasFDerivAt) u)
  have hLb : Bijective L := by
    refine ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hL⟩
  obtain ⟨⟨c₁, c₂, c₃⟩, hc⟩ := hLb.2 (M (0, 1, 0, 0))
  have hsplit : ∀ α σ y t : ℝ, M (α, σ, y, t) = L (α + c₁ * σ, y + c₂ * σ, t + c₃ * σ) := by
    intro α σ y t
    have e : ((α, σ, y, t) : ℝ × ℝ × ℝ × ℝ) =
        (α, 0, y, t) + σ • ((0, 1, 0, 0) : ℝ × ℝ × ℝ × ℝ) := by simp
    have e' : ((α + c₁ * σ, y + c₂ * σ, t + c₃ * σ) : ℝ × ℝ × ℝ) =
        (α, y, t) + σ • (c₁, c₂, c₃) := by simp [mul_comm]
    rw [e, e', map_add, map_add, map_smul, map_smul, hc,
      show M (α, 0, y, t) = L (α, y, t) from congrFun hMem (α, y, t)]
  -- the component is vertical, so the bend moves the bar across it
  have hc₁ : c₁ ≠ 0 := by
    intro h0
    set e := F.chart s₀
    have hes : ContDiff ℝ ∞ e := F.smooth_chart.comp (contDiff_prodMk_right s₀)
    obtain ⟨ε, hε, hup⟩ := hup
    set comp := (F.tangle s₀).component k₀
    have hcs : ContDiff ℝ ∞ comp := (F.tangle s₀).contDiff_component k₀
    have hbij : Bijective (fderiv ℝ e (barPoint x₀)) := by
      rw [← mfderiv_eq_fderiv]
      exact (F.isPositiveEmbedding s₀).bijective_mfderiv _
    set D := fderiv ℝ e (barPoint x₀)
    have hD := (hes.differentiable (by simp) (barPoint x₀)).hasFDerivAt
    -- directions of the chart
    have hpath : ∀ v : ℝ × ℝ × ℝ × ℝ, v.1 = 0 → HasDerivAt (fun τ : ℝ => G (v₀ + τ • v))
        (D (v.2.2.1 • EuclideanSpace.single 0 1 + v.2.1 • EuclideanSpace.single 1 1) -
          v.2.2.2 • deriv comp t₀) 0 := by
      intro v hv
      have hl : HasDerivAt (fun τ : ℝ => barPoint x₀ + τ •
          (v.2.2.1 • EuclideanSpace.single 0 1 + v.2.1 • EuclideanSpace.single 1 1 : V))
          (v.2.2.1 • EuclideanSpace.single 0 1 + v.2.1 • EuclideanSpace.single 1 1) 0 := by
        simpa only [one_smul, id] using ((hasDerivAt_id (0 : ℝ)).smul_const
          (v.2.2.1 • EuclideanSpace.single 0 1 + v.2.1 • EuclideanSpace.single 1 1 : V)).const_add
            (barPoint x₀)
      have ht : HasDerivAt (fun τ : ℝ => t₀ + τ * v.2.2.2) v.2.2.2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2).const_add t₀
      refine ((hD.comp_hasDerivAt_of_eq 0 hl (by simp)).sub
        (((hcs.differentiable (by simp) t₀).hasDerivAt).scomp_of_eq (0 : ℝ) ht (by simp))
          ).congr_of_eventuallyEq (.of_forall fun τ => ?_)
      simp only [G, v₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hv,
        smul_eq_mul, mul_zero, add_zero, zero_add, comp_apply, Pi.sub_apply, e, comp]
      congr 2
      ext i
      fin_cases i <;> simp [barPoint]
    have hM' : ∀ v : ℝ × ℝ × ℝ × ℝ, v.1 = 0 → M v =
        D (v.2.2.1 • EuclideanSpace.single 0 1 + v.2.1 • EuclideanSpace.single 1 1) -
          v.2.2.2 • deriv comp t₀ := fun v hv => by
      refine ((hM.comp_hasDerivAt_of_eq (0 : ℝ) ?_ (by simp)).unique (hpath v hv))
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add v₀
    have hkey := hsplit 0 1 (-c₂) (-c₃)
    rw [h0] at hkey
    simp only [zero_add, mul_one, neg_add_cancel] at hkey
    rw [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl, map_zero, hM' _ rfl] at hkey
    simp only at hkey
    -- the component runs along the third axis of the chart
    have hvert : ∃ l : ℝ, deriv comp t₀ = l • D (EuclideanSpace.single 2 1) := by
      have hline : ContDiff ℝ ∞ fun z : ℝ => (!₂[x₀, 0, z] : V) := by
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i <;> simp <;> fun_prop
      have hinj : InjOn comp (Icc 0 1) := fun _ hu _ hw h =>
        ((F.tangle s₀).component_injective hu hw h).2
      have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := by
        obtain ⟨u, hu, hue⟩ := hup (1 / 2) (by simpa using hε)
        have e' : u = t₀ := hinj (Ioo_subset_Icc_self hu) ht₀ (hue.trans he₀)
        exact e' ▸ hu
      obtain ⟨θ, hθ, hθ₀, δ, hδ, hgerm⟩ := exists_contDiff_parameter_germ hcs (hes.comp hline)
        hinj ht₀' ((F.tangle s₀).deriv_component_ne_zero k₀ ht₀) (z₀ := 1 / 2) he₀.symm
        ⟨ε, hε, hup⟩
      have h₁ : HasDerivAt (comp ∘ θ) (deriv θ (1 / 2) • deriv comp t₀) (1 / 2) :=
        ((hcs.differentiable (by simp) t₀).hasDerivAt).scomp_of_eq (1 / 2 : ℝ)
          (hθ.differentiable (by simp) _).hasDerivAt hθ₀.symm
      have hl : HasDerivAt (fun z : ℝ => barPoint x₀ + (z - 1 / 2) •
          (EuclideanSpace.single 2 1 : V)) (EuclideanSpace.single 2 1) (1 / 2) := by
        simpa only [one_smul, id] using (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).smul_const
          (EuclideanSpace.single 2 1 : V)).const_add (barPoint x₀)
      have h₂ := (hD.comp_hasDerivAt_of_eq (1 / 2) hl (by simp)).congr_of_eventuallyEq
        (f₁ := comp ∘ θ) (by
          filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) hδ] with z hz
          simp only [comp_apply]
          rw [(hgerm z (by rwa [Metric.mem_ball, Real.dist_eq] at hz)).2]
          simp only [comp_apply]
          congr 1
          ext i
          fin_cases i <;> simp [barPoint])
      have he := h₁.unique h₂
      refine ⟨(deriv θ (1 / 2))⁻¹, ?_⟩
      rw [← he, inv_smul_smul₀]
      intro h
      rw [h, zero_smul] at he
      simpa using congrArg (fun y : V => y 2) (hbij.1 (he.symm.trans (map_zero _).symm))
    obtain ⟨l, hl⟩ := hvert
    rw [hl, smul_smul, ← map_smul, ← map_sub] at hkey
    have := congrArg (fun y : V => y 1) (hbij.1 (hkey.trans (map_zero D).symm))
    simp at this
  refine ⟨c₁, hc₁, fun μ hμ => ?_⟩
  -- all zeros are near the meeting
  have hcpt : IsCompact (Icc (0 : ℝ) (N + 2 + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hloc : ∀ k : Fin n ⊕ Fin h, ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      ∀ r ∈ Icc (0 : ℝ) (N + 2 + 1) ×ˢ Icc (0 : ℝ) 1, r.1 ∈ Icc (0 : ℝ) (N + 2 + 1) →
        r.2 ∈ Icc (0 : ℝ) 1 →
        F.chart (s₀ + w.1) (barBend (fun x => w.2 * β x) (barPoint r.1)) =
          (F.tangle (s₀ + w.1)).component k r.2 →
        (∃ p : Fin (N + 2), r.1 = (p : ℕ) + 1) ∨ |w.1 + c₁ * w.2| ≤ μ * (|w.1| + |w.2|) := by
    intro k
    refine hcpt.eventually_forall_of_forall_eventually fun r₁ hr₁ => ?_
    obtain ⟨x₁, t₁⟩ := r₁
    have hcont : Continuous fun v : (ℝ × ℝ) × ℝ × ℝ =>
        F.chart (s₀ + v.1.1) (barBend (fun x => v.1.2 * β x) (barPoint v.2.1)) -
          (F.tangle (s₀ + v.1.1)).component k v.2.2 := by
      refine (F.smooth_chart.continuous.comp (f := fun v : (ℝ × ℝ) × ℝ × ℝ =>
        (s₀ + v.1.1, barBend (fun x => v.1.2 * β x) (barPoint v.2.1))) ?_).sub
        ((F.contDiff_component_uncurry k).continuous.comp
          (f := fun v : (ℝ × ℝ) × ℝ × ℝ => (s₀ + v.1.1, v.2.2)) (by fun_prop))
      have := hβ.continuous
      simp only [barBend_apply, barPoint]
      fun_prop
    by_cases he : F.chart s₀ (barPoint x₁) = (F.tangle s₀).component k t₁
    swap
    · refine (hcont.continuousAt.eventually_ne (x := ((0 : ℝ × ℝ), (x₁, t₁))) ?_).mono
        fun v hv _ _ e => absurd (sub_eq_zero.2 e) hv
      have e0 : barBend (fun x => ((0 : ℝ × ℝ), (x₁, t₁)).1.2 * β x) (barPoint x₁) =
          barPoint x₁ := by simp [barBend_apply, barPoint]
      rw [e0]
      simpa [sub_eq_zero] using he
    have hs₀ : ∀ᶠ v : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((0 : ℝ × ℝ), (x₁, t₁)), s₀ + v.1.1 ∈ Icc a b :=
      ((by fun_prop : Continuous fun v : (ℝ × ℝ) × ℝ × ℝ => s₀ + v.1.1).tendsto' _ s₀
        (by simp)).eventually (Icc_mem_nhds hab.1 hab.2)
    by_cases hxs : ∀ p : Fin (N + 2), x₁ ≠ (p : ℕ) + 1
    · -- the meeting itself
      obtain ⟨rfl, rfl, rfl⟩ : x₁ = x₀ ∧ k = k₀ ∧ t₁ = t₀ := by
        simpa using (honly ▸ ⟨⟨hr₁.1, hr₁.2, hxs, he⟩, Ioo_subset_Icc_self hab⟩ :
          ((s₀, x₁, k, t₁) : ℝ × ℝ × (Fin n ⊕ Fin h) × ℝ) ∈ ({(s₀, x₀, k₀, t₀)} : Set _))
      obtain ⟨K, hK, hanti⟩ := (LinearMap.injective_iff_antilipschitz L.toLinearMap).1 hL
      set Cst : ℝ := 1 + |c₂| + |c₃| + |c₁|
      set ε : ℝ := min (1 / (2 * K)) (μ / (2 * K * Cst))
      have hCst : 0 < Cst := by positivity
      have hε : 0 < ε := lt_min (by positivity) (by positivity)
      have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hM).def hε
      have hlim : Tendsto (fun v : (ℝ × ℝ) × ℝ × ℝ =>
          ((v.1.1, v.1.2, v.2.1 - x₁, v.2.2 - t₁) : ℝ × ℝ × ℝ × ℝ))
          (𝓝 ((0 : ℝ × ℝ), (x₁, t₁))) (𝓝 0) :=
        (by fun_prop : Continuous fun v : (ℝ × ℝ) × ℝ × ℝ =>
          ((v.1.1, v.1.2, v.2.1 - x₁, v.2.2 - t₁) : ℝ × ℝ × ℝ × ℝ)).tendsto' _ _ (by simp)
      filter_upwards [hlim.eventually ho,
        ((continuous_fst.comp continuous_snd).tendsto' ((0 : ℝ × ℝ), (x₁, t₁)) x₁ rfl).eventually
          hβ₀] with v hv hβv _ _ heq
      refine Or.inr ?_
      obtain ⟨⟨α, σ⟩, x, t⟩ := v
      simp only at hv hβv heq ⊢
      have hz : G (v₀ + (α, σ, x - x₁, t - t₁)) = 0 := by
        simp only [G, v₀, Prod.mk_add_mk, zero_add, add_sub_cancel, sub_eq_zero]
        rw [← heq]
        congr 1
        simp [barBend_apply, barPoint, show β x = 1 from hβv]
      have hz₀ : G v₀ = 0 := by simp [G, v₀, ← he₀, barPoint]
      rw [hz, hz₀, sub_zero, zero_sub, norm_neg, hsplit] at hv
      set u : ℝ × ℝ × ℝ := (α + c₁ * σ, x - x₁ + c₂ * σ, t - t₁ + c₃ * σ) with hu
      have h₁ : ‖u‖ ≤ K * ‖L u‖ := by
        simpa [dist_zero_right] using hanti.le_mul_dist u 0
      have hu1 : |α + c₁ * σ| ≤ ‖u‖ := norm_fst_le u
      have hu2 : |x - x₁ + c₂ * σ| ≤ ‖u‖ := (norm_fst_le u.2).trans (norm_snd_le u)
      have hu3 : |t - t₁ + c₃ * σ| ≤ ‖u‖ := (norm_snd_le u.2).trans (norm_snd_le u)
      have hS : 0 ≤ |α| + |σ| := by positivity
      have hbound : ‖((α, σ, x - x₁, t - t₁) : ℝ × ℝ × ℝ × ℝ)‖ ≤
          ‖u‖ + Cst * (|α| + |σ|) := by
        have h2 : |x - x₁| ≤ ‖u‖ + |c₂| * |σ| := by
          have := abs_sub (x - x₁ + c₂ * σ) (c₂ * σ)
          rw [add_sub_cancel_right, abs_mul] at this
          linarith
        have h3 : |t - t₁| ≤ ‖u‖ + |c₃| * |σ| := by
          have := abs_sub (t - t₁ + c₃ * σ) (c₃ * σ)
          rw [add_sub_cancel_right, abs_mul] at this
          linarith
        have e2 : |c₂| * |σ| ≤ Cst * (|α| + |σ|) := by
          refine mul_le_mul (by simp only [Cst]; linarith [abs_nonneg c₁, abs_nonneg c₃])
            (by linarith [abs_nonneg α]) (abs_nonneg _) hCst.le
        have e3 : |c₃| * |σ| ≤ Cst * (|α| + |σ|) := by
          refine mul_le_mul (by simp only [Cst]; linarith [abs_nonneg c₁, abs_nonneg c₂])
            (by linarith [abs_nonneg α]) (abs_nonneg _) hCst.le
        have e1 : |α| + |σ| ≤ Cst * (|α| + |σ|) :=
          le_mul_of_one_le_left hS (by
            simp only [Cst]; linarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃])
        rw [Prod.norm_mk, Prod.norm_mk, Prod.norm_mk]
        simp only [Real.norm_eq_abs, max_le_iff]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [norm_nonneg u, abs_nonneg α, abs_nonneg σ]
      have h₂ : ‖u‖ ≤ K * ε * (‖u‖ + Cst * (|α| + |σ|)) := by
        rw [mul_assoc]
        exact h₁.trans (mul_le_mul_of_nonneg_left
          (hv.trans (mul_le_mul_of_nonneg_left hbound hε.le)) K.2)
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have hKε : K * ε ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (min_le_left (1 / (2 * (K : ℝ))) (μ / (2 * K * Cst)))
          hK'.le
        refine this.trans_eq ?_
        field_simp
      have hKε' : 2 * (K * ε * Cst) ≤ μ := by
        have := mul_le_mul_of_nonneg_left (min_le_right (1 / (2 * (K : ℝ))) (μ / (2 * K * Cst)))
          (by positivity : (0 : ℝ) ≤ 2 * K * Cst)
        calc 2 * (K * ε * Cst) = 2 * K * Cst * ε := by ring
          _ ≤ 2 * K * Cst * (μ / (2 * K * Cst)) := this
          _ = μ := by field_simp
      have h₃ := mul_le_mul_of_nonneg_right hKε (norm_nonneg u)
      have h₄ := mul_le_mul_of_nonneg_right hKε' hS
      refine hu1.trans ?_
      nlinarith [h₂, h₃, h₄]
    · -- near a slot the bend is zero
      push Not at hxs
      obtain ⟨p, rfl⟩ := hxs
      filter_upwards [hs₀,
        ((continuous_fst.comp continuous_snd).tendsto'
          ((0 : ℝ × ℝ), (((p : ℕ) : ℝ) + 1, t₁)) _ rfl).eventually
          ((hβp p).and (eventually_ne_nhds (hxp p).symm))] with v hs ⟨hβv, hne⟩ hxI htI heq
      refine Or.inl ?_
      by_contra hslot
      push Not at hslot
      have e0 : barBend (fun x => v.1.2 * β x) (barPoint v.2.1) = barPoint v.2.1 := by
        simp only [comp_apply] at hβv
        simp [barBend_apply, barPoint, hβv]
      rw [e0] at heq
      have hmem : ((s₀ + v.1.1, v.2.1, k, v.2.2) : ℝ × ℝ × (Fin n ⊕ Fin h) × ℝ) ∈
          ({(s₀, x₀, k₀, t₀)} : Set _) := honly ▸ ⟨⟨hxI, htI, hslot, heq⟩, hs⟩
      simp only [mem_singleton_iff, Prod.ext_iff] at hmem
      exact hne hmem.2.1
  have hslab : ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1),
      F.chart (s₀ + w.1) (barBend (fun x => w.2 * β x) (barPoint x)) 2 ∈ Ioo (0 : ℝ) 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x₁ hx₁ => ?_
    have hc : Continuous fun v : (ℝ × ℝ) × ℝ =>
        F.chart (s₀ + v.1.1) (barBend (fun x => v.1.2 * β x) (barPoint v.2)) 2 := by
      refine (by fun_prop : Continuous fun y : V => y 2).comp (F.smooth_chart.continuous.comp
        (f := fun v : (ℝ × ℝ) × ℝ =>
          (s₀ + v.1.1, barBend (fun x => v.1.2 * β x) (barPoint v.2))) ?_)
      have := hβ.continuous
      simp only [barBend_apply, barPoint]
      fun_prop
    refine hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
    simpa [barBend_apply, barPoint] using F.mem_slab s₀ x₁ hx₁
  filter_upwards [hslab, eventually_all.2 hloc] with w h₁ h₂ x hx
  exact ⟨h₁ x hx, fun k t ht e => h₂ k (x, t) ⟨hx, ht⟩ hx ht e⟩

/-- **Moves on either side of a meeting.** There are a chart at the time of the meeting in which
the component met is upright and a sign such that, for small profiles that do not vanish at the
meeting, moves in thin boxes at the one end or the other, as the sign says, transfer to moves in
thin boxes about the bar bent by the profile. -/
theorem exists_bent_transfers (hg : BraidGroup.toPerm g = 1)
    (hX : IsInsertion d.obstacles g X) (hab : q.1 ∈ Ioo a b)
    (honly : {r ∈ F.meetings | r.1 ∈ Icc a b} = {q}) (hx : q.2.1 ∈ Ioo (0 : ℝ) (N + 2 + 1))
    (ht : q.2.2.2 ∈ Ioo (0 : ℝ) 1) (htr : F.IsTransverse q) :
    ∃ (G : BarFamily d) (c r : ℝ), c ≠ 0 ∧ 0 < r ∧ G.tangle q.1 = F.tangle q.1 ∧
      (∀ z ∈ G.meetings, z.1 = q.1 → z.2.1 = q.2.1) ∧
      (G.tangle q.1).component q.2.2.1 q.2.2.2 = G.chart q.1 (barPoint q.2.1) ∧
      (∃ ε > (0 : ℝ), ∀ z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
        (G.tangle q.1).component q.2.2.1 t = G.chart q.1 !₂[q.2.1, 0, z]) ∧
      ∀ P : ℝ → ℝ, ContDiff ℝ ∞ P → (∀ᶠ x in atTop, P x = 0) →
        (∀ p : Fin (N + 2), P ((p : ℕ) + 1) = 0) → (∀ x, |P x| < r) →
        (c * P q.2.1 < 0 → Transfers d.obstacles X (F.chart a) (F.tangle a)
          (G.chart q.1 ∘ barBend P) (F.tangle q.1)) ∧
        (0 < c * P q.2.1 → Transfers d.obstacles X (F.chart b) (F.tangle b)
          (G.chart q.1 ∘ barBend P) (F.tangle q.1)) := by
  obtain ⟨s₀, x₀, k₀, t₀⟩ := q
  simp only at hab honly hx ht ⊢
  have hqm : (s₀, x₀, k₀, t₀) ∈ F.meetings := (honly.symm ▸ rfl :
    (s₀, x₀, k₀, t₀) ∈ {r ∈ F.meetings | r.1 ∈ Icc a b}).1
  obtain ⟨hxI, -, hxp, he₀⟩ := id hqm
  simp only at hxp he₀
  obtain ⟨W, hW, hWpos, hWbar, hWslot, hW₀, hWup⟩ := F.exists_upright hqm ht htr
  have hWb : ∀ s x, F.chart s (W 1 (barPoint x)) = F.chart s (barPoint x) := fun s x => by
    rw [hWbar]
  set G := F.along id contDiff_id (fun _ => W 1)
    (hW.comp (contDiff_const.prodMk contDiff_snd)) (fun u => hWpos 1 _ (F.isPositiveEmbedding u))
    (fun _ => hWslot 1) (fun u x hx => by rw [hWb]; exact F.mem_slab u x hx) with hGdef
  have hGgap : ∀ k, G.gap k = F.gap k := fun k => funext fun r => by
    simp [gap, G, along, hWb]
  have hGm : G.meetings = F.meetings := by
    ext r
    simp [meetings, G, along, hWb]
  have honlyG : {r ∈ G.meetings | r.1 ∈ Icc a b} = {(s₀, x₀, k₀, t₀)} := by rw [hGm, honly]
  have htrG : G.IsTransverse (s₀, x₀, k₀, t₀) := by
    show Injective (fderiv ℝ (G.gap k₀) (s₀, x₀, t₀))
    rw [hGgap]
    exact htr
  have honeG : ∀ z ∈ G.meetings, z.1 = s₀ → z.2.1 = x₀ := fun z hz hzs => by
    have hz' : z ∈ ({(s₀, x₀, k₀, t₀)} : Set _) :=
      honlyG ▸ ⟨hz, hzs ▸ Ioo_subset_Icc_self hab⟩
    rw [mem_singleton_iff.1 hz']
  have heG : (G.tangle s₀).component k₀ t₀ = G.chart s₀ (barPoint x₀) := by
    simp [G, along, hWb, he₀]
  have hupG : ∃ ε > (0 : ℝ), ∀ z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
      (G.tangle s₀).component k₀ t = G.chart s₀ !₂[x₀, 0, z] := by
    simpa [G, along] using hWup
  obtain ⟨η₀, hη₀, hroom⟩ := G.exists_upright_room honeG hx hxp ht heG hupG
  -- the bump
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ > (0 : ℝ), ∀ p : Fin (N + 2), ρ < |((p : ℕ) : ℝ) + 1 - x₀| :=
    (((eventually_all.2 fun p : Fin (N + 2) => eventually_lt_nhds
      (abs_pos.2 (sub_ne_zero.2 (hxp p).symm))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp
      fun ρ h => ⟨h.2, h.1⟩
  set β : ContDiffBump x₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩ with hβdef
  have hβp : ∀ p : Fin (N + 2), ∀ᶠ x in 𝓝 (((p : ℕ) : ℝ) + 1), β x = 0 := fun p =>
    ((continuous_id.sub continuous_const).abs.continuousAt.eventually
      (eventually_gt_nhds (hρp p))).mono fun x hx => β.zero_of_le_dist (by
        rw [Real.dist_eq]; exact hx.le)
  have hβtop : ∀ᶠ x in atTop, β x = 0 := (eventually_ge_atTop (x₀ + ρ)).mono fun x hx =>
    β.zero_of_le_dist (le_trans (show ρ ≤ x - x₀ by linarith) (le_abs_self _))
  obtain ⟨c, hc, hfirst⟩ :=
    G.exists_firstOrder (a := a) (b := b) (q := (s₀, x₀, k₀, t₀)) hab honlyG htrG hupG
      β.contDiff β.eventuallyEq_one hβp
  refine ⟨G, c, η₀, hc, hη₀, rfl, honeG, heG, hupG, fun P hP hPtop hPp hPr => ?_⟩
  -- small times and bends on the line through the two sides
  set μ : ℝ := 1 / (2 * (1 + 1 / |c|))
  have hμ : 0 < μ := by positivity
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 (hfirst μ hμ)
  have key : ∀ η, η ≠ 0 → |η| < R / 2 → |η / c| < R / 2 → |η / c| < η₀ → 0 < η * (c * P x₀) →
      Transfers d.obstacles X (G.chart (s₀ + η)) (G.tangle (s₀ + η)) (G.chart s₀ ∘ barBend P)
        (F.tangle s₀) := by
    intro η hη hηR hηc hη0 hsign
    set τ := Real.smoothTransition
    have hτ := fun u => (⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ :
      τ u ∈ Icc (0 : ℝ) 1)
    have hw : ∀ u, dist ((η * (1 - τ u), η / c * τ u) : ℝ × ℝ) 0 < R := fun u => by
      obtain ⟨h0, h1⟩ := hτ u
      simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff, abs_mul]
      rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0]
      constructor <;> nlinarith [abs_nonneg η, abs_nonneg (η / c)]
    -- first the bend grows as the time comes back to the meeting
    have hbend : ContDiff ℝ ∞ (uncurry fun u => barBend fun x => η / c * τ u * β x) := by
      refine contDiff_euclidean.2 fun i => ?_
      have hc' : ∀ i, ContDiff ℝ ∞ fun r : ℝ × V => r.2 i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
      fin_cases i <;> simp [uncurry, barBend_apply]
      · exact hc' 0
      · exact (hc' 1).add (((contDiff_const.mul
          (Real.smoothTransition.contDiff.comp contDiff_fst))).mul (β.contDiff.comp (hc' 0)))
      · exact hc' 2
    set G₁ := G.along (fun u => s₀ + η * (1 - τ u))
      (contDiff_const.add (contDiff_const.mul
        (contDiff_const.sub Real.smoothTransition.contDiff)))
      (fun u => barBend fun x => η / c * τ u * β x) hbend
      (fun u => isPositiveEmbedding_comp_barBend (G.isPositiveEmbedding _)
        (contDiff_const.mul β.contDiff) (hβtop.mono fun x hx => by simp [hx]))
      (fun u p z => barShift_of_eq_zero rfl (by simp [(hβp p).self_of_nhds]))
      (fun u x hx => (hball (hw u) x hx).1) with hG₁
    have hG₁m : ∀ z ∈ G₁.meetings, z.1 ∉ uIcc (0 : ℝ) 1 := fun z ⟨hz, hzt, hzp, hze⟩ _ => by
      rcases (hball (hw z.1) z.2.1 hz).2 z.2.2.1 z.2.2.2 hzt hze with ⟨p, hp⟩ | hle
      · exact hzp p hp
      simp only at hle
      rw [show η * (1 - τ z.1) + c * (η / c * τ z.1) = η by field_simp; ring,
        abs_mul, abs_mul, abs_div] at hle
      obtain ⟨h0, h1⟩ := hτ z.1
      rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0] at hle
      have hb : |η| * (1 - τ z.1) + |η| / |c| * τ z.1 ≤ |η| * (1 + 1 / |c|) := by
        rw [mul_add, mul_one, mul_one_div]
        have : 0 ≤ |η| / |c| := by positivity
        nlinarith [abs_nonneg η]
      have : |η| ≤ |η| / 2 := hle.trans ((mul_le_mul_of_nonneg_left hb hμ.le).trans_eq (by
        simp only [μ]; field_simp))
      linarith [abs_pos.2 hη]
    have h₁ := G₁.transfers hg hX hG₁m
    -- then the profile changes at the time of the meeting
    set Q : ℝ → ℝ → ℝ := fun u x => (1 - τ u) * (η / c * β x) + τ u * P x
    have hQr : ∀ u x, |Q u x| < η₀ := fun u x => by
      obtain ⟨h0, h1⟩ := hτ u
      have hb : |η / c * β x| < η₀ := by
        rw [abs_mul, abs_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_right (abs_nonneg _) β.le_one).trans_lt hη0
      have ha := abs_add_le ((1 - τ u) * (η / c * β x)) (τ u * P x)
      rw [abs_mul (1 - τ u), abs_mul (τ u), abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg h0] at ha
      rcases h0.eq_or_lt with h | h
      · rw [← h] at ha
        simp only [Q, ← h]
        linarith
      · have := mul_lt_mul_of_pos_left (hPr x) h
        have := mul_le_mul_of_nonneg_left hb.le (sub_nonneg.2 h1)
        simp only [Q]
        nlinarith
    have hQb : ContDiff ℝ ∞ (uncurry fun u => barBend (Q u)) := by
      refine contDiff_euclidean.2 fun i => ?_
      have hc' : ∀ i, ContDiff ℝ ∞ fun r : ℝ × V => r.2 i := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
      have hT := Real.smoothTransition.contDiff.comp
        (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := V)) (n := ∞)
      fin_cases i <;> simp [uncurry, barBend_apply, Q]
      · exact hc' 0
      · exact (hc' 1).add (((contDiff_const.sub hT).mul
          (contDiff_const.mul (β.contDiff.comp (hc' 0)))).add (hT.mul (hP.comp (hc' 0))))
      · exact hc' 2
    have hQp : ∀ u (p : Fin (N + 2)), Q u ((p : ℕ) + 1) = 0 := fun u p => by
      simp [Q, (hβp p).self_of_nhds, hPp]
    have hpt : ∀ u x, barBend (Q u) (barPoint x) = !₂[x, Q u x, 1 / 2] := fun u x => by
      simp [barBend_apply, barPoint]
    set G₂ := G.along (fun _ => s₀) contDiff_const (fun u => barBend (Q u)) hQb
      (fun u => isPositiveEmbedding_comp_barBend (G.isPositiveEmbedding _)
        ((contDiff_const.mul (contDiff_const.mul β.contDiff)).add (contDiff_const.mul hP))
        (hβtop.mp (hPtop.mono fun x h₁ h₂ => by simp [Q, h₁, h₂])))
      (fun u p z => barShift_of_eq_zero rfl (by simpa using hQp u p))
      (fun u x hx => by rw [hpt]; exact (hroom x hx _ (hQr u x)).1) with hG₂
    have hG₂m : ∀ z ∈ G₂.meetings, z.1 ∉ uIcc (0 : ℝ) 1 := fun z ⟨hz, hzt, hzp, hze⟩ _ => by
      simp only [G₂, along, comp_apply, hpt] at hze
      obtain ⟨hv, hx₀ | ⟨p, hp⟩⟩ := (hroom z.2.1 hz _ (hQr z.1 z.2.1)).2 _ _ hzt hze
      · rw [hx₀] at hv
        have hβ1 : β x₀ = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
        obtain ⟨h0, h1⟩ := hτ z.1
        have hs : 0 < η / c * P x₀ := by
          rw [show η / c * P x₀ = η * (c * P x₀) / (c * c) by field_simp]
          exact div_pos hsign (mul_self_pos.2 hc)
        have hP0 : P x₀ ≠ 0 := fun h => by simp [h] at hs
        simp only [Q, hβ1, mul_one] at hv
        have he := congrArg (P x₀ * ·) hv
        simp only [mul_zero] at he
        rcases h0.eq_or_lt with h | h
        · rw [← h] at he
          linarith
        · nlinarith [mul_pos h (mul_self_pos.2 hP0), mul_nonneg (sub_nonneg.2 h1) hs.le]
      · exact hzp p hp
    have h₂ := G₂.transfers hg hX hG₂m
    simp only [G₁, G₂, along, τ, Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.one_of_one_le le_rfl, sub_zero, sub_self, mul_zero, add_zero,
      mul_one, Q, one_mul, zero_mul, zero_add] at h₁ h₂
    have e₀ : barBend (fun _ : ℝ => (0 : ℝ)) = id := funext fun v =>
      barShift_of_eq_zero rfl rfl
    simp only [e₀, comp_id] at h₁
    exact h₁.trans h₂
  -- an end is joined to the nearby times without meetings
  have hend : ∀ a' s, a' ∈ Icc a b → s ∈ Icc a b → s₀ ∉ uIcc a' s →
      Transfers d.obstacles X (F.chart a') (F.tangle a') (G.chart s) (G.tangle s) := by
    intro a' s ha' hs hns
    have hno : ∀ z ∈ F.meetings, z.1 ∉ uIcc a' s := fun z hz hzI => by
      have hz' : z ∈ ({(s₀, x₀, k₀, t₀)} : Set _) := honly ▸
        ⟨hz, (uIcc_subset_Icc ha' hs) hzI⟩
      exact hns (by rwa [mem_singleton_iff.1 hz'] at hzI)
    set F₁ := F.along (fun _ => a') contDiff_const W hW
      (fun u => hWpos u _ (F.isPositiveEmbedding a')) hWslot
      (fun u x hx => by rw [hWbar]; exact F.mem_slab a' x hx) with hF₁
    have hF₁m : ∀ z ∈ F₁.meetings, z.1 ∉ uIcc (0 : ℝ) 1 := fun z ⟨hz, hzt, hzp, hze⟩ _ => by
      simp only [F₁, along, comp_apply, hWbar] at hze
      exact hno (a', z.2.1, z.2.2.1, z.2.2.2) ⟨hz, hzt, hzp, hze⟩ left_mem_uIcc
    have h₁ := F₁.transfers hg hX hF₁m
    have h₂ := G.transfers hg hX (a := a') (b := s) (hGm ▸ hno)
    have e₀ : F.chart a' ∘ W 0 = F.chart a' := funext fun x => congrArg _ (hW₀ x)
    simp only [F₁, along, e₀] at h₁
    exact h₁.trans h₂
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), |η| < R / 2 ∧ |η / c| < R / 2 ∧ |η / c| < η₀ ∧
      s₀ + η ∈ Icc a b := by
    have h1 : Tendsto (fun η : ℝ => |η|) (𝓝 0) (𝓝 0) := continuous_abs.tendsto' 0 0 (by simp)
    have h2 : Tendsto (fun η : ℝ => |η / c|) (𝓝 0) (𝓝 0) :=
      (continuous_id.div_const c).abs.tendsto' 0 0 (by simp)
    exact (h1.eventually_lt_const (half_pos hR)).and ((h2.eventually_lt_const (half_pos hR)).and
      ((h2.eventually_lt_const hη₀).and (((continuous_const.add continuous_id).tendsto' (0 : ℝ)
        s₀ (by simp)).eventually (Icc_mem_nhds hab.1 hab.2))))
  constructor
  · intro hneg
    obtain ⟨η, ⟨h1, h2, h3, h4⟩, hη⟩ :=
      ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    refine (hend a (s₀ + η) ⟨le_rfl, (hab.1.trans hab.2).le⟩ h4 fun hm => ?_).trans
      (key η (ne_of_lt hη) h1 h2 h3 (mul_pos_of_neg_of_neg hη hneg))
    rw [uIcc_of_le h4.1] at hm
    linarith [hm.2, show η < 0 from hη]
  · intro hpos
    obtain ⟨η, ⟨h1, h2, h3, h4⟩, hη⟩ :=
      ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine (hend b (s₀ + η) ⟨(hab.1.trans hab.2).le, le_rfl⟩ h4 fun hm => ?_).trans
      (key η (ne_of_gt hη) h1 h2 h3 (mul_pos hη hpos))
    rw [uIcc_of_ge h4.2] at hm
    linarith [hm.1, show 0 < η from hη]

end BarFamily

end Canon.SlabTangle
