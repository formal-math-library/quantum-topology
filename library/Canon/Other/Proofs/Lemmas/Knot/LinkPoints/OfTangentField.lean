import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Analysis.GlobalIntegralCurve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# A compact curve with a tangent field is a link

A compact subset of space that is locally a straight line in smooth coordinates, with a smooth
field of space that is tangent to it and vanishes nowhere on it, is the image of a link running
along the field: the components are the integral curves.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace Canon

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the coordinates `ψ` the set `L` is the first axis and the field `V` is tangent to it. -/
structure IsTangentChart (V : E → E) (L : Set E) (ψ : OpenPartialHomeomorph E (ℝ × F)) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ ψ ψ.source
  contDiffOn_symm : ContDiffOn ℝ ∞ ψ.symm ψ.target
  mem_iff : ∀ x ∈ ψ.source, x ∈ L ↔ (ψ x).2 = 0
  tangent : ∀ x ∈ ψ.source, x ∈ L → (fderiv ℝ ψ x (V x)).2 = 0

variable {V : E → E} {L : Set E} {ψ : OpenPartialHomeomorph E (ℝ × F)} {K : ℝ≥0} {γ : ℝ → E}
  {t₀ : ℝ}

/-- Near a time at which it is on the curve, an integral curve stays on it. -/
lemma IsTangentChart.eventually_mem (hψ : IsTangentChart V L ψ) (hV : ContDiff ℝ ∞ V)
    (hK : LipschitzWith K V) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (hx : γ t₀ ∈ ψ.source)
    (hxL : γ t₀ ∈ L) : ∀ᶠ t in 𝓝 t₀, γ t ∈ L := by
  set O : Set ℝ := (fun s => (s, (0 : F))) ⁻¹' ψ.target
  have hO : IsOpen O := ψ.open_target.preimage (continuous_id.prodMk continuous_const)
  let p : ℝ → E := fun s => ψ.symm (s, 0)
  have hp : ContDiffOn ℝ ∞ p O :=
    hψ.contDiffOn_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hs => hs
  let w : ℝ → ℝ := fun s => (fderiv ℝ ψ (p s) (V (p s))).1
  set s₀ := (ψ (γ t₀)).1
  have hψx : ψ (γ t₀) = (s₀, 0) := Prod.ext rfl ((hψ.mem_iff _ hx).1 hxL)
  have hs₀ : s₀ ∈ O := show (s₀, (0 : F)) ∈ ψ.target from hψx ▸ ψ.map_source hx
  have hw : ContDiffOn ℝ ∞ w O :=
    ((((hψ.contDiffOn.fderiv_of_isOpen ψ.open_source le_rfl).comp hp
      fun s hs => ψ.map_target hs).clm_apply (hV.comp_contDiffOn hp))).fst
  obtain ⟨σ, hσ0, ε, hε, hσ⟩ :=
    ((hw.contDiffAt (hO.mem_nhds hs₀)).of_le (by simp) :
      ContDiffAt ℝ 1 w s₀).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hI : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - ε) (t₀ + ε) ∧ σ t ∈ O :=
    Filter.Eventually.and (show ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (t₀ - ε) (t₀ + ε) from
      Ioo_mem_nhds (by linarith) (by linarith))
      (((hσ t₀ ⟨by linarith, by linarith⟩).continuousAt).eventually_mem
        (hO.mem_nhds (hσ0 ▸ hs₀)))
  obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hI
  have hδ : ∀ t ∈ Ioo a b, HasDerivAt (fun u => p (σ u)) (V (p (σ t))) t ∧
      p (σ t) ∈ (univ : Set E) := by
    intro t htab
    obtain ⟨htε, htO⟩ := hab htab
    have hsrc : p (σ t) ∈ ψ.source := ψ.map_target htO
    have hfix : (σ t, (0 : F)) = ψ (p (σ t)) := (ψ.right_inv htO).symm
    have hd : HasFDerivAt ψ (fderiv ℝ ψ (p (σ t))) (p (σ t)) :=
      ((hψ.contDiffOn.contDiffAt (ψ.open_source.mem_nhds hsrc)).differentiableAt
        (by simp)).hasFDerivAt
    have hd' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (σ t, 0)) (ψ (p (σ t))) := by
      rw [← hfix]
      exact ((hψ.contDiffOn_symm.contDiffAt (ψ.open_target.mem_nhds htO)).differentiableAt
        (by simp)).hasFDerivAt
    have hid : (fderiv ℝ ψ.symm (σ t, 0)).comp (fderiv ℝ ψ (p (σ t))) = .id ℝ E :=
      (hd'.comp _ hd).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
        (eventually_of_mem (ψ.open_source.mem_nhds hsrc) fun y hy => ψ.left_inv hy))
    have hzero : fderiv ℝ ψ (p (σ t)) (V (p (σ t))) = (w (σ t), (0 : F)) :=
      Prod.ext rfl (hψ.tangent _ hsrc ((hψ.mem_iff _ hsrc).2 (by rw [← hfix])))
    have hd'' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (σ t, 0)) (σ t, 0) := by
      simpa only [← hfix] using hd'
    have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun u => (σ u, (0 : F))) t hd''
      ((hσ t htε).prodMk (hasDerivAt_const t (0 : F)))
    refine ⟨?_, mem_univ _⟩
    rw [← hzero, ← ContinuousLinearMap.comp_apply, hid] at hcomp
    exact hcomp
  have hstart : γ t₀ = p (σ t₀) := by
    show γ t₀ = ψ.symm (σ t₀, 0)
    rw [hσ0, ← hψx, ψ.left_inv hx]
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t htab
  rw [ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ)
    (fun _ _ => hK.lipschitzOnWith) ht (fun t _ => ⟨hγ t, mem_univ _⟩) hδ hstart htab]
  refine (hψ.mem_iff _ (ψ.map_target (hab htab).2)).2 ?_
  rw [ψ.right_inv (hab htab).2]

/-- An integral curve in `L` covers a neighbourhood in `L` of each of its points. -/
lemma IsTangentChart.image_mem_nhdsWithin (hψ : IsTangentChart V L ψ)
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (hsmooth : ContDiff ℝ ∞ γ) (hL : ∀ t, γ t ∈ L)
    (hx : γ t₀ ∈ ψ.source) (hne : V (γ t₀) ≠ 0) {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    γ '' U ∈ 𝓝[L] γ t₀ := by
  have hd : HasFDerivAt ψ (fderiv ℝ ψ (γ t₀)) (γ t₀) :=
    ((hψ.contDiffOn.contDiffAt (ψ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ (γ t₀))) (ψ (γ t₀)) :=
    ((hψ.contDiffOn_symm.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hx))).differentiableAt
      (by simp)).hasFDerivAt
  have hid : (fderiv ℝ ψ.symm (ψ (γ t₀))).comp (fderiv ℝ ψ (γ t₀)) = .id ℝ E :=
    (hd'.comp _ hd).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (eventually_of_mem (ψ.open_source.mem_nhds hx) fun y hy => ψ.left_inv hy))
  set c := (fderiv ℝ ψ (γ t₀) (V (γ t₀))).1
  have hc : c ≠ 0 := fun h => hne <| by
    have h0 : fderiv ℝ ψ (γ t₀) (V (γ t₀)) = 0 := Prod.ext h (hψ.tangent _ hx (hL t₀))
    simpa [h0] using (DFunLike.congr_fun hid (V (γ t₀))).symm
  have hg : ContDiffAt ℝ ∞ (fun t => (ψ (γ t)).1) t₀ :=
    ((hψ.contDiffOn.contDiffAt (ψ.open_source.mem_nhds hx)).comp t₀ hsmooth.contDiffAt).fst
  have hgd : HasStrictDerivAt (fun t => (ψ (γ t)).1) c t₀ := by
    have h1 : HasDerivAt (fun t => (ψ (γ t)).1) c t₀ :=
      (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt.comp_hasDerivAt t₀
        (hd.comp_hasDerivAt t₀ (hγ t₀))
    simpa [h1.deriv] using hg.hasStrictDerivAt (by simp)
  have hU' : U ∩ γ ⁻¹' ψ.source ∈ 𝓝 t₀ :=
    inter_mem hU (hsmooth.continuous.continuousAt (ψ.open_source.mem_nhds hx))
  have hmap : (fun t => (ψ (γ t)).1) '' (U ∩ γ ⁻¹' ψ.source) ∈ 𝓝 (ψ (γ t₀)).1 := by
    rw [← hgd.map_nhds_eq hc]
    exact image_mem_map hU'
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1
    ((continuous_fst.continuousAt.comp (ψ.continuousAt hx)) hmap)
  refine mem_nhdsWithin.2 ⟨ψ.source ∩ N, ψ.open_source.inter hNo, ⟨hx, hxN⟩, ?_⟩
  rintro y ⟨⟨hy, hyN⟩, hyL⟩
  obtain ⟨t, ⟨htU, htsrc⟩, ht⟩ := hN hyN
  refine ⟨t, htU, ψ.injOn htsrc hy (Prod.ext ht ?_)⟩
  rw [(hψ.mem_iff _ htsrc).1 (hL t), (hψ.mem_iff _ hy).1 hyL]

end

/-- A curve with everywhere non-zero velocity takes the value `γ 0` only at the multiples of a
least positive period, once it takes it twice. -/
lemma exists_least_period {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E}
    {v : E} (hγ : HasDerivAt γ v 0) (hv : v ≠ 0) (hp : ∃ c, c ≠ 0 ∧ Periodic γ c) :
    ∃ T > 0, Periodic γ T ∧ ∀ c, Periodic γ c → ∃ k : ℤ, c = k * T := by
  let G : AddSubgroup ℝ :=
    { carrier := {c | Periodic γ c}
      add_mem' := fun ha hb => ha.add_period hb
      zero_mem' := fun t => by rw [add_zero]
      neg_mem' := fun ha => ha.neg }
  obtain ⟨U, hU, hUo, h0U⟩ := mem_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hγ.eventually_ne (c := γ 0) hv))
  have hdense : ¬ Dense (G : Set ℝ) := fun hd => by
    obtain ⟨c, ⟨hcU, hc0⟩, hc⟩ := hd.inter_open_nonempty (U \ {0})
      (hUo.sdiff isClosed_singleton) (by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hUo 0 h0U
        exact ⟨ε / 2, hb (by simp [abs_of_pos hε, hε]), by simp [hε.ne']⟩)
    exact hU hcU hc0 (by simpa using hc 0)
  obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic G).resolve_left hdense
  have hG : ∀ c, Periodic γ c ↔ ∃ k : ℤ, c = k * a := fun c => by
    show c ∈ G ↔ _
    rw [ha, AddSubgroup.mem_closure_singleton]
    simp [eq_comm]
  obtain ⟨c, hc0, hc⟩ := hp
  obtain ⟨k, rfl⟩ := (hG c).1 hc
  have ha0 : a ≠ 0 := fun h => hc0 (by rw [h, mul_zero])
  refine ⟨|a|, abs_pos.2 ha0, ?_, fun d hd => ?_⟩
  · rcases abs_choice a with h | h <;> rw [h]
    · exact (hG a).2 ⟨1, by simp⟩
    · exact ((hG a).2 ⟨1, by simp⟩).neg
  · obtain ⟨l, rfl⟩ := (hG d).1 hd
    rcases abs_choice a with h | h <;> rw [h]
    · exact ⟨l, rfl⟩
    · exact ⟨-l, by push_cast; ring⟩

/-- A compact set that is a straight line in smooth coordinates near each of its points, with a
smooth field of compact support tangent to it and nowhere zero on it, is the union of finitely many
disjoint closed integral curves, taken with period one. -/
theorem exists_orbits_of_tangentField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} (hS : IsCompact S)
    {V : E → E} (hV : ContDiff ℝ ∞ V) (hV' : HasCompactSupport V) (hne : ∀ x ∈ S, V x ≠ 0)
    (hchart : ∀ x ∈ S, ∃ ψ : OpenPartialHomeomorph E (ℝ × F),
      x ∈ ψ.source ∧ IsTangentChart V S ψ) :
    ∃ (n : ℕ) (c : Fin n → ℝ → E), (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, Periodic (c i) 1) ∧
      (∀ i j a b, c i a = c j b → i = j ∧ ∃ m : ℤ, b = a + m) ∧
      (∀ i t, ∃ r : ℝ, 0 < r ∧ deriv (c i) t = r • V (c i t)) ∧ ⋃ i, range (c i) = S := by
  classical
  obtain ⟨B, hB⟩ := hV'.exists_bound_of_continuous hV.continuous
  obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
    hV' one_ne_zero
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  choose γ hγ0 hγ using
    exists_integralCurve hK (L := ⟨B, hB0⟩) (fun x => hB x)
  have hsmooth : ∀ x, ContDiff ℝ ∞ (γ x) := fun x => contDiff_integralCurve hV (hγ x)
  have hmem : ∀ x ∈ S, ∀ t, γ x t ∈ S := fun x hx => by
    have hop : IsOpen {t | γ x t ∈ S} := isOpen_iff_mem_nhds.2 fun t ht => by
      obtain ⟨ψ, hψx, hψ⟩ := hchart _ ht
      exact hψ.eventually_mem hV hK (hγ x) hψx ht
    exact eq_univ_iff_forall.1 (IsClopen.eq_univ
      ⟨hS.isClosed.preimage (hsmooth x).continuous, hop⟩ ⟨0, show γ x 0 ∈ S by rwa [hγ0]⟩)
  have hopen : ∀ x ∈ S, ∀ t, ∀ U ∈ 𝓝 t, γ x '' U ∈ 𝓝[S] γ x t := fun x hx t U hU => by
    obtain ⟨ψ, hψx, hψ⟩ := hchart _ (hmem x hx t)
    exact hψ.image_mem_nhdsWithin (hγ x) (hsmooth x) (hmem x hx) hψx (hne _ (hmem x hx t)) hU
  have heq : ∀ x y, y ∈ range (γ x) → range (γ y) = range (γ x) := by
    rintro x _ ⟨t, rfl⟩
    rw [integralCurve_unique hK (hγ (γ x t)) (fun u => (hγ x _).comp_add_const u t) (t₀ := 0)
      (by rw [hγ0, zero_add])]
    exact (Homeomorph.addRight t).surjective.range_comp (γ x)
  have hper : ∀ x ∈ S, ∃ c, c ≠ 0 ∧ Periodic (γ x) c := fun x hx => by
    by_contra! hnp
    have hinj : Injective (γ x) := fun a b hab =>
      (eq_of_sub_eq_zero (by_contra fun hne => hnp _ hne (periodic_integralCurve hK (hγ x) hab))).symm
    -- the range is closed in `S`
    have hclosed : IsClosed (range (γ x)) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have hyS : y ∈ S := hS.isClosed.closure_subset_iff.2 (range_subset_iff.2 (hmem x hx)) hy
      obtain ⟨N, hNo, hyN, hN⟩ := mem_nhdsWithin.1 (hopen y hyS 0 univ univ_mem)
      obtain ⟨z, hzN, t, rfl⟩ := mem_closure_iff.1 hy N hNo (hγ0 y ▸ hyN)
      obtain ⟨s, -, hs⟩ := hN ⟨hzN, hmem x hx t⟩
      rw [← heq x _ ⟨t, rfl⟩, heq y _ ⟨s, hs⟩]
      exact ⟨0, hγ0 y⟩
    have hc : IsCompact (range (γ x)) :=
      hS.of_isClosed_subset hclosed (range_subset_iff.2 (hmem x hx))
    -- an injective curve onto it would be a homeomorphism of the line
    obtain ⟨f, hf⟩ : ∃ f : ℝ ≃ range (γ x), ∀ t, (f t : E) = γ x t :=
      ⟨Equiv.ofInjective _ hinj, fun _ => rfl⟩
    have hfo : IsOpenMap f := fun U hU => isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨N, hNo, hyN, hN⟩ := mem_nhdsWithin.1 (hopen x hx t U (hU.mem_nhds ht))
      refine mem_of_superset ((hNo.preimage continuous_subtype_val).mem_nhds
        (show (f t : E) ∈ N from hf t ▸ hyN)) ?_
      rintro ⟨_, u, rfl⟩ hz
      obtain ⟨v, hv, hv'⟩ := hN ⟨hz, hmem x hx u⟩
      exact ⟨v, hv, Subtype.ext ((hf v).trans hv')⟩
    have hfc : Continuous f :=
      continuous_induced_rng.2 ((hsmooth x).continuous.congr fun t => (hf t).symm)
    have := isCompact_iff_compactSpace.1 hc
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ)
      (f.toHomeomorphOfContinuousOpen hfc hfo).symm.compactSpace
  -- finitely many integral curves cover `S`
  choose N hNo hxN hN using fun x : S =>
    mem_nhdsWithin.1 (hγ0 x.1 ▸ hopen x x.2 0 univ univ_mem)
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover N hNo fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxN _⟩
  let O : Finset (Set E) := t.image fun x => range (γ x.1)
  have hO : ∀ o : O, ∃ x, x ∈ S ∧ range (γ x) = o.1 := fun o => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 o.2
    exact ⟨x.1, x.2, hx⟩
  choose base hbase hrange using hO
  choose T hT hTper hTall using fun o : O => exists_least_period (hγ (base o) 0)
    (by rw [hγ0]; exact hne _ (hbase o)) (hper _ (hbase o))
  let e := O.equivFin.symm
  have hd : ∀ o u, HasDerivAt (fun u => γ (base o) (T o * u))
      (T o • V (γ (base o) (T o * u))) u := fun o u =>
    (hγ (base o) (T o * u)).scomp u (by simpa using (hasDerivAt_id u).const_mul (T o))
  refine ⟨O.card, fun i u => γ (base (e i)) (T (e i) * u),
    fun i => (hsmooth _).comp (contDiff_const.mul contDiff_id), fun i u => ?_,
    fun i j a b hab => ?_, fun i u => ⟨T (e i), hT _, (hd _ u).deriv⟩,
    subset_antisymm (iUnion_subset fun i => range_subset_iff.2 fun u => hmem _ (hbase (e i)) _)
      fun y hy => ?_⟩
  · simp only [mul_add, mul_one]
    exact hTper (e i) _
  · simp only at hab
    have hij : e i = e j := Subtype.ext <| by
      rw [← hrange, ← hrange, ← heq _ _ ⟨T (e i) * a, rfl⟩, hab, heq _ _ ⟨T (e j) * b, rfl⟩]
    refine ⟨e.injective hij, ?_⟩
    rw [← hij] at hab
    obtain ⟨k, hk⟩ := hTall (e i) _ (periodic_integralCurve hK (hγ _) hab)
    exact ⟨k, mul_left_cancel₀ (hT (e i)).ne' (by rw [mul_add]; linarith)⟩
  obtain ⟨x, hxt, hyN⟩ := mem_iUnion₂.1 (ht hy)
  obtain ⟨s, -, hs⟩ := hN x ⟨hyN, hy⟩
  set o : O := ⟨range (γ x.1), Finset.mem_image.2 ⟨x, hxt, rfl⟩⟩
  obtain ⟨u, hu⟩ : y ∈ range (γ (base o)) := (hrange o).symm ▸ ⟨s, hs⟩
  refine mem_iUnion.2 ⟨O.equivFin o, u / T o, ?_⟩
  show γ (base (e (O.equivFin o))) (T (e (O.equivFin o)) * (u / T o)) = y
  rw [show e (O.equivFin o) = o from O.equivFin.symm_apply_apply o,
    mul_div_cancel₀ _ (hT o).ne', hu]

/-- A compact set of space that is a straight line in smooth coordinates near each of its points,
with a smooth bounded Lipschitz field tangent to it and nowhere zero on it, is a link whose
velocity is everywhere a positive multiple of the field. -/
theorem Link.exists_of_tangentField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV : ContDiff ℝ ∞ V)
    (hV' : HasCompactSupport V) (hne : ∀ x ∈ S, V x ≠ 0)
    (hchart : ∀ x ∈ S, ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × F),
      x ∈ ψ.source ∧ IsTangentChart V S ψ) :
    ∃ L : Link, L.image = S ∧
      ∀ i t, ∃ r : ℝ, 0 < r ∧ deriv (L.curve i) t = r • V (L.curve i t) := by
  obtain ⟨n, c, hc, hper, hinj, hd, hU⟩ := exists_orbits_of_tangentField hS hV hV' hne hchart
  exact ⟨{
    numComponents := n
    curve := c
    smooth := hc
    periodic := hper
    deriv_ne_zero := fun i t h => by
      obtain ⟨r, hr, e⟩ := hd i t
      exact smul_ne_zero hr.ne' (hne _ (hU ▸ mem_iUnion.2 ⟨i, t, rfl⟩)) (e.symm.trans h)
    eq_imp := hinj }, hU, hd⟩

end Canon
