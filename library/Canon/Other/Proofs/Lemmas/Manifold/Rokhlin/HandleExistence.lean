import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleLinking
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains

/-!
# A cocycle of a filling with given values on the meridians

In a thin band about the lower level the orbits project the part off the cores to the exterior of
the attaching circles. A closed cochain of the exterior thus shows that the combination of the
cocycles of the cores with its values on the meridians is a coboundary on the band, and after
subtracting this coboundary it extends by zero to a cocycle of the filling.

## Main results

* `Canon.Bordism.MiddleHandles.exists_cocycle_of_exteriorCochain`
-/

noncomputable section

open Set Filter Topology
open scoped Real ComplexConjugate Manifold ContDiff

namespace Canon

open BoxCochain

section

variable {X : Type} [TopologicalSpace X]

/-- Subdivision does not change the value of a closed cochain on a cycle. -/
theorem IsClosedOn.evalChain_iterate_subdivideChain {n : ℕ} {O : Set X}
    {a : SingularSimplex X (n + 1) → ℝ} (ha : IsClosedOn a O) {z : singularChains X (n + 1)}
    (hz : z ∈ chainsWithin O (n + 1)) (hz0 : singularBoundary X n z = 0) (r : ℕ) :
    evalChain a ((subdivideChain X (n + 1))^[r] z) = evalChain a z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    set w := (subdivideChain X (n + 1))^[r] z with hw
    have hw0 : singularBoundary X n w = 0 := by
      rw [hw, singularBoundary_iterate_subdivideChain, hz0, iterate_map_zero]
    have hwO : w ∈ chainsWithin O (n + 1) := iterate_subdivideChain_mem_chainsWithin hz r
    have hT : chainHomotopy X (n + 1) w ∈ chainsWithin O (n + 2) := by
      refine map_mem_of_mem_chainsOf _ (fun σ hσ => ?_) hwO
      rw [chainHomotopy_toChain]
      exact pushChain_mem σ (fun t => hσ ⟨t, rfl⟩) _
    have h := singularBoundary_chainHomotopy (k := n) w
    rw [hw0, map_zero, add_zero] at h
    have h' := ha _ hT
    rw [h, map_sub, sub_eq_zero] at h'
    rw [Function.iterate_succ_apply', ← hw, ← h', ih]

/-- A closed cochain which is on the small simplices the coboundary of one cochain takes the
value zero on the cycles. -/
theorem IsClosedOn.vanishesOnRelCycles_of_small {ι : Type*} {U : ι → Set X} {O : Set X}
    {a : SingularSimplex X 2 → ℝ} (ha : IsClosedOn a O) (hU : ∀ i, IsOpen (U i))
    (hO : ∀ x ∈ O, ∃ i, x ∈ U i) (g : SingularSimplex X 1 → ℝ)
    (hg : ∀ i (σ : SingularSimplex X 2), range σ ⊆ U i → a σ = coboundaryOne g σ) :
    VanishesOnRelCycles a ∅ O := by
  intro z hz hz0
  rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz0
  obtain ⟨r, hr⟩ := (eventually_iterate_subdivideChain_mem_of_within hU hO hz).exists
  have key : smallChains U 2 ≤
      (evalChain a).eqLocus ((evalChain g).comp (singularBoundary X 1)) :=
    chainsOf_le fun σ ⟨i, hσ⟩ => by
      show evalChain a σ.toChain = evalChain g (singularBoundary X 1 σ.toChain)
      rw [evalChain_toChain, hg i σ hσ, coboundaryOne_eq_evalChain]
  rw [← ha.evalChain_iterate_subdivideChain hz hz0 r]
  refine (key hr).trans ?_
  rw [AddMonoidHom.comp_apply, singularBoundary_iterate_subdivideChain, hz0, iterate_map_zero,
    map_zero]

end

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier} {H : W.MiddleHandles f a b ι ι'} {l h : ℝ}

variable (H) in
/-- The part of the filling filled by the orbits, projected along them to the exterior of the
attaching circles. -/
theorem exists_orbitProjection :
    ∃ prj : C(↥(f ⁻¹' Ioo H.lo H.hi \ ⋃ j, H.chart j '' saddleAxes H.width H.lo H.hi (H.value j)),
      ↥(⋃ j, coreCircle (H.tube j))ᶜ), ∀ (q : ↥(f ⁻¹' Ioo H.lo H.hi \ ⋃ j,
        H.chart j '' saddleAxes H.width H.lo H.hi (H.value j)))
        (x : ↥(⋃ j, coreCircle (H.tube j))ᶜ),
        ∀ t ∈ Ioo H.lo H.hi, (q : W.carrier) = H.orbit (x.1, t) → prj q = x := by
  classical
  set D : Set (N.carrier × ℝ) := (⋃ j, coreCircle (H.tube j))ᶜ ×ˢ Ioo H.lo H.hi
  let φ : D → W.carrier := fun p => H.orbit p.1
  have hloc : ∀ p : D, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ H.orbit p.1 :=
    fun p => H.orbit_isLocalDiffeomorphAt p.1.1 p.2.1 p.1.2 p.2.2
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun p =>
    ((hloc p).contMDiffAt.continuousAt).comp continuous_subtype_val.continuousAt
  have hclosed : IsClosed (⋃ j, coreCircle (H.tube j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range ((H.continuous_tube j).comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hD : IsOpen D := hclosed.isOpen_compl.prod isOpen_Ioo
  have hemb : IsOpenEmbedding φ := by
    refine .of_continuous_injective_isOpenMap hcont
      (fun p q e => Subtype.ext (H.orbit_injOn p.2 q.2 e)) fun O hO => ?_
    have hO' : IsOpen (Subtype.val '' O : Set (N.carrier × ℝ)) := hD.isOpenMap_subtype_val O hO
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hΦ, heq⟩ := hloc p
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hO'.inter Φ.open_source) inter_subset_right).mem_nhds
        ⟨_, ⟨mem_image_of_mem _ hp, hΦ⟩, (heq hΦ).symm⟩) ?_
    rintro _ ⟨_, ⟨⟨q, hq, rfl⟩, hqΦ⟩, rfl⟩
    exact ⟨q, hq, heq hqΦ⟩
  have hr : range φ =
      f ⁻¹' Ioo H.lo H.hi \ ⋃ j, H.chart j '' saddleAxes H.width H.lo H.hi (H.value j) := by
    rw [← H.orbit_image]
    exact (range_comp H.orbit Subtype.val).trans (by rw [Subtype.range_coe])
  let e := (hemb.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)
  let pr : C(↥D, ↥(⋃ j, coreCircle (H.tube j))ᶜ) :=
    ⟨fun p => ⟨p.1.1, p.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨pr.comp ⟨e.symm, e.symm.continuous⟩, fun q x t ht hq => ?_⟩
  have he : e ⟨(x.1, t), x.2, ht⟩ = q := Subtype.ext hq.symm
  show pr (e.symm q) = x
  rw [← he, e.symm_apply_apply]
  rfl

variable (hl : H.IsWindow l h)

/-- In a thin band about the lower level the axes lie in the cores of the boxes. -/
theorem mem_closure_core_of_mem_saddleAxes {q : W.carrier} {j : Fin H.count}
    (hq : q ∈ H.chart j '' saddleAxes H.width H.lo H.hi (H.value j)) (hlq : l < f q)
    (hqv : f q < H.value j) :
    q ∈ closure (handleBox hl j '' {w | offCorePair w = 0}) := by
  obtain ⟨p, ⟨hp, hax⟩, rfl⟩ := hq
  rw [H.chart_height j p hp] at hlq hqv
  have h2 : p.2 = 0 := hax.resolve_left fun e => by
    rw [e, norm_zero] at hqv
    nlinarith [sq_nonneg ‖p.2‖]
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  have hlt : ‖p.1‖ < (H.boxRadii l h j).1 := by
    refine lt_of_pow_lt_pow_left₀ 2 hp1.le ?_
    rw [(hl.radii_sq j).1]
    rw [h2, norm_zero] at hlq
    linarith
  obtain ⟨w, hw⟩ := exists_saddleBox_eq (δ := H.width) hp1 hp2 (.inr h2) hlt
    (by rw [h2, norm_zero]; exact hp2)
  exact subset_closure ⟨w, (saddleBox_snd_eq_zero_iff H.width_pos).1 (hw ▸ h2),
    congrArg (H.chart j) hw⟩

/-- The part of a box off both planes in a thin band about the level, as pairs of numbers with
the directions of the chart: the orbit through a point starts at the tube point of the pair. -/
theorem exists_boxPairs (j : Fin H.count) :
    ∃ P : C(↥({w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0}), nonzeroPairs),
      (∀ e : SingularSimplex ↥({w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0}) 1,
        planeTurns firstOfPair (P.comp e) = -planeTurns offCocorePair
            ((subtypeInclusion _).comp e) ∧
          planeTurns secondOfPair (P.comp e) = planeTurns offCorePair
            ((subtypeInclusion _).comp e)) ∧
      ∀ w : ↥{w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0},
        handleBox hl j w.1 = H.orbit (H.tube j (pairDirection (P w)), f (handleBox hl j w.1)) := by
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  have hw := H.width_pos
  set S := saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2
  set Ω := {w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0}
  let sq := (isOpenEmbedding_squeeze H.width).isEmbedding.toHomeomorph
  have hin : ∀ w : Fin 4 → ℝ, ‖(S w).1‖ • (S w).2 ∈ range (squeeze H.width) := fun w => by
    obtain ⟨v, hv⟩ := exists_squeeze_eq hw (z := ‖(S w).1‖ • (S w).2) (by
      rw [norm_smul, norm_norm]
      exact (hl.saddleBox_spec j w).1.1)
    exact ⟨v, hv⟩
  have hScont : Continuous S := (isOpenEmbedding_saddleBox hw).continuous
  have hne1 : ∀ w : Ω, (S w).1 ≠ 0 := fun w => mt (saddleBox_fst_eq_zero_iff hw).1 w.2.2
  have hne2 : ∀ w : Ω, (S w).2 ≠ 0 := fun w => mt (saddleBox_snd_eq_zero_iff hw).1 w.2.1
  let v : C(↥Ω, ℂ) := ⟨fun w => sq.symm ⟨_, hin w.1⟩, sq.symm.continuous.comp
    (Continuous.subtype_mk ((hScont.fst.norm.smul hScont.snd).comp continuous_subtype_val)
      fun w => hin w.1)⟩
  have hv : ∀ w : Ω, squeeze H.width (v w) = ‖(S w).1‖ • (S w).2 := fun w =>
    congrArg Subtype.val (sq.apply_symm_apply ⟨_, hin w.1⟩)
  have hv0 : ∀ w : Ω, v w ≠ 0 := fun w e => by
    have h0 := hv w
    rw [e, squeeze_zero] at h0
    exact smul_ne_zero (norm_ne_zero_iff.2 (hne1 w)) (hne2 w) h0.symm
  refine ⟨⟨fun w => ⟨((S w).1, v w), hne1 w, hv0 w⟩,
    ((hScont.fst.comp continuous_subtype_val).prodMk v.continuous).subtype_mk _⟩,
    fun e => ⟨?_, ?_⟩, fun w => ?_⟩
  · let J : C(Fin 4 → ℝ, ℂ) := ⟨fun w => Complex.I * conj (offCocorePair w), by fun_prop⟩
    have h1 := planeTurns_conj (a := offCocorePair) (b := J) (e := (subtypeInclusion Ω).comp e)
      (e' := (subtypeInclusion Ω).comp e) Complex.I_ne_zero (fun t => (e t).2.2) fun t => rfl
    rw [← h1]
    refine planeTurns_congr (fun t => ?_) fun t => ?_
    · exact mul_ne_zero Complex.I_ne_zero ((map_ne_zero _).2 (e t).2.2)
    · obtain ⟨r, -, hr, -, e1, -⟩ := exists_pos_saddleBox_eq hw hp1 hp2 (e t).1
      exact ⟨r, hr, e1⟩
  · refine planeTurns_congr (fun t => (e t).2.1) fun t => ?_
    obtain ⟨-, s, -, hs, -, e2⟩ := exists_pos_saddleBox_eq hw hp1 hp2 (e t).1
    have h0 := hv (e t)
    rw [squeeze_eq hw, e2, smul_smul] at h0
    refine ⟨(H.width * (√(1 + ‖v (e t)‖ ^ 2))⁻¹)⁻¹ * (‖(S (e t).1).1‖ * s),
      mul_pos (by positivity) (mul_pos (norm_pos_iff.2 (hne1 _)) hs), ?_⟩
    show v (e t) = _
    rw [mul_smul]
    refine (inv_smul_smul₀ (by positivity : (H.width * (√(1 + ‖v (e t)‖ ^ 2))⁻¹) ≠ 0) _).symm.trans
      (congrArg _ h0)
  · show H.chart j (S w) = _
    refine (congrArg (H.chart j) ?_).trans (H.orbit_tube j _ _ (hv0 w) _
      ⟨hl.lo_lt.trans (handleBox_height hl j _).1, (handleBox_height hl j _).2.trans hl.lt_hi⟩).symm
    have hfw : H.value j - f (handleBox hl j w) = ‖(S w).1‖ ^ 2 - ‖(S w).2‖ ^ 2 := by
      rw [show f (handleBox hl j w) = H.value j - ‖(S w).1‖ ^ 2 + ‖(S w).2‖ ^ 2 from
        H.chart_height j _ (hl.saddleBox_spec j w).1]
      ring
    have hn := norm_pos_iff.2 (hne1 w)
    have hr : saddleRadius ‖squeeze H.width (v w)‖ (H.value j - f (handleBox hl j w)) =
        ‖(S w).1‖ := by
      rw [hfw, hv, norm_smul, norm_norm]
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).1 ?_
      show saddleRadius _ _ ^ 2 = _
      rw [saddleRadius_sq, show (‖(S w).1‖ ^ 2 - ‖(S w).2‖ ^ 2) ^ 2 +
        4 * (‖(S w).1‖ * ‖(S w).2‖) ^ 2 = (‖(S w).1‖ ^ 2 + ‖(S w).2‖ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
    refine Prod.ext ?_ ?_
    · show (S w).1 = saddleRadius ‖squeeze H.width (v w)‖ _ • (‖(S w).1‖⁻¹ • (S w).1)
      rw [hr, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    · show (S w).2 = (saddleRadius ‖squeeze H.width (v w)‖ _)⁻¹ • squeeze H.width (v w)
      rw [hr, hv, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]

/-- In a thin band about the lower level the combination of the cocycles of the cores with minus
the values of a closed cochain of the exterior on the meridians is a coboundary. -/
theorem exists_bandPrimitive (hfc : Continuous f) {a' : ℝ} (ha' : a' < b ∧ ∀ j, a' < H.value j)
    {ψ : Fin H.count → SingularSimplex W.carrier 2 → ℝ}
    (hψ : ∀ j, IsClosedOn (ψ j) {x | l < f x} ∧
      (∀ i τ, ψ j ((handleBox hl i).comp τ) =
        if j = i then planeCocycle offCorePair τ else 0) ∧
      ∀ σ : SingularSimplex W.carrier 2,
        range σ ⊆ {x | l < f x} \ closure (handleBox hl j '' {w | offCorePair w = 0}) → ψ j σ = 0)
    (μ : Fin H.count → C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ))
    (hμ : ∀ j z, (μ j z : N.carrier) = H.tube j (1, (z : ℂ)))
    {u : SingularSimplex ↥(⋃ i, coreCircle (H.tube i))ᶜ 1 → ℝ} (hu : IsClosedOn u univ) :
    ∃ h₀ : SingularSimplex W.carrier 1 → ℝ,
      ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | l < f x ∧ f x < a'} →
        coboundaryOne h₀ σ = ∑ j, -u (circleEdge (μ j)) * ψ j σ := by
  classical
  set S : Set W.carrier := {x | l < f x ∧ f x < a'}
  have hS : IsOpen S := (isOpen_lt continuous_const hfc).inter (isOpen_lt hfc continuous_const)
  obtain ⟨prj, hprj⟩ := H.exists_orbitProjection
  let lam : Fin H.count → C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ) := fun j =>
    ⟨fun z => ⟨H.tube j (z, 1), H.tube_notMem_circles j one_ne_zero⟩,
      Continuous.subtype_mk ((H.continuous_tube j).comp (continuous_id.prodMk continuous_const)) _⟩
  choose P hPt hPo using exists_boxPairs hl
  choose k hk using fun j => exists_eq_turns_tube j hu (μ j) (lam j) (hμ j) fun z => rfl
  let c : Fin H.count → ℝ := fun j => -u (circleEdge (μ j))
  let y₀ : SingularSimplex W.carrier 2 → ℝ := fun σ => ∑ j, c j * ψ j σ
  have hy₀ : IsClosedOn y₀ {x | l < f x} := fun z hz => by
    rw [evalChain_sum_smul, Finset.sum_eq_zero fun i _ => by rw [(hψ i).1 z hz, mul_zero]]
  -- the cover of the band
  let core : Fin H.count → Set W.carrier := fun j =>
    closure (handleBox hl j '' {w | offCorePair w = 0})
  let U : Option (Fin H.count) → Set W.carrier := fun o =>
    o.elim (S \ ⋃ j, core j) fun j => S ∩ range (handleBox hl j)
  have hU : ∀ o, IsOpen (U o) := by
    rintro (_ | j)
    exacts [hS.sdiff (isClosed_iUnion_of_finite fun j => isClosed_closure),
      hS.inter (isOpenEmbedding_handleBox hl j).isOpen_range]
  have hcover : ∀ x ∈ S, ∃ o, x ∈ U o := fun x hx => by
    by_cases hc : x ∈ ⋃ j, core j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      exact ⟨some j, hx, image_subset_range _ _ (closure_core_inter_subset hl j ⟨hx.1, hj⟩)⟩
    · exact ⟨none, hx, hc⟩
  -- the projection of the band off the cores
  have hmem : ∀ x : ↥(S \ ⋃ j, core j), (x : W.carrier) ∈
      f ⁻¹' Ioo H.lo H.hi \ ⋃ j, H.chart j '' saddleAxes H.width H.lo H.hi (H.value j) := fun x =>
    ⟨⟨hl.lo_lt.trans x.2.1.1, (x.2.1.2.trans ha'.1).trans H.lt_hi⟩, fun hm => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact x.2.2 (mem_iUnion_of_mem j
        (mem_closure_core_of_mem_saddleAxes hl hj x.2.1.1 (x.2.1.2.trans (ha'.2 j))))⟩
  let prj₀ : C(↥(S \ ⋃ j, core j), ↥(⋃ i, coreCircle (H.tube i))ᶜ) :=
    prj.comp ⟨fun x => ⟨x.1, hmem x⟩, continuous_subtype_val.subtype_mk _⟩
  have hξ : ∀ j w, handleBox hl j w ∈ S → offCocorePair w ≠ 0 := fun j w hS' h0 =>
    (hS'.2.trans (ha'.2 j)).not_ge (closure_cocore_subset hl j
      (subset_closure ⟨w, h0, rfl⟩))
  have hη : ∀ j w, handleBox hl j w ∈ S → handleBox hl j w ∉ core j → offCorePair w ≠ 0 :=
    fun j w _ hc h0 => hc (subset_closure ⟨w, h0, rfl⟩)
  let K : Fin H.count → (Fin 4 → ℝ) → ℝ := fun j w =>
    if hw : w ∈ {w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0} then k j (P j ⟨w, hw⟩)
    else 0
  let gj : Fin H.count → SingularSimplex (Fin 4 → ℝ) 1 → ℝ := fun j e =>
    u (circleEdge (lam j)) * -planeTurns offCocorePair e +
      u (circleEdge (μ j)) * planeTurns offCorePair e +
        (K j (e (simplexVertex 1)) - K j (e (simplexVertex 0)))
  let g : SingularSimplex W.carrier 1 → ℝ := fun e =>
    if he : range e ⊆ S \ ⋃ j, core j then
      -u (prj₀.comp (⟨fun t => ⟨e t, he ⟨t, rfl⟩⟩, e.continuous.subtype_mk _⟩ :
        SingularSimplex ↥(S \ ⋃ j, core j) 1))
    else ∑ j, boxPullback (handleBox hl j) (fun e => -gj j e) e
  -- on a box the projection turns as the pairs of directions
  have hbox : ∀ j (e : SingularSimplex (Fin 4 → ℝ) 1), (∀ t, handleBox hl j (e t) ∈ S) →
      g ((handleBox hl j).comp e) = -gj j e := by
    intro j e he
    simp only [g]
    split_ifs with hc
    · have hΩ : ∀ t, e t ∈ {w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0} := fun t =>
        ⟨hη j _ (he t) fun hm => (hc ⟨t, rfl⟩).2 (mem_iUnion_of_mem j hm), hξ j _ (he t)⟩
      let eΩ : SingularSimplex ↥{w : Fin 4 → ℝ | offCorePair w ≠ 0 ∧ offCocorePair w ≠ 0} 1 :=
        ⟨fun t => ⟨e t, hΩ t⟩, e.continuous.subtype_mk _⟩
      have heq : prj₀.comp (⟨fun t => ⟨(handleBox hl j).comp e t, hc ⟨t, rfl⟩⟩,
          ((handleBox hl j).comp e).continuous.subtype_mk _⟩ :
            SingularSimplex ↥(S \ ⋃ j, core j) 1) = (H.tubePairs j).comp ((P j).comp eΩ) :=
        ContinuousMap.ext fun t => hprj _ (H.tubePairs j (P j (eΩ t))) _
          ⟨hl.lo_lt.trans (handleBox_height hl j (e t)).1,
            (handleBox_height hl j (e t)).2.trans hl.lt_hi⟩ (hPo j (eΩ t))
      rw [heq, hk j, (hPt j eΩ).1, (hPt j eΩ).2]
      simp only [gj, K, dif_pos (hΩ _)]
      rfl
    · rw [Finset.sum_eq_single j (fun i _ hi => boxPullback_eq_zero fun τ hτ => by
        have h0 := DFunLike.congr_fun hτ (simplexVertex 0)
        exact absurd ⟨_, rfl⟩ (disjoint_left.1 (pairwise_disjoint_range_handleBox hl hi)
          ⟨_, h0⟩)) (fun hj => absurd (Finset.mem_univ j) hj),
        boxPullback_comp (isOpenEmbedding_handleBox hl j).injective]
  have hsmall : ∀ o (σ : SingularSimplex W.carrier 2), range σ ⊆ U o →
      y₀ σ = coboundaryOne g σ := by
    rintro (_ | j) σ hσ
    · have hψ0 : y₀ σ = 0 := Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
        ((hψ i).2.2 σ fun x hx => ⟨(hσ hx).1.1, fun hc => (hσ hx).2 (mem_iUnion_of_mem i hc)⟩)
      let σ' : SingularSimplex ↥(S \ ⋃ j, core j) 2 :=
        ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
      have hgf : ∀ i, g (σ.face i) = -u (prj₀.comp (σ'.face i)) := fun i =>
        (dif_pos (show range (σ.face i) ⊆ S \ ⋃ j, core j from
          (range_comp_subset_range _ σ).trans hσ)).trans rfl
      have h0 := (hu.comp_continuous prj₀) σ'.toChain (by
        rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
      rw [← coboundaryOne_eq_evalChain] at h0
      rw [hψ0, coboundaryOne, hgf, hgf, hgf]
      simp only [coboundaryOne] at h0
      linarith
    · obtain ⟨τ, rfl⟩ := exists_comp_eq (isOpenEmbedding_handleBox hl j).isEmbedding
        (hσ.trans inter_subset_right)
      have hτS : ∀ t, handleBox hl j (τ t) ∈ S := fun t => (hσ ⟨t, rfl⟩).1
      have hψ0 : y₀ ((handleBox hl j).comp τ) = c j * planeCocycle offCorePair τ := by
        simp only [y₀, (hψ _).2.1]
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
          (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl]
      have hgf : ∀ i, g (SingularSimplex.face ((handleBox hl j).comp τ) i) = -gj j
          (SingularSimplex.face τ i) :=
        fun i => hbox j (SingularSimplex.face τ i) fun t => hτS _
      have h0 := planeTurns_triangle (a := offCocorePair) (σ := τ) fun t => hξ j _ (hτS t)
      have hv : ∀ (i : Fin 3) (m : Fin 2), SingularSimplex.face τ i (simplexVertex m) =
          τ (simplexVertex (i.succAbove m)) := fun i m =>
        congrArg τ (stdSimplex.map_vertex i.succAbove m)
      rw [hψ0, coboundaryOne, hgf, hgf, hgf, planeCocycle]
      simp only [gj, hv, c]
      simp [Fin.succAbove]
      linear_combination (-u (circleEdge (lam j))) * h0
  -- the combination is a coboundary on the band
  obtain ⟨h₀, -, hh₀⟩ := ((show IsClosedOn y₀ S from fun z hz => hy₀ z
    (chainsWithin_mono (fun x hx => hx.1) hz)).vanishesOnRelCycles_of_small hU hcover g
    hsmall).exists_primitive
  exact ⟨h₀, fun σ hσ => (coboundaryOne_eq_evalChain h₀ σ).trans (hh₀ σ hσ)⟩

/-- A closed cochain of the exterior of the attaching circles gives a cocycle of the filling,
zero below and above the middle band, with minus its values on the meridians as values across
the cocores. -/
theorem exists_cocycle_of_exteriorCochain (hf : W.IsOrderedMorse f a b)
    {τ' : Fin H.count → SingularSimplex (Fin 4 → ℝ) 2}
    (hτ' : ∀ j, planeCocycle offCorePair (τ' j) = 1)
    (hτb : ∀ j i t, f (handleBox hl j ((τ' j).face i t)) = b)
    (μ : Fin H.count → C(Circle, ↥(⋃ i, coreCircle (H.tube i))ᶜ))
    (hμ : ∀ j z, (μ j z : N.carrier) = H.tube j (1, (z : ℂ)))
    {u : SingularSimplex ↥(⋃ i, coreCircle (H.tube i))ᶜ 1 → ℝ} (hu : IsClosedOn u univ) :
    ∃ y ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier),
      (∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → y σ = 0) ∧
      (∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → y σ = 0) ∧
      ∀ j, y ((handleBox hl j).comp (τ' j)) = -u (circleEdge (μ j)) := by
  classical
  have hfc : Continuous f := hf.isAdapted.isMorse.1.continuous
  obtain ⟨a', haa', ha'⟩ : ∃ a', a < a' ∧ a' < b ∧ ∀ j, a' < H.value j := by
    have : ∀ᶠ t in 𝓝[>] a, t < b ∧ ∀ j, t < H.value j :=
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hf.lt)).and
        (eventually_all.2 fun j =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (H.value_mem j).1))
    obtain ⟨t, ht, h⟩ := ((eventually_mem_nhdsWithin (a := a) (s := Ioi a)).and this).exists
    exact ⟨t, ht, h⟩
  set S : Set W.carrier := {x | l < f x ∧ f x < a'}
  obtain ⟨ψ, hψ⟩ := exists_coreCocycles hl hf
  let c : Fin H.count → ℝ := fun j => -u (circleEdge (μ j))
  let y₀ : SingularSimplex W.carrier 2 → ℝ := fun σ => ∑ j, c j * ψ j σ
  have hy₀ : IsClosedOn y₀ {x | l < f x} := fun z hz => by
    rw [evalChain_sum_smul, Finset.sum_eq_zero fun i _ => by rw [(hψ i).1 z hz, mul_zero]]
  obtain ⟨h₀, hh₀⟩ := exists_bandPrimitive hl hfc ha'
    (fun j => ⟨(hψ j).1, (hψ j).2.1, (hψ j).2.2.1⟩) μ hμ hu
  let h₁ : SingularSimplex W.carrier 1 → ℝ := fun e => if range e ⊆ S then h₀ e else 0
  let y₁ : SingularSimplex W.carrier 2 → ℝ := fun σ =>
    if range σ ⊆ {x | f x < a'} then 0 else y₀ σ - coboundaryOne h₁ σ
  have heq : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | l < f x} →
      y₁ σ = y₀ σ - coboundaryOne h₁ σ := fun σ hσ => by
    simp only [y₁]
    split_ifs with hlow
    · have hS' : range σ ⊆ S := fun x hx => ⟨hσ hx, hlow hx⟩
      have : coboundaryOne h₁ σ = coboundaryOne h₀ σ := by
        have hf' : ∀ i, h₁ (σ.face i) = h₀ (σ.face i) := fun i =>
          if_pos (show range (σ.face i) ⊆ S from (range_comp_subset_range _ σ).trans hS')
        simp only [coboundaryOne, hf']
      rw [this, hh₀ σ hS', sub_self]
    · rfl
  let V : Bool → Set W.carrier := fun o => bif o then {x | l < f x} else {x | f x < a'}
  have hVclosed : ∀ o, IsClosedOn y₁ (V o) := by
    rintro (_ | _) z hz
    · exact evalChain_eq_zero_of_mem_chainsWithin (fun σ hσ => if_pos hσ)
        (singularBoundary_mem_chainsWithin hz)
    · have hb := singularBoundary_mem_chainsWithin hz
      have e : evalChain y₁ (singularBoundary W.carrier 2 z) =
          (evalChain y₀ - (evalChain h₁).comp (singularBoundary W.carrier 1))
            (singularBoundary W.carrier 2 z) := by
        refine (chainsOf_le (H := (evalChain y₁).eqLocus
          (evalChain y₀ - (evalChain h₁).comp (singularBoundary W.carrier 1))) (fun σ hσ => ?_) hb
              :)
        show evalChain y₁ σ.toChain = evalChain y₀ σ.toChain -
          evalChain h₁ (singularBoundary W.carrier 1 σ.toChain)
        rw [evalChain_toChain, evalChain_toChain, ← coboundaryOne_eq_evalChain]
        exact heq σ hσ
      rw [e, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, singularBoundary_boundary, map_zero,
        hy₀ z hz, sub_zero]
  obtain ⟨y, hy, hyV⟩ := exists_isClosedOn_eq_on_small (U := V) (O := univ)
    (by rintro (_ | _); exacts [isOpen_lt hfc continuous_const, isOpen_lt continuous_const hfc])
    (fun x _ => (lt_or_ge (f x) a').elim (fun e => ⟨false, e⟩)
      fun e => ⟨true, (hl.lt_a.trans haa').trans_le e⟩) hVclosed
  have hya : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → y σ = 0 := fun σ hσ => by
    have hs : range σ ⊆ {x | f x < a'} := fun x hx => (hσ hx).trans_lt haa'
    rw [hyV false σ hs]
    exact if_pos hs
  have hzero : ∀ e : SingularSimplex W.carrier 1, range e ⊆ {x | b ≤ f x} → h₁ e = 0 :=
    fun e he => if_neg fun hs =>
      (ha'.1.trans_le (he ⟨simplexVertex 0, rfl⟩)).not_gt (hs ⟨simplexVertex 0, rfl⟩).2
  have hyb : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → y σ = 0 := fun σ hσ => by
    have hs : range σ ⊆ {x | l < f x} := fun x hx => (hl.lt_a.trans hf.lt).trans_le (hσ hx)
    rw [hyV true σ hs, heq σ hs, coboundaryOne, hzero _ ((range_comp_subset_range _ σ).trans hσ),
      hzero _ ((range_comp_subset_range _ σ).trans hσ),
      hzero _ ((range_comp_subset_range _ σ).trans hσ)]
    simp [y₀, (hψ _).2.2.2.1 σ hσ]
  refine ⟨y, ⟨fun τ => ?_, fun σ hσ => hyb σ fun x hx => ?_⟩, hya, hyb, fun j => ?_⟩
  · have h0 := hy τ.toChain (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
    rw [singularBoundary_toChain, map_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => by simp
  · have hx1 := hσ hx
    rw [hf.boundary_eq W] at hx1
    exact hf.lt_one.le.trans_eq (show f x = 1 from hx1).symm
  · have hs : range ((handleBox hl j).comp (τ' j)) ⊆ {x | l < f x} := by
      rintro _ ⟨t, rfl⟩
      exact (handleBox_height hl j _).1
    have hface : ∀ i, h₁ (SingularSimplex.face ((handleBox hl j).comp (τ' j)) i) = 0 := fun i =>
      hzero _ (by rintro _ ⟨t, rfl⟩; exact (hτb j i t).ge)
    rw [hyV true _ hs, heq _ hs, coboundaryOne, hface, hface, hface]
    simp only [y₀, (hψ _).2.1]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
      (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl, hτ']
    simp [c]

end Bordism.MiddleHandles

end Canon

end
