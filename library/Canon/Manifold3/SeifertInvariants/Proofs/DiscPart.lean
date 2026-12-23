/-
The part over a disc exists, with one sign at each tube.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeSign
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart.Product

/-!
# The part over a disc

A section with indices `β` at the centres of positive tubes, read in the positive product over the
chart less the centres, gives the data of the part over the disc: on a small tube round a centre
the section is a small loop of winding `d` and the fibre runs `d` times along the positive
direction, for one sign `d`.

## Main results

* `NormalSurfaces.SeifertClass.exists_tubeWords`: one small tube.
* `NormalSurfaces.SeifertClass.exists_discPart`: the data.
-/

open Set Function Metric Topology Manifold3 FundamentalGroup
open scoped Manifold unitInterval
open Canon.AxisPunctures (complement base lasso)

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {J : ℂ → Quotient S.fibres} {n : ℕ} {F : Set (Quotient S.fibres)}
  {s : Quotient S.fibres → M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] in
/-- Near its centre the chart of a tube has a coordinate in the chart of the disc. -/
theorem exists_chartCoordinate (hJ : IsOpenEmbedding J) {j : ℂ → Quotient S.fibres}
    (hj : IsOpenEmbedding j) (k : Fin n) (hj0 : j 0 = J ((k : ℕ) : ℂ)) :
    ∃ (ε : ℝ) (G : ℂ → ℂ), 0 < ε ∧ G 0 = ((k : ℕ) : ℂ) ∧ ContinuousOn G (closedBall 0 ε) ∧
      (∀ v ∈ closedBall (0 : ℂ) ε, J (G v) = j v ∧ G v ∈ ball ((k : ℕ) : ℂ) (1 / 4)) ∧
      ∀ v ∈ closedBall (0 : ℂ) ε \ {0}, G v ∈ complement n := by
  set Q := J '' ball ((k : ℕ) : ℂ) (1 / 4) with hQ
  have hQ0 : j 0 ∈ Q := ⟨_, mem_ball_self (by norm_num), hj0.symm⟩
  obtain ⟨ε, hε, hεQ⟩ := nhds_basis_closedBall.mem_iff.1
    (((hJ.isOpenMap _ isOpen_ball).preimage hj.continuous).mem_nhds
      (show (0 : ℂ) ∈ j ⁻¹' Q from hQ0))
  let eJ := hJ.toOpenPartialHomeomorph J
  let G : ℂ → ℂ := fun v => eJ.symm (j v)
  have hGv : ∀ v ∈ closedBall (0 : ℂ) ε,
      J (G v) = j v ∧ G v ∈ ball ((k : ℕ) : ℂ) (1 / 4) := fun v hv => by
    obtain ⟨z, hz, hzv⟩ := hεQ hv
    have e' : G v = z := by
      simp only [G, eJ, ← hzv, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rw [e']
    exact ⟨hzv, hz⟩
  have hne : ∀ v ∈ closedBall (0 : ℂ) ε \ {0}, G v ≠ ((k : ℕ) : ℂ) := fun v hv he =>
    hv.2 (hj.injective (by rw [← (hGv v hv.1).1, he, hj0]))
  refine ⟨ε, G, hε, hJ.injective ((hGv 0 (mem_closedBall_self hε.le)).1.trans hj0),
    eJ.continuousOn_symm.comp hj.continuous.continuousOn fun v hv => ?_, hGv, fun v hv =>
    mem_complement_of_dist_lt k (hne v hv) ((mem_ball.1 (hGv v hv.1).2).trans (by norm_num))⟩
  obtain ⟨z, -, hzv⟩ := hεQ hv
  exact ⟨z, mem_univ _, hzv⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] in
/-- The product over the disc lies over its chart. -/
theorem fibreMk_planeProduct (e : ↥(discSpace S J n) ≃ₜ complement n × Circle)
    (hproj : ∀ x : ↥(discSpace S J n), S.fibreMk (x : M) = J (e x).1) (a : ℂ × Circle)
    (ha : a.1 ∈ complement n) : S.fibreMk (planeProduct e a) = J a.1 := by
  rw [show a = ((⟨a.1, ha⟩ : complement n).1, a.2) from rfl, planeProduct_eq, hproj,
    Homeomorph.apply_symm_apply]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] in
/-- The product over the disc reaches every point over it. -/
theorem exists_planeProduct_eq (hJ : Injective J)
    (e : ↥(discSpace S J n) ≃ₜ complement n × Circle)
    (hproj : ∀ x : ↥(discSpace S J n), S.fibreMk (x : M) = J (e x).1) (x : M) (v : ℂ)
    (hv : v ∈ complement n) (hx : S.fibreMk x = J v) : ∃ u, planeProduct e (v, u) = x :=
  ⟨(e ⟨x, v, hv, hx.symm⟩).2, by
    have h1 : (e ⟨x, v, hv, hx.symm⟩).1 = (⟨v, hv⟩ : complement n) :=
      Subtype.ext (hJ ((hproj ⟨x, v, hv, hx.symm⟩).symm.trans hx))
    rw [show ((v, (e ⟨x, v, hv, hx.symm⟩).2) : ℂ × Circle) =
      ((⟨v, hv⟩ : complement n).1, (e ⟨x, v, hv, hx.symm⟩).2) from rfl, planeProduct_eq, ← h1,
      Prod.mk.eta, Homeomorph.symm_apply_apply]⟩

/-- The loop with exponents `p` and `q` has these winding numbers. -/
theorem representsLoop_slopeMap (p q : ℤ) :
    RepresentsLoop (torusClass (1, 1) p q)
      ⟨fun θ : Circle => (θ ^ p, θ ^ q), Torus.continuous_slopeMap _ _⟩ := by
  refine (Torus.representsLoop_iff_torusEquiv _ _).2
    ((torusEquiv_torusClass ((1, 1) : Circle × Circle) _ _).trans ?_)
  rw [Torus.loopClass_slopeMap]
  rfl

/-- The rim of a small disc round a centre is a conjugate of the power of the lasso by its
winding. -/
theorem exists_conj_lasso_rim {R : ℝ} (hR : 0 < R) {G : ℂ → ℂ}
    (hGc : ContinuousOn G (closedBall 0 R)) (k : Fin n) (hG0 : G 0 = ((k : ℕ) : ℂ))
    (hGb : ∀ v ∈ closedBall (0 : ℂ) R, G v ∈ ball ((k : ℕ) : ℂ) (1 / 4))
    (hGK : ∀ v ∈ closedBall (0 : ℂ) R \ {0}, G v ∈ complement n) {d : ℤ}
    (hd : Circle.winding (fun v => Jordan.dir (G v - G 0)) 0 R = d) :
    ∃ (μ : C(Circle, complement n)) (g : FundamentalGroup (complement n) (base n)),
      (∀ v, (μ v : ℂ) = G (0 + (R : ℂ) * v)) ∧ RepresentsLoop (g * lasso n k ^ d * g⁻¹) μ := by
  have hsph : ∀ v : Circle, (0 : ℂ) + (R : ℂ) * v ∈ sphere (0 : ℂ) R :=
    Circle.add_mul_mem_sphere hR.le
  have hsR : sphere (0 : ℂ) R ⊆ closedBall (0 : ℂ) R \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hR.ne'⟩
  have hGne : ∀ v ∈ closedBall (0 : ℂ) R \ {0}, G v ≠ ((k : ℕ) : ℂ) := fun v hv => hGK v hv k
  let w : C(Circle, ℂ) := ⟨fun v => G (0 + (R : ℂ) * v) - G 0,
    (hGc.comp_continuous (by fun_prop) fun v => (hsR (hsph v)).1).sub continuous_const⟩
  have hw0 : ∀ v, w v ≠ 0 := fun v h0 => hGne _ (hsR (hsph v)) ((sub_eq_zero.1 h0).trans hG0)
  let μ : C(Circle, complement n) := ⟨fun v => ⟨G (0 + (R : ℂ) * v), hGK _ (hsR (hsph v))⟩,
    (hGc.comp_continuous (by fun_prop) fun v => (hsR (hsph v)).1).subtype_mk _⟩
  obtain ⟨g, hg⟩ := exists_conj_lasso_zpow k w hw0 (fun v => by
      have := hGb _ (hsR (hsph v)).1
      rwa [mem_ball, dist_eq_norm, ← hG0] at this)
    (d := d) (by
      rw [← hd, Circle.winding_eq_degree hR.le (g := fun v => Jordan.dir (G v - G 0))
        (Jordan.continuousOn_dir.comp
          ((hGc.mono (hsR.trans sdiff_subset)).sub continuousOn_const) fun v hv =>
            sub_ne_zero.2 (fun h0 => hGne v (hsR hv) (h0.trans hG0)))]
      rfl)
    μ (fun v => by simp [μ, w, hG0])
  exact ⟨μ, g, fun v => rfl, hg⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] in
/-- The curve cut out by a section on the torus of radius `ρ` of a tube. -/
theorem exists_sectionTorusLoop {V : S.FibredTube} {j : ℂ → Quotient S.fibres} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : ρ ^ V.α = R) {c : ℂ → ℂ × Circle}
    (hcc : ContinuousOn c (sphere (0 : ℂ) R))
    (hcR : ∀ v ∈ sphere (0 : ℂ) R, tubeProj V.p V.α (c v) = v ∧ V.openTube (c v) = s (j v))
    {β : ℤ} (hβ : Circle.winding (fun v => (c v).2) 0 R = β) :
    ∃ γ : C(Circle, Circle × Circle), Circle.degree (ContinuousMap.snd.comp γ) = β ∧
      Circle.degree (ContinuousMap.fst.comp γ) * (V.α : ℤ) - β * V.p = 1 ∧
      ∀ v : Circle, V.openTube ((ρ : ℂ) * ((γ v).1 : ℂ), (γ v).2) =
        s (j (0 + (R : ℂ) * v)) := by
  have hsph : ∀ v : Circle, (0 : ℂ) + (R : ℂ) * v ∈ sphere (0 : ℂ) R :=
    Circle.add_mul_mem_sphere hR.le
  have hcn : ∀ v ∈ sphere (0 : ℂ) R, ‖(c v).1‖ = ρ := fun v hv => by
    refine (pow_left_inj₀ (norm_nonneg _) hρ.le V.α_pos.ne').1 ?_
    rw [← norm_tubeProj (p := V.p), (hcR v hv).1, mem_sphere_zero_iff_norm.1 hv, hRρ]
  have hcne : ∀ v ∈ sphere (0 : ℂ) R, (c v).1 ≠ 0 := fun v hv =>
    norm_ne_zero_iff.1 (by rw [hcn v hv]; exact hρ.ne')
  have hc1 : Continuous fun v : Circle => c (0 + (R : ℂ) * v) :=
    hcc.comp_continuous (by fun_prop) hsph
  let γ : C(Circle, Circle × Circle) :=
    ⟨fun v => (Jordan.dir (c (0 + (R : ℂ) * v)).1, (c (0 + (R : ℂ) * v)).2),
      (Jordan.continuousOn_dir.comp_continuous hc1.fst fun v => hcne _ (hsph v)).prodMk hc1.snd⟩
  refine ⟨γ, ?_, ?_, fun v => ?_⟩
  · rw [← hβ, Circle.winding_eq_degree hR.le (g := fun v => (c v).2) hcc.snd]
    rfl
  · have h1 := winding_det V.α_pos.ne' hR hcc fun v hv => (hcR v hv).1
    rw [hβ, Circle.winding_eq_degree hR.le (g := fun v => Jordan.dir (c v).1)
        (Jordan.continuousOn_dir.comp hcc.fst hcne)] at h1
    exact h1
  · show V.openTube ((ρ : ℂ) * (Jordan.dir (c (0 + (R : ℂ) * v)).1 : ℂ),
      (c (0 + (R : ℂ) * v)).2) = _
    rw [← hcn _ (hsph v), Jordan.norm_mul_dir (hcne _ (hsph v))]
    exact (hcR _ (hsph v)).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] in
/-- The classes of fibre and meridian of a torus, from a loop of the section and a fibre. -/
theorem exists_conj_torusClasses (e : ↥(discSpace S J n) ≃ₜ complement n × Circle)
    (L : C(complement n, ↥(discSpace S J n))) {ν : C(Circle, ↥(discSpace S J n))}
    (hν : ∀ u, (e (ν u)).1 = base n) (hνdeg : Circle.degree ((fibreCoord e).comp ν) = -1)
    {h : FundamentalGroup ↥(discSpace S J n) (L (base n))} (hh : RepresentsLoop h ν)
    (T : C(Circle × Circle, ↥(discSpace S J n))) {k : Fin n} {β p : ℤ} {α : ℕ} {d : ℤˣ}
    {γ : C(Circle, Circle × Circle)} (hγβ : Circle.degree (ContinuousMap.snd.comp γ) = β)
    (hdet : Circle.degree (ContinuousMap.fst.comp γ) * (α : ℤ) - β * p = 1)
    {μ : C(Circle, complement n)} {g : FundamentalGroup (complement n) (base n)}
    (hg : RepresentsLoop (g * lasso n k ^ (d : ℤ) * g⁻¹) μ) (hLμ : L.comp μ = T.comp γ)
    {b : complement n} (hbase : ∀ θ : Circle, (e (T (θ ^ p, θ ^ (α : ℤ)))).1 = b)
    (hdeg : Circle.degree ((fibreCoord e).comp
      (T.comp ⟨fun θ => (θ ^ p, θ ^ (α : ℤ)), Torus.continuous_slopeMap _ _⟩)) = (d : ℤ)) :
    ∃ (c : Path (T (1, 1)) (L (base n)))
      (u : FundamentalGroup ↥(discSpace S J n) (L (base n))),
      fundamentalGroupMulEquivOfPath c
          (FundamentalGroup.map T (1, 1) (torusClass (1, 1) p α)) =
        u * h ^ (-(d : ℤ)) * u⁻¹ ∧
      fundamentalGroupMulEquivOfPath c
          (FundamentalGroup.map T (1, 1) (torusClass (1, 1) 1 0)) =
        u * (coneLoop L k ^ α * h ^ β) ^ (d : ℤ) * u⁻¹ ∧
      ∃ a : ℤ, a * (α : ℤ) - β * p = 1 ∧ fundamentalGroupMulEquivOfPath c
          (FundamentalGroup.map T (1, 1) (torusClass (1, 1) a β)) =
        u * coneLoop L k ^ (d : ℤ) * u⁻¹ := by
  -- the classes
  have := pathConnectedSpace_complement n
  have : PathConnectedSpace ↥(discSpace S J n) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  let c₀ : Path (T (1, 1)) (L (base n)) := PathConnectedSpace.somePath _ _
  let Θ : FundamentalGroup (Circle × Circle) (1, 1) →*
      FundamentalGroup ↥(discSpace S J n) (L (base n)) :=
    (fundamentalGroupMulEquivOfPath c₀).toMonoidHom.comp (FundamentalGroup.map T (1, 1))
  have hΘ : ∀ {x : FundamentalGroup (Circle × Circle) (1, 1)} {ξ : C(Circle, Circle × Circle)},
      RepresentsLoop x ξ → RepresentsLoop (Θ x) (T.comp ξ) := fun hx =>
    (representsLoop_mulEquivOfPath_iff c₀).2 (hx.map T)
  set a := Circle.degree (ContinuousMap.fst.comp γ) with ha
  have hq : RepresentsLoop (Θ (torusClass (1, 1) a β)) (L.comp μ) := by
    rw [hLμ]
    refine hΘ ?_
    let π : Path (γ 1) ((1, 1) : Circle × Circle) := PathConnectedSpace.somePath _ _
    rw [← mulEquivOfPath_torusClass π, representsLoop_mulEquivOfPath_iff, ← hγβ,
      ← circleClass_eq_torusClass]
    exact representsLoop_circleClass γ
  obtain ⟨z, hz⟩ := isConj_iff.1 ((hg.map L).isConj hq)
  set u := z * FundamentalGroup.map L _ g with hu
  have hqu : Θ (torusClass (1, 1) a β) = u * coneLoop L k ^ (d : ℤ) * u⁻¹ := by
    rw [← hz, map_mul, map_mul, map_inv, map_zpow, hu, mul_inv_rev, coneLoop]
    group
  have hfib : Θ (torusClass (1, 1) p α) = h ^ (-(d : ℤ)) :=
    eq_zpow_fibre e (hΘ (representsLoop_slopeMap p α)) hh hbase hν hνdeg hdeg
  have hcomm : ∀ x, Commute h x := commute_of_representsLoop e hh hν
  refine ⟨c₀, u, ?_, ?_, a, hdet, hqu⟩
  · show Θ (torusClass (1, 1) p α) = _
    rw [hfib, ((hcomm u).zpow_left (-(d : ℤ))).symm.eq, mul_inv_cancel_right]
  · show Θ (torusClass (1, 1) 1 0) = _
    rw [torusClass_meridian _ hdet, map_mul, map_zpow, map_zpow, hqu, hfib, conj_zpow,
      ← zpow_mul, ← zpow_mul, ((hcomm _).zpow_left β).symm.mul_zpow, ← zpow_natCast
        (coneLoop L k), ← zpow_mul, ← zpow_mul, mul_comm (d : ℤ) (α : ℤ),
      show -(d : ℤ) * -β = β * d by ring, mul_assoc (u * _) u⁻¹,
      ← ((hcomm u⁻¹).zpow_left (β * (d : ℤ))).eq]
    group

/-- **One small tube.**  Inside a quarter disc round a centre a positive tube has as the classes
of its fibre and meridian conjugates, with one sign, of the fibre and of the relator of the
cone. -/
theorem exists_tubeWords (hJ : IsOpenEmbedding J)
    (e : ↥(discSpace S J n) ≃ₜ complement n × Circle)
    (hproj : ∀ x : ↥(discSpace S J n), S.fibreMk (x : M) = J (e x).1)
    (hpos : ∀ a : ℂ × Circle, a.1 ∈ complement n → IsPositiveAt o (planeProduct e) a)
    (hs : S.IsSectionOn univ F s) (L : C(complement n, ↥(discSpace S J n)))
    (hL : ∀ z, (L z : M) = s (J z)) {ν : C(Circle, ↥(discSpace S J n))}
    (hν : ∀ u, (e (ν u)).1 = base n) (hνdeg : Circle.degree ((fibreCoord e).comp ν) = -1)
    {h : FundamentalGroup ↥(discSpace S J n) (L (base n))} (hh : RepresentsLoop h ν)
    {k : Fin n} {V : S.FibredTube} (hV : V.IsPositive o)
    (hVc : S.fibreMk V.centre = J ((k : ℕ) : ℂ)) {β : ℤ}
    (hβ : S.HasIndex o s (J ((k : ℕ) : ℂ)) β) :
    ∃ (W : S.FibredTube) (hmem : ∀ x : Metric.closedBall (0 : ℂ) 1 × Circle,
        (x.1 : ℂ) ≠ 0 → W.toFun x ∈ discSpace S J n),
      W.α = V.α ∧ W.IsPositive o ∧ S.fibreMk W.centre = J ((k : ℕ) : ℂ) ∧
      range W.toFun ⊆ S.fibreMk ⁻¹' (J '' ball ((k : ℕ) : ℂ) (1 / 4)) ∧
      ∃ (c : Path (boundaryMap W (boundaryPoint_mem W hmem) (1, 1)) (L (base n)))
        (u : FundamentalGroup ↥(discSpace S J n) (L (base n))) (d : ℤˣ),
        fundamentalGroupMulEquivOfPath c
            (FundamentalGroup.map (boundaryMap W (boundaryPoint_mem W hmem)) (1, 1)
              (torusClass (1, 1) W.p W.α)) = u * h ^ (-(d : ℤ)) * u⁻¹ ∧
        fundamentalGroupMulEquivOfPath c
            (FundamentalGroup.map (boundaryMap W (boundaryPoint_mem W hmem)) (1, 1)
              (torusClass (1, 1) 1 0)) =
          u * (coneLoop L k ^ V.α * h ^ β) ^ (d : ℤ) * u⁻¹ ∧
        ∃ a : ℤ, a * (V.α : ℤ) - β * W.p = 1 ∧ fundamentalGroupMulEquivOfPath c
            (FundamentalGroup.map (boundaryMap W (boundaryPoint_mem W hmem)) (1, 1)
              (torusClass (1, 1) a β)) =
          u * coneLoop L k ^ (d : ℤ) * u⁻¹ := by
  classical
  obtain ⟨j, hj, hj0⟩ := V.exists_isTubeChart
  rw [hVc] at hj0
  have hφ : IsPositiveAt o V.openTube (0, 1) := V.isPositiveAt_openTube_iff.2 hV
  obtain ⟨δ, c, hδ, hsub, hc, hcs, hind⟩ :=
    hj.exists_hasIndex hφ hs (Filter.univ_mem (f := 𝓝 _))
  rw [hj0] at hind
  have hw : Circle.winding (fun v => (c v).2) 0 δ = β := hind.unique hβ
  obtain ⟨ε, G, hε, hG0, hGε, hGv, hGn⟩ :=
    exists_chartCoordinate hJ hj.isOpenEmbedding k hj0
  obtain ⟨ρ, hρ, hρ1, hρδ, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ δ ∧ ρ ≤ ε :=
    ⟨min 1 (min δ ε), lt_min one_pos (lt_min hδ hε), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set R : ℝ := ρ ^ V.α with hR
  have hR0 : 0 < R := pow_pos hρ _
  have hRρ : R ≤ ρ := pow_le_of_le_one hρ.le hρ1 V.α_pos.ne'
  have hRε : closedBall (0 : ℂ) R ⊆ closedBall 0 ε :=
    closedBall_subset_closedBall (hRρ.trans hρε)
  have hGc : ContinuousOn G (closedBall 0 R) := hGε.mono hRε
  have hGK : ∀ v ∈ closedBall (0 : ℂ) R \ {0}, G v ∈ complement n := fun v hv =>
    hGn v ⟨hRε hv.1, hv.2⟩
  -- the sign
  obtain ⟨d, hd, hwd, horb⟩ := exists_tubeSign hj hφ Canon.AxisPunctures.isOpen_complement
    (continuousOn_planeProduct e) (injOn_planeProduct e)
    (fibreMk_planeProduct e hproj) (exists_planeProduct_eq hJ.injective e hproj)
    hpos hR0 hGc (fun v hv => (hGv v (hRε hv)).1) hGK
  -- the small tube
  set W := hj.isTube.toFibredTube hρ with hW
  have hWn : ∀ x : closedBall (0 : ℂ) 1 × Circle,
      tubeProj V.p V.α ((ρ : ℂ) * x.1, x.2) ∈ closedBall (0 : ℂ) R := fun x => by
    rw [mem_closedBall_zero_iff, norm_tubeProj]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 x.1.2)
  have hWp : ∀ x : closedBall (0 : ℂ) 1 × Circle,
      S.fibreMk (W.toFun x) = j (tubeProj V.p V.α ((ρ : ℂ) * x.1, x.2)) := fun x =>
    (hj.fibreMk_eq _).symm
  have hmem : ∀ x : closedBall (0 : ℂ) 1 × Circle, (x.1 : ℂ) ≠ 0 →
      W.toFun x ∈ discSpace S J n := fun x hx => by
    have hv : tubeProj V.p V.α ((ρ : ℂ) * x.1, x.2) ∈ closedBall (0 : ℂ) R \ {0} :=
      ⟨hWn x, fun h0 => mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') hx
        ((tubeProj_eq_zero_iff V.α_pos.ne').1 h0)⟩
    exact ⟨_, hGK _ hv, ((hGv _ (hRε hv.1)).1).trans (hWp x).symm⟩
  refine ⟨W, hmem, rfl, (hj.isTube.isPositive_toFibredTube_iff hρ).2 hφ, ?_, ?_, ?_⟩
  · show S.fibreMk (V.openTube ((ρ : ℂ) * 0, 1)) = _
    rw [← hj.fibreMk_eq, ← hj0]
    simp [tubeProj, V.α_pos.ne']
  · rintro _ ⟨x, rfl⟩
    show S.fibreMk (W.toFun x) ∈ J '' ball ((k : ℕ) : ℂ) (1 / 4)
    rw [hWp]
    exact ⟨_, (hGv _ (hRε (hWn x))).2, (hGv _ (hRε (hWn x))).1⟩
  set T := boundaryMap W (boundaryPoint_mem W hmem) with hT
  -- the curve of the section
  have hRsub : closedBall (0 : ℂ) R \ {0} ⊆ closedBall 0 δ \ {0} :=
    sdiff_subset_sdiff_left (closedBall_subset_closedBall (hRρ.trans hρδ))
  have hsph : ∀ v : Circle, (0 : ℂ) + (R : ℂ) * v ∈ sphere (0 : ℂ) R :=
    Circle.add_mul_mem_sphere hR0.le
  have hsR : sphere (0 : ℂ) R ⊆ closedBall (0 : ℂ) R \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hR0.ne'⟩
  have hcR : ∀ v ∈ sphere (0 : ℂ) R, tubeProj V.p V.α (c v) = v ∧ V.openTube (c v) = s (j v) :=
    fun v hv => hcs v (hsub (hRsub (hsR hv)))
  obtain ⟨γ, hγβ, hdet, hγc⟩ := exists_sectionTorusLoop hR0 hρ hR.symm
    (hc.mono (hsR.trans (hRsub.trans hsub))) hcR
    ((winding_snd_eq hR0 (hRρ.trans hρδ) (hc.mono hsub)).trans hw)
  have hTγ : ∀ v : Circle, ((T (γ v) : ↥(discSpace S J n)) : M) =
      s (j (0 + (R : ℂ) * v)) := hγc
  obtain ⟨μ, g, hμ, hg⟩ := exists_conj_lasso_rim hR0 hGc k hG0 (fun v hv => (hGv v (hRε hv)).2)
    hGK hwd
  have hLμ : L.comp μ = T.comp γ := ContinuousMap.ext fun v => Subtype.ext (by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hL, hTγ, hμ]
    exact congrArg s (hGv _ (hRε (hsR (hsph v)).1)).1)
  -- the orbit
  let ξ : C(Circle, Circle × Circle) := ⟨fun θ => (θ ^ V.p, θ ^ (V.α : ℤ)),
    Torus.continuous_slopeMap _ _⟩
  set a₀ : ℂ × Circle := ((ρ : ℂ), 1) with ha₀
  set v₀ := tubeProj V.p V.α a₀ with hv₀
  have hv₀R : v₀ ∈ closedBall (0 : ℂ) R \ {0} := by
    refine ⟨?_, fun h0 => Complex.ofReal_ne_zero.2 hρ.ne'
      ((tubeProj_eq_zero_iff V.α_pos.ne').1 h0)⟩
    rw [mem_closedBall_zero_iff, hv₀, norm_tubeProj, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  have hTξ : ∀ θ, ((T (ξ θ) : ↥(discSpace S J n)) : M) =
      V.openTube (tubeAct V.p V.α θ a₀) := fun θ => by
    show V.openTube _ = V.openTube _
    simp [ξ, tubeAct, a₀, mul_comm]
  have hbase : ∀ θ, (e (T (ξ θ))).1 = (⟨G v₀, hGK _ hv₀R⟩ : complement n) := fun θ =>
    Subtype.ext (hJ.injective (by
      rw [← hproj, hTξ, ← hj.fibreMk_eq, tubeProj_tubeAct]
      exact ((hGv _ (hRε hv₀R.1)).1).symm))
  have hdeg : Circle.degree ((fibreCoord e).comp (T.comp ξ)) = d := by
    refine horb a₀ hv₀R _ fun θ => ?_
    rw [show ((G (tubeProj V.p V.α a₀), ((fibreCoord e).comp (T.comp ξ)) θ) : ℂ × Circle) =
      ((⟨G v₀, hGK _ hv₀R⟩ : complement n).1, (e (T (ξ θ))).2) from rfl, planeProduct_eq,
      ← hbase θ, Prod.mk.eta, Homeomorph.symm_apply_apply]
    exact hTξ θ
  obtain ⟨du, rfl⟩ : ∃ du : ℤˣ, (du : ℤ) = d := by
    rcases hd with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩
  obtain ⟨c₀, u, hf, hm, ha⟩ := exists_conj_torusClasses e L hν hνdeg hh T hγβ hdet hg hLμ hbase hdeg
  exact ⟨c₀, u, du, hf, hm, ha⟩

variable (o) in
/-- **The part over a disc.** -/
theorem exists_discPart (hJ : IsOpenEmbedding J)
    (hreg : J '' complement n ⊆ S.regularPart) (hs : S.IsSectionOn univ F s)
    (hF : F ⊆ range fun k : Fin n => J ((k : ℕ) : ℂ)) (V : Fin n → S.FibredTube)
    (hV : ∀ k, (V k).IsPositive o)
    (hVc : ∀ k : Fin n, S.fibreMk (V k).centre = J ((k : ℕ) : ℂ))
    {β : Fin n → ℤ} (hβ : ∀ k : Fin n, S.HasIndex o s (J ((k : ℕ) : ℂ)) (β k)) :
    Nonempty (DiscPart o S J s (fun k => (V k).α) β) := by
  classical
  obtain ⟨e, hproj, hpos⟩ := exists_positive_product o hJ hreg
  have hJF : ∀ z : complement n, J z ∈ (univ : Set (Quotient S.fibres)) \ F := fun z =>
    ⟨mem_univ _, fun hz => by
      obtain ⟨k, hk⟩ := hF hz
      exact z.2 k (hJ.injective hk).symm⟩
  let L : C(complement n, ↥(discSpace S J n)) :=
    ⟨fun z => ⟨s (J z), z, z.2, (hs.fibreMk_eq _ (hJF z)).symm⟩,
      (hs.continuousOn.comp_continuous (hJ.continuous.comp continuous_subtype_val)
        hJF).subtype_mk _⟩
  have hL : ∀ z, (L z : M) = s (J z) := fun z => rfl
  have hLb : (e (L (base n))).1 = base n :=
    Subtype.ext (hJ.injective ((hproj _).symm.trans (hs.fibreMk_eq _ (hJF _))))
  let ν : C(Circle, ↥(discSpace S J n)) :=
    ⟨fun u => e.symm (base n, (e (L (base n))).2 * u⁻¹),
      e.symm.continuous.comp (by fun_prop)⟩
  have hν : ∀ u, (e (ν u)).1 = base n := fun u =>
    congrArg Prod.fst (e.apply_symm_apply _)
  have hν1 : ν 1 = L (base n) := by
    show e.symm _ = _
    rw [inv_one, mul_one, Homeomorph.symm_apply_eq]
    exact Prod.ext hLb.symm rfl
  have hνdeg : Circle.degree ((fibreCoord e).comp ν) = -1 := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (e (L (base n))).2
    refine Circle.degree_eq_of_lift (F := fun x => t - x) (continuous_const.sub continuous_id)
      (fun x => ?_) (t := 0) (by simp; ring)
    show _ = (e (e.symm _)).2
    rw [Homeomorph.apply_symm_apply, Circle.exp_sub, ht, div_eq_mul_inv]
  obtain ⟨h, hh⟩ : ∃ h : FundamentalGroup ↥(discSpace S J n) (L (base n)),
      RepresentsLoop h ν :=
    ⟨fundamentalGroupMulEquivOfPath ((Path.refl (ν 1)).cast rfl hν1.symm) (circleClass ν),
      (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_circleClass ν)⟩
  choose W hmem hα hWpos hWc hWr c u d hf hm hq using fun k => exists_tubeWords hJ e hproj hpos hs L
    hL hν hνdeg hh (hV k) (hVc k) (hβ k)
  exact ⟨{
    sectionMap := L
    coe_sectionMap := hL
    fibreMap := ν
    fibreMap_one := hν1
    injective_fibreMap := fun x y hxy =>
      inv_injective (mul_left_cancel (Prod.mk.inj (e.symm.injective hxy)).2)
    fibreMk_fibreMap := fun x => by rw [hproj, hν]
    fibreClass := h
    representsLoop_fibreClass := hh
    fibreClass_commute := commute_of_representsLoop e hh hν
    tube := W
    tube_α := hα
    tube_isPositive := hWpos
    tube_centre := hWc
    tube_range := hWr
    tube_mem := hmem
    tether := c
    conj := u
    sign := d
    map_tubeFibre := hf
    map_meridian := hm
    map_sectionCurve := hq }⟩

end NormalSurfaces.SeifertClass
