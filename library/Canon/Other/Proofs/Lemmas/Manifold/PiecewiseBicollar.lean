import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Bicollars of piecewise regular spheres

Let a compact sphere be covered by finitely many closed pieces, each with a function on an open
set about it, so that near each point the sphere is in the zeros of the smaller or of the greater
of two of them, and at each point one vector raises all the functions of its pieces. A flow along
which all of them rise gives the sphere a bicollar, corners included.

## Main results

* `Canon.exists_bicollar_of_directions`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {κ : Type*} [Finite κ] {O K : κ → Set M} {g : κ → M → ℝ}

/-- A compactly supported field along which the functions of all pieces rise. -/
theorem exists_field_pos {C : Set M} (hC : IsCompact C) (hK : ∀ k, IsClosed (K k))
    (hO : ∀ k, IsOpen (O k)) (hKO : ∀ k, K k ⊆ O k)
    (hg : ∀ k, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g k) (O k))
    (hdir : ∀ x ∈ C, ∃ v, ∀ k, x ∈ K k → 0 < mvfderiv (𝓡 3) (g k) x v) :
    ∃ (X : (y : M) → TangentSpace (𝓡 3) y) (L : Set M),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle (𝓡 3) M)) ∧
      IsCompact L ∧
      (∀ y ∉ L, X y = 0) ∧ ∀ k, ∀ y ∈ C, y ∈ K k → 0 < mvfderiv (𝓡 3) (g k) y (X y) := by
  classical
  have hloc : ∀ x ∈ C, ∃ (U : Set M) (Y : (y : M) → TangentSpace (𝓡 3) y), U ∈ 𝓝 x ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) M)) U ∧
      IsOpen U ∧ ∀ k, ∀ y ∈ U, y ∈ K k → 0 < mvfderiv (𝓡 3) (g k) y (Y y) := fun x hx => by
    obtain ⟨v, hv⟩ := hdir x hx
    set c := chartAt E3 x
    have hxc : x ∈ c.source := mem_chart_source _ x
    have hc : HasMFDerivAt (𝓡 3) (𝓡 3) c x (ContinuousLinearMap.id ℝ _) := by
      have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡 3) hxc).hasMFDerivAt
      rw [mfderiv_extChartAt_self] at h₁
      simpa [c] using h₁
    obtain ⟨U, Y, hU, hxU, hUc, hY, hYv⟩ := exists_local_field_mfderiv_eq c.open_source
      (contMDiffOn_chart (I := 𝓡 3) (x := x) (n := ∞)) hxc
      (by rw [hc.mfderiv]; exact surjective_id) (show E3 from v)
    have hYx : Y x = v := by
      have := hYv x hxU
      rw [hc.mfderiv] at this
      exact this
    -- near the point only its own pieces matter, and their functions rise
    have hev : ∀ k, ∀ᶠ y in 𝓝 x, y ∈ K k → 0 < mvfderiv (𝓡 3) (g k) y (Y y) := fun k => by
      by_cases hk : x ∈ K k
      · have hc : ContinuousOn (fun y => mvfderiv (𝓡 3) (g k) y (Y y)) (O k ∩ U) :=
          Sutured.continuousOn_mfderiv_apply ((hO k).inter hU) ((hg k).mono inter_subset_left)
            (hY.mono inter_subset_right)
        have h := (hc.continuousAt (((hO k).inter hU).mem_nhds ⟨hKO k hk, hxU⟩)).eventually_mem
          (isOpen_Ioi.mem_nhds (show mvfderiv (𝓡 3) (g k) x (Y x) ∈ Ioi 0 from hYx ▸ hv k hk))
        exact h.mono fun y hy _ => hy
      · filter_upwards [(hK k).isOpen_compl.mem_nhds hk] with y hy h using absurd h hy
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (eventually_all.2 hev)
    exact ⟨U ∩ V, Y, (hU.inter hVo).mem_nhds ⟨hxU, hxV⟩, hY.mono inter_subset_left, hU.inter hVo,
      fun k y hy => hV y hy.2 k⟩
  choose! U Y hUx hY hUo hUk using hloc
  have hb : ∀ x ∈ C, ∃ χ : SmoothBumpFunction (𝓡 3) x, tsupport χ ⊆ U x := fun x hx => by
    obtain ⟨χ, hχ⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 3) (hUx x hx)).ex_mem
    exact ⟨χ, hχ⟩
  choose! χ hχ using hb
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x _ => {y | (1 : ℝ) / 2 < χ x y}) fun x hx => by
    have : (1 : ℝ) / 2 < χ x x := by rw [SmoothBumpFunction.eq_one]; norm_num
    exact (χ x).continuous.continuousAt.eventually_const_lt this |> id
  refine ⟨fun y => ∑ x ∈ s, χ x.1 y • Y x.1 y, ⋃ x ∈ s, tsupport (χ x.1), ?_,
    s.isCompact_biUnion fun x _ => (χ x.1).hasCompactSupport, fun y hy => ?_, fun k y hy hyk => ?_⟩
  · exact ContMDiff.sum_section fun x _ => ContMDiffOn.smul_section_of_tsupport
      (χ x.1).contMDiff.contMDiffOn (hUo x.1 x.2) (hχ x.1 x.2) (hY x.1 x.2)
  · exact Finset.sum_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (mem_biUnion hx h)]
      exact zero_smul ℝ _
  · rw [map_sum]
    obtain ⟨z, hz, hzy⟩ := mem_iUnion₂.1 (hs hy)
    have hterm : ∀ x : C, (0 : ℝ) ≤ mvfderiv (𝓡 3) (g k) y (χ x.1 y • Y x.1 y) ∧
        (0 < χ x.1 y → 0 < mvfderiv (𝓡 3) (g k) y (χ x.1 y • Y x.1 y)) := fun x => by
      rw [map_smul, smul_eq_mul]
      by_cases h : y ∈ tsupport (χ x.1)
      · exact ⟨mul_nonneg (χ x.1).nonneg (hUk x.1 x.2 k y (hχ x.1 x.2 h) hyk).le,
          fun h0 => mul_pos h0 (hUk x.1 x.2 k y (hχ x.1 x.2 h) hyk)⟩
      · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
        exact ⟨le_rfl, fun h0 => absurd h0 (lt_irrefl 0)⟩
    exact Finset.sum_pos' (fun x _ => (hterm x).1)
      ⟨z, hz, (hterm z).2 (lt_trans one_half_pos hzy)⟩

variable {C : Set M}

/-- A sphere that near each point is in the zeros of the smaller or greater of two functions, all
raised at each point by one vector, has a bicollar along which they rise. -/
theorem exists_bicollar_of_directions (hC : IsCompact C) (φ : sphere (0 : E3) 1 ≃ₜ C)
    (hK : ∀ k, IsClosed (K k)) (hKC : ∀ k, K k ⊆ C) (hO : ∀ k, IsOpen (O k))
    (hKO : ∀ k, K k ⊆ O k) (hg : ∀ k, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (g k) (O k))
    (hdir : ∀ x ∈ C, ∃ v, ∀ k, x ∈ K k → 0 < mvfderiv (𝓡 3) (g k) x v)
    (hzero : ∀ x ∈ C, ∃ j k, x ∈ K j ∧ x ∈ K k ∧ ∃ W ∈ 𝓝 x,
      (∀ y ∈ C ∩ W, min (g j y) (g k y) = 0) ∨ ∀ y ∈ C ∩ W, max (g j y) (g k y) = 0) :
    ∃ e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding e ∧
      (∀ u, e (u, ⟨0, by simp⟩) = φ u) ∧
      ∀ k u, (φ u : M) ∈ K k → StrictMono fun t => g k (e (u, t)) := by
  classical
  obtain ⟨X, L, hX, hL, hX0, hXpos⟩ := exists_field_pos hC hK hO hKO hg hdir
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hL hX0
  have hΦc : Continuous fun p : ℝ × M => Φ p.1 p.2 :=
    (contMDiff_flow_of_eq_zero hX hΦ0 hint hL hX0).continuous
  set V : κ → Set M := fun k => O k ∩ {y | 0 < mvfderiv (𝓡 3) (g k) y (X y)}
  have hV : ∀ k, IsOpen (V k) := fun k =>
    (Sutured.continuousOn_mfderiv_apply (hO k) (hg k) hX.contMDiffOn).isOpen_inter_preimage (hO k)
      isOpen_Ioi
  have hKV : ∀ k, K k ⊆ V k := fun k y hy => ⟨hKO k hy, hXpos k y (hKC k hy) hy⟩
  -- along a segment in the open set of a piece its function rises
  have hmono : ∀ k a, ∀ r : ℝ, (∀ s ∈ Icc (-r) r, Φ s a ∈ V k) →
      StrictMonoOn (fun s => g k (Φ s a)) (Icc (-r) r) := fun k a r hr => by
    have hd : ∀ s ∈ Icc (-r) r,
        HasDerivAt (fun s => g k (Φ s a)) (mvfderiv (𝓡 3) (g k) (Φ s a) (X (Φ s a))) s :=
      fun s hs => hasDerivAt_map_curve (hint a) (((hg k).contMDiffAt
        ((hO k).mem_nhds (hr s hs).1)).mdifferentiableAt (by simp)) rfl
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s (Ioo_subset_Icc_self hs)).deriv]
    exact (hr s (Ioo_subset_Icc_self hs)).2
  have hev : ∀ x ∈ C, ∀ᶠ p : ℝ × M in 𝓝 (0, x), p.2 ∈ C →
      (Φ p.1 p.2 ∈ C → p.1 = 0) ∧
        ∀ k, p.2 ∈ K k → Φ p.1 p.2 ∈ V k := fun x hx => by
    obtain ⟨j, k, hj, hk, W, hW, hz⟩ := hzero x hx
    have hN : interior W ∩ V j ∩ V k ∈ 𝓝 x :=
      inter_mem (inter_mem (interior_mem_nhds.2 hW) ((hV j).mem_nhds (hKV j hj)))
        ((hV k).mem_nhds (hKV k hk))
    have h1 := (hΦc.tendsto (0, x)).eventually_mem (by rw [hΦ0]; exact hN)
    have h2 : ∀ i, ∀ᶠ p : ℝ × M in 𝓝 (0, x), p.2 ∈ K i → Φ p.1 p.2 ∈ V i := fun i => by
      by_cases hi : x ∈ K i
      · exact ((hΦc.tendsto (0, x)).eventually_mem
          (by rw [hΦ0]; exact (hV i).mem_nhds (hKV i hi))).mono fun p hp _ => hp
      · exact ((continuous_snd.tendsto ((0 : ℝ), x)).eventually_mem
          ((hK i).isOpen_compl.mem_nhds hi)).mono fun p hp h => absurd h hp
    rw [nhds_prod_eq] at h1
    obtain ⟨T, hT, A, hA, hTA⟩ := eventually_prod_iff.1 h1
    obtain ⟨r, hr, hrT⟩ := Metric.eventually_nhds_iff.1 hT
    filter_upwards [(eventually_all.2 h2), prod_mem_nhds
      (ball_mem_nhds (0 : ℝ) hr) hA] with p hp ⟨hpt, hpA⟩ hpC
    refine ⟨fun hΦp => ?_, hp⟩
    set a := p.2
    have hseg : ∀ s ∈ Icc (-|p.1|) |p.1|, Φ s a ∈ interior W ∩ V j ∩ V k := fun s hs =>
      hTA (hrT (by
        rw [Real.dist_eq, sub_zero]
        exact (abs_le.2 hs).trans_lt (by simpa using hpt))) hpA
    have h0 : (0 : ℝ) ∈ Icc (-|p.1|) |p.1| := ⟨by linarith [abs_nonneg p.1], abs_nonneg _⟩
    have ht : p.1 ∈ Icc (-|p.1|) |p.1| := abs_le.1 le_rfl
    have haW : a ∈ interior W := by simpa [hΦ0] using (hseg 0 h0).1.1
    have hj' := hmono j a _ fun s hs => (hseg s hs).1.2
    have hk' := hmono k a _ fun s hs => (hseg s hs).2
    by_contra hne
    have hW0 := fun y hy hyC => (⟨hyC, interior_subset hy⟩ : y ∈ C ∩ W)
    have hlt : ∀ u v, u ∈ Icc (-|p.1|) |p.1| → v ∈ Icc (-|p.1|) |p.1| → u < v →
        Φ u a ∈ C → Φ v a ∈ C → False := fun u v hu hv huv huC hvC => by
      rcases hz with hz | hz <;> have h₁ := hz _ (hW0 _ (hseg u hu).1.1 huC) <;>
        have h₂ := hz _ (hW0 _ (hseg v hv).1.1 hvC) <;>
        have h₃ : g j (Φ u a) < g j (Φ v a) := hj' hu hv huv <;>
        have h₄ : g k (Φ u a) < g k (Φ v a) := hk' hu hv huv
      · exact (min_lt_min h₃ h₄).ne (h₁.trans h₂.symm)
      · exact (max_lt_max h₃ h₄).ne (h₁.trans h₂.symm)
    have haC : Φ 0 a ∈ C := (hΦ0 a).symm ▸ hpC
    rcases lt_or_gt_of_ne hne with h | h
    exacts [hlt _ _ ht h0 h hΦp haC, hlt _ _ h0 ht h haC hΦp]
  obtain ⟨δ, hδ, hδC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun t x => x ∈ C →
      (Φ t x ∈ C → t = 0) ∧ ∀ k, x ∈ K k → Φ t x ∈ V k) (x₀ := (0 : ℝ)) hev)
  have hδ' : ∀ t : ℝ, |t| < δ → ∀ x ∈ C, (Φ t x ∈ C → t = 0) ∧ ∀ k, x ∈ K k → Φ t x ∈ V k :=
    fun t ht x hx => hδC (by simpa [Real.dist_eq] using ht) x hx hx
  set r := δ / 3
  have hr : 0 < r := by positivity
  -- the shell as a product
  let Sh : Set E3 := {x | ‖x‖ ∈ Ioo (1 : ℝ) 3}
  have hSh : IsOpen Sh := isOpen_Ioo.preimage continuous_norm
  have hne : ∀ x : Sh, ‖(x : E3)‖ ≠ 0 := fun x h => by linarith [x.2.1]
  let ψ : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 ≃ₜ Sh :=
    { toFun := fun p => ⟨(2 + (p.2 : ℝ)) • (p.1 : E3), by
        simp only [Sh, mem_ofPred_eq, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
          abs_of_pos (show (0 : ℝ) < 2 + p.2 by linarith [p.2.2.1])]
        constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
      invFun := fun x => (⟨‖(x : E3)‖⁻¹ • (x : E3), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x)]⟩,
        ⟨‖(x : E3)‖ - 2, by constructor <;> linarith [x.2.1, x.2.2]⟩)
      left_inv := fun p => by
        have h : ‖(2 + (p.2 : ℝ)) • (p.1 : E3)‖ = 2 + p.2 := by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
            abs_of_pos (by linarith [p.2.2.1])]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp only [h]
          rw [inv_smul_smul₀ (by linarith [p.2.2.1])]
        · simp only [h]; ring
      right_inv := fun x => Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ (hne x)])
      continuous_toFun := by fun_prop
      continuous_invFun := Continuous.prodMk (Continuous.subtype_mk
        (f := fun x : Sh => ‖(x : E3)‖⁻¹ • (x : E3))
        ((Continuous.inv₀ (by fun_prop) hne).smul continuous_subtype_val) fun x => by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne x)])
        (by fun_prop) }
  let e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → M := fun p => Φ ((p.2 : ℝ) * r) (φ p.1)
  have hec : Continuous e := hΦc.comp (f := fun p : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 =>
    ((p.2 : ℝ) * r, (φ p.1 : M))) (by fun_prop)
  have hei : Injective e := fun p q hpq => by
    have h : Φ ((p.2 : ℝ) * r - q.2 * r) (φ p.1) = φ q.1 := by
      rw [show (p.2 : ℝ) * r - q.2 * r = -((q.2 : ℝ) * r) + p.2 * r by ring, hadd,
        show Φ ((p.2 : ℝ) * r) (φ p.1) = Φ ((q.2 : ℝ) * r) (φ q.1) from hpq, ← hadd,
        neg_add_cancel, hΦ0]
    have ht : |(p.2 : ℝ) * r - q.2 * r| < δ := by
      rw [← sub_mul, abs_mul, abs_of_pos hr]
      calc |(p.2 : ℝ) - q.2| * r ≤ 2 * r := mul_le_mul_of_nonneg_right (abs_le.2
            ⟨by linarith [p.2.2.1, q.2.2.2], by linarith [p.2.2.2, q.2.2.1]⟩) hr.le
        _ < δ := by simp only [r]; linarith
    have h0 := (hδ' _ ht _ (φ p.1).2).1 (h ▸ (φ q.1).2)
    rw [h0, hΦ0] at h
    refine Prod.ext (φ.injective (Subtype.ext h)) (Subtype.ext ?_)
    rw [← sub_mul] at h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hr.ne')
  have heo : IsOpenMap e := fun S hS => by
    have : Nonempty M := ⟨φ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
    let f : E3 → M := fun x => if h : x ∈ Sh then e (ψ.symm ⟨x, h⟩) else Classical.arbitrary M
    have hf : ∀ p, f (ψ p).1 = e p := fun p => by simp [f, (ψ p).2]
    have hU : IsOpen (Subtype.val '' (ψ '' S)) :=
      hSh.isOpenMap_subtype_val _ (ψ.isOpenMap _ hS)
    rw [show e '' S = f '' (Subtype.val '' (ψ '' S)) by
      rw [image_image, image_image]; exact image_congr fun p _ => (hf p).symm]
    refine isOpen_image_of_injOn_of_chartedSpace (n := 3) finrank_euclideanSpace_fin hU ?_ ?_
    · refine (continuousOn_iff_continuous_domRestrict.2 ?_ : ContinuousOn f Sh).mono
        (Subtype.coe_image_subset _ _)
      exact (hec.comp ψ.symm.continuous).congr fun x => by simp [f, x.2]
    · rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ _ ⟨_, ⟨q, -, rfl⟩, rfl⟩ h
      rw [hf, hf] at h
      rw [hei h]
  refine ⟨e, .of_continuous_injective_isOpenMap hec hei heo, fun u => by simp [e, hΦ0],
    fun k u hu s t hst => ?_⟩
  have hI : ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) * r ∈ Icc (-r) r := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  exact hmono k _ r (fun s hs => (hδ' s ((abs_le.2 hs).trans_lt (by simp only [r]; linarith))
    _ (φ u).2).2 k hu) (hI s) (hI t) (mul_lt_mul_of_pos_right hst hr)

end Canon

end
