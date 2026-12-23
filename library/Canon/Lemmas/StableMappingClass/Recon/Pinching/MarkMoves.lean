/-
A smooth family of diffeomorphisms of a surface moving finitely many marks.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Moving marks by a family of diffeomorphisms

Finitely many distinct interior points are carried to all nearby families of points by the members
of one smooth family of diffeomorphisms with the identity as member at zero.

## Main results

* `StableMappingClass.Recon.exists_pushFamily`: one point, inside a neighbourhood.
* `StableMappingClass.Recon.exists_markFamily`: finitely many points.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Module Filter Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth family of orientation preserving diffeomorphisms, the identity at zero. -/
structure IsDiffeoFamily (I : ModelWithCorners ℝ E H) [IsManifold I 1 M] (G : W → M → M) :
    Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, W).prod I) I ∞ (uncurry G)
  /-- The member at zero is the identity. -/
  zero : ∀ x, G 0 x = x
  /-- The members are diffeomorphisms preserving every orientation. -/
  exists_diffeomorph : ∀ v, ∃ Φ : M ≃ₘ⟮I, I⟯ M, ⇑Φ = G v ∧
    ∀ o : Manifold.Orientation I M, o.Preserves o Φ

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The constant family of the identity. -/
theorem isDiffeoFamily_id : IsDiffeoFamily (M := M) I fun _ : W => id :=
  ⟨contMDiff_snd, fun _ => rfl,
    fun _ => ⟨Diffeomorph.refl I M ∞, rfl, fun o x => o.preservesAt_id x⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A family with the parameters changed linearly. -/
theorem IsDiffeoFamily.comp_clm {G : W → M → M} (hG : IsDiffeoFamily I G) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] W) :
    IsDiffeoFamily I fun v => G (L v) :=
  ⟨hG.contMDiff.comp ((L.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun x => by simp [hG.zero], fun v => hG.exists_diffeomorph (L v)⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Composing two families member by member. -/
theorem IsDiffeoFamily.comp {G G' : W → M → M} (hG : IsDiffeoFamily I G)
    (hG' : IsDiffeoFamily I G') : IsDiffeoFamily I fun v => G v ∘ G' v := by
  refine ⟨hG.contMDiff.comp (contMDiff_fst.prodMk hG'.contMDiff), fun x => ?_, fun v => ?_⟩
  · simp [hG.zero, hG'.zero]
  · obtain ⟨Φ, hΦ, hp⟩ := hG.exists_diffeomorph v
    obtain ⟨Ψ, hΨ, hq⟩ := hG'.exists_diffeomorph v
    refine ⟨Ψ.trans Φ, by rw [Diffeomorph.coe_trans, hΦ, hΨ], fun o x => ?_⟩
    exact (hp o (Ψ x)).comp (hq o x) (Φ.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _)

/-- **Pushing one point**: a family supported in a given neighbourhood of an interior point moves
it to all points near it. -/
theorem exists_pushFamily {a : M} (ha : I.IsInteriorPoint a) {N : Set M} (hN : N ∈ 𝓝 a) :
    ∃ G : E → M → M, IsDiffeoFamily I G ∧ (∀ v x, x ∉ N → G v x = x) ∧
      ∀ᶠ b in 𝓝 a, G (extChartAt I a b - extChartAt I a a) a = b := by
  set φ := extChartAt I a
  set c := φ a
  have hnhds : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 c := by
    refine inter_mem ?_ (extChartAt_preimage_mem_nhds hN)
    have h : φ.target ∈ 𝓝[range I] c := extChartAt_target_mem_nhdsWithin a
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint ha)] at h
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  obtain ⟨ε, T, hε, hTs, hTs', hTid, hTtr, hT0⟩ :=
    BumpTranslation.exists_family c (r := R / 4) (by positivity)
  set K : Set E := closedBall c (R / 2)
  have hKR : K ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have hKt : K ⊆ φ.target := fun y hy => (hsub (hKR hy)).1
  have hid : ∀ v y, y ∉ K → T v y = y := fun v y hy => hTid v y fun h =>
    hy (ball_subset_closedBall (by rwa [show 2 * (R / 4) = R / 2 by ring] at h))
  have hid' : ∀ v y, y ∉ K → (T v).symm y = y := fun v y hy =>
    (Homeomorph.symm_apply_eq _).2 (hid v y hy).symm
  have hmap : ∀ v y, y ∈ K → T v y ∈ K := fun v y hy => by
    by_contra h
    exact h (((T v).injective (hid v _ h)).symm ▸ hy)
  have hmap' : ∀ v y, y ∈ K → (T v).symm y ∈ K := fun v y hy => by
    by_contra h
    have h1 := hid v _ h
    rw [Homeomorph.apply_symm_apply] at h1
    exact h (h1 ▸ hy)
  have hG : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × M => chartExtend I a K (fun y => T p.1 y) p.2) :=
    contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs hid hmap
  have hG' : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × M => chartExtend I a K (fun y => (T p.1).symm y) p.2) :=
    contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs' hid' hmap'
  have hoff : ∀ v x, x ∉ φ.symm '' K → chartExtend I a K (fun y => T v y) x = x := fun v x hx =>
    chartExtend_of_notMem hx
  refine ⟨fun v => chartExtend I a K fun y => T v y, ⟨hG, fun x => ?_, fun v => ?_⟩,
    fun v x hx => hoff v x ?_, ?_⟩
  · show chartExtend I a K (fun y => T 0 y) x = x
    unfold chartExtend
    split_ifs with h
    · simp only [hT0]; exact φ.left_inv h.1
    · rfl
  · let Φ : M ≃ₘ⟮I, I⟯ M :=
      { toFun := chartExtend I a K (fun y => T v y)
        invFun := chartExtend I a K (fun y => (T v).symm y)
        left_inv := chartExtend_chartExtend hKt (hmap v) (fun y => (T v).symm_apply_apply y)
        right_inv := chartExtend_chartExtend hKt (hmap' v) (fun y => (T v).apply_symm_apply y)
        contMDiff_toFun := hG.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hG'.comp (contMDiff_const.prodMk contMDiff_id) }
    exact ⟨Φ, rfl, fun o => Manifold.Orientation.preserves_of_eq_off_chartBall o (ρ := R / 2)
      (R := R) (by positivity) (by linarith) (fun y hy => (hsub hy).1) (f := Φ.toHomeomorph)
      Φ.contMDiff Φ.symm.contMDiff (hoff v)⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hsub (hKR hy)).2
  · have hU : φ.source ∩ φ ⁻¹' ball c (min ε (R / 4)) ∈ 𝓝 a :=
      (isOpen_extChartAt_preimage' a isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source a, mem_ball_self (lt_min hε (by positivity))⟩
    filter_upwards [hU] with b ⟨hbs, hbb⟩
    have hv : ‖φ b - c‖ ≤ ε :=
      ((mem_ball_iff_norm.1 hbb).trans_le (min_le_left _ _)).le
    rw [chartExtend_of_mem_source (hid _) (mem_extChartAt_source a),
      hTtr _ hv c (mem_closedBall_self (by positivity)), add_sub_cancel, φ.left_inv hbs]

/-- **Moving finitely many points**: one family of diffeomorphisms moves distinct interior points to
all families of points near them, by parameters that are their coordinates. -/
theorem exists_markFamily {ι : Type*} [Fintype ι] {m₀ : ι → M} (hm : Injective m₀)
    (hint : ∀ i, I.IsInteriorPoint (m₀ i)) :
    ∃ G : (ι → E) → M → M, IsDiffeoFamily I G ∧ ∀ᶠ m in 𝓝 m₀, ∀ i,
      G (fun j => extChartAt I (m₀ j) (m j) - extChartAt I (m₀ j) (m₀ j)) (m₀ i) = m i := by
  classical
  obtain ⟨U, hU, hUd⟩ := (finite_range m₀).t2_separation
  let N : ι → Set M := fun i => U (m₀ i)
  have hN : ∀ i, N i ∈ 𝓝 (m₀ i) := fun i => (hU (m₀ i)).2.mem_nhds (hU (m₀ i)).1
  have hdis : Pairwise (Disjoint on N) := fun i k hik =>
    hUd (mem_range_self i) (mem_range_self k) (hm.ne hik)
  choose P hP hfix hmove using fun i => exists_pushFamily (hint i) (hN i)
  suffices h : ∀ s : Finset ι, ∃ G : (ι → E) → M → M, IsDiffeoFamily I G ∧
      (∀ v x, (∀ i ∈ s, x ∉ N i) → G v x = x) ∧
      ∀ v, ∀ i ∈ s, ∀ x ∈ N i, P i (v i) x ∈ N i → G v x = P i (v i) x by
    obtain ⟨G, hG, -, hs⟩ := h Finset.univ
    refine ⟨G, hG, ?_⟩
    refine eventually_all.2 fun i => ?_
    filter_upwards [((continuous_apply i).tendsto m₀).eventually (hmove i),
      ((continuous_apply i).tendsto m₀).eventually (hN i)] with m hb hbN
    rw [hs _ i (Finset.mem_univ i) _ (mem_of_mem_nhds (hN i)) (by rwa [hb]), hb]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => id, isDiffeoFamily_id, fun _ _ _ => rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨G, hG, hGfix, hGval⟩ := ih
    refine ⟨fun v => G v ∘ P j (v j),
      hG.comp ((hP j).comp_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) j)),
      fun v x hx => ?_, fun v i hi x hx hPx => ?_⟩
    · change G v (P j (v j) x) = x
      rw [hfix j _ _ (hx j (Finset.mem_insert_self j s)),
        hGfix v x fun i hi => hx i (Finset.mem_insert_of_mem hi)]
    · change G v (P j (v j) x) = _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hGfix v _ fun k hk h =>
          disjoint_left.1 (hdis fun e : k = i => hj (e ▸ hk)) h hPx
      · rw [hfix j _ _ fun h => disjoint_left.1 (hdis fun e : i = j => hj (e ▸ hi)) hx h,
          hGval v i hi x hx hPx]

end StableMappingClass.Recon
