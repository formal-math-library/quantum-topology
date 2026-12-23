/-
Normal sections near the lines where a field has its zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSection
import Canon.Lemmas.SeibergWitten.VortexSurface.PatchedSection

/-!
# Normal sections near lines

A set where the field of the equations does not move has flat coordinates near the zeros of the
field. The line of such coordinates has a normal section of its own, and off the set it has the
zeros of the given section. So a normal section can be changed to that of the lines.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_isJoined`: normal sections that are explicit near the
  lines.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn hn1 hv hv1

omit [T2Space Y] [CompactSpace Y] hn hn1 hv hv1 in
/-- The spinor of a line is not in the line bundle of the line. -/
private theorem alphaPart_spinor {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F) :
    alphaPart Z.line Z.spin Z.spinor = 0 := by
  rw [alphaPart, Z.imQ_mul_spinor, neg_mul, mul_assoc,
    imQ_mul_self_of_dotProduct_self Z.isFlatLine.isFlatFrame.spinorDirection, mul_neg_one, neg_neg,
    sub_self, smul_zero]

variable {J : Type*} [Finite J] (N : StillSet he u J) (hN : N.IsSlow 1) {μ : ℝ → Y → ℝ}
  {m₀ : ℝ} (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)

include hN hm hμm

omit [Finite J] in
/-- The normal section of a chart near the part of the chart off the set. -/
private theorem StillSet.exists_isNormalSection {V V' : Set Y} (hV : V ⊆ V')
    (hV'N : closure V' ⊆ interior N.carrier) {σ₀ : ℝ → Y → ℍ[ℝ]}
    (h₀ : N.IsContinued V v μ σ₀) {M : ℝ} (hμσ : ∀ t, ∀ y ∉ V, |μ t y - 1| ≤ M * ‖σ₀ t y‖ ^ 2)
    {Ω : Set (ℝ × Y)} (hΩ : ∀ᶠ y in 𝓝ˢ (N.domain \ V'), y ∉ V' → ∀ t, (t, y) ∈ Ω) {W : Set Y}
    (hW : N.domain ⊆ interior W) (j : J) :
    let σ₁ (t : ℝ) (y : Y) := ‖(N.chart j).rate‖⁻¹ •
      alphaPart (v t y) (direction he u y) (N.chart j).spinor
    let B₁ (t : ℝ) (y : Y) := (2 * ‖(N.chart j).rate‖) •
      betaPart (v t y) (direction he u y) (N.chart j).spinor
    ∃ K U : Set Y, IsClosed K ∧ IsOpen U ∧ K ⊆ U ∧
      U ⊆ (N.chart j).toFun '' (N.chart j).source ∧ U ⊆ W ∧
      (∀ p ∈ closure (N.chart j).region, (N.chart j).toFun p ∉ interior N.carrier →
        (N.chart j).toFun p ∈ K) ∧ (∀ y ∈ U, ∀ t, (t, y) ∈ Ω ∧ σ₀ t y = σ₁ t y) ∧
      (∀ i, IsSteady e (![σ₁, fun _ _ => 0, B₁] i)) ∧
      IsNormalSection he u v {p | p.2 ∈ U} σ₁ (fun _ _ => 0) B₁ := by
  intro σ₁ B₁
  set Z := N.chart j
  have hf := Z.isFlatLine.isFlatRegion
  have hfc : ContinuousOn Z.toFun Z.source := hf.contMDiffOn.continuousOn
  set E : Set (ℝ × ℂ) := closure Z.region ∩ Z.toFun ⁻¹' (interior N.carrier)ᶜ
  have hE0 : IsCompact E := by
    have h1 := (hfc.mono Z.closure_subset).preimage_isClosed_of_isClosed isClosed_closure
      isOpen_interior.isClosed_compl (t := (interior N.carrier)ᶜ)
    exact Z.isCompact_closure.of_isClosed_subset h1 inter_subset_left
  have hES : E ⊆ Z.source := inter_subset_left.trans Z.closure_subset
  -- where the field is that of the section
  have h1 : ∀ᶠ y in 𝓝ˢ (Z.toFun '' E), y ∉ V ∧ y ∈ W ∧ ∀ t, (t, y) ∈ Ω ∧
      N.field y = μ t y • v t y ∧ σ₀ t y = σ₁ t y := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨p, ⟨hp, hpN⟩, rfl⟩
    have h2 : Z.toFun p ∈ N.domain := .inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
    have h3 : Z.toFun p ∉ closure V' := fun h => hpN (hV'N h)
    have h4 : Z.toFun p ∉ V' := fun h => h3 (subset_closure h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3, mem_interior_iff_mem_nhds.1 (hW h2),
      eventually_nhdsSet_iff_forall.1 hΩ _ ⟨h2, h4⟩, h₀.eventually_eq j p hp fun h => h4 (hV h)]
      with y hy1 hy2 hy3 hy4
    have h5 : y ∉ V' := fun h => hy1 (subset_closure h)
    exact ⟨fun h => h5 (hV h), hy2, fun t => ⟨hy3 h5 t, hy4 t⟩⟩
  obtain ⟨U, hU, hEU, h2⟩ := eventually_nhdsSet_iff_exists.1 h1
  have h3 : IsOpen (Z.source ∩ Z.toFun ⁻¹' U) := hfc.isOpen_inter_preimage hf.isOpen hU
  obtain ⟨L, hL, hEL, hLU⟩ := exists_compact_between hE0 h3 fun p hp =>
    ⟨hES hp, hEU (mem_image_of_mem _ hp)⟩
  have hLS : L ⊆ Z.source := fun p hp => (hLU hp).1
  -- the field has length one on the line
  have hL1 (p : ℝ × ℂ) (hp : p ∈ L) (hp0 : p.2 = 0) (hc : 0 < Z.length p.1) :
      ∀ᶠ t in 𝓝 p.1, Z.length t = 1 := by
    have h4 : ∀ᶠ t in 𝓝 p.1, (t, (0 : ℂ)) ∈ Z.source ∩ Z.toFun ⁻¹' U := by
      have h5 : ContinuousAt (fun t : ℝ => (t, (0 : ℂ))) p.1 := by fun_prop
      refine h5.eventually (h3.mem_nhds ?_)
      rw [← hp0]
      exact hLU hp
    filter_upwards [h4, Z.isFlatLine.contDiff.continuous.continuousAt.eventually (lt_mem_nhds hc)]
      with t ht htc
    obtain ⟨h5, -, h6⟩ := h2 _ ht.2
    obtain ⟨-, h7, h8⟩ := h6 0
    have h9 := Z.isFlatLine.field_apply _ ht.1
    simp only [acrossField, map_zero, mul_zero, Complex.zero_re, Complex.ofReal_zero, add_zero,
      Complex.zero_im, zero_smul] at h9
    have h10 : 0 < μ 0 (Z.toFun (t, 0)) := hm.trans_le (hμm _ _)
    have h11 : Z.length t • Z.line = μ 0 (Z.toFun (t, 0)) • v 0 (Z.toFun (t, 0)) := h9.symm.trans h7
    have h12 : Z.length t = μ 0 (Z.toFun (t, 0)) := by
      have h13 := congrArg (fun x => x ⬝ᵥ x) h11
      simp only [smul_dotProduct, dotProduct_smul, hf.dotProduct_line, hv1, smul_eq_mul,
        mul_one] at h13
      exact (mul_self_inj_of_nonneg htc.le h10.le).1 h13
    rw [← h12] at h11
    have h13 := smul_right_injective _ htc.ne' h11
    have h14 : σ₀ 0 (Z.toFun (t, 0)) = 0 := by
      rw [h8]
      simp only [σ₁]
      rw [← h13, Z.isFlatLine.direction_eq _ ht.1, alphaPart_spinor, smul_zero]
    have h15 := hμσ 0 _ h5
    rw [h14, norm_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h15
    rw [h12, h15]
  have hF (p : ℝ × ℂ) (hp : p ∈ L) :
      ∀ᶠ y in 𝓝 (Z.toFun p), ∀ t, ∃ l > (0 : ℝ), N.field y = l • v t y := by
    filter_upwards [hU.mem_nhds (hLU hp).2] with y hy t
    exact ⟨μ t y, hm.trans_le (hμm t y), ((h2 y hy).2.2 t).2.1⟩
  obtain ⟨h4, h5, -⟩ := Z.isNormalSection hn hn1 hv hv1 (by simpa using (hN j).1) hL hLS hL1 hF
  have h6 : Z.toFun '' interior L ⊆ U := image_subset_iff.2 fun p hp => (hLU (interior_subset hp)).2
  exact ⟨Z.toFun '' E, Z.toFun '' interior L, (hE0.image_of_continuousOn (hfc.mono hES)).isClosed,
    hf.isOpen_image he isOpen_interior (interior_subset.trans hLS), image_mono hEL,
    image_mono (interior_subset.trans hLS), fun y hy => (h2 y (h6 hy)).2.1,
    fun p hp hpN => ⟨p, ⟨hp, hpN⟩, rfl⟩, fun y hy t => ⟨((h2 y (h6 hy)).2.2 t).1,
      ((h2 y (h6 hy)).2.2 t).2.2⟩, h4, h5.mono fun p hp => image_mono interior_subset hp⟩

/-- **The normal section near the lines** can be taken from the flat coordinates. -/
theorem StillSet.exists_isJoined {V V' : Set Y} (hVV' : V ⊆ V')
    (hV'N : closure V' ⊆ interior N.carrier) {σ₀ : ℝ → Y → ℍ[ℝ]}
    (h₀ : N.IsContinued V v μ σ₀) {M : ℝ} (hμσ : ∀ t, ∀ y ∉ V, |μ t y - 1| ≤ M * ‖σ₀ t y‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hεσ : ∀ᶠ y in 𝓝ˢ (N.core \ V), ∀ t, ε ≤ ‖σ₀ t y‖) {Ω : Set (ℝ × Y)}
    (hΩ : ∀ᶠ y in 𝓝ˢ (N.domain \ V'), y ∉ V' → ∀ t, (t, y) ∈ Ω) {σ P B : ℝ → Y → ℍ[ℝ]}
    (hσ : IsTransverseSection he u v σ) (hσn : IsNormalSection he u v Ω σ P B)
    (hs : ∀ j, IsSteady e (![σ, P, B] j)) (hp : IsPositiveMultiple Ω ε σ₀ σ) {W : Set Y}
    (hW : N.domain ⊆ interior W) :
    ∃ σ' P' B' : ℝ → Y → ℍ[ℝ], IsTransverseSection he u v σ' ∧ IsNormalSection he u v Ω σ' P' B' ∧
      (∀ j, IsSteady e (![σ', P', B'] j)) ∧ IsPositiveMultiple Ω ε σ₀ σ' ∧
      N.IsJoined (interior N.carrier) v μ σ' P' B' ∧
      ∀ t, ∀ y ∉ W, σ' t y = σ t y ∧ P' t y = P t y ∧ B' t y = B t y := by
  classical
  have := Fintype.ofFinite J
  choose K U hK hU hKU hUS hUW hEK hUΩ hs₁ hσ₁ using
    N.exists_isNormalSection hn hn1 hv hv1 hN hm hμm hVV' hV'N h₀ hμσ hΩ hW
  have key (s : Finset J) : ∃ σ' P' B' : ℝ → Y → ℍ[ℝ], IsTransverseSection he u v σ' ∧
      IsNormalSection he u v Ω σ' P' B' ∧ (∀ j, IsSteady e (![σ', P', B'] j)) ∧
      IsPositiveMultiple Ω ε σ₀ σ' ∧ (∀ j ∈ s, ∀ᶠ y in 𝓝ˢ (K j), ∀ t,
        σ' t y = ‖(N.chart j).rate‖⁻¹ • alphaPart (v t y) (direction he u y) (N.chart j).spinor ∧
        P' t y = 0 ∧ B' t y = (2 * ‖(N.chart j).rate‖) •
          betaPart (v t y) (direction he u y) (N.chart j).spinor) ∧
      ∀ t, ∀ y ∉ W, σ' t y = σ t y ∧ P' t y = P t y ∧ B' t y = B t y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨σ, P, B, hσ, hσn, hs, hp, by simp, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | insert j s hj ih =>
      obtain ⟨σ', P', B', h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨σ'', P'', B'', h7, h8, h9, h10, h11, h12⟩ := h2.exists_patch hn hn1 hv hv1 h1 h3 h4
        (hσ₁ j) (hs₁ j) (hK j) (hU j) (hKU j) (fun t y hy => ⟨(hUΩ j y hy t).1, hy, rfl⟩)
        ⟨1, 1, one_pos, fun p hp => ⟨1, le_rfl, le_rfl, by simp [(hUΩ j p.2 hp p.1).2]⟩⟩
      refine ⟨σ'', P'', B'', h7, h8, h9, h10, fun i hi => ?_, fun t y hy => ?_⟩
      · rcases eq_or_ne i j with rfl | hij
        · exact h11
        · filter_upwards [h5 i (Finset.mem_of_mem_insert_of_ne hi hij),
            (hU i).mem_nhdsSet.2 (hKU i)] with y hy1 hy2 t
          obtain ⟨h14, h15, h16⟩ := h12 t y fun h => disjoint_left.1 (N.disjoint hij)
            (hUS i hy2) (hUS j h)
          rw [h14, h15, h16]
          exact hy1 t
      · obtain ⟨h14, h15, h16⟩ := h12 t y fun h => hy (hUW j h)
        rw [h14, h15, h16]
        exact h6 t y hy
  obtain ⟨σ', P', B', h1, h2, h3, h4, h5, h6⟩ := key Finset.univ
  have hVN : V ⊆ interior N.carrier := (hVV'.trans subset_closure).trans hV'N
  refine ⟨σ', P', B', h1, h2, h3, h4, ⟨⟨?_, fun j p hp hpN => ?_⟩, fun j p hp hpN => ?_⟩, h6⟩
  · obtain ⟨C, d, hd, hf⟩ := h4
    obtain ⟨c, hc, h7⟩ := h₀.exists_vacuum_eq
    have h8 : N.core \ interior N.carrier ⊆ N.core \ V := sdiff_subset_sdiff_right hVN
    have h9 : N.core \ interior N.carrier ⊆ N.domain \ V' :=
      sdiff_subset_sdiff subset_union_left (subset_closure.trans hV'N)
    have h10 : N.core \ interior N.carrier ⊆ (closure V')ᶜ := fun y hy h => hy.2 (hV'N h)
    refine ⟨d * ε, mul_pos hd hε, ?_⟩
    filter_upwards [nhdsSet_mono h8 h7, nhdsSet_mono h8 hεσ, nhdsSet_mono h9 hΩ,
      isClosed_closure.isOpen_compl.mem_nhdsSet.2 h10] with y hy1 hy2 hy3 hy4 t
    obtain ⟨f, h11, -, -, -, h12⟩ := hf (t, y) (hy3 (fun h => hy4 (subset_closure h)) t)
    have h13 : 0 < f := hd.trans_le h11
    have h14 : σ' t y = f • σ₀ t y := h12 (hy2 t)
    have h15 : 0 < ‖σ₀ t y‖ := hε.trans_le (hy2 t)
    rw [h14, norm_smul, Real.norm_of_nonneg h13.le, (hy1 t).2, smul_smul]
    refine ⟨mul_le_mul h11 (hy2 t) hε.le h13.le, ?_⟩
    congr 1
    field_simp
  · have h7 := eventually_nhdsSet_iff_forall.1 (h5 j (Finset.mem_univ j)) _ (hEK j p hp hpN)
    filter_upwards [h7, h₀.eventually_eq j p hp fun h => hpN (hVN h)] with y hy1 hy2 t
    exact ⟨(hy2 t).1, (hy1 t).1⟩
  · exact (eventually_nhdsSet_iff_forall.1 (h5 j (Finset.mem_univ j)) _ (hEK j p hp hpN)).mono
      fun y hy t => (hy t).2

end SeibergWitten.VortexEnd
