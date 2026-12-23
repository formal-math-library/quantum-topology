/-
The coefficients on the wide strip of a holomorphic disc at late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CommonEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetFactors

/-!
# The coefficients on a wide strip come to rest

The surface of a holomorphic disc in a plug is a curve with a wide strip. Behind the pages the
linearised equation has walls as coefficients. They come to rest at the ends of the disc, and the
limits are the same for all discs with the same field and with the same limits of their lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsDiscEnd.exists_norm_coefficient_le`: **the coefficients
  of discs with the same limits**.
-/

open Complex Filter Metric SeibergWitten.LargeField SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Limits at the end `ς` of a strip are uniform on compact sets. -/
private theorem exists_forall_norm_sub_le {E : Type*} [NormedAddCommGroup E] {K : Set ℝ}
    (hK : IsCompact K) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {f : ℂ → E} {f₀ : ℝ → E}
    (h : ∀ x ∈ K, Tendsto f (comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop) (𝓝 (f₀ x))) {ε : ℝ}
    (hε : 0 < ε) : ∃ T, ∀ z : ℂ, z.re ∈ K → T ≤ ς * z.im → ‖f z - f₀ z.re‖ ≤ ε := by
  refine hK.induction_on (p := fun s => ∃ T, ∀ z : ℂ, z.re ∈ s → T ≤ ς * z.im →
    ‖f z - f₀ z.re‖ ≤ ε) ⟨0, fun z hz => absurd hz (notMem_empty _)⟩
    (fun s t hst ⟨T, hT⟩ => ⟨T, fun z hz => hT z (hst hz)⟩)
    (fun s t ⟨T, hT⟩ ⟨T', hT'⟩ => ⟨max T T', fun z hz h => hz.elim
      (fun hz => hT z hz ((le_max_left _ _).trans h))
      fun hz => hT' z hz ((le_max_right _ _).trans h)⟩) fun x hx => ?_
  obtain ⟨⟨δ, T⟩, ⟨hδ, -⟩, h1⟩ := ((nhds_basis_ball.comap re).inf
    (atTop_basis.comap fun z : ℂ => ς * z.im)).mem_iff.1
      (h x hx (closedBall_mem_nhds (f₀ x) (half_pos hε)))
  refine ⟨K ∩ ball x δ, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds x hδ)), T, fun z hz hzT => ?_⟩
  have h2 : f₀ z.re ∈ closedBall (f₀ x) (ε / 2) := by
    have hb : (comap re (𝓝 z.re) ⊓ comap (fun z => ς * z.im) atTop).NeBot := by
      refine Tendsto.neBot (f := fun s : ℝ => (⟨z.re, ς * s⟩ : ℂ)) (x := atTop) (tendsto_inf.2
        ⟨tendsto_comap_iff.2 tendsto_const_nhds, tendsto_comap_iff.2
          (tendsto_id.congr fun s => ?_)⟩)
      rcases hς with rfl | rfl <;> simp
    refine isClosed_closedBall.mem_of_tendsto (h _ hz.1) ?_
    filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually (isOpen_ball.mem_nhds hz.2),
      (tendsto_comap.mono_left inf_le_right).eventually (eventually_ge_atTop T)] with w hw hw'
      using h1 ⟨hw, hw'⟩
  have h3 : f z ∈ closedBall (f₀ x) (ε / 2) := h1 ⟨hz.2, hzT⟩
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (f z) (f₀ z.re) (f₀ x), mem_closedBall.1 h2, mem_closedBall.1 h3]

/-- Functions that agree on an open strip agree on its edges. -/
private theorem eq_of_mem_Icc {f g : ℂ → ℝ} {a b : ℝ} {I : Set ℝ} (hab : a < b)
    (h : ∀ z : ℂ, z.re ∈ Ioo a b → f z = g z) (hI : Ioo a b ⊆ I) (hI' : I ⊆ Icc a b)
    (hf : Continuous f) (hg : ContinuousOn g (re ⁻¹' I)) {z : ℂ} (hz : z.re ∈ I) : f z = g z :=
  EqOn.of_subset_closure (s := re ⁻¹' Ioo a b) h hf.continuousOn hg (preimage_mono hI)
    ((preimage_mono (hI'.trans_eq (closure_Ioo hab.ne).symm)).trans
      isOpenMap_re.preimage_closure_subset_closure_preimage) hz

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {A : Set M}

section Sheet

variable {K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {Γ : EdgeAxis w d} {j : Fin g ⊕ Fin g}
  {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ}
  {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B' : Set ℝ} {m c' : ℂ → ℝ}

/-- The values of functions determine them. -/
private theorem DiscSetting.IsEdgeSheet.injective_value
    (h : D.IsEdgeSheet Γ j C x₀ x₁ F₁ E k' n n' S₀ B' m c') {z : ℂ}
    (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) : Function.Injective (k' z) := by
  obtain ⟨A₁, A', Q, hF, -⟩ := h.exists_isSurfaceChart
  obtain ⟨h1, -, -, -, h2⟩ := h.factors z hz
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  have h3 := h2 b _ (hF.mfderiv_eq hz 1)
  rw [hb, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero, or_iff_right (norm_ne_zero_iff.1 (by
    rw [norm_imQ (D.isDiscSection.isCurveSetting.dotProduct_self _ _)]
    exact one_ne_zero))] at h3
  have h4 := (h.norm_le z hz (n z * b)).1
  rw [h3, norm_zero, mul_zero, norm_le_zero_iff] at h4
  exact (mul_eq_zero.1 h4).resolve_left fun h0 => by norm_num [h0] at h1

end Sheet

variable [RiemannSurface S] [Nonempty S]

/-- The coefficients behind the pages come to rest at the ends of a disc: the walls, and the
coefficient of the derivative in the time. The limits are the same for all discs with the limits `Λ`
of the lines and the limit `v` of the unit field at the points of the strip. -/
private theorem AlignedField.exists_wideEnd (N : AlignedField F A H' P ν ε δ μ B) (hμ : 0 < μ)
    (hε : ε < 1 / 2) (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (Γ : Fin g ⊕ Fin g → EdgeAxis w d)
    (Λ : Fin g ⊕ Fin g → ℝ → ℂ) (x₁ : Fin g ⊕ Fin g → ℝ) (v : M → ℍ[ℝ]) :
    ∃ (m₀ c₀ : Fin g → ℝ → ℝ) (n₀ : Fin g → ℝ → ℂ), ∀ {ℓ' : ℝ} (_ : 0 ≤ ℓ')
      {e : (y : M) → TangentSpace (𝓡 3) y} {z : SymmetricProductSpace S g}
      {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ς : ℤˣ} {v₁ s₁ : M → ℍ[ℝ]} {X : WideCurve M g}
      (_ : N.IsDiscEnd Γ ℓ' x₁ e z Λ₀ Λ ς v₁ s₁ X)
      (_ : ∀ j (x : ℝ), (edgeCoord (zeroSign j) x).re ∈ Ico (x₁ j) 0 →
        v₁ (N.restingPoint j (Γ j) (Λ j) x) = v (N.restingPoint j (Γ j) (Λ j) x))
      {K κ C ℓ α β h : ℝ} {q : Fin g → Bool → ℝ} (_ : X.IsWide N.isFrame e K κ C (4 * μ) ℓ α β h
        (edgePlaces (N.axisPlace 0)) q (edgePlaces x₁))
      (_ : ∀ z ∈ X.Z, z.re ∈ Icc 0 1) {η : ℝ}, 0 < η → ∃ T, ∀ z : ℂ, T ≤ ((ς : ℤ) : ℝ) * z.im →
        ∀ i, |X.m i (z.re, z.im) - m₀ i z.re| ≤ η ∧ |X.c i (z.re, z.im) - c₀ i z.re| ≤ η ∧
          (z.re ∈ Icc (edgePlaces (N.axisPlace 0) i false) (edgePlaces (N.axisPlace 0) i true) \
            Icc 0 1 → ∀ b, ‖X.A z b i - n₀ i z.re * b i‖ ≤ η * ‖b i‖) := by
  choose ml sl hml using fun j => N.exists_edgeWall hμ hε (hν j) (Γ j) (Λ j)
  choose Θ hΘ using fun j => N.exists_edgeEnd hμ hε (hν j) (Γ j) (Λ j)
  -- the place before the ends of the walls, and its handle
  let u (i : Fin g) (s : ℝ) : ℝ := max (x₁ (.inr i) - 4 * μ) (min s (1 - x₁ (.inl i) + 4 * μ))
  let j (i : Fin g) (s : ℝ) : Fin g ⊕ Fin g := edgeHandle i (0 < s)
  refine ⟨fun i s => if u i s ∈ Icc 0 1 then 0 else
      -zeroSign (j i (u i s)) * ml (j i (u i s)) (u i s),
    fun i s => if u i s ∈ Icc 0 1 then 0 else sl (j i (u i s)) (u i s),
    fun i s => restingFactor (1 - 2 * ε) (v (N.restingPoint (j i s) (Γ (j i s)) (Λ (j i s)) s))
      (Θ (j i s) s), ?_⟩
  intro ℓ' hℓ' e z' Λ₀ ς v₁ s₁ X hX hvv K₂ κ₂ C ℓ₂ α β h q hw hZ' η hη
  obtain ⟨hP, hD, rfl, hμℓ, -, hX, -, hZ, hΛ⟩ := hX
  rename_i H K κ ℓ l a₀ a₁ b₁ t f X₀ D p _ s x y n R G K₁ x₀
  obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
  obtain rfl := eq_of_heq hN
  have hς : ((ς : ℤ) : ℝ) = 1 ∨ ((ς : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  have h01 (i : Fin g) (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) :
      X.m i (s, t) = 0 ∧ X.c i (s, t) = 0 := by
    obtain ⟨_, _, _, h⟩ := hw.exists_isSlowWall
    exact ((h i).1.isThinWall t).page hs
  have hc : 0 < 1 - 2 * ε := by linarith
  obtain ⟨r, E, π, N₁, N₁', F₁, E', k, n₁, n₂, S₀, B₁, m, c', -, -, -, -, hS, hmr, hml', hA, hJ⟩ :=
    hX.exists_isAtlas
  have hplace (j : Fin g ⊕ Fin g) : x₁ j < D.field.axisPlace 0 j ∧ D.field.axisPlace 0 j < 0 := by
    have h1 : D.field.axisPlace 0 j = -D.field.delay j / (1 - 2 * ε) := by
      simp [AlignedField.axisPlace]
    have h2 : D.field.delay j + (1 - 2 * ε) * x₁ j < D.field.delay j + (1 - 2 * ε) * x₀ j := by
      have h3 := (hS j).strictMono.lt_iff_lt.1 ((hS j).point_barrier.2.trans_lt
        (hP.lt.trans_eq (hS j).point_barrier.1.symm))
      exact (div_lt_div_iff_of_pos_right hμ).1 h3
    rw [h1]
    exact ⟨(lt_of_mul_lt_mul_left (by linarith) hc.le).trans (hS j).lt_axis,
      div_neg_of_neg_of_pos (neg_neg_of_pos (D.field.delay_pos hμ (by linarith [hP.two_lt]) j)) hc⟩
  -- limits on the sheets
  let Q (j : Fin g ⊕ Fin g) : Set ℝ :=
    {x | (edgeCoord (zeroSign j) x).re ∈ Icc (x₁ j - 4 * D.μ) 0}
  have hQ (j : Fin g ⊕ Fin g) : IsCompact (Q j) := by
    have h1 : Continuous fun x : ℝ => (edgeCoord (zeroSign j) x).re := by
      simp only [edgeCoord, ofReal_re]
      fun_prop
    refine (isCompact_Icc (a := -(2 + |x₁ j - 4 * D.μ|))
      (b := 2 + |x₁ j - 4 * D.μ|)).of_isClosed_subset (isClosed_Icc.preimage h1) fun x hx => ?_
    have h2 := neg_abs_le (x₁ j - 4 * D.μ)
    obtain ⟨h3, h4⟩ := hx
    cases j <;> simp only [edgeCoord, zeroSign, Sum.elim_inl, Sum.elim_inr, ofReal_re] at h3 h4 <;>
      constructor <;> linarith
  have hQ' (j : Fin g ⊕ Fin g) {x : ℝ} (hx : x ∈ Q j) :
      (edgeCoord (zeroSign j) x).re ∈ Ioo (x₁ j - 8 * D.μ) (D.μ / (1 - 2 * ε)) :=
    ⟨by linarith [hx.1], hx.2.trans_lt (by positivity)⟩
  have hT (j : Fin g ⊕ Fin g) : ∃ T, ∀ z : ℂ, z.re ∈ Q j → T ≤ ((ς : ℤ) : ℝ) * z.im →
      |m j z - ml j z.re| ≤ η ∧ |c' j z - sl j z.re| ≤ η ∧
      ((edgeCoord (zeroSign j) z).re ∈ Ico (x₁ j) 0 → ‖n₂ j z - restingFactor (1 - 2 * ε)
        (v (D.field.restingPoint j (Γ j) (Λ j) z.re)) (Θ j z.re)‖ ≤ η) := by
    obtain ⟨T₁, h1⟩ := exists_forall_norm_sub_le (hQ j) hς (fun x hx => (hml j hP
      ⟨rfl, rfl, rfl, rfl, .rfl⟩ hμℓ (hS j) hς (hΛ.line j) (hQ' j hx)).1) hη
    obtain ⟨T₂, h2⟩ := exists_forall_norm_sub_le (hQ j) hς (fun x hx => (hml j hP
      ⟨rfl, rfl, rfl, rfl, .rfl⟩ hμℓ (hS j) hς (hΛ.line j) (hQ' j hx)).2) hη
    obtain ⟨T₃, h3⟩ := exists_forall_norm_sub_le (hQ j) hς (fun x hx => (hΘ j hP
      ⟨rfl, rfl, rfl, rfl, .rfl⟩ hμℓ (hS j) hς (hΛ.line j) hΛ.contMDiff hΛ.continuous hΛ.normal
      hΛ.unit (hQ' j hx)).2.2) hη
    refine ⟨max T₁ (max T₂ T₃), fun z hz hzT => ⟨h1 z hz ((le_max_left _ _).trans hzT),
      h2 z hz ((le_max_left _ _).trans ((le_max_right _ _).trans hzT)), fun h => ?_⟩⟩
    rw [← hvv j z.re h]
    exact h3 z hz ((le_max_right _ _).trans ((le_max_right _ _).trans hzT))
  choose T hT using hT
  obtain ⟨T₀, hT₀⟩ := (finite_range T).bddAbove
  -- the walls
  have hwall (i : Fin g) (s : Bool) {z : ℂ} (hz : (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈
      Ico (x₁ (edgeHandle i s) - 4 * D.μ) 0) :
      X.m i (z.re, z.im) = -zeroSign (edgeHandle i s) * m (edgeHandle i s) z ∧
        X.c i (z.re, z.im) = c' (edgeHandle i s) z := by
    have h0 : Continuous fun z : ℂ => (z.re, z.im) := by fun_prop
    have h1 := (hplace (edgeHandle i s)).1.trans (hplace (edgeHandle i s)).2
    have h2 {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f
        (edgePart (edgeHandle i s) (x₁ (edgeHandle i s) - 8 * D.μ) (ℓ / 4))) :
        ContinuousOn f {z : ℂ | (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈
          Ico (x₁ (edgeHandle i s) - 4 * D.μ) 0} :=
      hf.continuousOn.mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2, hP.edge_mem_Ioc.1]⟩
    rw [re_edgeCoord_edgeHandle] at hz
    have h3 := h2 (hS _).isWalled.contDiffOn_mass
    have h4 := h2 (hS _).isWalled.contDiffOn_shear
    simp only [re_edgeCoord_edgeHandle] at h3 h4
    cases s
    · change x₁ (.inr i) < 0 at h1
      exact ⟨(eq_of_mem_Icc (by linarith) (fun z hz => (hmr i z hz).1) Ioo_subset_Ico_self
        Ico_subset_Icc_self ((X.m i).continuous.comp h0) h3 hz).trans
          (by simp [edgeHandle, zeroSign]),
        eq_of_mem_Icc (by linarith) (fun z hz => (hmr i z hz).2) Ioo_subset_Ico_self
          Ico_subset_Icc_self ((X.c i).continuous.comp h0) h4 hz⟩
    · change x₁ (.inl i) < 0 at h1
      change 1 - z.re ∈ Ico (x₁ (.inl i) - 4 * D.μ) 0 at hz
      have h5 : re ⁻¹' Ioc 1 (1 - x₁ (.inl i) + 4 * D.μ) ⊆
          {z : ℂ | 1 - z.re ∈ Ico (x₁ (.inl i) - 4 * D.μ) 0} := fun z hz =>
        ⟨by linarith [hz.2], by linarith [hz.1]⟩
      have h6 : z.re ∈ Ioc 1 (1 - x₁ (.inl i) + 4 * D.μ) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      exact ⟨(eq_of_mem_Icc (by linarith) (fun z hz => (hml' i z hz).1) Ioo_subset_Ioc_self
        Ioc_subset_Icc_self ((X.m i).continuous.comp h0) (h3.mono h5).neg h6).trans
          (by simp [edgeHandle, zeroSign]),
        eq_of_mem_Icc (by linarith) (fun z hz => (hml' i z hz).2) Ioo_subset_Ioc_self
          Ioc_subset_Icc_self ((X.c i).continuous.comp h0) (h4.mono h5) h6⟩
  refine ⟨T₀, fun z hz i => ?_⟩
  have hu : u i z.re ∉ Icc 0 1 → ∀ t : ℝ, (edgeCoord (zeroSign (j i (u i z.re))) ⟨u i z.re, t⟩).re ∈
      Ico (x₁ (j i (u i z.re)) - 4 * D.μ) 0 := fun h t => by
    have h1 := (hplace (.inl i)).1.trans (hplace (.inl i)).2
    have h2 := (hplace (.inr i)).1.trans (hplace (.inr i)).2
    rcases lt_or_ge 0 (u i z.re) with h0 | h0
    · have h3 : j i (u i z.re) = edgeHandle i true := by simp [j, h0]
      rw [h3, re_edgeCoord_edgeHandle, if_pos rfl]
      have h4 : u i z.re ≤ 1 - x₁ (.inl i) + 4 * D.μ := max_le (by linarith) (min_le_right _ _)
      exact ⟨by simp only [edgeHandle, if_true]; linarith, by
        linarith [not_le.1 fun h' => h ⟨h0.le, h'⟩]⟩
    · have h3 : j i (u i z.re) = edgeHandle i false := by simp [j, not_lt.2 h0]
      rw [h3, re_edgeCoord_edgeHandle, if_neg (by simp)]
      exact ⟨le_max_left _ _, h0.lt_of_ne fun h' => h (by rw [h']; simp)⟩
  obtain ⟨h1, h2⟩ := hX.wall_eq i z.re z.im
  have hT' (k : Fin g ⊕ Fin g) := (hT₀ ⟨k, rfl⟩).trans hz
  refine ⟨?_, ?_, fun hz' b => ?_⟩
  · beta_reduce
    rw [h1]
    change |X.m i (u i z.re, z.im) - _| ≤ η
    split_ifs with h3
    · rw [(h01 i _ h3 _).1, sub_zero, abs_zero]
      exact hη.le
    · have h4 := hu h3 z.im
      have h5 : |-zeroSign (j i (u i z.re))| = 1 := by
        rcases zeroSign_eq (j i (u i z.re)) with h | h <;> simp [h]
      rw [(hwall i _ h4).1, ← mul_sub, abs_mul, h5, one_mul]
      exact (hT _ ⟨u i z.re, z.im⟩ (Ico_subset_Icc_self h4) (hT' _)).1
  · beta_reduce
    rw [h2]
    change |X.c i (u i z.re, z.im) - _| ≤ η
    split_ifs with h3
    · rw [(h01 i _ h3 _).2, sub_zero, abs_zero]
      exact hη.le
    · have h4 := hu h3 z.im
      rw [(hwall i _ h4).2]
      exact (hT _ ⟨u i z.re, z.im⟩ (Ico_subset_Icc_self h4) (hT' _)).2.1
  · obtain ⟨⟨h3, h4⟩, h5⟩ := hz'
    change D.field.axisPlace 0 (.inr i) ≤ z.re at h3
    change z.re ≤ 1 - D.field.axisPlace 0 (.inl i) at h4
    obtain ⟨g1, g2⟩ := hplace (.inl i)
    obtain ⟨g3, g4⟩ := hplace (.inr i)
    have h6 : (edgeCoord (zeroSign (j i z.re)) z).re ∈ Ico (x₁ (j i z.re)) 0 := by
      simp only [j, re_edgeCoord_edgeHandle]
      rcases lt_or_ge 0 z.re with h0 | h0
      · have h7 := not_le.1 fun h => h5 ⟨h0.le, h⟩
        simp only [h0, decide_true, if_true, edgeHandle]
        constructor <;> linarith
      · simp only [not_lt.2 h0, decide_false, Bool.false_eq_true, if_false, edgeHandle]
        exact ⟨by linarith, h0.lt_of_ne fun h => h5 (by rw [h]; simp)⟩
    have h7 : z ∈ sheetPart (4 * D.μ) ℓ' (edgePlaces x₁) i (0 < z.re) :=
      mem_sheetPart_edgePlaces.2 ⟨by linarith [h6.1], h6.2.trans_le hℓ'⟩
    obtain ⟨U, hU, hF⟩ := hA.exists_isCurveChart i (0 < z.re)
    have h8 := hJ.apply_eq hw.isWideLift hZ.isClosed hU hF
      (fun z hz => (hA.mem_interior i _ z hz).2)
      ((hS (j i z.re)).injective_value ⟨by linarith [h6.1], by linarith [h6.2, hP.edge_mem_Ioc.1]⟩)
      h7 ⟨fun h => h5 (hZ' z h), by simp only [edgePlaces]; simp; constructor <;> linarith⟩ h5 b
    have h9 : z.re ∈ Q (j i z.re) :=
      show (edgeCoord _ z).re ∈ Icc _ _ from ⟨by linarith [h6.1], h6.2.le⟩
    rw [h8, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hT _ z h9 (hT' _)).2.2 h6) (norm_nonneg _)

/-- **The linearised equations of discs with the same limits** have near coefficients behind the
pages at late times, if the unit fields agree on the arcs there. -/
theorem AlignedField.IsDiscEnd.exists_norm_coefficient_le {N : AlignedField F A H' P ν ε δ μ B}
    {s : FineScale w d} {Z : StripSize g} (hZ : N.IsStripSize s Z)
    {Γ : Fin g ⊕ Fin g → EdgeAxis w d} {ℓ' : ℝ} (hℓ' : 0 ≤ ℓ') {e : (y : M) → TangentSpace (𝓡 3) y}
    {z : SymmetricProductSpace S g} {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {Λ : Fin g ⊕ Fin g → ℝ → ℂ} {ς : ℤˣ} {v₀ s₀ v₁ s₁ : M → ℍ[ℝ]} {X X₁ : WideCurve M g}
    (h : N.IsDiscEnd Γ ℓ' (N.rayPlace s s.strip) e z Λ₀ Λ ς v₀ s₀ X)
    (h₁ : N.IsDiscEnd Γ ℓ' (N.rayPlace s s.strip) e z Λ₀ Λ ς v₁ s₁ X₁)
    (hv : ∀ j (x : ℝ), (edgeCoord (zeroSign j) x).re ∈ Ico (N.rayPlace s s.strip j) 0 →
      v₀ (N.restingPoint j (Γ j) (Λ j) x) = v₁ (N.restingPoint j (Γ j) (Λ j) x))
    (hX : X.IsWide N.isFrame e Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX₁ : X₁.IsWide N.isFrame e Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXZ : ∀ z ∈ X.Z, z.re ∈ Icc 0 1) (hXZ₁ : ∀ z ∈ X₁.Z, z.re ∈ Icc 0 1) {η : ℝ} (hη : 0 < η) :
    ∃ T, ∀ z : ℂ, T ≤ ((ς : ℤ) : ℝ) * z.im → ∀ j,
      (|X.m j (z.re, z.im) - X₁.m j (z.re, z.im)| ≤ η ∧
        |X.c j (z.re, z.im) - X₁.c j (z.re, z.im)| ≤ η) ∧
      (z.re ∈ Icc (Z.p j false) (Z.p j true) \ Icc 0 1 →
        ∀ b, ‖(X.A z b - X₁.A z b) j‖ ≤ η * ‖b j‖) := by
  have hN : 0 < μ ∧ ε < 1 / 2 ∧ ∀ j, IsSqueeze w δ (P j) (ν j) := by
    obtain ⟨hP, ⟨-, -, hμ, -⟩, -⟩ := h
    exact ⟨hμ ▸ DiscSetting.pos _, by linarith [hP.mem_Ioc.2], hP.isSqueeze⟩
  obtain ⟨m₀, c₀, n₀, key⟩ := N.exists_wideEnd hN.1 hN.2.1 hN.2.2 Γ Λ (N.rayPlace s s.strip) v₁
  rw [hZ.r_eq, hZ.p_eq, hZ.q'_eq] at hX hX₁
  obtain ⟨T₁, hT₁⟩ := key hℓ' h hv hX hXZ (half_pos hη)
  obtain ⟨T₂, hT₂⟩ := key hℓ' h₁ (fun _ _ _ => rfl) hX₁ hXZ₁ (half_pos hη)
  refine ⟨max T₁ T₂, fun z hz j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT₁ z ((le_max_left _ _).trans hz) j
  obtain ⟨h4, h5, h6⟩ := hT₂ z ((le_max_right _ _).trans hz) j
  have key {x y z : ℝ} (hx : |x - z| ≤ η / 2) (hy : |y - z| ≤ η / 2) : |x - y| ≤ η := by
    rw [abs_sub_comm] at hy
    linarith [abs_sub_le x z y]
  refine ⟨⟨key h1 h4, key h2 h5⟩, fun hz b => ?_⟩
  rw [hZ.p_eq] at hz
  have h7 := norm_sub_le (X.A z b j - n₀ j z.re * b j) (X₁.A z b j - n₀ j z.re * b j)
  rw [sub_sub_sub_cancel_right] at h7
  exact h7.trans (by linarith [h3 hz b, h6 hz b])

end SeibergWitten.HeegaardPlug
