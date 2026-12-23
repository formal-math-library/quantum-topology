/-
The sheets of a holomorphic disc at its ends.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Sheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting

/-!
# The sheets of a disc at its ends

A holomorphic disc in the symmetric product of the surface converges to a tuple of different points
for late and for early times. So it consists of sheets, which are strips in the surface. The edges
of a sheet lie in the collars of two curves of the diagram, and it converges to a point in which
these two curves meet.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_sheets`: the sheets at an end.
-/

open Complex Filter FloerAnalysis.GenericCurves MeasureTheory Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The limit of a coordinate** at an end is real. -/
private theorem exists_tendsto_coordinate {X : ℂ → ℂ} {K κ ℓ ς : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ)
    (hς : ς = 1 ∨ ς = -1) (hX : ContDiffOn ℝ ∞ X {z | z.re ∈ Ioo 0 ℓ})
    (hK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(X z).im| ≤ K * z.re ∧
      ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * |z.im|)) :
    ∃ y : ℝ, Tendsto X (comap (fun z : ℂ => ς * z.im) atTop ⊓ 𝓟 {z | z.re ∈ Ioo 0 ℓ}) (𝓝 y) := by
  have hςς (s : ℝ) : ς * (ς * s) = s := by rcases hς with rfl | rfl <;> simp
  have hς1 (s : ℝ) : ς * s ≤ |s| := by
    rcases hς with rfl | rfl
    · simpa using le_abs_self s
    · simpa using neg_le_abs s
  have hd {z : ℂ} (hz : z.re ∈ Ioo 0 ℓ) : DifferentiableAt ℝ X z :=
    (hX.contDiffAt ((isOpen_Ioo.preimage continuous_re).mem_nhds hz)).differentiableAt (by simp)
  have hKs {z : ℂ} (hz : z.re ∈ Ioo 0 ℓ) : ‖fderiv ℝ X z‖ ≤ K * Real.exp (-κ * (ς * z.im)) := by
    have h1 := (hK z hz).2
    have h2 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
    refine h1.trans ?_
    gcongr K * Real.exp ?_
    exact mul_le_mul_of_nonpos_left (hς1 _) (by linarith)
  -- lines
  let γ (x s : ℝ) : ℂ := x + s * (ς * I)
  have hγr (x s : ℝ) : (γ x s).re = x := by simp [γ]
  have hγi (x s : ℝ) : (γ x s).im = ς * s := by simp [γ, mul_comm]
  have hℓ2 : ℓ / 2 ∈ Ioo 0 ℓ := ⟨by positivity, half_lt_self hℓ⟩
  have hu (s : ℝ) : HasDerivAt (fun s => X (γ (ℓ / 2) s)) (fderiv ℝ X (γ (ℓ / 2) s) (ς * I)) s := by
    have h1 : HasDerivAt (γ (ℓ / 2)) (1 * (ς * I)) s :=
      ((ofRealCLM.hasDerivAt (x := s)).mul_const (ς * I)).const_add _
    rw [one_mul] at h1
    exact (hd (z := γ (ℓ / 2) s) (by rwa [hγr])).hasFDerivAt.comp_hasDerivAt s h1
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun s => X (γ (ℓ / 2) s)) atTop (𝓝 L) := by
    refine ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun s _ => (hu s).differentiableAt.hasDerivAt)
      (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0).const_mul K).mono'
        (aestronglyMeasurable_deriv _ _) (.of_forall fun s => ?_))⟩
    have h1 := hKs (z := γ (ℓ / 2) s) (by rwa [hγr])
    rw [hγi, hςς] at h1
    rw [(hu s).deriv]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_).trans h1
    have h2 : ‖(ς * I : ℂ)‖ = 1 := by rcases hς with rfl | rfl <;> simp
    rw [h2, mul_one]
  have h1 : Tendsto X (comap (fun z : ℂ => ς * z.im) atTop ⊓ 𝓟 {z | z.re ∈ Ioo 0 ℓ}) (𝓝 L) := by
    have h1 : Tendsto (fun z : ℂ => ς * z.im)
      (comap (fun z : ℂ => ς * z.im) atTop ⊓ 𝓟 {z | z.re ∈ Ioo 0 ℓ}) atTop :=
      tendsto_comap.mono_left inf_le_left
    have h2 : Tendsto (fun s => K * Real.exp (-κ * s) * ℓ) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_neg_of_pos hκ))).const_mul K).mul_const ℓ
    refine (tendsto_iff_of_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (eventually_inf_principal.2 (.of_forall fun z hz => ?_)) (h2.comp h1))).1 (hL.comp h1)
    have h3 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := X) (𝕜 := ℝ)
      (s := {w | w.re ∈ Ioo 0 ℓ ∧ w.im = z.im}) (C := K * Real.exp (-κ * (ς * z.im))) (x := z)
      (y := γ (ℓ / 2) (ς * z.im)) (fun w hw => hd hw.1) (fun w hw => hw.2 ▸ hKs hw.1)
      (((convex_Ioo 0 ℓ).linear_preimage reLm).inter ((convex_singleton z.im).linear_preimage imLm))
      ⟨hz, rfl⟩ ⟨by rwa [hγr], by rw [hγi, hςς]⟩
    have h4 : γ (ℓ / 2) (ς * z.im) - z = (ℓ / 2 - z.re : ℝ) :=
      Complex.ext (by simp [γ]) (by rw [sub_im, hγi, hςς, sub_self, ofReal_im])
    rw [dist_eq_norm]
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hKs hz)))
    rw [h4, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have h2 (η : ℝ) (hη : η ∈ Ioo 0 ℓ) : |L.im| ≤ K * η := by
    have h2 : Tendsto (fun s => X (γ η s)) atTop (𝓝 L) := by
      refine h1.comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2
        (.of_forall fun s => ?_)⟩)
      · exact tendsto_id.congr fun s => by rw [Function.comp_apply, hγi, hςς, id]
      · simpa only [mem_ofPred_eq, hγr] using hη
    refine le_of_tendsto ((continuous_im.tendsto L).comp h2).abs (.of_forall fun s => ?_)
    have h3 := (hK (γ η s) (by rwa [hγr])).1
    rwa [hγr] at h3
  have h3 : |L.im| ≤ 0 := by
    have h3 := ((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    exact ge_of_tendsto h3 (eventually_of_mem (Ioo_mem_nhdsGT hℓ) h2)
  exact ⟨L.re, by rwa [show (L.re : ℂ) = L from Complex.ext rfl (abs_nonpos_iff.1 h3).symm]⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **The sheets at an end** of a disc: each runs from a collar of one kind to one of the other
kind, and it has a limit, at which the curves cross. -/
theorem IsDiscPlan.exists_sheets (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) : ∃ (R₀ : ℝ) (π : Fin g → Fin g) (p : Fin g → ℂ → S) (y₁ y₂ : Fin g → ℝ),
      (∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R₀ < ς * ζ.im →
        (∀ i, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (p i) ζ ∧ p i ζ ∈ points (q ζ)) ∧
          ∀ s ∈ points (q ζ), ∃ i, p i ζ = s) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → R₀ < ς * z.im →
        p i ⟨1 - z.re, z.im⟩ = P (.inl i) (X (.inl i) z) ∧
          p i z = P (.inr (π i)) (X (.inr (π i)) z)) ∧ Function.Bijective π ∧
      ∀ i, P (.inl i) (y₁ i) = P (.inr (π i)) (y₂ i) ∧ ∀ U ∈ 𝓝 (P (.inl i) (y₁ i)), ∃ R : ℝ,
        ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → R < ς * ζ.im → p i ζ ∈ U := by
  obtain ⟨x, hx, hcx, hqx⟩ := h.exists_limit ς hς
  obtain ⟨φ, c', r, hφ, hev⟩ := exists_discs hx hcx
  -- the sheets
  let Q (k : Fin g) (s : SymmetricProductSpace S g) : S :=
    (φ k).symm (c' k + coordinate (φ k) (c' k) (r k) s)
  have hQ {k : Fin g} {s : SymmetricProductSpace S g} (hs : s ∈ onePoint (φ k) (c' k) (r k) g) :
      ContMDiffAt 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ) ω (Q k) s := by
    have h1 := (contMDiffOn_coordinate (hφ k).1 (hφ k).2).contMDiffAt
      ((isOpen_onePoint (hφ k).2).mem_nhds hs)
    have h2 : c' k + coordinate (φ k) (c' k) (r k) s ∈ (φ k).target := (hφ k).2 <| by
      simpa [mem_closedBall_iff_norm] using (FloerAnalysis.symm_add_coordinate_mem hs).1.le
    exact ((contMDiffOn_symm_of_mem_maximalAtlas (hφ k).1).contMDiffAt
      ((φ k).open_target.mem_nhds h2)).comp s (contMDiffAt_const.add h1)
  have hx' := hev.self_of_nhds
  have hinj {s : SymmetricProductSpace S g} (hs : (points s).Nodup)
      (hs' : points s = (Finset.univ : Finset (Fin g)).val.map fun k => Q k s) {i j : Fin g}
      (hij : Q i s = Q j s) : i = j := Multiset.inj_on_of_nodup_map (hs' ▸ hs) i
    (Finset.mem_univ_val i) j (Finset.mem_univ_val j) hij
  -- the tuples
  let l' (s : Set ℂ) : Filter ℂ := comap (fun z : ℂ => ς * z.im) atTop ⊓ 𝓟 s
  have hl' {s : Set ℂ} {p : ℂ → Prop} :
      (∀ᶠ z in l' s, p z) ↔ ∃ R, ∀ z ∈ s, R < ς * z.im → p z := by
    rw [eventually_inf_principal, eventually_comap]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := eventually_atTop.1 h
      exact ⟨R, fun z hz h => hR _ h.le z rfl hz⟩
    · rintro ⟨R, hR⟩
      filter_upwards [eventually_gt_atTop R] with b hb z hz hzs
      exact hR z hzs (hz ▸ hb)
  have hq : Tendsto q (l' (verticalStrip 0 1)) (𝓝 x) := fun U hU => hl'.2 (hqx U hU)
  have hℓ := h.edge_mem_Ioc
  -- the edges
  let e (j : Fin g ⊕ Fin g) (z : ℂ) : ℂ := ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩
  have he (j : Fin g ⊕ Fin g) :
      Tendsto (e j) (l' {z | z.re ∈ Ioo 0 ℓ}) (l' (verticalStrip 0 1)) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left),
      tendsto_principal.2 (eventually_inf_principal.2 (.of_forall fun z hz => ?_))⟩
    have h1 : z.re ∈ Ioo 0 ℓ := hz
    change 1 / 2 + zeroSign j * (1 / 2 - z.re) ∈ Ioo 0 1
    rcases j with j | j
    · change 1 / 2 + 1 * (1 / 2 - z.re) ∈ Ioo 0 1
      constructor <;> linarith [h1.1, h1.2, hℓ.2]
    · change 1 / 2 + -1 * (1 / 2 - z.re) ∈ Ioo 0 1
      constructor <;> linarith [h1.1, h1.2, hℓ.2]
  have hX (j : Fin g ⊕ Fin g) := exists_tendsto_coordinate hℓ.1 h.exponent_pos hς (h.contDiffOn j)
    fun z hz => (h.norm_le j z hz).2
  choose y hy using hX
  have : (l' {z | z.re ∈ Ioo 0 ℓ}).NeBot := by
    refine neBot_iff.2 fun h1 => ?_
    obtain ⟨R, hR⟩ := hl'.1 (show ∀ᶠ z in l' {z | z.re ∈ Ioo 0 ℓ}, False from
      h1 ▸ eventually_bot)
    refine hR ⟨ℓ / 2, ς * (R + 1)⟩ ⟨half_pos hℓ.1, half_lt_self hℓ.1⟩ ?_
    rcases hς with rfl | rfl <;> simp
  have key (j : Fin g ⊕ Fin g) : ∃ k, P j (y j) = Q k x ∧
      ∀ᶠ z in l' {z | z.re ∈ Ioo 0 ℓ}, P j (X j z) = Q k (q (e j z)) := by
    have h1 : ∀ᶠ z in l' {z | z.re ∈ Ioo 0 ℓ}, ∃ k, P j (X j z) = Q k (q (e j z)) := by
      filter_upwards [((hq.comp (he j)).eventually hev), mem_inf_of_right (mem_principal_self _)]
        with z h1 hz
      have h2 := (h.mem_points_iff j z hz _).2 ⟨j, rfl, rfl⟩
      rw [show points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩) = _ from h1.2.2.2] at h2
      obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h2
      exact ⟨k, hk.symm⟩
    have h2 : Tendsto (fun z => P j (X j z)) (l' {z | z.re ∈ Ioo 0 ℓ}) (𝓝 (P j (y j))) :=
      (h.collar j (y j) (by simpa using hℓ.1.trans_le h.edge_le)).1.continuousAt.tendsto.comp (hy j)
    have h3 (k : Fin g) (hk : P j (y j) ≠ Q k x) :
        ∀ᶠ z in l' {z | z.re ∈ Ioo 0 ℓ}, P j (X j z) ≠ Q k (q (e j z)) :=
      not_frequently.1 fun h3 => hk (tendsto_nhds_unique_of_frequently_eq h2
        ((hQ (hx'.2.2.1 k)).continuousAt.tendsto.comp (hq.comp (he j))) h3)
    obtain ⟨k, hk⟩ : ∃ k, P j (y j) = Q k x := by
      by_contra! h4
      obtain ⟨z, ⟨k, hk⟩, h5⟩ := (h1.and (eventually_all.2 fun k => h3 k (h4 k))).exists
      exact h5 k hk
    refine ⟨k, hk, ?_⟩
    filter_upwards [h1, eventually_all.2 fun k' => eventually_imp_distrib_left.2
      fun hk' : k ≠ k' => h3 k' fun h4 => hk' (hinj hx'.2.1 hx'.2.2.2 (hk.symm.trans h4))]
      with z ⟨k', hk'⟩ hz
    obtain rfl : k = k' := by_contra fun h4 => hz k' h4 hk'
    exact hk'
  choose k hk hkz using key
  have hsurj (j : Fin g ⊕ Fin g) (m : Fin g) : ∃ i, zeroSign i = zeroSign j ∧ k i = m := by
    obtain ⟨z, ⟨h1, h2⟩, hz⟩ := ((((hq.comp (he j)).eventually hev).and (eventually_all.2 hkz)).and
      (mem_inf_of_right (mem_principal_self _))).exists
    obtain ⟨i, hi, h3⟩ := (h.mem_points_iff j z hz (Q m (q (e j z)))).1 <| by
      rw [show points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩) = _ from h1.2.2.2]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val m)
    have h4 : e i z = e j z := by simp only [e, hi]
    exact ⟨i, hi, hinj h1.2.1 h1.2.2.2
      ((congrArg (fun ζ => Q (k i) (q ζ)) h4).symm.trans ((h2 i).symm.trans h3))⟩
  have h1 : Function.Bijective fun i => k (.inl i) := Finite.surjective_iff_bijective.1 fun m => by
    obtain ⟨i | i, hi, hm⟩ := hsurj (.inl m) m
    · exact ⟨i, hm⟩
    · norm_num [zeroSign] at hi
  have h2 : Function.Bijective fun i => k (.inr i) := Finite.surjective_iff_bijective.1 fun m => by
    obtain ⟨i | i, hi, hm⟩ := hsurj (.inr m) m
    · norm_num [zeroSign] at hi
    · exact ⟨i, hm⟩
  let π (i : Fin g) : Fin g := (Equiv.ofBijective _ h2).symm (k (.inl i))
  have hπ (i : Fin g) : k (.inr (π i)) = k (.inl i) := (Equiv.ofBijective _ h2).apply_symm_apply _
  obtain ⟨R₁, hR₁⟩ := hl'.1 (hq.eventually hev)
  obtain ⟨R₂, hR₂⟩ := hl'.1 (eventually_all.2 hkz)
  refine ⟨max R₁ R₂, π, fun i ζ => Q (k (.inl i)) (q ζ), fun i => y (.inl i),
    fun i => y (.inr (π i)), fun ζ hζ hR => ?_, fun i z hz hR => ?_,
    (Equiv.ofBijective _ h2).symm.bijective.comp h1, fun i => ⟨?_, fun U hU => ?_⟩⟩
  · have h3 := hR₁ ζ hζ ((le_max_left _ _).trans_lt hR)
    refine ⟨fun i => ⟨(hQ (h3.2.2.1 _)).comp ζ (h.contMDiffAt ζ hζ),
      (FloerAnalysis.symm_add_coordinate_mem (h3.2.2.1 _)).2⟩, fun s hs => ?_⟩
    rw [h3.2.2.2] at hs
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hs
    obtain ⟨i, rfl⟩ := h1.2 m
    exact ⟨i, rfl⟩
  · have h3 := hR₂ z hz ((le_max_right _ _).trans_lt hR)
    have h4 : e (.inl i) z = ⟨1 - z.re, z.im⟩ := by
      simp only [e, zeroSign, Sum.elim_inl]
      ring_nf
    have h5 : e (.inr (π i)) z = z := by
      simp only [e, zeroSign, Sum.elim_inr]
      ring_nf
    rw [h3, h3, h4, h5, hπ]
    exact ⟨rfl, rfl⟩
  · rw [hk, hk, hπ]
  · rw [hk] at hU
    exact hl'.1 (((hQ (hx'.2.2.1 _)).continuousAt.tendsto.comp hq).eventually_mem hU)

end SeibergWitten.HeegaardPlug
