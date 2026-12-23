import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree

/-!
# The degree of composites

On an open set where a map is injective and regular it covers a neighbourhood of each value, and
composing with such a map, on either side, multiplies degrees by the sign of its differential.

## Main results

* `Canon.CassonHeegaard.eventually_tupleDegree_eq_of_compact`,
  `Canon.CassonHeegaard.tupleDegree_biUnion`
* `Canon.CassonHeegaard.exists_injOn_nhds`, `Canon.CassonHeegaard.eventually_mem_image`
* `Canon.CassonHeegaard.tupleDegree_comp_right`, `Canon.CassonHeegaard.tupleDegree_comp_left`
* `Canon.CassonHeegaard.tupleDegree_update_mul`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*} [Fintype ι] {φ γ B : SUTwoTuple ι → SUTwoTuple ι}
  {W V U : Set (SUTwoTuple ι)} {c k : SUTwoTuple ι}

/-- The degree is locally constant in the target when the solutions in a compact neighbourhood
avoid the boundary. -/
theorem eventually_tupleDegree_eq_of_compact (hW : IsOpen W) (hφ : IsSmoothFamily fun _ => φ)
    {C : Set (SUTwoTuple ι)} (hC : IsCompact C) (hWC : W ⊆ C)
    (hsol : ∀ u ∈ C, φ u = c → u ∈ W) :
    ∀ᶠ c' in 𝓝 c, (∀ u ∈ C, φ u = c' → u ∈ W) ∧
      tupleDegree φ W c' = tupleDegree φ W c := by
  have := CharacterVariety.compactSpace_suTwo
  obtain ⟨K, hK, hSK, hKW⟩ := exists_compact_between
    (hC.inter_right (isClosed_singleton.preimage hφ.continuous)) hW fun u hu => hsol u hu.1 hu.2
  have hbd : ∀ᶠ c' in 𝓝 c, c' ∉ φ '' (C \ interior K) :=
    ((hC.diff isOpen_interior).image hφ.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨u, hu, he⟩ => hu.2 (hSK ⟨hu.1, he⟩)
  have hin : ∀ᶠ c' in 𝓝 c, ∀ u ∈ C, φ u = c' → u ∈ interior K :=
    hbd.mono fun c' hc' u hu he => not_not.1 fun hni => hc' ⟨u, ⟨hu, hni⟩, he⟩
  exact (hin.mono fun c' h u hu he => hKW (interior_subset (h u hu he))).and
    (eventually_tupleDegree_eq hW hφ hK hKW
      (hin.mono fun c' h u hu => interior_subset (h u (hWC hu.1) hu.2)))

/-- A map without solutions has degree zero. -/
theorem tupleDegree_eq_zero (hW : IsOpen W) (hφ : IsSmoothFamily fun _ => φ)
    (h : ∀ u ∈ W, φ u ≠ c) : tupleDegree φ W c = 0 := by
  classical
  have he : W ∩ φ ⁻¹' {c} = ∅ := Set.eq_empty_of_forall_notMem fun u hu => h u hu.1 hu.2
  rw [(tupleDegree_eq_finsum hW hφ (he ▸ isCompact_empty)
    fun u hu e => absurd e (h u hu)).2, he, finsum_mem_empty]

/-- The degree is the sum over finitely many disjoint open sets. -/
theorem tupleDegree_biUnion {α : Type*} (s : Finset α) {O : α → Set (SUTwoTuple ι)}
    (hO : ∀ a ∈ s, IsOpen (O a)) (hd : (s : Set α).PairwiseDisjoint O)
    (hφ : IsSmoothFamily fun _ => φ) (hc : IsCompact ((⋃ a ∈ s, O a) ∩ φ ⁻¹' {c})) :
    tupleDegree φ (⋃ a ∈ s, O a) c = ∑ a ∈ s, tupleDegree φ (O a) c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact tupleDegree_eq_zero (by simp) hφ fun u hu => by simp at hu
  | insert a s ha ih =>
    have hRo : IsOpen (⋃ b ∈ s, O b) :=
      isOpen_biUnion fun b hb => hO b (Finset.mem_insert_of_mem hb)
    have haR : Disjoint (O a) (⋃ b ∈ s, O b) := disjoint_iUnion₂_right.2 fun b hb =>
      hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun e => ha (e ▸ hb)
    rw [Finset.set_biUnion_insert] at hc ⊢
    rw [tupleDegree_union (hO a (Finset.mem_insert_self a s)) hRo haR hφ hc, Finset.sum_insert ha,
      ih (fun b hb => hO b (Finset.mem_insert_of_mem hb)) (hd.subset (by simp))]
    rw [show (⋃ b ∈ s, O b) ∩ φ ⁻¹' {c} = ((O a ∪ ⋃ b ∈ s, O b) ∩ φ ⁻¹' {c}) \ O a from
      Set.ext fun x => ⟨fun hx => ⟨⟨.inr hx.1, hx.2⟩, disjoint_right.1 haR hx.1⟩,
        fun hx => ⟨hx.1.1.resolve_left hx.2, hx.1.2⟩⟩]
    exact hc.diff (hO a (Finset.mem_insert_self a s))

variable [DecidableEq ι]

/-- The degree of a single regular solution is its sign. -/
theorem tupleDegree_eq_sign (hW : IsOpen W) (hφ : IsSmoothFamily fun _ => φ)
    {u : SUTwoTuple ι} (hu : W ∩ φ ⁻¹' {c} = {u}) (hdet : (differentialMatrix φ u).det ≠ 0) :
    tupleDegree φ W c = SignType.sign (differentialMatrix φ u).det := by
  rw [(tupleDegree_eq_finsum hW hφ (hu ▸ isCompact_singleton) fun v hv hvc => by
    obtain rfl : v = u := hu.subset ⟨hv, hvc⟩
    exact hdet).2, hu, finsum_mem_singleton]

/-- A smooth map is injective and regular near a regular tuple. -/
theorem exists_injOn_nhds (hφ : IsSmoothFamily fun _ => φ) {u : SUTwoTuple ι}
    (hdet : (differentialMatrix φ u).det ≠ 0) :
    ∃ U, IsOpen U ∧ u ∈ U ∧ InjOn φ U ∧ ∀ x ∈ U, (differentialMatrix φ x).det ≠ 0 := by
  set G := coneMap (quaternionExtension φ) 0
  set x := quaternionTuple u
  have h : ContDiffAt ℝ (∞ : ℕ∞ω) G x :=
    (contDiffAt_coneMap (E := ℝ) (f := fun _ => quaternionExtension φ)
      (c := fun _ => (0 : ι → ℍ[ℝ])) (p := ((0 : ℝ), x)) (quaternionTuple_ne_zero u)
      (contDiffAt_quaternionExtension hφ (p := ((0 : ℝ), x)) (quaternionTuple_ne_zero u))
      contDiff_const).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hD : (fderiv ℝ G x).det ≠ 0 := fun e => hdet (sign_eq_zero_iff.1 (by
    rw [← sign_det_fderiv_quaternionExtension hφ u 0, e, sign_zero]))
  let L := (LinearMap.equivOfDetNeZero (fderiv ℝ G x).toLinearMap hD).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt G (L : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ])) x :=
    (show (L : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ])) = fderiv ℝ G x from
      ContinuousLinearMap.ext fun _ => rfl)
      ▸ h.hasStrictFDerivAt (by simp)
  set O := (hs.toOpenPartialHomeomorph G).source
  refine ⟨quaternionTuple ⁻¹' O ∩ {v | (differentialMatrix φ v).det ≠ 0},
    ((hs.toOpenPartialHomeomorph G).open_source.preimage continuous_quaternionTuple).inter
      (isOpen_ne.preimage (hφ.continuous_differentialMatrix 0).matrix_det),
    ⟨hs.mem_toOpenPartialHomeomorph_source, hdet⟩, fun v hv w hw e => ?_, fun v hv => hv.2⟩
  refine injective_quaternionTuple ((hs.toOpenPartialHomeomorph G).injOn hv.1 hw.1 ?_)
  simp only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe, G]
  funext i
  simp [coneMap, quaternionExtension, direction_quaternionTuple, norm_quaternionTuple, e]

/-- Near a regular tuple the sign of the differential is constant. -/
theorem eventually_sign_det_eq (hφ : IsSmoothFamily fun _ => φ) {u : SUTwoTuple ι}
    (hdet : (differentialMatrix φ u).det ≠ 0) :
    ∀ᶠ v in 𝓝 u, SignType.sign (differentialMatrix φ v).det =
      SignType.sign (differentialMatrix φ u).det := by
  have hc : ContinuousAt (fun v => (differentialMatrix φ v).det) u :=
    (hφ.continuous_differentialMatrix 0).matrix_det.continuousAt
  rcases lt_or_gt_of_ne hdet with h | h
  · exact (hc.eventually (gt_mem_nhds h)).mono fun v hv => by rw [sign_neg hv, sign_neg h]
  · exact (hc.eventually (lt_mem_nhds h)).mono fun v hv => by rw [sign_pos hv, sign_pos h]

/-- Near a value of an injective regular map the sign is constant and every point is a value. -/
theorem eventually_mem_image_sign_eq (hB : IsSmoothFamily fun _ => B) (hV : IsOpen V)
    (hinj : InjOn B V) {p : SUTwoTuple ι} (hp : p ∈ V)
    (hdet : ∀ v ∈ V, (differentialMatrix B v).det ≠ 0) :
    ∀ᶠ x in 𝓝 (B p), ∃ v ∈ V, B v = x ∧
      SignType.sign (differentialMatrix B v).det = SignType.sign (differentialMatrix B p).det := by
  have := CharacterVariety.compactSpace_suTwo
  obtain ⟨C, hC, hpC, hCV⟩ := exists_compact_between isCompact_singleton hV
    (singleton_subset_iff.2 hp)
  have hpi : p ∈ interior C := hpC rfl
  have hsingle : interior C ∩ B ⁻¹' {B p} = {p} := Subset.antisymm
    (fun v hv => hinj (hCV (interior_subset hv.1)) hp hv.2)
    (singleton_subset_iff.2 ⟨hpi, rfl⟩)
  filter_upwards [eventually_tupleDegree_eq_of_compact isOpen_interior hB hC interior_subset
    fun v hv he => (hinj (hCV hv) hp he) ▸ hpi] with x hx
  have h0 := tupleDegree_eq_sign isOpen_interior hB hsingle (hdet p hp)
  have hne : ∃ v ∈ interior C, B v = x := by
    by_contra! hno
    rw [h0, tupleDegree_eq_zero isOpen_interior hB hno] at hx
    rcases lt_or_gt_of_ne (hdet p hp) with hd | hd <;> simp [sign_neg, sign_pos, hd] at hx
  obtain ⟨v, hv, rfl⟩ := hne
  refine ⟨v, hCV (interior_subset hv), rfl, ?_⟩
  have hsingle' : interior C ∩ B ⁻¹' {B v} = {v} := Subset.antisymm
    (fun w hw => hinj (hCV (interior_subset hw.1)) (hCV (interior_subset hv)) hw.2)
    (singleton_subset_iff.2 ⟨hv, rfl⟩)
  rw [h0, tupleDegree_eq_sign isOpen_interior hB hsingle' (hdet v (hCV (interior_subset hv)))] at hx
  have h := hx.2
  revert h
  generalize SignType.sign (differentialMatrix B v).det = s
  generalize SignType.sign (differentialMatrix B p).det = t
  cases s <;> cases t <;> simp

/-- An injective regular map covers a neighbourhood of each of its values. -/
theorem eventually_mem_image (hB : IsSmoothFamily fun _ => B) (hV : IsOpen V) (hinj : InjOn B V)
    {p : SUTwoTuple ι} (hp : p ∈ V) (hdet : ∀ v ∈ V, (differentialMatrix B v).det ≠ 0) :
    ∀ᶠ x in 𝓝 (B p), x ∈ B '' V :=
  (eventually_mem_image_sign_eq hB hV hinj hp hdet).mono fun _ ⟨v, hv, hvx, _⟩ => ⟨v, hv, hvx⟩

/-- An injective regular map takes open subsets to open sets. -/
theorem isOpen_image_of_injOn (hB : IsSmoothFamily fun _ => B) (hinj : InjOn B V)
    (hdet : ∀ v ∈ V, (differentialMatrix B v).det ≠ 0) {O : Set (SUTwoTuple ι)} (hO : IsOpen O)
    (hOV : O ⊆ V) : IsOpen (B '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact eventually_mem_image hB hO (hinj.mono hOV) hp fun v hv => hdet v (hOV hv)

/-- Composing on the right with an injective regular map multiplies the degree by its sign. -/
theorem tupleDegree_comp_right (hφ : IsSmoothFamily fun _ => φ) (hB : IsSmoothFamily fun _ => B)
    (hV : IsOpen V) (hinj : InjOn B V) {σ : SignType} (hσ : σ ≠ 0)
    (hdet : ∀ v ∈ V, SignType.sign (differentialMatrix B v).det = σ) {O : Set (SUTwoTuple ι)}
    (hO : IsOpen O) (hOV : O ⊆ B '' V)
    (hc : IsCompact (V ∩ B ⁻¹' O ∩ (φ ∘ B) ⁻¹' {c})) :
    tupleDegree (φ ∘ B) (V ∩ B ⁻¹' O) c = (σ : ℤ) * tupleDegree φ O c := by
  have := CharacterVariety.compactSpace_suTwo
  have hdet' : ∀ v ∈ V, (differentialMatrix B v).det ≠ 0 := fun v hv e => hσ (by
    rw [← hdet v hv, e, sign_zero])
  have hφB : IsSmoothFamily fun _ => φ ∘ B := hφ.comp hB
  have hA : IsOpen (V ∩ B ⁻¹' O) := hV.inter (hO.preimage hB.continuous)
  obtain ⟨K, hK, hSK, hKA⟩ := exists_compact_between hc hA inter_subset_left
  have hiV : interior K ⊆ V := fun v hv => (hKA (interior_subset hv)).1
  have hO' : IsOpen (B '' interior K) :=
    isOpen_image_of_injOn hB hinj hdet' isOpen_interior hiV
  have hTsub : O ∩ φ ⁻¹' {c} ⊆ B '' (V ∩ B ⁻¹' O ∩ (φ ∘ B) ⁻¹' {c}) := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hOV hx.1
    exact ⟨v, ⟨⟨hv, hx.1⟩, hx.2⟩, rfl⟩
  have hT : IsCompact (O ∩ φ ⁻¹' {c}) := by
    convert hc.image hB.continuous using 1
    exact Subset.antisymm hTsub (image_subset_iff.2 fun v hv => ⟨hv.1.2, hv.2⟩)
  rw [tupleDegree_mono hA isOpen_interior (interior_subset.trans hKA) hφB hc hSK,
    tupleDegree_mono hO hO' (image_subset_iff.2 fun v hv => (hKA (interior_subset hv)).2) hφ hT
      (hTsub.trans (image_mono hSK))]
  have h1 := eventually_tupleDegree_eq_of_compact isOpen_interior hφB hK interior_subset
    (fun v hv he => hSK ⟨hKA hv, he⟩)
  have h2 := eventually_tupleDegree_eq_of_compact hO' hφ (hK.image hB.continuous)
    (image_mono interior_subset) (c := c) fun x hx he => by
      obtain ⟨v, hv, rfl⟩ := hx
      exact ⟨v, hSK ⟨hKA hv, he⟩, rfl⟩
  obtain ⟨c', ⟨hc1, hc2⟩, hreg⟩ := exists_regular_near hO' hφ (h1.and h2)
  rw [← hc1.2, ← hc2.2]
  have hd : ∀ v, (differentialMatrix (φ ∘ B) v).det =
      (differentialMatrix φ (B v)).det * (differentialMatrix B v).det := fun v => by
    rw [← Matrix.det_mul, ← hφ.differentialMatrix_comp hB 0 0]
    rfl
  have hK' : IsCompact (K ∩ (φ ∘ B) ⁻¹' {c'}) :=
    hK.inter_right (isClosed_singleton.preimage hφB.continuous)
  have heq : interior K ∩ (φ ∘ B) ⁻¹' {c'} = K ∩ (φ ∘ B) ⁻¹' {c'} :=
    Subset.antisymm (inter_subset_inter_left _ interior_subset) fun v hv =>
      ⟨hc1.1 v hv.1 hv.2, hv.2⟩
  have himg : B '' interior K ∩ φ ⁻¹' {c'} = B '' (interior K ∩ (φ ∘ B) ⁻¹' {c'}) :=
    (image_inter_preimage _ _ _).symm
  rw [(tupleDegree_eq_finsum isOpen_interior hφB (heq ▸ hK') fun v hv he => by
      rw [hd]
      exact mul_ne_zero (hreg _ ⟨v, hv, rfl⟩ he) (hdet' v (hiV hv))).2,
    (tupleDegree_eq_finsum hO' hφ
      (himg ▸ (heq ▸ hK').image hB.continuous) hreg).2, himg,
    finsum_mem_image ((hinj.mono hiV).mono inter_subset_left), mul_finsum_mem]
  refine finsum_mem_congr rfl fun v hv => ?_
  rw [hd, sign_mul, hdet v (hiV hv.1), SignType.coe_mul, mul_comm]

/-- Composing on the left with an injective regular map multiplies the degree by its sign. -/
theorem tupleDegree_comp_left (hγ : IsSmoothFamily fun _ => γ) (hφ : IsSmoothFamily fun _ => φ)
    (hU : IsOpen U) (hinj : InjOn γ U) (hdet : ∀ x ∈ U, (differentialMatrix γ x).det ≠ 0)
    (hk : k ∈ U) (hkc : γ k = c) (hW : IsOpen W)
    (hc : IsCompact (W ∩ φ ⁻¹' U ∩ φ ⁻¹' {k})) :
    tupleDegree (γ ∘ φ) (W ∩ φ ⁻¹' U) c =
      (SignType.sign (differentialMatrix γ k).det : ℤ) * tupleDegree φ (W ∩ φ ⁻¹' U) k := by
  have := CharacterVariety.compactSpace_suTwo
  have hγφ : IsSmoothFamily fun _ => γ ∘ φ := hγ.comp hφ
  have hA : IsOpen (W ∩ φ ⁻¹' U) := hW.inter (hU.preimage hφ.continuous)
  have hSeq : W ∩ φ ⁻¹' U ∩ (γ ∘ φ) ⁻¹' {c} = W ∩ φ ⁻¹' U ∩ φ ⁻¹' {k} := Set.ext fun u =>
    and_congr_right fun hu => ⟨fun h => hinj hu.2 hk (h.trans hkc.symm),
      fun h => (congrArg γ h).trans hkc⟩
  obtain ⟨K, hK, hSK, hKA⟩ := exists_compact_between hc hA inter_subset_left
  rw [tupleDegree_mono hA isOpen_interior (interior_subset.trans hKA) hγφ (hSeq ▸ hc)
      (hSeq ▸ hSK),
    tupleDegree_mono hA isOpen_interior (interior_subset.trans hKA) hφ hc hSK]
  have h1 := eventually_tupleDegree_eq_of_compact isOpen_interior hγφ hK interior_subset
    (fun u hu he => hSK (hSeq.subset ⟨hKA hu, he⟩))
  have h2 := eventually_tupleDegree_eq_of_compact isOpen_interior hφ hK interior_subset
    (fun u hu he => hSK ⟨hKA hu, he⟩)
  have h3 := eventually_mem_image_sign_eq hγ hU hinj hk hdet
  rw [hkc] at h3
  have hpull : ∀ {P : SUTwoTuple ι → Prop}, (∀ᶠ x in 𝓝 c, P x) → ∀ᶠ y in 𝓝 k, P (γ y) :=
    fun {P} hP => (hγ.continuous.tendsto' k c hkc).eventually hP
  obtain ⟨k', ⟨⟨⟨hk1, hk2⟩, hk3⟩, hkU⟩, hreg⟩ := exists_regular_near isOpen_interior hφ
    ((((hpull h1).and h2).and (hpull h3)).and (hU.mem_nhds hk))
  obtain ⟨v, hv, hvk, hsign⟩ := hk3
  obtain rfl := hinj hv hkU hvk
  rw [← hk1.2, ← hk2.2]
  have hset : interior K ∩ (γ ∘ φ) ⁻¹' {γ v} = interior K ∩ φ ⁻¹' {v} := Set.ext fun u =>
    and_congr_right fun hu => ⟨fun h => hinj (hKA (interior_subset hu)).2 hv h,
      fun h => congrArg γ h⟩
  have hd : ∀ u, (differentialMatrix (γ ∘ φ) u).det =
      (differentialMatrix γ (φ u)).det * (differentialMatrix φ u).det := fun u => by
    rw [← Matrix.det_mul, ← hγ.differentialMatrix_comp hφ 0 0]
    rfl
  have hK' : IsCompact (interior K ∩ φ ⁻¹' {v}) := by
    rw [show interior K ∩ φ ⁻¹' {v} = K ∩ φ ⁻¹' {v} from Subset.antisymm
      (inter_subset_inter_left _ interior_subset) fun u hu => ⟨hk2.1 u hu.1 hu.2, hu.2⟩]
    exact hK.inter_right (isClosed_singleton.preimage hφ.continuous)
  have hf := tupleDegree_eq_finsum isOpen_interior hφ hK' hreg
  rw [(tupleDegree_eq_finsum isOpen_interior hγφ (hset ▸ hK') fun u hu he => by
      have hu' : φ u = v := hinj (hKA (interior_subset hu)).2 hv he
      rw [hd, hu']
      exact mul_ne_zero (hdet v hv) (hreg u hu hu')).2,
    hf.2, hset, mul_finsum_mem]
  refine finsum_mem_congr rfl fun u hu => ?_
  rw [hd, show φ u = v from hu.2, sign_mul, hsign, SignType.coe_mul]

/-- A left translation in one member has degree one over every target. -/
theorem tupleDegree_update_mul (a : SUTwoGroup) (j : ι) (c : SUTwoTuple ι) :
    tupleDegree (fun x => Function.update x j (a * x j)) univ c = 1 := by
  set f := fun x : SUTwoTuple ι => Function.update x j (a * x j) with hfdef
  have hf : IsSmoothFamily fun (_ : ℝ) => f := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · simpa [hfdef] using (isSmoothValue_const a).mul (isSmoothValue_apply (κ := ι) i)
    · simpa [hfdef, hi] using isSmoothValue_apply (κ := ι) i
  have hsingle : univ ∩ f ⁻¹' {c} = {Function.update c j (a⁻¹ * c j)} := by
    rw [univ_inter]
    ext x
    constructor
    · rintro rfl
      funext i
      rcases eq_or_ne i j with rfl | hi <;> simp [*]
    · rintro rfl
      simp [hfdef]
  have hM : differentialMatrix f (Function.update c j (a⁻¹ * c j)) = 1 := by
    set u := Function.update c j (a⁻¹ * c j)
    ext r ⟨i, l⟩
    have e : (fun t => f (Function.update u i (u i * oneParameter l t))) =
        fun t => Function.update (f u) i (f u i * oneParameter l t) := funext fun t =>
      funext fun n => by
        rcases eq_or_ne n i with rfl | hn <;> rcases eq_or_ne n j with rfl | hn' <;>
          simp [f, mul_assoc, *]
    simp only [differentialMatrix, Matrix.of_apply, e, velocity_update]
    exact (Matrix.one_apply).trans (Pi.single_apply _ _ _).symm |>.symm
  rw [tupleDegree_eq_sign isOpen_univ hf hsingle (by rw [hM, Matrix.det_one]; exact one_ne_zero),
    hM, Matrix.det_one, sign_one]
  rfl

end Canon.CassonHeegaard

end
