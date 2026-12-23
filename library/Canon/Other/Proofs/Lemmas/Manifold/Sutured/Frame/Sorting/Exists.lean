import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.CutComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Kept
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Lowered
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.PartBody
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Swap

/-!
# A sheet that sorts the parts of a splitting or misses the cores

At a small level each part of a splitting that holds a core has a collared body. The sheet either
lowers such a part or is swapped, above half the level in this part only, so that the part is kept.
If some part is lowered, the cuts of small width sort the parts; if none is, the new sheet misses
the bodies, so the cores above a given height.

## Main results

* `Canon.Sutured.IsLoweredPart.congr`, `Canon.Sutured.IsKeptPart.congr`
* `Canon.Sutured.Frame.exists_sorts_or_off`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

section
variable {N : Type} [TopologicalSpace N] {k : N → ℝ} {φ φ' : N → ℂ} {a : ℝ}

/-- Lowering depends on the sheet in the band only. -/
theorem IsLoweredPart.congr (h : IsLoweredPart φ k a) (ha : 0 ≤ a)
    (he : ∀ x, -a ≤ k x → φ' x = φ x) : IsLoweredPart φ' k a := by
  obtain ⟨⟨H, hH, hkeep⟩, hlow⟩ := h
  have hset : {y | 0 ≤ k y ∧ φ' y ≠ 1} = {y | 0 ≤ k y ∧ φ y ≠ 1} :=
    Set.ext fun y => and_congr_right fun hy => by rw [he y (by linarith)]
  refine ⟨⟨H, hH, fun x hx t ht => ?_⟩, fun x hx hx1 => ?_⟩
  · rw [he _ (hH.mapsTo (mk_mem_prod ht hx)), he x hx]
    exact hkeep x hx t ht
  · rw [hset]
    exact hlow x hx (by rwa [← he x (by linarith)])

/-- Being kept depends on the sheet in the band only. -/
theorem IsKeptPart.congr (h : IsKeptPart φ k a) (ha : 0 ≤ a)
    (he : ∀ x, -a ≤ k x → φ' x = φ x) : IsKeptPart φ' k a := by
  obtain ⟨hoff, H, y, hy, hH, hE⟩ := h
  have hset : {z | -a ≤ k z ∧ φ' z ≠ 1} = {z | -a ≤ k z ∧ φ z ≠ 1} :=
    Set.ext fun z => and_congr_right fun hz => by rw [he z hz]
  refine ⟨fun x hx => by rw [he x (by linarith)]; exact hoff x hx, H, y, hy, hH,
    fun x hx hx1 => ?_⟩
  rw [he x hx] at hx1
  obtain ⟨h1, h2⟩ := hE x hx hx1
  refine ⟨fun hxE t ht => ?_, fun hxE => h2 (by rwa [hset] at hxE)⟩
  rw [he _ (hH.mapsTo (mk_mem_prod ht hx))]
  exact h1 (by rwa [hset] at hxE) t ht

end

variable {O : Set SphereThree} {P : Piece SphereThree} {φ ψ : SphereThree → ℂ}

/-- Transversality to the discs depends on the sheet near them only. -/
private theorem isTransversal_congr {φ' : SphereThree → ℂ} {U : Set SphereThree} (hU : IsOpen U)
    (hψU : P.sheet ψ ⊆ U) (he : EqOn φ' φ U) (h : Piece.IsDiscSystem.IsTransversal P ψ φ) :
    Piece.IsDiscSystem.IsTransversal P ψ φ' := by
  have hset : P.sheet ψ ∩ φ' ⁻¹' {1} = P.sheet ψ ∩ φ ⁻¹' {1} :=
    Set.ext fun x => and_congr_right fun hx => by simp [he (hψU hx)]
  have hev : ∀ x ∈ P.sheet ψ, φ' =ᶠ[𝓝 x] φ := fun x hx => he.eventuallyEq_of_mem
    (hU.mem_nhds (hψU hx))
  refine ⟨fun x hx h1 => ?_, fun x hx h0 h1 => ?_, fun x hx h1 => ?_⟩
  · rw [Filter.EventuallyEq.mfderiv_eq ((hev x hx).mono fun y hy => by simp only [hy] :
      (fun y => ((φ' y).im, (ψ y).im)) =ᶠ[𝓝 x] fun y => ((φ y).im, (ψ y).im))]
    exact h.transverse x hx ((he (hψU hx)).symm.trans h1)
  · rw [Filter.EventuallyEq.mfderiv_eq ((hev x hx).mono fun y hy => by simp only [hy] :
      (fun y => (P.height y, (φ' y).im, (ψ y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, (φ y).im, (ψ y).im))]
    exact h.transverse_edge x hx h0 ((he (hψU hx)).symm.trans h1)
  · rw [hset]
    exact h.arcs x hx ((he (hψU hx)).symm.trans h1)

/-- **Sorts.** A sheet in arcs on the discs of a splitting can be swapped so that its cut sorts the
parts or so that it is off all cores above a given height. -/
theorem Frame.exists_sorts_or_off {G : (SphereThree → ℂ) → Prop}
    (hswap : ∀ φ φ', G φ → P.IsSheet φ' → P.MeetsEdge φ' → EqOn φ' φ P.edge →
      (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) →
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') → G φ')
    (hG : ∀ χ, G χ → P.IsSheet χ ∧ P.MeetsEdge χ ∧
      ∀ a : {y | 0 < P.height y ∧ χ y = 1}, Injective (FundamentalGroup.map
        (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
          C({y | 0 < P.height y ∧ χ y = 1}, {y | 0 < P.height y})) a))
    (F : Frame O P) (hψ : P.IsDiscSystem ψ) (hsplit : F.Splits ψ)
    (hφ : G φ) (hpos : Piece.IsDiscSystem.IsTransversal P ψ φ) {η : ℝ} (hη : 0 < η) :
    ∃ φ', G φ' ∧ Piece.IsDiscSystem.IsTransversal P ψ φ' ∧
      ((∀ᶠ ε in 𝓝[>] (0 : ℝ), F.Sorts φ' ψ ε) ∨
        ∀ i x, η ≤ P.height x → 0 ≤ F.core i x → φ' x ≠ 1) := by
  classical
  obtain ⟨hs, hm, -⟩ := hG φ hφ
  set q : SphereThree → ℝ := fun x => Piece.cutGauge ψ x * P.height x
  have hq : Continuous q :=
    (Piece.contMDiff_cutGauge hψ.contMDiff).continuous.mul P.continuous_height
  -- the parts at the cores
  set ι := {i : Fin F.card // ∃ x, 0 < P.height x ∧ 0 ≤ F.core i x}
  have hpart : ∀ a : ι, ∃ g, P.CutsOffPart ψ g ∧ F.MovesInto a {y | 0 < P.height y ∧ 0 < g y} ∧
      {y | 0 < P.height y ∧ 0 ≤ F.core a y} ⊆ {y | 0 < P.height y ∧ 0 < g y} ∧
      (∀ j, j ≠ a.1 → Disjoint {y | 0 < P.height y ∧ 0 < g y} {y | 0 ≤ F.core j y}) ∧
      ∀ y, 0 < P.height y ∧ 0 < g y →
        connectedComponentIn {y | 0 < P.height y ∧ ψ y ≠ 1} y =
          {y | 0 < P.height y ∧ 0 < g y} := by
    rintro ⟨i, x, hx, hxi⟩
    have hne := hsplit.1 i x hx.le hxi
    rcases hsplit.2 x hx hne with ⟨-, hd⟩ | ⟨j, hmov, hsub, hd, g, hg, hV⟩
    · exact absurd hxi (disjoint_left.1 (hd i) (mem_connectedComponentIn ⟨hx, hne⟩))
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd i hij) (mem_connectedComponentIn ⟨hx, hne⟩) hxi
    rw [hV] at hmov hsub hd
    refine ⟨g, hg, hmov, hsub, hd, fun y hy => ?_⟩
    exact (connectedComponentIn_eq (hV.ge hy)).symm.trans hV
  choose g hg hmov hsub hoth hcompV using hpart
  set V : ι → Set SphereThree := fun a => {y | 0 < P.height y ∧ 0 < g a y}
  have hVo : ∀ a, IsOpen (V a) := fun a => (isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_lt continuous_const (hg a).contMDiff.continuous)
  have hVd : ∀ {a b}, a ≠ b → Disjoint (V a) (V b) := fun {a b} hab => disjoint_left.2
    fun y ha hb => by
      obtain ⟨x, hx, hxb⟩ := b.2
      have hxV : x ∈ V a := by
        have := hsub b ⟨hx, hxb⟩
        rwa [← hcompV b y hb, hcompV a y ha] at this
      exact disjoint_left.1 (hoth a b (Subtype.coe_ne_coe.2 hab.symm)) hxV hxb
  have hdich : ∀ x, 0 < P.height x → ψ x ≠ 1 →
      P.IsStageFree (connectedComponentIn {y | 0 < P.height y ∧ ψ y ≠ 1} x) ∨ ∃ a, x ∈ V a := by
    intro x hx hne
    rcases hsplit.2 x hx hne with ⟨hfree, -⟩ | ⟨i, hmv, hcore, -, -⟩
    · exact .inl hfree
    obtain ⟨T, -, hT, -⟩ := hmv {x} (singleton_subset_iff.2 (mem_connectedComponentIn ⟨hx, hne⟩))
      isCompact_singleton
    obtain ⟨hTh, hTi⟩ := hT (mem_image_of_mem T rfl)
    refine .inr ⟨⟨i, T x, hTh, hTi.le⟩, ?_⟩
    have hTV := hsub ⟨i, T x, hTh, hTi.le⟩ ⟨hTh, hTi.le⟩
    have := hcompV _ _ hTV
    rw [← connectedComponentIn_eq (hcore ⟨hTh, hTi.le⟩)] at this
    exact this.le (mem_connectedComponentIn ⟨hx, hne⟩)
  -- one level for all parts
  have hweight : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i x, η ≤ P.height x → 0 ≤ F.core i x → δ ≤ q x := by
    have hK : IsCompact (P.side ∩ {x | η ≤ P.height x ∧ ∃ i, 0 ≤ F.core i x}) := by
      refine P.isCompact_side.inter_right ?_
      rw [show {x | η ≤ P.height x ∧ ∃ i, 0 ≤ F.core i x} =
          {x | η ≤ P.height x} ∩ ⋃ i, {x | 0 ≤ F.core i x} by ext x; simp]
      exact (isClosed_le continuous_const P.continuous_height).inter
        (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (F.continuous_core i))
    obtain ⟨m, hm0, hmle⟩ := hK.exists_forall_le' (a := (0 : ℝ)) hq.continuousOn fun x hx => by
      obtain ⟨hx0, hxη, i, hi⟩ := hx
      exact mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 (hsplit.1 i x hx0 hi)))
        (hη.trans_le hxη)
    filter_upwards [Ioc_mem_nhdsGT hm0] with δ hδ i x hxη hi
    exact hδ.2.trans (hmle x ⟨hη.le.trans hxη, hxη, i, hi⟩)
  have hhalf : Tendsto (fun δ : ℝ => δ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.div_const 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact half_pos hδ
  obtain ⟨η₀, hη₀, hlevels⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (hψ.eventually_regular_weight hs hpos)
  have hcollar := hψ.eventually_collar hs hpos
  obtain ⟨δ, ⟨⟨⟨hbody, hδw⟩, hΦ⟩, hΦ'⟩, hδ : 0 < δ, hδη⟩ :=
    ((((eventually_all.2 fun a => (hg a).eventually_exists_collaredBody hψ).and hweight).and
      hcollar).and (hhalf.eventually hcollar) |>.and (Ioc_mem_nhdsGT hη₀)).exists
  choose k hk hband heq hclass using hbody
  have hbandV : ∀ a x, -(δ / 2) ≤ k a x → x ∈ V a := fun a x hx => ((hband a).le hx).1
  -- a sheet agreeing with the first on the low levels has the collared parts
  have hcol : ∀ χ : SphereThree → ℂ, (∀ x, q x ≤ δ / 2 → χ x = φ x) →
      ∀ a, P.IsCollaredPart ψ χ (g a) (k a) δ := by
    refine fun χ hχ a => ⟨hδ, hg a, hk a, hband a, heq a, hclass a, fun b hb => ?_⟩
    obtain ⟨Φ, hΦc, hΦ0, -, hmove⟩ := hΦ' b hb
    refine ⟨Φ, hΦc, hΦ0, fun x hx t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hmove x hx t ht
    refine ⟨h1, ?_⟩
    rw [hχ x hx.2, hχ (Φ t x) (show q (Φ t x) ≤ δ / 2 by
      linarith [show q (Φ t x) = q x + t from h1, show t ≤ δ / 2 - q x from ht.2])]
    exact h2
  -- the swaps
  have key : ∀ s : Finset ι, ∃ χ, G χ ∧ (∀ x, (∀ a ∈ s, x ∈ V a → q x ≤ δ / 2) → χ x = φ x) ∧
      ∀ a ∈ s, IsLoweredPart χ (k a) (δ / 2) ∨ IsKeptPart χ (k a) (δ / 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨φ, hφ, fun x _ => rfl, by simp⟩
    | @insert b s hb ih =>
      obtain ⟨χ, hχG, hχe, hχp⟩ := ih
      obtain ⟨hsχ, hmχ, hincχ⟩ := hG χ hχG
      have hlow : ∀ x, q x ≤ δ / 2 → χ x = φ x := fun x hx => hχe x fun _ _ _ => hx
      have hVb : EqOn χ φ (V b) := fun x hx => hχe x fun a ha hxa =>
        absurd hxa (disjoint_left.1 (hVd (ne_of_mem_of_not_mem ha hb).symm) hx)
      have hposχ : Piece.IsDiscSystem.IsTransversal P ψ χ := by
        refine isTransversal_congr (isOpen_lt hq (continuous_const (y := δ / 2))) (fun x hx => ?_)
          (fun x hx => hlow x (le_of_lt hx)) hpos
        show Piece.cutGauge ψ x * P.height x < δ / 2
        rw [Piece.cutGauge, show ψ x = 1 from hx.2, sub_self, map_zero, zero_mul]
        exact half_pos hδ
      have hband' : ∀ x, x ∈ V b → q x ∈ Icc (δ / 2) δ →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x ≠ 0 ∧ (χ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
            (fun y => (q y, (χ y).im)) x)) := fun x hx hqx => by
        obtain ⟨hr, hr'⟩ := hlevels ⟨(half_pos hδ).trans_le hqx.1, hqx.2.trans hδη⟩
        refine ⟨hr x hx.1.le rfl, fun h1 => ?_⟩
        rw [Filter.EventuallyEq.mfderiv_eq ((hVb.eventuallyEq_of_mem ((hVo b).mem_nhds hx)).mono
          fun y hy => by simp only [hy] :
          (fun y => (Piece.cutGauge ψ y * P.height y, (χ y).im)) =ᶠ[𝓝 x]
            fun y => (Piece.cutGauge ψ y * P.height y, (φ y).im))]
        exact hr' x ⟨hx.1.le, (hVb hx).symm.trans h1⟩ rfl
      have hflow' : ∃ Φ : ℝ → SphereThree → SphereThree,
          (Continuous fun p : ℝ × SphereThree => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
          ∀ x, x ∈ V b → q x ∈ Icc (δ / 2) δ → ∀ t ∈ Icc (δ / 2 - q x) (δ - q x),
            q (Φ t x) = q x + t ∧ (χ (Φ t x) = 1 ↔ χ x = 1) := by
        obtain ⟨Φ, hΦc, hΦ0, -, hmove⟩ := hΦ (δ / 2) ⟨half_pos hδ, by linarith⟩
        refine ⟨Φ, hΦc, hΦ0, fun x hx hqx t ht => ?_⟩
        obtain ⟨h1, h2⟩ := hmove x hqx t ht
        refine ⟨h1, ?_⟩
        have hIcc : ∀ r ∈ uIcc 0 t, r ∈ Icc (δ / 2 - q x) (δ - q x) := fun r hr =>
          uIcc_subset_Icc ⟨by linarith [hqx.1], by linarith [hqx.2]⟩ ht hr
        have hmem : Φ t x ∈ V b := by
          refine (hg b).mem_of_isPreconnected (isPreconnected_uIcc.image (fun r => Φ r x)
            (hΦc.comp (continuous_id.prodMk continuous_const)).continuousOn) ?_
            ⟨0, left_mem_uIcc, hΦ0 x⟩ hx.2 _ (mem_image_of_mem _ right_mem_uIcc)
          rintro _ ⟨r, hr, rfl⟩
          show 0 < q (Φ r x)
          linarith [show q (Φ r x) = q x + r from (hmove x hqx r (hIcc r hr)).1, (hIcc r hr).1]
        rw [hVb hx, hVb hmem]
        exact h2
      rcases (hcol χ hlow b).isLoweredPart_or_exists_kept hψ hsχ hmχ hincχ hposχ
        hband' hflow' with hl | ⟨χ', h1, h2, h3, h4, h5, h6, he, hkept⟩
      · refine ⟨χ, hχG, fun x hx => hχe x fun a ha => hx a (Finset.mem_insert_of_mem ha), ?_⟩
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        exacts [.inl hl, hχp a ha]
      refine ⟨χ', hswap χ χ' hχG h1 h2 h3 h4 h5 h6, fun x hx => ?_, fun a ha => ?_⟩
      · rw [he x (hx b (Finset.mem_insert_self b s))]
        exact hχe x fun a ha => hx a (Finset.mem_insert_of_mem ha)
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact .inr hkept
      have hea : ∀ x, -(δ / 2) ≤ k a x → χ' x = χ x := fun x hx => he x fun hxb =>
        absurd hxb (disjoint_left.1 (hVd (ne_of_mem_of_not_mem ha hb)) (hbandV a x hx))
      exact (hχp a ha).imp (·.congr (half_pos hδ).le hea) (·.congr (half_pos hδ).le hea)
  obtain ⟨φ', hφ', hφ'e, hjudge⟩ := key Finset.univ
  have hlow : ∀ x, q x ≤ δ / 2 → φ' x = φ x := fun x hx => hφ'e x fun _ _ _ => hx
  have hpos' : Piece.IsDiscSystem.IsTransversal P ψ φ' := by
    refine isTransversal_congr (isOpen_lt hq (continuous_const (y := δ / 2))) (fun x hx => ?_)
      (fun x hx => hlow x (le_of_lt hx)) hpos
    show Piece.cutGauge ψ x * P.height x < δ / 2
    rw [Piece.cutGauge, show ψ x = 1 from hx.2, sub_self, map_zero, zero_mul]
    exact half_pos hδ
  refine ⟨φ', hφ', hpos', ?_⟩
  by_cases hall : ∀ a, ¬ IsLoweredPart φ' (k a) (δ / 2)
  · -- all kept: off the cores above the height
    refine .inr fun i x hxη hi => ?_
    set a : ι := ⟨i, x, hη.trans_le hxη, hi⟩
    refine ((hjudge a (Finset.mem_univ a)).resolve_left (hall a)).1 x ?_
    have hqδ := hδw i x hxη hi
    rw [heq a x (hsub a ⟨hη.trans_le hxη, hi⟩) (show δ / 3 ≤ q x by linarith)]
    exact sub_nonneg.2 hqδ
  push Not at hall
  obtain ⟨a₀, ha₀⟩ := hall
  obtain ⟨hs', -, -⟩ := hG φ' hφ'
  have hφc := hs'.contMDiff.continuous
  set U := {y | 0 < P.height y ∧ φ' y ≠ 1 ∧ ψ y ≠ 1}
  choose base hbase using fun a => (hk a).isConnected.nonempty
  have hcompU : ∀ a, ∀ x ∈ V a, φ' x ≠ 1 →
      connectedComponentIn U x = connectedComponentIn {y | y ∈ V a ∧ φ' y ≠ 1} x := by
    refine fun a x hx h1 => Subset.antisymm ?_ (connectedComponentIn_mono x fun y hy =>
      ⟨hy.1.1, hy.2, (hg a).ne_one y hy.1.1 hy.1.2⟩)
    have hxU : x ∈ U := ⟨hx.1, h1, (hg a).ne_one x hx.1 hx.2⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxU) fun y hy => ⟨?_, (connectedComponentIn_subset U x hy).2.1⟩
    exact (hcompV a x hx).le (connectedComponentIn_mono x (show U ⊆ {z | 0 < P.height z ∧ ψ z ≠ 1}
      from fun z hz => ⟨hz.1, hz.2.2⟩) hy)
  refine .inl ((hψ.eventually_cutComponent hs' hpos').and self_mem_nhdsWithin |>.mono
    fun ε ⟨hcut, (hε : 0 < ε)⟩ => ?_)
  refine ⟨fun i => if h : ∃ a : ι, a.1 = i ∧ ¬ IsLoweredPart φ' (k a) (δ / 2) then
      connectedComponentIn {y | y ∈ V h.choose ∧ φ' y ≠ 1} (base h.choose) ∩
        {y | 0 ≤ P.cutHeight φ' ε y} else ∅, ⟨a₀, dif_neg ?_⟩, fun x hx => ?_⟩
  · rintro ⟨a, ha, hal⟩
    exact hal (Subtype.ext ha ▸ ha₀)
  obtain ⟨hC, hext⟩ := hcut x hx
  simp only at hC hext ⊢
  have hw : 0 < Piece.cutGauge φ' x * P.height x := by
    have h0 : 0 ≤ Piece.cutGauge φ' x * P.height x - ε := hx.1
    linarith
  have hh : 0 < P.height x := pos_of_mul_pos_right hw (Complex.normSq_nonneg _)
  have hφx : φ' x ≠ 1 := fun h => by
    rw [Piece.cutGauge, h, sub_self, map_zero, zero_mul] at hw
    exact lt_irrefl _ hw
  have hsubE : connectedComponentIn {y | 0 ≤ P.cutHeight φ' ε y ∧ ψ y ≠ 1} x ⊆
      connectedComponentIn U x := hC.le.trans inter_subset_left
  rcases hdich x hh hx.2 with hfree | ⟨a, hxa⟩
  · exact .inl (hfree.mono (hsubE.trans (connectedComponentIn_mono x fun y hy => ⟨hy.1, hy.2.2⟩)))
  rw [hcompU a x hxa hφx] at hC hext hsubE
  have hmove : F.MovesInto a (connectedComponentIn {y | 0 ≤ P.cutHeight φ' ε y ∧ ψ y ≠ 1} x) :=
    fun K hK => hmov a K (hK.trans (hsubE.trans ((connectedComponentIn_subset _ _).trans
      fun y hy => hy.1)))
  by_cases hl : IsLoweredPart φ' (k a) (δ / 2)
  · refine .inr ⟨a, hmove, .inl ⟨dif_neg ?_, ?_⟩⟩
    · rintro ⟨b, hb, hbl⟩
      exact hbl (Subtype.ext hb ▸ hl)
    · obtain ⟨c, hc, hlift, hno⟩ :=
        (hcol φ' hlow a).isLoweredOn hψ hφc F (hmov a) hl ⟨hxa, hφx⟩
      exact ⟨c, hc, hlift.mono hsubE, hno⟩
  have hkept := (hjudge a (Finset.mem_univ a)).resolve_left hl
  by_cases hxE : x ∈ connectedComponentIn {y | y ∈ V a ∧ φ' y ≠ 1} (base a)
  swap
  · exact .inl (((hcol φ' hlow a).isStageFree_of_isKeptPart hψ hkept (hbase a) ⟨hxa, hφx⟩
      hxE).mono hsubE)
  have hEx := connectedComponentIn_eq hxE
  refine .inr ⟨a, hmove, .inr ⟨?_, fun c hc X hXC hXcpt => ?_⟩⟩
  · have hex : ∃ b : ι, b.1 = a.1 ∧ ¬ IsLoweredPart φ' (k b) (δ / 2) := ⟨a, rfl, hl⟩
    rw [dif_pos hex, show hex.choose = a from Subtype.ext hex.choose_spec.1, hEx]
    exact hC.symm
  · obtain ⟨T, hT, hXT, hTE, hT'⟩ := (hcol φ' hlow a).exists_class_of_isKeptPart hψ hφc hkept
      (hbase a) hXcpt (hXC.trans (hsubE.trans hEx.ge))
    obtain ⟨c', hc', hcc'⟩ := hext c hc T (hTE.trans hEx.le) hT
    obtain ⟨Gc, hGc, hlift⟩ := hT' c' hc'
    exact ⟨Gc, hGc, hlift.congr fun y hy =>
      congrArg (Gc y / ·) (hcc' ⟨hXT hy, hXC hy⟩)⟩

end Canon.Sutured

end
