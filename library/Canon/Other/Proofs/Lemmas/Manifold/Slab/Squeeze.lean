import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Moving a slab off a closed set

In a splitting of space into a plane and a line, a slab is the product of a compact set of the
plane and an interval. It is squeezed along the line onto a thin layer about one level. If a
closed set meets that level in finitely many points, an isotopy of the plane moves the base off
them, so an isotopy of space supported near the slab moves the slab off the closed set.

## Main results

* `Canon.exists_isIsotopicToIdIn_slab_avoiding`
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth function that is one on an interval, increases before it, decreases after it, and
vanishes off a larger one. -/
theorem exists_plateau {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, β t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∈ Icc a b, β t = 1) ∧
      (∀ t, t ≤ a' ∨ b' ≤ t → β t = 0) ∧ ∀ c ∈ Icc a b, ∀ t, deriv β t * (t - c) ≤ 0 := by
  set u : ℝ → ℝ := fun t => smoothTransition ((t - a') / (a - a'))
  set v : ℝ → ℝ := fun t => smoothTransition ((b' - t) / (b' - b))
  have hu : ∀ t, a ≤ t → u t = 1 := fun t ht =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hv : ∀ t, t ≤ b → v t = 1 := fun t ht =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hum : Monotone u := fun s t hst =>
    smoothTransition.monotone (by gcongr)
  have hvm : Antitone v := fun s t hst =>
    smoothTransition.monotone (by gcongr)
  refine ⟨fun t => u t * v t, (smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop)), fun t => ⟨mul_nonneg
        (smoothTransition.nonneg _) (smoothTransition.nonneg _), mul_le_one₀
        (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩,
    fun t ht => by simp only [hu t ht.1, hv t ht.2, mul_one], ?_, fun c hc t => ?_⟩
  · rintro t (ht | ht)
    · simp only [u, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 ha.le)), zero_mul]
    · simp only [v, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 hb.le)), mul_zero]
  · rcases le_or_gt t a with h | h
    · rcases eq_or_lt_of_le (h.trans hc.1) with rfl | htc
      · simp
      have he : (fun x => u x * v x) =ᶠ[𝓝 t] u := by
        filter_upwards [Iio_mem_nhds (htc.trans_le hc.2)] with x hx
        rw [hv x (le_of_lt hx), mul_one]
      rw [he.deriv_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hum.deriv_nonneg (sub_nonpos.2 htc.le)
    · have he : (fun x => u x * v x) =ᶠ[𝓝 t] v := by
        filter_upwards [Ioi_mem_nhds h] with x hx
        rw [hu x (le_of_lt hx), one_mul]
      rw [he.deriv_eq]
      rcases le_or_gt c t with hct | hct
      · exact mul_nonpos_of_nonpos_of_nonneg hvm.deriv_nonpos (sub_nonneg.2 hct)
      · have hb' : v =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Iio_mem_nhds (hct.trans_le hc.2)] with x hx using hv x (le_of_lt hx)
        rw [hb'.deriv_eq, deriv_const, zero_mul]

variable (L : E3 ≃L[ℝ] E2 × ℝ)

/-- A slab is squeezed along the line onto a layer of any thickness about any of its levels, by
an isotopy supported near it that does not move the plane coordinate. -/
theorem exists_isIsotopicToIdIn_squeeze {P W : Set E2} (hP : IsCompact P) (hW : IsOpen W)
    (hPW : P ⊆ W) {a' a b b' c ε : ℝ} (ha : a' < a) (hb : b < b') (hc : c ∈ Icc a b)
    (hε : 0 < ε) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) (L ⁻¹' W ×ˢ Ioo a' b') h ∧
      ∀ x ∈ L ⁻¹' P ×ˢ Icc a b, (L (h x)).1 = (L x).1 ∧ |(L (h x)).2 - c| ≤ ε := by
  obtain ⟨δ, hδ, hδW⟩ := hP.exists_cthickening_subset_open hW hPW
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E2) (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ) (E := P)).isClosed_compl hP.isClosed
    (disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ P))
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_between hb
  obtain ⟨β, hβs, hβ, hβ1, hβ0, hβm⟩ := exists_plateau ha₁' hb₁
  -- the factor by which distances to the level shrink
  set l : ℝ := min 1 (ε / (b - a + 1))
  have hba : 0 < b - a + 1 := by linarith [hc.1, hc.2]
  have hl : 0 < l := lt_min one_pos (div_pos hε hba)
  have hl1 : l ≤ 1 := min_le_left _ _
  set w : E3 → ℝ := fun q => -(1 - l) * (χ (L q).1 * (β (L q).2 * ((L q).2 - c))) with hwdef
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have h1 : ContDiff ℝ ∞ fun q => (L q).1 := contDiff_fst.comp L.contDiff
  have h2 : ContDiff ℝ ∞ fun q => (L q).2 := contDiff_snd.comp L.contDiff
  have hw : ContDiff ℝ ∞ w :=
    contDiff_const.mul ((hχs.comp h1).mul ((hβs.comp h2).mul (h2.sub contDiff_const)))
  set B := b₁ - a₁
  have hwb : ∀ q, |w q| ≤ B := fun q => by
    have hB : |β (L q).2 * ((L q).2 - c)| ≤ B := by
      by_cases ht : (L q).2 ∈ Ioo a₁ b₁
      · rw [abs_mul, abs_of_nonneg (hβ _).1]
        refine (mul_le_of_le_one_left (abs_nonneg _) (hβ _).2).trans (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [ht.1, ht.2, hc.1, hc.2, ha₁', hb₁]
      · rw [hβ0 _ (by rcases not_and_or.1 ht with h | h <;> [left; right] <;> linarith)]
        simp only [zero_mul, abs_zero, B]
        linarith [hc.1, hc.2, ha₁', hb₁]
    rw [hwdef, abs_mul, abs_mul]
    calc |-(1 - l)| * (|χ (L q).1| * |β (L q).2 * ((L q).2 - c)|) ≤ 1 * (1 * B) :=
          mul_le_mul (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith)
            (mul_le_mul (by rw [abs_of_nonneg (hχ _).1]; exact (hχ _).2) hB (abs_nonneg _)
              zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = B := by ring
  set v : E3 := L.symm (0, 1)
  have hv : L v = (0, 1) := L.apply_symm_apply _
  have hpos : ∀ q, 0 < 1 + fderiv ℝ w q v := fun q => by
    have hline : HasDerivAt (fun s : ℝ => w (q + s • v)) (fderiv ℝ w q v) 0 := by
      have hl0 : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      exact (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl0 (by simp)
    have hval : HasDerivAt (fun s : ℝ => w (q + s • v))
        (-(1 - l) * (χ (L q).1 * (deriv β (L q).2 * ((L q).2 - c) + β (L q).2))) 0 := by
      have he : (fun s : ℝ => w (q + s • v)) = fun s =>
          -(1 - l) * (χ (L q).1 * (β ((L q).2 + s) * ((L q).2 + s - c))) := by
        funext s
        simp [hwdef, map_add, map_smul, hv]
      rw [he]
      have hb' : HasDerivAt (fun s => β ((L q).2 + s)) (deriv β (L q).2) 0 := by
        have := (hβs.differentiable (by simp) ((L q).2 + 0)).hasDerivAt.comp_const_add (L q).2 0
        simpa using this
      simpa using ((hb'.mul (((hasDerivAt_id (0 : ℝ)).const_add (L q).2).sub_const c)).const_mul
        (χ (L q).1)).const_mul (-(1 - l))
    rw [hline.unique hval]
    have e1 := hβm c hc (L q).2
    have e2 := hβ (L q).2
    have e3 := hχ (L q).1
    nlinarith [mul_nonneg e3.1 (neg_nonneg.2 e1), mul_le_mul e3.2 e2.2 e2.1 zero_le_one]
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hTv⟩ := exists_isotopy_along hw hwb v hpos
  set S : Set E3 := L ⁻¹' cthickening δ P ×ˢ Icc a₁ b₁
  have hS : ∀ q ∉ S, w q = 0 := fun q hq => by
    rcases not_and_or.1 hq with h | h
    · show -(1 - l) * (χ (L q).1 * _) = 0
      rw [hχ0 fun hm => h (thickening_subset_cthickening _ _ hm)]
      simp
    · show -(1 - l) * (χ (L q).1 * (β (L q).2 * _)) = 0
      rw [hβ0 _ (by
        rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith)]
      simp
  let D : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun τ =>
    { toFun := T τ
      invFun := U τ
      left_inv := hUT τ
      right_inv := hTU τ
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨T 1, ⟨D, ?_, ?_, hT0, rfl, S, ?_, ?_, fun τ q hq => ?_⟩, fun x hx => ?_⟩
  · rw [← contMDiff_iff_contDiff] at hT
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hT
    exact hT
  · rw [← contMDiff_iff_contDiff] at hU
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hU
    exact hU
  · exact L.toHomeomorph.isCompact_preimage.2 (hP.cthickening.prod isCompact_Icc)
  · exact preimage_mono (prod_mono hδW fun t ht =>
      ⟨ha₁.trans_le ht.1, ht.2.trans_lt hb₁'⟩)
  · obtain ⟨k, hk⟩ := hTv τ
    show T τ q = q
    rw [hk, hS q hq, zero_smul, smul_zero, add_zero]
  · rw [hT1, map_add, map_smul, hv, hwdef]
    simp only [hχ1 hx.1, Pi.one_apply, hβ1 _ hx.2, one_mul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, smul_eq_mul, mul_one]
    refine ⟨trivial, ?_⟩
    rw [show (L x).2 + -(1 - l) * ((L x).2 - c) - c = l * ((L x).2 - c) by ring, abs_mul,
      abs_of_pos hl]
    have : |(L x).2 - c| ≤ b - a + 1 :=
      abs_le.2 ⟨by linarith [hx.2.1, hc.2], by linarith [hx.2.2, hc.1]⟩
    calc l * |(L x).2 - c| ≤ ε / (b - a + 1) * (b - a + 1) :=
          mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ _ hba.ne'

/-- An isotopy of the plane is spread over a layer to an isotopy of space which keeps the height. -/
theorem exists_isIsotopicToIdIn_lift {W : Set E2} {φ : E2 → E2}
    (hφ : IsIsotopicToIdIn (𝓡 2) W φ) {a' a b b' : ℝ} (ha : a' < a)
    (hb : b < b') :
    ∃ h, IsIsotopicToIdIn (𝓡 3) (L ⁻¹' W ×ˢ Ioo a' b') h ∧
      ∀ x, (L x).2 ∈ Icc a b → L (h x) = (φ (L x).1, (L x).2) := by
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_between hb
  obtain ⟨β, hβs, -, hβ1, hβ0, -⟩ := exists_plateau ha₁' hb₁
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, K, hK, hKW, hKΦ⟩ := hφ
  let lift : (ℝ → E2 → E2) → ℝ → E3 → E3 := fun F s x =>
    L.symm (F (s * β (L x).2) (L x).1, (L x).2)
  have hlift : ∀ F : ℝ → E2 → E2, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × E2 => F p.1 p.2) →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => lift F p.1 p.2 := fun F hF => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hF ⊢
    rw [contMDiff_iff_contDiff] at hF ⊢
    have hLp : ContDiff ℝ ∞ fun p : ℝ × E3 => L p.2 := L.contDiff.comp contDiff_snd
    exact L.symm.contDiff.comp ((hF.comp ((contDiff_fst.mul (hβs.comp hLp.snd)).prodMk
      hLp.fst)).prodMk hLp.snd)
  have hinv : ∀ F G : ℝ → E2 → E2, (∀ r z, G r (F r z) = z) →
      ∀ s x, lift G s (lift F s x) = x := fun F G h s x => by simp [lift, h]
  have hs : ∀ F : ℝ → E2 → E2, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × E2 => F p.1 p.2) → ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (lift F s) :=
    fun F hF s => (hlift F hF).comp (contMDiff_const.prodMk contMDiff_id)
  let D : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun s =>
    { toFun := lift (fun r z => Φ r z) s
      invFun := lift (fun r z => (Φ r).symm z) s
      left_inv := hinv _ _ (fun r => (Φ r).symm_apply_apply) s
      right_inv := hinv _ _ (fun r => (Φ r).apply_symm_apply) s
      contMDiff_toFun := hs (fun r z => Φ r z) hΦ s
      contMDiff_invFun := hs (fun r z => (Φ r).symm z) hΦ' s }
  refine ⟨D 1, ⟨D, hlift (fun r z => Φ r z) hΦ, hlift (fun r z => (Φ r).symm z) hΦ', fun x => ?_,
    rfl, L ⁻¹' K ×ˢ Icc a₁ b₁,
    L.toHomeomorph.isCompact_preimage.2 (hK.prod isCompact_Icc),
    preimage_mono (prod_mono hKW fun t ht => ⟨ha₁.trans_le ht.1, ht.2.trans_lt hb₁'⟩),
    fun s x hx => ?_⟩, fun x hx => ?_⟩
  · show L.symm (Φ (0 * β (L x).2) (L x).1, (L x).2) = x
    rw [zero_mul, hΦ0, Prod.mk.eta, L.symm_apply_apply]
  · show L.symm (Φ (s * β (L x).2) (L x).1, (L x).2) = x
    rcases not_and_or.1 hx with h | h
    · rw [hKΦ _ _ h, Prod.mk.eta, L.symm_apply_apply]
    · rw [hβ0 _ (by rcases not_and_or.1 h with h | h <;> [left; right] <;> linarith), mul_zero,
        hΦ0, Prod.mk.eta, L.symm_apply_apply]
  · show L (L.symm (Φ (1 * β (L x).2) (L x).1, (L x).2)) = _
    rw [L.apply_symm_apply, hβ1 _ hx, mul_one]

/-- Finitely many points are moved out of a compact set inside a connected open set larger than
it. -/
theorem exists_isIsotopicToIdIn_disjoint_finite {P W : Set E2} (hP : IsCompact P)
    (hW : IsOpen W) (hc : IsPreconnected W) (hPW : P ⊆ W) (hne : (W \ P).Nonempty) {Z : Set E2}
    (hZ : Z.Finite) :
    ∃ φ, IsIsotopicToIdIn (𝓡 2) W φ ∧ Disjoint (φ '' P) Z := by
  suffices h : ∃ g, IsIsotopicToIdIn (𝓡 2) W g ∧ ∀ z ∈ Z, z ∈ W → g z ∉ P by
    obtain ⟨g, hg, hgZ⟩ := h
    obtain ⟨φ, hφ, hl, hr⟩ := hg.exists_inverse
    refine ⟨φ, hφ, disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hz
    by_cases hw : φ p ∈ W
    · exact hgZ _ hz hw (by rwa [hr p])
    · exact hw (hφ.mapsTo (hPW hp))
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨id, .id, fun z hz => absurd hz (notMem_empty z)⟩
  | @insert z Z hz hZ ih =>
    obtain ⟨g, hg, hgZ⟩ := ih
    by_cases hgz : z ∈ W → g z ∉ P
    · exact ⟨g, hg, fun y hy => by rcases hy with rfl | hy; exacts [hgz, hgZ y hy]⟩
    push Not at hgz
    obtain ⟨hzW, hgzP⟩ := hgz
    have hgzW : g z ∈ W := hg.mapsTo hzW
    set S := g '' (Z ∩ W)
    have hS : S.Finite := (hZ.inter_of_left W).image g
    have hinf : ¬(W \ P) ⊆ S := fun hsub => by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW.sdiff hP.isClosed) y hy
      exact infinite_of_mem_nhds y (ball_mem_nhds y hr) (hS.subset (hball.trans hsub))
    obtain ⟨y, hy, hyS⟩ := not_subset.1 hinf
    obtain ⟨m, hm, hmz⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) (hW.sdiff hS.isClosed)
      (isPreconnected_diff_finite (E := E2)
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hW hc hS)
      (x := g z) (y := y) ⟨hgzW, fun ⟨u, hu, e⟩ => hz (hg.bijective.injective e ▸ hu.1)⟩
      ⟨hy.1, hyS⟩
    refine ⟨m ∘ g, (hm.mono sdiff_subset).comp hg, fun u hu huW => ?_⟩
    rcases hu with rfl | hu
    · rw [comp_apply, hmz]
      exact hy.2
    · rw [comp_apply, hm.apply_of_notMem fun h => h.2 ⟨u, ⟨hu, huW⟩, rfl⟩]
      exact hgZ u hu huW

/-- A slab is moved off a closed set which meets one of its levels in finitely many points, by an
isotopy supported in any open set around it. -/
theorem exists_isIsotopicToIdIn_slab_avoiding {P : Set E2} (hP : IsCompact P)
    (hPc : IsPreconnected P) (hPne : P.Nonempty) {a b : ℝ} {O : Set E3} (hO : IsOpen O)
    (hPO : L ⁻¹' P ×ˢ Icc a b ⊆ O) {X : Set E3} (hX : IsClosed X)
    (hlev : ∃ c ∈ Icc a b, (O ∩ X ∩ {x | (L x).2 = c}).Finite) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) O h ∧ Disjoint (h '' (L ⁻¹' P ×ˢ Icc a b)) X := by
  obtain ⟨c, hc, hfin⟩ := hlev
  -- a product neighbourhood of the slab inside the open set
  obtain ⟨u, v, hu, hv, hPu, hIv, huv⟩ := generalized_tube_lemma hP isCompact_Icc
    (hO.preimage L.symm.continuous) (fun p hp => hPO (by
      show L (L.symm p) ∈ P ×ˢ Icc a b
      rwa [L.apply_symm_apply]))
  obtain ⟨δ, hδ, hδu⟩ := hP.exists_thickening_subset_open hu hPu
  obtain ⟨η, hη, hηv⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open hv hIv
  set W := thickening δ P
  have hWc : IsPreconnected W := by
    obtain ⟨p₀, hp₀⟩ := hPne
    refine isPreconnected_of_forall p₀ fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_thickening_iff.1 hq
    exact ⟨P ∪ ball p δ, union_subset (self_subset_thickening hδ P)
      fun y hy => mem_thickening_iff.2 ⟨p, hp, hy⟩, .inl hp₀, .inr hqp,
      hPc.union p hp (mem_ball_self hδ) (convex_ball p δ).isPreconnected⟩
  have hne : (W \ P).Nonempty := by
    by_contra h
    have hWP : W = P := subset_antisymm (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h))
      (self_subset_thickening hδ P)
    rcases isClopen_iff.1 ⟨hP.isClosed, hWP ▸ isOpen_thickening⟩ with h' | h'
    · exact hPne.ne_empty h'
    · exact noncompact_univ E2 (h' ▸ hP)
  have hsub : ∀ {a' b'}, a - η ≤ a' → b' ≤ b + η → L ⁻¹' W ×ˢ Ioo a' b' ⊆ O :=
    fun {a' b'} h1 h2 x hx => by
      have hη' : (L x).2 ∈ thickening η (Icc a b) := by
        obtain ⟨-, hx2⟩ := hx
        revert hx2
        generalize (L x).2 = t
        intro hx2
        rcases lt_or_ge t a with h | h
        · exact mem_thickening_iff.2 ⟨a, left_mem_Icc.2 (hc.1.trans hc.2), by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx2.1]⟩
        · rcases le_or_gt t b with h' | h'
          · exact self_subset_thickening hη _ ⟨h, h'⟩
          · exact mem_thickening_iff.2 ⟨b, right_mem_Icc.2 (hc.1.trans hc.2), by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx2.2]⟩
      have hm : L x ∈ L.symm ⁻¹' O := huv (mk_mem_prod (hδu hx.1) (hηv hη'))
      rwa [mem_preimage, L.symm_apply_apply] at hm
  obtain ⟨φ, hφ, hφZ⟩ := exists_isIsotopicToIdIn_disjoint_finite hP isOpen_thickening hWc
    (self_subset_thickening hδ P) hne
    (hfin.image fun x => (L x).1)
  -- a layer about the level which the moved base does not meet
  set Y := L.symm ⁻¹' X
  have hlevel : (φ '' P) ×ˢ {c} ⊆ Yᶜ := fun p hp hpY => by
    obtain ⟨⟨q, hq, hqp⟩, hp2⟩ := hp
    refine disjoint_left.1 hφZ ⟨q, hq, hqp⟩ ⟨L.symm p, ⟨⟨hsub (a' := a - η) (b' := b + η) le_rfl
      le_rfl ?_, hpY⟩, ?_⟩, by simp⟩
    · show L (L.symm p) ∈ W ×ˢ Ioo (a - η) (b + η)
      rw [L.apply_symm_apply]
      exact ⟨hqp ▸ hφ.mapsTo (self_subset_thickening hδ P hq), by
        rw [hp2]; constructor <;> linarith [hc.1, hc.2]⟩
    · show (L (L.symm p)).2 = c
      rw [L.apply_symm_apply]
      exact hp2
  obtain ⟨u', v', -, hv', hPu', hcv', huv'⟩ := generalized_tube_lemma
    (hP.image hφ.contMDiff.continuous) isCompact_singleton
    (hX.preimage L.symm.continuous).isOpen_compl hlevel
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hv' c (hcv' rfl)
  set ε := min (r / 2) (η / 2)
  have hε : 0 < ε := lt_min (half_pos hr) (half_pos hη)
  obtain ⟨s, hs, hs'⟩ := exists_isIsotopicToIdIn_squeeze L hP isOpen_thickening
    (self_subset_thickening hδ P) (a' := a - η) (b' := b + η) (by linarith) (by linarith) hc hε
  obtain ⟨l, hl, hl'⟩ := exists_isIsotopicToIdIn_lift L hφ (a' := a - η) (a := c - ε) (b := c + ε)
    (b' := b + η) (by linarith [min_le_right (r / 2) (η / 2), hc.1])
    (by linarith [min_le_right (r / 2) (η / 2), hc.2])
  refine ⟨l ∘ s, (hl.mono (hsub le_rfl le_rfl)).comp (hs.mono (hsub le_rfl le_rfl)),
    disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxX
  obtain ⟨h1, h2⟩ := hs' x hx
  have h3 : (L (s x)).2 ∈ Icc (c - ε) (c + ε) := by
    constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
  have h4 := hl' (s x) h3
  rw [h1] at h4
  refine huv' (show L (l (s x)) ∈ u' ×ˢ v' from ?_) (by simpa [Y] using hxX)
  rw [h4]
  exact ⟨hPu' ⟨_, hx.1, rfl⟩, hrv (by
    rw [mem_ball, Real.dist_eq]
    linarith [min_le_left (r / 2) (η / 2)])⟩

end Canon

end
