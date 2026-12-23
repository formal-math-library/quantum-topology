/-
A level which keeps the second homology of a band.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Ordered
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.Handles.Crossing

/-!
# A level which keeps the second homology

Let a band have critical points of index one, two and three only, no second homology just above
its lower level and no first homology.  Some of its two-handles can be moved below a level and
the others above it so that the part below has the second homology of the band and still no first
homology: with one field for all orders every subset of the two-handles makes a part, and the
choice of handles applies.

## Main results

* `FloerAnalysis.homology_of_crossings`: crossing several critical values of one index.
* `FloerAnalysis.exists_selected_level`: the level.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon
open CategoryTheory AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] [T2Space X] [CompactSpace X]
  {g : X → ℝ} {O : Set X} {b c : ℝ} {V : X → EuclideanSpace ℝ (Fin n)} {φ : ℝ → X → X}
  (hband : HandleCalculus.IsHeightBand n g O b c) (hg : IsMorseFunction (𝓡 n) g)
  (hG : IsGradientLike g V) (hF : IsFlowOf φ V) (K : Type) [Field K]
include hband hg hG hF

omit hband hg hG hF [IsManifold (𝓡 n) ∞ X] [T2Space X] [CompactSpace X]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] in
/-- Below higher levels there are more points. -/
theorem bandBelow_mono {s s' : ℝ} (h : s ≤ s') : bandBelow φ g O s ⊆ bandBelow φ g O s' :=
  fun _ ⟨t, ht⟩ => ⟨t, ht.1, ht.2.trans_le h⟩

/-- The part of the band below a level and its saturation have the same homology. -/
theorem bijective_inclusion_bandBelow (s : ℝ) (k : ℕ) :
    Bijective (inclusionHomologyMap K (bandBelow φ g O s) {x | x ∈ O ∧ g x < s}
      (fun x hx => ⟨0, by simpa [hF.map_zero] using hx⟩) k).hom := by
  have hsub : {x | x ∈ O ∧ g x < s} ⊆ bandBelow φ g O s :=
    fun x hx => ⟨0, by simpa [hF.map_zero] using hx⟩
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_saturation hF
    (hband.isOpen.inter (isOpen_Iio.preimage hg.1.continuous)) hsub
    (by rintro x ⟨u, hu⟩ t; exact ⟨u - t, by rwa [← hF.map_add, sub_add_cancel]⟩)
    (fun x hx => hx) fun x _ => ordConnected_setOf_mem_band_below hband hg hG hF s x
  have := quasiIso_singularChainMap_of_homotopyEquiv K
    (restrictPair (ContinuousMap.id X) (fun _ hx => hsub hx :
      MapsTo (ContinuousMap.id X) {x | x ∈ O ∧ g x < s} (bandBelow φ g O s))) E
    fun x => Subtype.ext (hE x)
  exact (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap
    (singularChainMap K (restrictPair (ContinuousMap.id X) (fun _ hx => hsub hx :
      MapsTo (ContinuousMap.id X) {x | x ∈ O ∧ g x < s} (bandBelow φ g O s)))) k).1 inferInstance)

/-- **Crossing critical values of one index.** -/
theorem homology_of_crossings {s s' : ℝ} (hbs : b < s) (hss' : s ≤ s') {i : ℕ}
    (hinj : InjOn g ({z | IsCriticalPoint (𝓡 n) g z} ∩ O))
    (hreg : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ≠ s ∧ g q ≠ s')
    (hidx : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ∈ Ioo s s' → HasMorseIndex n g q i)
    (h : bandBelow φ g O s ⊆ bandBelow φ g O s') :
    (∀ k, k ≠ i → Surjective (inclusionHomologyMap K _ _ h k).hom) ∧
      ∀ k, k + 1 ≠ i → Injective (inclusionHomologyMap K _ _ h k).hom := by
  classical
  have hfin : {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'}.Finite :=
    hg.finite_setOf_isCriticalPoint.subset fun q hq => hq.1
  induction hN : hfin.toFinset.card using Nat.strong_induction_on generalizing s' with
  | _ N ih =>
  by_cases hne : ∃ q, IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q ∈ Ioo s s'
  swap
  · have hsup : bandBelow φ g O s' ⊆ bandBelow φ g O s := by
      rw [bandBelow_eq hband hg hG hF (hbs.trans_le hss'), bandBelow_eq hband hg hG hF hbs]
      rintro x ⟨hx, hav⟩
      refine ⟨hx, fun q hq hl => hav q ⟨hq.1, hq.2.1, not_lt.1 fun hlt => hne ?_⟩ hl⟩
      exact ⟨q, hq.2.1, hq.1, hq.2.2.lt_of_ne (hreg q hq.1 hq.2.1).1.symm, hlt⟩
    refine ⟨fun k _ y => ⟨(inclusionHomologyMap K _ _ hsup k).hom y, ?_⟩,
      fun k _ x y e => ?_⟩
    · rw [inclusionHomologyMap_inclusionHomologyMap]
      exact inclusionHomologyMap_self K _ k y
    · have h1 := congrArg (inclusionHomologyMap K _ _ hsup k).hom e
      rwa [inclusionHomologyMap_inclusionHomologyMap, inclusionHomologyMap_inclusionHomologyMap,
        inclusionHomologyMap_self, inclusionHomologyMap_self] at h1
  obtain ⟨p, hp, hmax⟩ := hfin.toFinset.exists_max_image g
    (by obtain ⟨q, hq⟩ := hne; exact ⟨q, hfin.mem_toFinset.2 hq⟩)
  obtain ⟨hpc, hpO, hps, hps'⟩ := hfin.mem_toFinset.1 hp
  -- a level between the highest value and the others
  obtain ⟨m, hsm, hmp, hbetween⟩ : ∃ m, s < m ∧ m < g p ∧
      ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ∈ Icc m (g p) → q = p := by
    have h0 : ∀ᶠ m in 𝓝[<] g p, m < g p := self_mem_nhdsWithin
    have h1 : ∀ᶠ m in 𝓝[<] g p, s < m := nhdsWithin_le_nhds (eventually_gt_nhds hps)
    have h2 : ∀ᶠ m in 𝓝[<] g p, ∀ q ∈ {q | IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ g q < g p},
        g q < m :=
      (hg.finite_setOf_isCriticalPoint.subset fun q hq => hq.1).eventually_all.2
        fun q hq => nhdsWithin_le_nhds (eventually_gt_nhds hq.2.2)
    obtain ⟨m, hm0, hm1, hm2⟩ := (h0.and (h1.and h2)).exists
    refine ⟨m, hm1, hm0, fun q hqO hqc hq => by_contra fun hqp => ?_⟩
    exact (hm2 q ⟨hqc, hqO, hq.2.lt_of_ne fun e => hqp (hinj ⟨hqc, hqO⟩ ⟨hpc, hpO⟩ e)⟩).not_ge
      hq.1
  have hregm : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → g q ≠ m := fun q hqO hqc e =>
    hmp.ne (e.symm.trans (congrArg g (hbetween q hqO hqc ⟨e.ge, e.le.trans hmp.le⟩)))
  have hlt : (hg.finite_setOf_isCriticalPoint.subset fun q (hq : IsCriticalPoint (𝓡 n) g q ∧
      q ∈ O ∧ g q ∈ Ioo s m) => hq.1).toFinset.card < N := by
    rw [← hN]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨p, hp, fun h' => ?_⟩)
    · refine Finite.toFinset_subset_toFinset.2 fun q hq => ?_
      exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans (hmp.trans hps')⟩
    · exact ((Finite.mem_toFinset _).1 h').2.2.2.not_ge hmp.le
  obtain ⟨hS, hI⟩ := ih _ hlt hsm.le (fun q hqO hqc => ⟨(hreg q hqO hqc).1, hregm q hqO hqc⟩)
    (fun q hqO hqc hq => hidx q hqO hqc ⟨hq.1, hq.2.trans (hmp.trans hps')⟩)
    (bandBelow_mono hsm.le) _ rfl
  have hstep := isHandleStep_bandBelow hband hg hG hF K (hbs.trans hsm) (hmp.trans hps') hpO hpc
    ⟨hmp, hps'⟩ (fun q hqO hqc hq => by
      rcases le_or_gt (g q) (g p) with hle | hgt
      · exact hbetween q hqO hqc ⟨hq.1, hle⟩
      · refine absurd (hmax q (hfin.mem_toFinset.2 ⟨hqc, hqO, hps.trans hgt, ?_⟩)) hgt.not_ge
        exact hq.2.lt_of_ne (hreg q hqO hqc).2) (hidx p hpO hpc ⟨hps, hps'⟩)
    (bandBelow_mono (hmp.trans hps').le)
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h' := (hstep.surjective k hk).comp (hS k hk)
    intro y
    obtain ⟨x, hx⟩ := h' y
    exact ⟨x, by rw [← hx, Function.comp_apply, inclusionHomologyMap_inclusionHomologyMap]⟩
  · intro x y e
    refine hI k hk (hstep.injective k hk ?_)
    rwa [inclusionHomologyMap_inclusionHomologyMap, inclusionHomologyMap_inclusionHomologyMap]

omit hG hF in
/-- **A level which keeps the second homology.** -/
theorem exists_selected_level (hn : 3 ≤ n)
    (hidx : ∀ p, IsCriticalPoint (𝓡 n) g p → ∃ i, HasMorseIndex n g p i)
    (hinj : InjOn g ({z | IsCriticalPoint (𝓡 n) g z} ∩ O))
    (h13 : ∀ p ∈ O, ∀ i, IsCriticalPoint (𝓡 n) g p → HasMorseIndex n g p i → 1 ≤ i ∧ i ≤ 3)
    {s₀ : ℝ} (hbs₀ : b < s₀) (hs₀ : ∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → s₀ < g q)
    (hH2 : Subsingleton ((singularChainComplexB K {x | x ∈ O ∧ g x < s₀}).homology 2))
    (hH1 : Subsingleton ((singularChainComplexB K O).homology 1)) :
    ∃ (g' : X → ℝ) (l u : ℝ), IsMorseFunction (𝓡 n) g' ∧ HandleCalculus.IsHeightBand n g' O b c ∧
      (∀ z ∉ O, g' =ᶠ[𝓝 z] g) ∧ InjOn g' ({z | IsCriticalPoint (𝓡 n) g' z} ∩ O) ∧
      b < l ∧ l < u ∧ u < c ∧ ∀ s ∈ Ioo l u,
      (∀ q ∈ O, IsCriticalPoint (𝓡 n) g' q → ∃ i, HasMorseIndex n g' q i ∧
        (g' q < s ∧ (i = 1 ∨ i = 2) ∨ s < g' q ∧ (i = 2 ∨ i = 3))) ∧
      Subsingleton ((singularChainComplexB K {x | x ∈ O ∧ g' x < s}).homology 1) ∧
      Bijective (inclusionHomologyMap K O {x | x ∈ O ∧ g' x < s} (fun _ hx => hx.1) 2).hom := by
  classical
  obtain ⟨V, hG, hlev⟩ := hband.exists_field_levelled hg hidx
  obtain ⟨φ, hF⟩ := exists_isFlowOf hG.1
  have hbc := hband.lt
  have : Finite {q // IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ HasMorseIndex n g q 2} :=
    (hg.finite_setOf_isCriticalPoint.subset fun q hq => hq.1).to_subtype
  let J := {q // IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ HasMorseIndex n g q 2}
  let _ : Fintype J := Fintype.ofFinite J
  -- the parts: orbits through the band from no three-handle and no two-handle outside `T`
  let C : Finset J → Set X := fun T => {q | q ∈ O ∧ IsCriticalPoint (𝓡 n) g q ∧
    (HasMorseIndex n g q 3 ∨ ∃ h : IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ HasMorseIndex n g q 2,
      (⟨q, h⟩ : J) ∉ T)}
  let P : Finset J → Set X := fun T => bandAvoiding φ O (C T)
  let η : X → ℝ := fun q => (g q - b) / (c - b) / 8
  have hη : ∀ q ∈ O, η q ∈ Ioo (0 : ℝ) (1 / 8) := fun q hq => by
    obtain ⟨h1, h2⟩ := hband.mem_Ioo q hq
    refine ⟨div_pos (div_pos (by linarith) (by linarith)) (by norm_num), ?_⟩
    show (g q - b) / (c - b) / 8 < 1 / 8
    rw [div_lt_div_iff_of_pos_right (by norm_num), div_lt_one (by linarith)]
    linarith
  -- orders with `T` low, `j` in the middle and the others high
  have horder : ∀ (T : Finset J) (j : Option J), ∃ (g' : X → ℝ) (A B : ℝ),
      IsMorseFunction (𝓡 n) g' ∧ IsGradientLike g' V ∧ HandleCalculus.IsHeightBand n g' O b c ∧
      (∀ z ∉ O, g' =ᶠ[𝓝 z] g) ∧
      (∀ q, IsCriticalPoint (𝓡 n) g' q ↔ IsCriticalPoint (𝓡 n) g q) ∧
      (∀ q i, IsCriticalPoint (𝓡 n) g q → HasMorseIndex n g q i → HasMorseIndex n g' q i) ∧
      InjOn g' ({z | IsCriticalPoint (𝓡 n) g' z} ∩ O) ∧ 0 < B ∧ b < A + B * 1 ∧
      A + B * 4 < c ∧ ∀ q ∈ O, ∀ i, IsCriticalPoint (𝓡 n) g q → HasMorseIndex n g q i →
        g' q ∈ Ioo (A + B * i) (A + B * (i + 1)) ∧
        ∀ h : IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ HasMorseIndex n g q 2,
          g' q = A + B * (2 + ((if (some ⟨q, h⟩ : Option J) = j then 4 else
            if (⟨q, h⟩ : J) ∈ T then 1 else 6) / 8 + η q)) := by
    intro T j
    let κ : X → ℝ := fun q =>
      if h : IsCriticalPoint (𝓡 n) g q ∧ q ∈ O ∧ HasMorseIndex n g q 2 then
        (if (some ⟨q, h⟩ : Option J) = j then 4 else if (⟨q, h⟩ : J) ∈ T then 1 else 6)
      else 1
    have hκ : ∀ q, κ q = 1 ∨ κ q = 4 ∨ κ q = 6 := fun q => by
      simp only [κ]; split_ifs <;> norm_num
    have hθ : ∀ q ∈ O, κ q / 8 + η q ∈ Ioo (0 : ℝ) 1 := fun q hq => by
      obtain ⟨h1, h2⟩ := hη q hq
      rcases hκ q with e | e | e <;> rw [e] <;> constructor <;> linarith
    obtain ⟨g', A, B, hg', hG', hband', hout, hiff, hgi, hB, hbA, hAc, hval⟩ := hlev _ hθ
    have hn' : B * (4 : ℝ) ≤ B * (n + 1) := mul_le_mul_of_nonneg_left
      (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]) hB.le
    refine ⟨g', A, B, hg', hG', hband', hout, hiff, hgi, ?_, hB, by linarith, by linarith,
      fun q hq i hqc hi => ⟨?_, fun h => ?_⟩⟩
    · rintro u ⟨hu, huO⟩ v ⟨hv, hvO⟩ e
      obtain ⟨i, hi⟩ := hidx u ((hiff u).1 hu)
      obtain ⟨i', hi'⟩ := hidx v ((hiff v).1 hv)
      rw [hval u huO i ((hiff u).1 hu) hi, hval v hvO i' ((hiff v).1 hv) hi', add_right_inj,
        mul_right_inj' hB.ne'] at e
      obtain rfl : i = i' := by
        rcases lt_trichotomy i i' with h | h | h
        · have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
          linarith [(hθ u huO).2, (hθ v hvO).1]
        · exact h
        · have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast h
          linarith [(hθ v hvO).2, (hθ u huO).1]
      have e2 : η u = η v := by
        have h1 := hη u huO
        have h2 := hη v hvO
        rcases hκ u with e1 | e1 | e1 <;> rcases hκ v with e3 | e3 | e3 <;> rw [e1, e3] at e <;>
          linarith [h1.1, h1.2, h2.1, h2.2]
      refine hinj ⟨(hiff u).1 hu, huO⟩ ⟨(hiff v).1 hv, hvO⟩ ?_
      have e4 : (g u - b) / (c - b) = (g v - b) / (c - b) := by
        simp only [η] at e2; linarith
      rw [div_left_inj' (by linarith : c - b ≠ 0)] at e4
      linarith
    · rw [hval q hq i hqc hi]
      obtain ⟨h1, h2⟩ := hθ q hq
      constructor <;> nlinarith
    · rw [hval q hq 2 h.1 h.2.2]
      simp only [κ, dif_pos h]
      norm_num
  have hav : ∀ {g' : X → ℝ} {L : ℝ}, HandleCalculus.IsHeightBand n g' O b c →
      IsMorseFunction (𝓡 n) g' → IsGradientLike g' V →
      (∀ q, IsCriticalPoint (𝓡 n) g' q ↔ IsCriticalPoint (𝓡 n) g q) → b < L → ∀ S : Set X,
      (∀ q ∈ O, IsCriticalPoint (𝓡 n) g q → (L ≤ g' q ↔ q ∈ S)) →
      S ⊆ {q | q ∈ O ∧ IsCriticalPoint (𝓡 n) g q} →
      bandBelow φ g' O L = bandAvoiding φ O S := by
    intro g' L hb' hg' hG' hiff hL S hS hSs
    rw [bandBelow_eq hb' hg' hG' hF hL]
    congr 1
    ext q
    exact ⟨fun ⟨h1, h2, h3⟩ => (hS q h1 ((hiff q).1 h2)).1 h3,
      fun h => ⟨(hSs h).1, (hiff q).2 (hSs h).2, (hS q (hSs h).1 (hSs h).2).2 h⟩⟩
  have hCs : ∀ T, C T ⊆ {q | q ∈ O ∧ IsCriticalPoint (𝓡 n) g q} := fun T q hq => ⟨hq.1, hq.2.1⟩
  -- at a level among the two-handles one finds the part of those below it
  have hP : ∀ {g' : X → ℝ} {A B L : ℝ}, HandleCalculus.IsHeightBand n g' O b c →
      IsMorseFunction (𝓡 n) g' → IsGradientLike g' V →
      (∀ q, IsCriticalPoint (𝓡 n) g' q ↔ IsCriticalPoint (𝓡 n) g q) → 0 < B → b < A + B * 1 →
      A + B * 2 ≤ L → L ≤ A + B * 3 →
      (∀ q ∈ O, ∀ i, IsCriticalPoint (𝓡 n) g q → HasMorseIndex n g q i →
        g' q ∈ Ioo (A + B * i) (A + B * (i + 1))) →
      ∀ T : Finset J, (∀ q : J, L ≤ g' q.1 ↔ q ∉ T) → bandBelow φ g' O L = P T := by
    intro g' A B L hb' hg' hG' hiff hB hbA hL2 hL3 hval T hT
    refine hav hb' hg' hG' hiff (by linarith) (C T) (fun q hq hqc => ?_) (hCs T)
    obtain ⟨i, hi⟩ := hidx q hqc
    obtain ⟨h1, h2⟩ := hval q hq i hqc hi
    obtain ⟨hi1, hi3⟩ := h13 q hq i hqc hi
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · push_cast at h1 h2
      refine iff_of_false (by linarith : g' q < L).not_ge ?_
      rintro ⟨-, -, h | ⟨h, -⟩⟩
      · exact absurd (hi.unique h) (by norm_num)
      · exact absurd (hi.unique h.2.2) (by norm_num)
    · refine (hT ⟨q, hqc, hq, hi⟩).trans ⟨fun h => ⟨hq, hqc, Or.inr ⟨_, h⟩⟩, ?_⟩
      rintro ⟨-, -, h | ⟨_, h⟩⟩
      · exact absurd (hi.unique h) (by norm_num)
      · exact h
    · push_cast at h1 h2
      exact iff_of_true (by linarith) ⟨hq, hqc, Or.inl hi⟩
  have hP' : ∀ {g' : X → ℝ} {A B : ℝ}, HandleCalculus.IsHeightBand n g' O b c →
      IsMorseFunction (𝓡 n) g' → IsGradientLike g' V →
      (∀ q, IsCriticalPoint (𝓡 n) g' q ↔ IsCriticalPoint (𝓡 n) g q) → 0 < B → b < A + B * 1 →
      (∀ q ∈ O, ∀ i, IsCriticalPoint (𝓡 n) g q → HasMorseIndex n g q i →
        g' q ∈ Ioo (A + B * i) (A + B * (i + 1))) →
      bandBelow φ g' O (A + B * 2) = P ∅ ∧ bandBelow φ g' O (A + B * 3) = P Finset.univ := by
    intro g' A B hb' hg' hG' hiff hB hbA hval
    constructor <;> refine hP hb' hg' hG' hiff hB hbA (by linarith) (by linarith) hval _ fun q => ?_
    · exact iff_of_true (hval q.1 q.2.2.1 2 q.2.1 q.2.2.2).1.le (by simp)
    · refine iff_of_false ?_ (by simp)
      have := (hval q.1 q.2.2.1 2 q.2.1 q.2.2.2).2
      push_cast at this
      exact (this.trans_le (by linarith)).not_ge
  obtain ⟨g₀, A, B, hg₀, hG₀, hband₀, -, hiff₀, hgi₀, hinj₀, hB, hbA, hAc, hval₀⟩ :=
    horder ∅ none
  have hval₀' := fun q hq i hqc hi => (hval₀ q hq i hqc hi).1
  obtain ⟨e₂, e₃⟩ := hP' hband₀ hg₀ hG₀ hiff₀ hB hbA hval₀'
  have hU : bandBelow φ g₀ O c = bandAvoiding φ O ∅ :=
    hav hband₀ hg₀ hG₀ hiff₀ hbc ∅
      (fun q hq hqc => iff_of_false (hband₀.mem_Ioo q hq).2.not_ge (notMem_empty q))
      (empty_subset _)
  have hlow : bandBelow φ g₀ O (A + B * 1) = bandBelow φ g O s₀ := by
    rw [hav hband₀ hg₀ hG₀ hiff₀ hbA {q | q ∈ O ∧ IsCriticalPoint (𝓡 n) g q}
      (fun q hq hqc => by
        obtain ⟨i, hi⟩ := hidx q hqc
        refine iff_of_true ((le_trans ?_ (hval₀' q hq i hqc hi).1.le)) ⟨hq, hqc⟩
        have : (1 : ℝ) ≤ i := by exact_mod_cast (h13 q hq i hqc hi).1
        nlinarith) subset_rfl,
      hav hband hg hG (fun q => Iff.rfl) hbs₀ {q | q ∈ O ∧ IsCriticalPoint (𝓡 n) g q}
        (fun q hq hqc => iff_of_true (hs₀ q hq hqc).le ⟨hq, hqc⟩) subset_rfl]
  have hcross : ∀ (i : ℕ), 1 ≤ i → i ≤ 3 →
      ∀ h : bandBelow φ g₀ O (A + B * i) ⊆ bandBelow φ g₀ O (A + B * (i + 1)),
      (∀ k, k ≠ i → Surjective (inclusionHomologyMap K _ _ h k).hom) ∧
        ∀ k, k + 1 ≠ i → Injective (inclusionHomologyMap K _ _ h k).hom := fun i hi1 hi3 h => by
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    refine homology_of_crossings hband₀ hg₀ hG₀ hF K (by nlinarith) (by nlinarith) hinj₀
      (fun q hq hqc => ?_) (fun q hq hqc hqI => ?_) h
    all_goals obtain ⟨i', hi'⟩ := hidx q ((hiff₀ q).1 hqc)
    all_goals obtain ⟨h1, h2⟩ := hval₀' q hq i' ((hiff₀ q).1 hqc) hi'
    · constructor <;> intro e <;> rw [e] at h1 h2
      · have h3 : (i' : ℝ) < i := by nlinarith
        have h4 : (i : ℝ) < i' + 1 := by nlinarith
        norm_cast at h3 h4; omega
      · have h3 : (i' : ℝ) < i + 1 := by nlinarith
        have h4 : (i : ℝ) + 1 < i' + 1 := by nlinarith
        norm_cast at h3 h4; omega
    · have h3 : (i' : ℝ) < i + 1 := by nlinarith [hqI.2]
      have h4 : (i : ℝ) < i' + 1 := by nlinarith [hqI.1]
      obtain rfl : i' = i := by norm_cast at h3 h4; omega
      exact hgi₀ q i' ((hiff₀ q).1 hqc) hi'
  have htop₀ : (∀ q ∈ O, IsCriticalPoint (𝓡 n) g₀ q → g₀ q ≠ A + B * 3 ∧ g₀ q ≠ c) ∧
      ∀ q ∈ O, IsCriticalPoint (𝓡 n) g₀ q → g₀ q ∈ Ioo (A + B * 3) c →
        HasMorseIndex n g₀ q 3 := by
    refine ⟨fun q hq hqc => ⟨fun e => ?_, (hband₀.mem_Ioo q hq).2.ne⟩, fun q hq hqc hqI => ?_⟩
    all_goals obtain ⟨i, hi⟩ := hidx q ((hiff₀ q).1 hqc)
    all_goals obtain ⟨h1, h2⟩ := hval₀' q hq i ((hiff₀ q).1 hqc) hi
    · rw [e] at h1 h2
      have h3 : (i : ℝ) < 3 := by nlinarith
      have h4 : (3 : ℝ) < i + 1 := by nlinarith
      norm_cast at h3 h4; omega
    · have h4 : (3 : ℝ) < i + 1 := by nlinarith [hqI.1]
      obtain rfl : i = 3 := by
        have := (h13 q hq i ((hiff₀ q).1 hqc) hi).2
        norm_cast at h4; omega
      exact hgi₀ q 3 ((hiff₀ q).1 hqc) hi
  have hPmono : ∀ S T : Finset J, S ⊆ T → P S ⊆ P T := fun S T hST x hx =>
    ⟨hx.1, fun q hq => hx.2 q ⟨hq.1, hq.2.1, hq.2.2.imp_right fun ⟨h, hn⟩ => ⟨h, mt (@hST _) hn⟩⟩⟩
  have hPU : ∀ T, P T ⊆ bandAvoiding φ O ∅ := fun T x hx => ⟨hx.1, fun q hq => hq.elim⟩
  -- the choice of the two-handles
  obtain ⟨T, hT1, hT2⟩ := exists_handle_selection (K := K) (P := P) (U := bandAvoiding φ O ∅) hPU
    (fun T => by
      obtain ⟨g', A', B', hg', hG', hband', -, hiff', -, -, hB', hbA', -, hval'⟩ := horder T none
      rw [← hP (L := A' + B' * (2 + 1 / 2)) hband' hg' hG' hiff' hB' hbA' (by linarith)
        (by linarith) (fun q hq i hqc hi => (hval' q hq i hqc hi).1) T fun q => by
        rw [(hval' q.1 q.2.2.1 2 q.2.1 q.2.2.2).2 q.2, if_neg (by simp)]
        have hq := hη q.1 q.2.2.1
        by_cases h : q ∈ T
        · exact iff_of_false (by rw [if_pos h]; nlinarith [hq.1, hq.2]) (not_not.2 h)
        · exact iff_of_true (by rw [if_neg h]; nlinarith [hq.1, hq.2]) h]
      exact isOpen_bandBelow hband' hg' hF _)
    hPmono
    (fun S T x hx => ⟨hx.1.1, fun q hq => by
      rcases hq.2.2 with h | ⟨h, hn⟩
      · exact hx.1.2 q ⟨hq.1, hq.2.1, Or.inl h⟩
      · rcases not_and_or.1 (mt Finset.mem_inter.2 hn) with hn | hn
        · exact hx.1.2 q ⟨hq.1, hq.2.1, Or.inr ⟨h, hn⟩⟩
        · exact hx.2.2 q ⟨hq.1, hq.2.1, Or.inr ⟨h, hn⟩⟩⟩)
    (fun S T x hx => by
      by_contra hn
      rw [mem_union, not_or] at hn
      obtain ⟨q, hq, hl⟩ : ∃ q ∈ C S, Tendsto (fun t => φ t x) atBot (𝓝 q) := by
        by_contra! h
        exact hn.1 ⟨hx.1, h⟩
      obtain ⟨q', hq', hl'⟩ : ∃ q ∈ C T, Tendsto (fun t => φ t x) atBot (𝓝 q) := by
        by_contra! h
        exact hn.2 ⟨hx.1, h⟩
      obtain rfl := tendsto_nhds_unique hl hl'
      refine hx.2 q ⟨hq.1, hq.2.1, ?_⟩ hl
      rcases hq.2.2 with h | ⟨h, hnS⟩
      · exact Or.inl h
      rcases hq'.2.2 with h' | ⟨_, hnT⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h, Finset.notMem_union.2 ⟨hnS, hnT⟩⟩)
    (fun T j hj => by
      obtain ⟨g', A', B', hg', hG', hband', -, hiff', hgi', hinj', hB', hbA', -, hval'⟩ :=
        horder T (some j)
      have hv := fun q hq i hqc hi => (hval' q hq i hqc hi).1
      have hq2 := fun q : J => (hval' q.1 q.2.2.1 2 q.2.1 q.2.2.2).2 q.2
      have hη' := fun q : J => hη q.1 q.2.2.1
      have e₁ : bandBelow φ g' O (A' + B' * (2 + 3 / 8)) = P (T.erase j) :=
        hP hband' hg' hG' hiff' hB' hbA' (by linarith) (by linarith) hv _ fun q => by
          rw [hq2 q]
          by_cases h : q = j
          · exact iff_of_true (by rw [if_pos (by rw [h])]; nlinarith [hη' q |>.1]) (by simp [h])
          · rw [if_neg (by simpa using h)]
            by_cases hT : q ∈ T
            · exact iff_of_false (by rw [if_pos hT]; nlinarith [hη' q |>.2]) (by simp [h, hT])
            · exact iff_of_true (by rw [if_neg hT]; nlinarith [hη' q |>.1]) (by simp [hT])
      have e₂ : bandBelow φ g' O (A' + B' * (2 + 11 / 16)) = P T :=
        hP hband' hg' hG' hiff' hB' hbA' (by linarith) (by linarith) hv _ fun q => by
          rw [hq2 q]
          by_cases h : q = j
          · exact iff_of_false (by rw [if_pos (by rw [h])]; nlinarith [hη' q |>.2]) (by simp [h, hj])
          · rw [if_neg (by simpa using h)]
            by_cases hT : q ∈ T
            · exact iff_of_false (by rw [if_pos hT]; nlinarith [hη' q |>.2]) (not_not.2 hT)
            · exact iff_of_true (by rw [if_neg hT]; nlinarith [hη' q |>.1]) hT
      have hvj := hq2 j
      rw [if_pos rfl] at hvj
      have hstep := isHandleStep_bandBelow hband' hg' hG' hF K (a := A' + B' * (2 + 3 / 8))
        (a' := A' + B' * (2 + 11 / 16)) (by linarith) (by linarith) j.2.2.1 ((hiff' _).2 j.2.1)
        ⟨by rw [hvj]; nlinarith [hη' j |>.1], by rw [hvj]; nlinarith [hη' j |>.2]⟩
        (fun q hq hqc hqI => by
          obtain ⟨i, hi⟩ := hidx q ((hiff' q).1 hqc)
          obtain ⟨h1, h2⟩ := hv q hq i ((hiff' q).1 hqc) hi
          obtain rfl : i = 2 := by
            have h3 : (i : ℝ) < 3 := by nlinarith [hqI.2]
            have h4 : (1 : ℝ) < i := by nlinarith [hqI.1]
            norm_cast at h3 h4; omega
          let q' : J := ⟨q, (hiff' q).1 hqc, hq, hi⟩
          by_contra hne
          have hne' : q' ≠ j := fun e => hne (congrArg Subtype.val e)
          have hvq : g' q = _ := hq2 q'
          rw [if_neg (by simpa using hne')] at hvq
          by_cases hT : q' ∈ T
          · rw [if_pos hT] at hvq; nlinarith [hη' q' |>.2, hqI.1]
          · rw [if_neg hT] at hvq; nlinarith [hη' q' |>.1, hqI.2])
        (hgi' _ 2 j.2.1 j.2.2.2) (bandBelow_mono (by linarith))
      revert hstep
      generalize bandBelow_mono (φ := φ) (g := g') (O := O)
        (show A' + B' * (2 + 3 / 8) ≤ A' + B' * (2 + 11 / 16) by linarith) = h
      revert h
      rw [e₁, e₂]
      exact fun _ h => h)
    (by
      rw [← e₂]
      have h0 : Subsingleton
          ((singularChainComplexB K (bandBelow φ g₀ O (A + B * ((1 : ℕ) : ℝ)))).homology 2) := by
        rw [Nat.cast_one, hlow]
        exact (bijective_inclusion_bandBelow hband hg hG hF K s₀ 2).2.subsingleton
      have h' := ((hcross 1 le_rfl (by norm_num) (bandBelow_mono (by push_cast; linarith))).1
        2 (by norm_num)).subsingleton
      have e : A + B * (((1 : ℕ) : ℝ) + 1) = A + B * 2 := by norm_num
      exact e ▸ h')
    (by
      rw [← e₃]
      have hU1 : Subsingleton ((singularChainComplexB K (bandBelow φ g₀ O c)).homology 1) := by
        have he : {x | x ∈ O ∧ g₀ x < c} = O :=
          Set.ext fun x => ⟨And.left, fun h => ⟨h, (hband₀.mem_Ioo x h).2⟩⟩
        have : Subsingleton ((singularChainComplexB K {x | x ∈ O ∧ g₀ x < c}).homology 1) := by
          rw [he]; exact hH1
        exact (bijective_inclusion_bandBelow hband₀ hg₀ hG₀ hF K c 1).2.subsingleton
      exact ((homology_of_crossings hband₀ hg₀ hG₀ hF K (i := 3) (by linarith) (by linarith) hinj₀
        (htop₀).1 (htop₀).2 (bandBelow_mono (by linarith))).2 1 (by norm_num)).subsingleton)
    (by
      have h2 := (homology_of_crossings hband₀ hg₀ hG₀ hF K (i := 3) (s := A + B * 3) (s' := c)
        (by linarith) (by linarith) hinj₀ (htop₀).1 (htop₀).2
        (bandBelow_mono (by linarith))).1 2 (by norm_num)
      revert h2
      generalize bandBelow_mono (φ := φ) (g := g₀) (O := O)
        (show A + B * 3 ≤ c by linarith) = h
      revert h
      rw [e₃, hU]
      exact fun _ h => h)
  obtain ⟨g', A', B', hg', hG', hband', hout', hiff', hgi', hinj', hB', hbA', hAc', hval'⟩ :=
    horder T none
  have hv := fun q hq i hqc hi => (hval' q hq i hqc hi).1
  have hq2 := fun q : J => (hval' q.1 q.2.2.1 2 q.2.1 q.2.2.2).2 q.2
  refine ⟨g', A' + B' * (2 + 3 / 8), A' + B' * (2 + 5 / 8), hg', hband', hout', hinj',
    by linarith, by linarith, by linarith, fun L hLlu => ?_⟩
  obtain ⟨hL, hL'⟩ := hLlu
  have hsides : ∀ q : J, if q ∈ T then g' q.1 < L else L < g' q.1 := fun q => by
    have hv := hq2 q
    rw [if_neg (by simp)] at hv
    obtain ⟨h1, h2⟩ := hη q.1 q.2.2.1
    by_cases h : q ∈ T
    · rw [if_pos h] at hv ⊢; nlinarith
    · rw [if_neg h] at hv ⊢; nlinarith
  have eT : bandBelow φ g' O L = P T :=
    hP hband' hg' hG' hiff' hB' hbA' (by linarith) (by linarith) hv T fun q => by
      have := hsides q
      by_cases h : q ∈ T
      · rw [if_pos h] at this; exact iff_of_false this.not_ge (not_not.2 h)
      · rw [if_neg h] at this; exact iff_of_true this.le h
  have hsubL : {x | x ∈ O ∧ g' x < L} ⊆ bandBelow φ g' O L :=
    fun x hx => ⟨0, by simpa [hF.map_zero] using hx⟩
  have hPbij := fun k => bijective_inclusion_bandBelow hband' hg' hG' hF K L k
  have heO : {x | x ∈ O ∧ g' x < c} = O :=
    Set.ext fun x => ⟨And.left, fun h => ⟨h, (hband'.mem_Ioo x h).2⟩⟩
  have hUO : O ⊆ bandAvoiding φ O ∅ := fun x hx => ⟨⟨0, by rwa [hF.map_zero]⟩, fun q hq => hq.elim⟩
  have hcongr : ∀ {U S U' S' : Set X} (h : S ⊆ U) (h' : S' ⊆ U') (k : ℕ), U = U' → S = S' →
      Bijective (inclusionHomologyMap K U S h k).hom →
        Bijective (inclusionHomologyMap K U' S' h' k).hom := by
    rintro _ _ _ _ h h' k rfl rfl hb
    exact hb
  have hObij : Bijective (inclusionHomologyMap K (bandAvoiding φ O ∅) O hUO 2).hom := by
    have hU' : bandBelow φ g' O c = bandAvoiding φ O ∅ := hav hband' hg' hG' hiff' hbc ∅
      (fun q hq hqc => iff_of_false (hband'.mem_Ioo q hq).2.not_ge (notMem_empty q))
      (empty_subset _)
    exact hcongr _ _ 2 hU' heO (bijective_inclusion_bandBelow hband' hg' hG' hF K c 2)
  refine ⟨fun q hq hqc => ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hidx q ((hiff' q).1 hqc)
    refine ⟨i, hgi' q i ((hiff' q).1 hqc) hi, ?_⟩
    obtain ⟨h1, h2⟩ := hv q hq i ((hiff' q).1 hqc) hi
    obtain ⟨hi1, hi3⟩ := h13 q hq i ((hiff' q).1 hqc) hi
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · push_cast at h1 h2
      exact Or.inl ⟨by linarith, Or.inl rfl⟩
    · have := hsides ⟨q, (hiff' q).1 hqc, hq, hi⟩
      split_ifs at this
      exacts [Or.inl ⟨this, Or.inr rfl⟩, Or.inr ⟨this, Or.inl rfl⟩]
    · push_cast at h1 h2
      exact Or.inr ⟨by linarith, Or.inr rfl⟩
  · have : Subsingleton ((singularChainComplexB K (bandBelow φ g' O L)).homology 1) := by
      rw [eT]; exact hT1
    exact (hPbij 1).1.subsingleton
  · have hLU : bandBelow φ g' O L ⊆ bandAvoiding φ O ∅ := eT ▸ hPU T
    have h2 : Bijective (inclusionHomologyMap K _ _ hLU 2).hom := by
      revert hLU
      rw [eT]
      exact fun _ => hT2
    refine (hObij.of_comp_iff' _).1 ?_
    have e : (inclusionHomologyMap K _ _ hUO 2).hom ∘
        (inclusionHomologyMap K O {x | x ∈ O ∧ g' x < L} (fun _ hx => hx.1) 2).hom =
        (inclusionHomologyMap K _ _ hLU 2).hom ∘
          (inclusionHomologyMap K _ _ hsubL 2).hom := funext fun x => by
      exact (inclusionHomologyMap_inclusionHomologyMap K _ _ _ _).trans
        (inclusionHomologyMap_inclusionHomologyMap K _ _ _ _).symm
    rw [e]
    exact h2.comp (hPbij 2)

end FloerAnalysis

end
