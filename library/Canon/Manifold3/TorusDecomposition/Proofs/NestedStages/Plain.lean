import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Gaps

/-!
# All but boundedly many nested stages are plain

Each vertex of the mesh is in one stage less the next at most, and each side of a triangle has a
switch for one stage at most.  A stage with neither is plain.

## Main results

* `Canon.Chartwise.IsNestedStages.ncard_corner`: equal counts before partners at a corner.
* `Canon.Chartwise.IsNestedStages.gap_of_corner`, `isPlainStage`.
* `Canon.Chartwise.IsNestedStages.ncard_not_isPlainStage_le`: a bound in terms of the mesh alone.
-/

open Set Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise.IsNestedStages

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {n j i k : ℕ} {p q r a b a' b' : E}

omit [DecidableEq E] in
/-- A vertex is in at most one stage less the next. -/
theorem not_vertex_mem (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) {v : E}
    (hv : {v} ∈ K.faces) (hk : k < n) (hjk : j < k) (hjv : h (j + 1) (φ v) ≤ 0)
    (hkv : 0 ≤ h k (φ v)) : False :=
  (hm.isTransverseTo (j + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).apply_vertex_ne_zero hv
    (le_antisymm hjv (hc.subset_of_le (Nat.succ_le_of_lt hjk) hk.le hkv))

variable [FiniteDimensional ℝ E]

/-- Partners on the two sides at a vertex have as many points of each edge before them. -/
theorem ncard_corner (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hi : i ∈ Finset.Icc 1 n)
    (hk : k ∈ Finset.Icc 1 n) (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a ∈ segment ℝ p q) (ha' : a' ∈ segment ℝ p r)
    (haa : ArePartners (fun i => h i ∘ φ) i {p, q, r} a a') :
    {z ∈ segment ℝ p a | h k (φ z) = 0}.ncard = {z ∈ segment ℝ p a' | h k (φ z) = 0}.ncard := by
  obtain ⟨f, hf, hd, hNf, hzero, hpart⟩ := hc.exists_pair hm hN hi hk
  have hset : ∀ x : E, {z ∈ segment ℝ p x | f z = 0 ∧ h k (φ z) = 0} =
      {z ∈ segment ℝ p x | h k (φ z) = 0} := fun x => ext fun z =>
    and_congr_right fun _ => and_iff_right_of_imp fun h' => (hzero z).2 (.inr h')
  rw [← hset a, ← hset a']
  exact KneserMilnor.ncard_corner hf hd hNf
    (fun x y hxy hx => ((hpart k (.inr rfl) _ hs x y hx).1 hxy).eq_zero.2) hs hpq hpr hqr ha ha'
    ((hpart i (.inl rfl) _ hs a a' haa.eq_zero.1).2 haa)

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Partners for the stage `j` or the next are partners for minus their product. -/
private lemma arePartners_gap (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hj : j < n)
    (hi : i = j ∨ i = j + 1) {s : Finset E} (hs : s ∈ K.faces) (ha : h i (φ a) = 0) :
    ArePartners (fun _ x => -(h j (φ x) * h (j + 1) (φ x))) 1 s a b ↔
      ArePartners (fun m => h m ∘ φ) i s a b := by
  rcases hi with rfl | rfl
  · exact hc.arePartners_neg_mul_iff hm (by omega) hj.le hj hs ha
  · simp only [mul_comm (h j (φ _))]
    exact hc.arePartners_neg_mul_iff hm (by omega) hj hj.le hs ha

/-- A gap whose ends have partners of which the later is on the side at `p` leads to a gap on
that side. -/
theorem gap_of_corner (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hs : {p, q, r} ∈ K.faces) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hg : IsStageGap K (fun i => h i ∘ φ) j a b) (ha : a ∈ segment ℝ p q) (hb : b ∈ segment ℝ p q)
    (hab : a ∈ segment ℝ p b) (hi : i = j ∨ i = j + 1) (hk : k = j ∨ k = j + 1)
    (haa : ArePartners (fun i => h i ∘ φ) i {p, q, r} a a')
    (hbb : ArePartners (fun i => h i ∘ φ) k {p, q, r} b b')
    (hb' : b' ∈ segment ℝ p r) : IsStageGap K (fun i => h i ∘ φ) j a' b' := by
  have h1 : j ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hj₀, hj.le⟩
  have h2 : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, hj⟩
  exact (hc.isStageGap_iff hj).2 (KneserMilnor.gap_of_corner
    (hc.isTransverseTo_neg_mul hm (by omega) h1 h2) (hc.isSmoothNear_neg_mul hm hj.le hj)
    (hc.hasNormalTrace_neg_mul hm hN (by omega) h1 h2) hs hpq hpr hqr
    ((hc.isStageGap_iff hj).1 hg) ha hb hab
    ((hc.arePartners_gap hm hj hi hs haa.eq_zero.1).2 haa)
    ((hc.arePartners_gap hm hj hk hs hbb.eq_zero.1).2 hbb) hb')

/-- The stage is plain when it holds no vertex and has no switch. -/
theorem isPlainStage (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hv : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0))
    (hsw : ∀ s ∈ K.faces, ∀ p q, ¬ IsSwitch K (fun i => h i ∘ φ) j s p q) :
    IsPlainStage K (fun i => h i ∘ φ) j := by
  refine ⟨hv, fun s hs hs3 a b hg i k a' b' hi hk haa hbb => ?_⟩
  have h1 : j ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨hj₀, hj.le⟩
  have h2 : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, hj⟩
  rcases KneserMilnor.isGap_or_isSwitch (hc.isTransverseTo_neg_mul hm (by omega) h1 h2)
    (hc.isSmoothNear_neg_mul hm hj.le hj) (hc.hasNormalTrace_neg_mul hm hN (by omega) h1 h2) hs hs3
    ((hc.isStageGap_iff hj).1 hg) ((hc.arePartners_gap hm hj hi hs haa.eq_zero.1).2 haa)
    ((hc.arePartners_gap hm hj hk hs hbb.eq_zero.1).2 hbb) with h' |
    ⟨p, -, q, -, c, d, -, hpq, r, c', d', hpr, hqr, rfl, hgap, hc₁, hd, hcd, hcc, hdd, hc', hd'⟩
  · exact (hc.isStageGap_iff hj).2 h'
  have hgap' := (hc.isStageGap_iff hj).2 hgap
  obtain ⟨l, hl, hl0⟩ : ∃ l, (l = j ∨ l = j + 1) ∧ h l (φ c) = 0 :=
    hgap'.2.2.1.elim (fun h0 => ⟨j, .inl rfl, h0⟩) fun h0 => ⟨j + 1, .inr rfl, h0⟩
  obtain ⟨l', hl', hl0'⟩ : ∃ l, (l = j ∨ l = j + 1) ∧ h l (φ d) = 0 :=
    hgap'.2.2.2.1.elim (fun h0 => ⟨j, .inl rfl, h0⟩) fun h0 => ⟨j + 1, .inr rfl, h0⟩
  exact absurd ⟨hpq, r, c, d, l, l', c', d', hpr, hqr, rfl, hgap', hl, hl', hc₁, hd, hcd,
    (hc.arePartners_gap hm hj hl hs hl0).1 hcc, (hc.arePartners_gap hm hj hl' hs hl0').1 hdd,
    hc', hd'⟩ (hsw _ hs p q)

/-- A switch on a side of a triangle belongs to one stage. -/
theorem not_lt_stage (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) {s : Finset E} (hs : s ∈ K.faces) (hj₀ : 1 ≤ j)
    (hjk : j < k) (hk : k < n) (hsj : IsSwitch K (fun i => h i ∘ φ) j s p q)
    (hsk : IsSwitch K (fun i => h i ∘ φ) k s p q) : False := by
  obtain ⟨hpq, r, a, b, i₁, k₁, a', b', hpr, hqr, rfl, hg, hi₁, hk₁, ha, hb, hab, haa, hbb, ha',
    hb'⟩ := hsj
  obtain ⟨-, r', c, d, i₂, k₂, c', d', hpr', hqr', heq, hg', hi₂, hk₂, hc₁, hd, hcd, hcc, hdd,
    hc', hd'⟩ := hsk
  obtain rfl : r = r' := by
    have h1 : r ∈ ({p, q, r'} : Finset E) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1 | h1
    exacts [absurd h1.symm hpr, absurd h1.symm hqr, h1]
  have hI : ∀ {l m : ℕ}, (m = l ∨ m = l + 1) → 1 ≤ l → l < n → m ∈ Finset.Icc 1 n :=
    fun hm' hl₀ hln => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hkey : ∀ {m m' : ℕ}, m ∈ Finset.Icc 1 n → m' ∈ Finset.Icc 1 n → ∀ {x y x' y' : E},
      x ∈ segment ℝ p q → y ∈ segment ℝ p q →
      ArePartners (fun i => h i ∘ φ) m {p, q, r} x x' →
      ArePartners (fun i => h i ∘ φ) m' {p, q, r} y y' → x' ∈ segment ℝ p r →
      y' ∈ segment ℝ q r → y ∉ segment ℝ p x := by
    intro m m' hm₁ hm₂ x y x' y' hx hy hxx hyy hx' hy'
    obtain ⟨f, hf, hd, hNf, -, hpart⟩ := hc.exists_pair hm hN hm₁ hm₂
    exact KneserMilnor.notMem_segment_of_corners hf hd hNf hs hpq hpr hqr hx hy
      ((hpart m (.inl rfl) _ hs x x' hxx.eq_zero.1).2 hxx)
      ((hpart m' (.inr rfl) _ hs y y' hyy.eq_zero.1).2 hyy) hx' hy'
  have had := hkey (hI hi₁ hj₀ (hjk.trans hk)) (hI hk₂ (by omega) hk) ha hd haa hdd ha' hd'
  have hcb := hkey (hI hi₂ (by omega) hk) (hI hk₁ hj₀ (hjk.trans hk)) hc₁ hb hcc hbb hc' hb'
  obtain ⟨ta, hta, rfl⟩ := exists_lineMap_eq ha
  obtain ⟨tb, htb, rfl⟩ := exists_lineMap_eq hb
  obtain ⟨tc, htc, rfl⟩ := exists_lineMap_eq hc₁
  obtain ⟨td, htd, rfl⟩ := exists_lineMap_eq hd
  rw [lineMap_mem_segment_iff hpq hta.1 htb.1] at hab
  rw [lineMap_mem_segment_iff hpq htc.1 htd.1] at hcd
  rw [lineMap_mem_segment_iff hpq htd.1 hta.1, not_le] at had
  rw [lineMap_mem_segment_iff hpq htb.1 htc.1, not_le] at hcb
  have hab₁ : ta < tb := hab.lt_of_ne fun e => hg.2.1 (by rw [e])
  have hcd₁ : tc < td := hcd.lt_of_ne fun e => hg'.2.1 (by rw [e])
  obtain ⟨u, hu₁, hu₂⟩ := exists_between
    (show max ta tc < min tb td from max_lt (lt_min hab₁ had) (lt_min hcb hcd₁))
  obtain ⟨-, hneg⟩ := hg.2.2.2.2 (AffineMap.lineMap p q u) (openSegment_lineMap p q hab₁ ▸
    mem_image_of_mem _ ⟨(le_max_left _ _).trans_lt hu₁, hu₂.trans_le (min_le_left _ _)⟩)
  obtain ⟨hpos, -⟩ := hg'.2.2.2.2 (AffineMap.lineMap p q u) (openSegment_lineMap p q hcd₁ ▸
    mem_image_of_mem _ ⟨(le_max_right _ _).trans_lt hu₁, hu₂.trans_le (min_le_right _ _)⟩)
  exact (show 0 ≤ h (j + 1) (φ (AffineMap.lineMap p q u)) from
    hc.subset_of_le (Nat.succ_le_of_lt hjk) hk.le hpos.le).not_gt hneg

/-- All but a number of stages that the mesh bounds are plain: as many as it has vertices and
triples of a face and two of its vertices. -/
theorem ncard_not_isPlainStage_le (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hN : HasNormalTraces K (fun i => h i ∘ φ) n) :
    {j | 1 ≤ j ∧ j < n ∧ ¬ IsPlainStage K (fun i => h i ∘ φ) j}.ncard ≤
      {v | {v} ∈ K.faces}.ncard +
        (K.faces ×ˢ ({v | {v} ∈ K.faces} ×ˢ {v | {v} ∈ K.faces})).ncard := by
  set V := {v : E | {v} ∈ K.faces}
  have hV : V.Finite := hm.finite.preimage Finset.singleton_injective.injOn
  set A := {j | ∃ v ∈ V, j < n ∧ 1 ≤ j ∧ 0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0}
  set B := {j | ∃ x ∈ K.faces ×ˢ (V ×ˢ V), j < n ∧ 1 ≤ j ∧
    IsSwitch K (fun i => h i ∘ φ) j x.1 x.2.1 x.2.2}
  have hsub : {j | 1 ≤ j ∧ j < n ∧ ¬ IsPlainStage K (fun i => h i ∘ φ) j} ⊆ A ∪ B := by
    rintro j ⟨hj₀, hj, hno⟩
    by_contra hAB
    refine hno (hc.isPlainStage hm hN hj₀ hj (fun v hv hv' => hAB (.inl ⟨v, hv, hj, hj₀, hv'⟩))
      fun s hs p q hsw => hAB (.inr ?_))
    obtain ⟨-, r, -, -, -, -, -, -, -, -, hseq, -⟩ := id hsw
    have hmem : ∀ z ∈ s, z ∈ V := fun z hz =>
      K.down_closed hs (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty _)
    exact ⟨(s, p, q), ⟨hs, hmem p (hseq ▸ by simp), hmem q (hseq ▸ by simp)⟩, hj, hj₀, hsw⟩
  have hfin : ∀ {C : Set ℕ}, (∀ j ∈ C, j < n) → C.Finite := fun hC =>
    (finite_Iio n).subset fun j hj => hC j hj
  have hA : A.Finite := hfin (by rintro j ⟨_, _, hj, _⟩; exact hj)
  have hB : B.Finite := hfin (by rintro j ⟨_, _, hj, _⟩; exact hj)
  refine ((ncard_le_ncard hsub (hA.union hB)).trans (ncard_union_le A B)).trans
    (Nat.add_le_add ?_ ?_)
  · choose! code hcode using fun j (hj : j ∈ A) => hj
    refine ncard_le_ncard_of_injOn code (fun j hj => (hcode j hj).1) (fun j hj l hl he => ?_) hV
    obtain ⟨hv, hjn, -, hjv, hjv'⟩ := hcode j hj
    obtain ⟨-, hln, -, hlv, hlv'⟩ := hcode l hl
    rw [← he] at hlv hlv'
    rcases lt_trichotomy j l with h' | h' | h'
    exacts [(hc.not_vertex_mem hm hv hln h' hjv' hlv).elim, h',
      (hc.not_vertex_mem hm hv hjn h' hlv' hjv).elim]
  · choose! code hcode using fun j (hj : j ∈ B) => hj
    refine ncard_le_ncard_of_injOn code (fun j hj => (hcode j hj).1) (fun j hj l hl he => ?_)
      (hm.finite.prod (hV.prod hV))
    obtain ⟨hx, hjn, hj₀, hjs⟩ := hcode j hj
    obtain ⟨-, hln, hl₀, hls⟩ := hcode l hl
    rw [← he] at hls
    rcases lt_trichotomy j l with h' | h' | h'
    exacts [(hc.not_lt_stage hm hN hx.1 hj₀ h' hln hjs hls).elim, h',
      (hc.not_lt_stage hm hN hx.1 hl₀ h' hjn hls hjs).elim]

end Canon.Chartwise.IsNestedStages
