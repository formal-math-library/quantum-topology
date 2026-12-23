import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ChainPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingExists

/-!
# Surgery on a chain is a rational surgery

A chain in the solid torus with framings `c₁, c₂, …` fills to a solid torus whose meridian has
slope the first column `(P, Q)` of the matrix of the chain, `P / Q = c₁ - 1 / (c₂ - ⋯)`; every
coprime pair is, up to sign, the column of a chain whose coefficients after the first are at
least two.

## Main results

* `Canon.chainMatrix_cons_col`, `Canon.isCoprime_chainMatrix`
* `Canon.fillsToSlope_chainTubes`: iterated slam-dunks;
* `Canon.exists_chainMatrix_col`: the continued fraction.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The column of a chain from that of the chain after its first member. -/
theorem chainMatrix_cons_col (c : ℤ) (l : List ℤ) :
    chainMatrix (c :: l) 0 0 = c * chainMatrix l 0 0 - chainMatrix l 1 0 ∧
      chainMatrix (c :: l) 1 0 = chainMatrix l 0 0 := by
  simp [chainMatrix, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- The column of the empty chain is `(1, 0)`. -/
theorem chainMatrix_nil_col : chainMatrix [] 0 0 = 1 ∧ chainMatrix [] 1 0 = 0 := by
  simp [chainMatrix]

/-- The two entries of the column of a chain are coprime. -/
theorem isCoprime_chainMatrix (l : List ℤ) :
    IsCoprime (chainMatrix l 0 0) (chainMatrix l 1 0) := by
  induction l with
  | nil =>
    rw [chainMatrix_nil_col.1, chainMatrix_nil_col.2]
    exact isCoprime_one_left
  | cons c l ih =>
    rw [(chainMatrix_cons_col c l).1, (chainMatrix_cons_col c l).2]
    obtain ⟨a, b, h⟩ := ih
    exact ⟨-b, a + b * c, by linear_combination h⟩

/-- Equal pairs give equal slopes. -/
theorem Slope.ofCoprime_congr {a b a' b' : ℤ} (ha : a = a') (hb : b = b') (h : IsCoprime a b) :
    Slope.ofCoprime a b h = Slope.ofCoprime a' b' (ha ▸ hb ▸ h) := by
  subst ha hb; rfl

/-- The boundary tori of a family of tubes are together embedded. -/
theorem isEmbedding_sigma_boundaryTorus {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X]
    [T2Space X] {T : ι → SolidTorus → X} (hT : IsTubeFamily T) :
    IsEmbedding fun x : (_ : ι) × Torus => hT.boundaryTorus x.1 x.2 := by
  refine (Continuous.isClosedEmbedding (continuous_sigma fun i =>
    (((hT.isTube i).isEmbedding.continuous.comp
      SolidTorus.continuous_boundaryMap).subtype_mk _)) ?_).isEmbedding
  rintro ⟨i, t⟩ ⟨k, t'⟩ e
  have e' : T i (SolidTorus.boundaryMap t) = T k (SolidTorus.boundaryMap t') :=
    congrArg Subtype.val e
  obtain rfl : i = k := by
    by_contra hne
    exact disjoint_left.1 (hT.disjoint hne) ⟨_, rfl⟩ ⟨_, e'.symm⟩
  exact congrArg (Sigma.mk i)
    (SolidTorus.boundaryMap_injective ((hT.isTube i).isEmbedding.injective e'))

/-- Surgery along the longitudes of the turned tubes of a chain gives a solid torus whose meridian
has the column of the chain as slope. -/
theorem fillsToSlope_chainTubes (l : List ℤ) :
    FillsToSlope (isTubeFamily_chainTubes l)
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right)
      (Slope.ofCoprime _ _ (isCoprime_chainMatrix l)) := by
  induction l with
  | nil =>
    have he : tubeExterior (chainTubes []) = univ := eq_univ_of_forall fun q hq => by
      obtain ⟨k, -⟩ := mem_iUnion.1 hq
      exact k.elim0
    refine ⟨Subtype.val, fun k => k.elim0, Homeomorph.refl Torus, ?_, ?_, fun k => k.elim0,
      fun x q hq => by simpa using hq⟩
    · refine ⟨fun k => k.elim0, ?_, fun k => k.elim0, fun k => k.elim0, ?_, fun k => k.elim0,
        fun k => k.elim0, fun k => k.elim0⟩
      · exact IsClosed.isClosedEmbedding_subtypeVal (he ▸ isClosed_univ)
      · rw [Subtype.range_coe, he, univ_union]
    · rw [Slope.ofCoprime_congr chainMatrix_nil_col.1 chainMatrix_nil_col.2]
      exact Slope.ofCoprime_isRepresentedBy _ (by simp [meridian_eq_range_torusCurve])
  | cons c l ih =>
    set T := chainTubes (c :: l)
    have hT : IsTubeFamily T := isTubeFamily_chainTubes (c :: l)
    have : CompactSpace (tubeExterior T) :=
      isCompact_iff_compactSpace.1 hT.isClosed_tubeExterior.isCompact
    obtain ⟨N, tN, hN, -, j, h, hf⟩ := exists_isDehnFilling_family
      (isEmbedding_sigma_boundaryTorus hT) (p := fun _ => 0) (q := fun _ => 1)
      fun _ => isCoprime_one_right
    let em : Fin l.length ↪ Fin (c :: l).length := Fin.succEmb l.length
    have hout' : ∀ i ∉ range em, i = ⟨0, Nat.succ_pos _⟩ := by
      rintro ⟨i, hi⟩ hni
      rcases i with _ | i
      · rfl
      · exact absurd ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩ hni
    have hin : ∀ k, T (em k) = closedMeridianTube ∘ chainTubes l k := fun k =>
      chainTubes_cons_succ c l k
    have hout : ∀ i ∉ range em, Disjoint (range (T i)) (range closedMeridianTube) := by
      intro i hi
      rw [hout' i hi, disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, e⟩
      have h1 := three_eighths_le_norm_closedMeridianTube q
      rw [e] at h1
      change 3 / 8 ≤ ‖((closedChainTube 0 (solidTwist c p)).2 : ℂ)‖ at h1
      linarith [norm_closedChainTube_zero_le (solidTwist c p)]
    obtain ⟨j', h', hf', hjj⟩ := hf.exists_replace isTube_closedMeridianTube hin hout ih
    let zero : {i // i ∉ range em} := ⟨⟨0, Nat.succ_pos _⟩, fun ⟨k, hk⟩ =>
      Nat.succ_ne_zero _ (congrArg Fin.val hk)⟩
    have : Unique {i // i ∉ range em} :=
      ⟨⟨zero⟩, fun i => Subtype.ext (hout' i.1 i.2)⟩
    have hcop : IsCoprime (c * chainMatrix l 0 0 - chainMatrix l 1 0) (chainMatrix l 0 0) := by
      simpa [(chainMatrix_cons_col c l).1, (chainMatrix_cons_col c l).2] using
        isCoprime_chainMatrix (c :: l)
    obtain ⟨jp, hp, A, hg, hA, -, hbd⟩ := fillsToSlope_corePair c _ _ (isCoprime_chainMatrix l)
      hcop (isTubeFamily_replaceTubes hT isTube_closedMeridianTube hout) rfl
      (fun i => show T i.1 = _ by rw [hout' i.1 i.2]; rfl)
      (t := fun o => o.elim (Slope.ofCoprime _ _ (isCoprime_chainMatrix l))
        fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) rfl fun _ => rfl
    obtain ⟨G, hG⟩ := hf'.exists_homeomorph hg
    refine ⟨G ∘ j, fun i => G ∘ h i, A, hf.map_homeomorph G, ?_,
      fun k => range_subset_iff.2 (chainTubes_mem_openPart _ k), fun x q hq => ?_⟩
    · rw [Slope.ofCoprime_congr (chainMatrix_cons_col c l).1 (chainMatrix_cons_col c l).2]
      exact hA
    · have hq' : (q : SolidTorus) ∈ tubeExterior (replaceTubes T closedMeridianTube em) := by
        rw [hq]
        simp only [tubeExterior, mem_compl_iff, mem_iUnion, not_exists]
        rintro o ⟨p, -, e⟩
        refine SolidTorus.boundaryMap_notMem_openPart (A x) (e ▸ ?_)
        rcases o with _ | i
        exacts [closedMeridianTube_mem_openPart p, chainTubes_mem_openPart _ _ p]
      show G (j q) = _
      rw [← hbd x ⟨q, hq'⟩ hq, ← hG, hjj ⟨q, hq'⟩ q.2]

/-- The continued fraction of `q / r` for `0 ≤ r < q`: all its coefficients are at least two. -/
theorem exists_chainMatrix_col_of_lt {q r : ℤ} (h : IsCoprime q r) (hr : 0 ≤ r) (hrq : r < q) :
    ∃ l : List ℤ, chainMatrix l 0 0 = q ∧ chainMatrix l 1 0 = r ∧ (∀ c ∈ l, 2 ≤ c) ∧
      ∀ t, t <:+ l → 0 < chainMatrix t 0 0 := by
  induction hn : r.toNat using Nat.strong_induction_on generalizing q r with
  | _ n ih =>
    rcases hr.eq_or_lt with rfl | hpos
    · obtain rfl : q = 1 := by
        rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with hu | hu <;> omega
      refine ⟨[], chainMatrix_nil_col.1, chainMatrix_nil_col.2, by simp, fun t ht => ?_⟩
      rw [List.suffix_nil.1 ht, chainMatrix_nil_col.1]
      exact one_pos
    · set r' := (-q) % r with hr'
      set c := -((-q) / r) with hc
      have hdiv : c * r = q + r' := by
        have := Int.emod_def (-q) r
        rw [hr', hc]
        linear_combination -this
      have h0 : 0 ≤ r' := Int.emod_nonneg _ hpos.ne'
      have h1 : r' < r := Int.emod_lt_of_pos _ hpos
      have hcop : IsCoprime r r' := by
        obtain ⟨a, b, hab⟩ := h
        exact ⟨b + a * c, -a, by linear_combination hab + a * hdiv⟩
      obtain ⟨l, hl0, hl1, hl2, hl3⟩ := ih r'.toNat (by omega) hcop h0 h1 rfl
      obtain ⟨he0, he1⟩ := chainMatrix_cons_col c l
      rw [hl0, hl1] at he0
      refine ⟨c :: l, by rw [he0]; linarith, he1.trans hl0, ?_, fun t ht => ?_⟩
      · rintro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · by_contra hlt
          nlinarith [show c ≤ 1 by omega]
        · exact hl2 b hb
      · rcases List.suffix_cons_iff.1 ht with rfl | ht
        · rw [he0]; linarith
        · exact hl3 t ht

/-- Every coprime pair with `p` positive is, up to sign, the column of a chain whose coefficients
after the first are at least two and whose tails have nonzero numerators. -/
theorem exists_chainMatrix_col {p q : ℤ} (hp : 0 < p) (h : IsCoprime p q) :
    ∃ l : List ℤ, (chainMatrix l 0 0 = p ∧ chainMatrix l 1 0 = q ∨
        chainMatrix l 0 0 = -p ∧ chainMatrix l 1 0 = -q) ∧
      (q ≠ 0 → l ≠ []) ∧ (∀ c ∈ l.tail, 2 ≤ c) ∧
      ∀ t, t <:+ l → chainMatrix t 0 0 ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · obtain rfl : p = 1 := by
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with hu | hu <;> omega
    refine ⟨[], .inl ⟨chainMatrix_nil_col.1, chainMatrix_nil_col.2⟩, by simp, by simp,
      fun t ht => ?_⟩
    rw [List.suffix_nil.1 ht, chainMatrix_nil_col.1]
    exact one_ne_zero
  obtain ⟨s, hs, hsq⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 < s * q := by
    rcases hq.lt_or_gt with hq | hq
    exacts [⟨-1, .inr rfl, by omega⟩, ⟨1, .inl rfl, by omega⟩]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
  set r := (-(s * p)) % (s * q) with hr
  set c := -((-(s * p)) / (s * q)) with hc
  have hdiv : c * (s * q) = s * p + r := by
    have := Int.emod_def (-(s * p)) (s * q)
    rw [hr, hc]
    linear_combination -this
  have hcop : IsCoprime (s * q) r := by
    obtain ⟨a, b, hab⟩ := h
    exact ⟨b * s + a * s * c, -(a * s),
      by linear_combination hab + a * s * hdiv + (a * p + b * q) * hs2⟩
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ :=
    exists_chainMatrix_col_of_lt hcop (Int.emod_nonneg _ hsq.ne') (Int.emod_lt_of_pos _ hsq)
  obtain ⟨he0, he1⟩ := chainMatrix_cons_col c l
  rw [hl0, hl1] at he0
  have he0' : chainMatrix (c :: l) 0 0 = s * p := by rw [he0]; linarith
  refine ⟨c :: l, ?_, by simp, hl2, fun t ht => ?_⟩
  · rcases hs with rfl | rfl
    · exact .inl ⟨by simpa using he0', by simpa using he1.trans hl0⟩
    · exact .inr ⟨by simpa using he0', by simpa using he1.trans hl0⟩
  · rcases List.suffix_cons_iff.1 ht with rfl | ht
    · rw [he0']
      exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hp.ne'
    · exact (hl3 t ht).ne'

end Canon

end
