/-
The index of a compact zero set of three coordinates in an oriented three-manifold.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularHomology.ChainIndex
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# The index of a compact zero set

Let `c = (U, f)` be a chart with values in `ℝ³` on an oriented three-manifold whose zero set `Z`
is compact and lies in the interior.  A chain which represents the orientation along `Z` has one
index at `Z`, whatever the chain: the *index* of `c`, the local degree of `f` at `Z`.  It does not
change when the chart moves in a family with compact zero set.

## Main definitions

* `AlgebraicTopology.ZeroSetChart.orientedIndex`: the index.

## Main results

* `AlgebraicTopology.ZeroSetChart.orientedIndex_eq_chainIndex`: any chain along `Z` computes it.
* `AlgebraicTopology.ZeroSetChart.orientedIndex_eq_zero`: it is zero without zeros.
* `AlgebraicTopology.ZeroSetChart.orientedIndex_eq_of_subset`: excision.
* `AlgebraicTopology.ZeroSetChart.orientedIndex_eq_of_family`: homotopy invariance.
* `AlgebraicTopology.ZeroSetChart.orientedIndex_eq_add`: additivity over disjoint pieces.
-/

open CategoryTheory Module Set Filter
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

/-- The identity pushes every chain to itself. -/
private theorem push_id {X : Type*} [TopologicalSpace X] (n : ℕ) (P : singularChain X n) :
    singularChainPush n (ContinuousMap.id X) P = P := by
  rw [singularChainPush, Finsupp.lmapDomain_apply,
    show singularSimplexMap n (ContinuousMap.id X) = id from
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]

namespace ZeroSetChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)

/-- The zero set of the chart is compact and lies in the interior of the manifold. -/
def HasCompactZeroSet (I : ModelWithCorners ℝ E H) (c : ZeroSetChart M (Fin 3 → ℝ)) : Prop :=
  IsCompact c.zeroSet ∧ ∀ x ∈ c.zeroSet, I.IsInteriorPoint x

open Classical in
/-- The index of a chart with compact zero set in the interior: the index of a chain which
represents the orientation along the zero set. -/
def orientedIndex (c : ZeroSetChart M (Fin 3 → ℝ)) : ℤ :=
  if h : HasCompactZeroSet I c then
    c.chainIndex (Manifold.exists_forall_isLocalCycleAt o hE h.1 h.2).choose
  else 0

variable {c : ZeroSetChart M (Fin 3 → ℝ)}

/-- Every chain which represents the orientation along the zero set computes the index. -/
theorem orientedIndex_eq_chainIndex (h : HasCompactZeroSet I c) {z : singularChain M 3}
    (hz : singularChainBoundary M 3 z ∈ singularChainsIn M c.zeroSetᶜ 2)
    (hl : ∀ x ∈ c.zeroSet, Manifold.IsLocalCycleAt o z x) :
    c.orientedIndex hE o = c.chainIndex z := by
  obtain ⟨hz₀, hl₀⟩ := (Manifold.exists_forall_isLocalCycleAt o hE h.1 h.2).choose_spec
  rw [orientedIndex, dif_pos h]
  set z₀ := (Manifold.exists_forall_isLocalCycleAt o hE h.1 h.2).choose with hz₀def
  refine c.chainIndex_eq_of_homologousRel hz₀ ?_
  have hb : singularChainBoundary M 3 (z₀ - z) ∈ singularChainsIn M c.zeroSetᶜ (3 - 1) := by
    rw [map_sub]
    exact Submodule.sub_mem _ hz₀ hz
  have hzero := (Manifold.isLocallyDetected_of_isInteriorPoint (I := I) hE h.1 h.2).2 (z₀ - z) hb
    fun x hx => by
      have h1 := ((hl₀ x hx).homologousRel hE (h.2 x hx) (hl x hx)).add
        (HomologousRel.refl _ (-z))
      rwa [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (HomologousRel.of_sub (c := z) hzero).symm

/-- A chart without zeros has index zero. -/
theorem orientedIndex_eq_zero (h : c.zeroSet = ∅) : c.orientedIndex hE o = 0 := by
  rw [c.orientedIndex_eq_chainIndex hE o (z := 0)
    ⟨h ▸ isCompact_empty, fun x hx => absurd (h ▸ hx) (notMem_empty x)⟩
    (by rw [map_zero]; exact Submodule.zero_mem _)
    fun x hx => absurd (h ▸ hx) (notMem_empty x)]
  exact c.chainIndex_zero

/-- **Excision.**  A chart on a smaller neighbourhood of the zero set, with the same map, has the
same index. -/
theorem orientedIndex_eq_of_subset (h : HasCompactZeroSet I c)
    (c' : ZeroSetChart M (Fin 3 → ℝ)) (hU : c'.nhd ⊆ c.nhd)
    (hf : ∀ y : c'.nhd, c'.toMap y = c.toMap ⟨y, hU y.2⟩) (hZ : c.zeroSet ⊆ c'.nhd) :
    c'.orientedIndex hE o = c.orientedIndex hE o := by
  have hzero : c'.zeroSet = c.zeroSet := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · have hx' := c'.zeroSet_subset hx
      exact (c.mem_zeroSet_iff (hU hx')).2
        ((hf ⟨x, hx'⟩).symm.trans ((c'.mem_zeroSet_iff hx').1 hx))
    · exact (c'.mem_zeroSet_iff (hZ hx)).2
        ((hf ⟨x, hZ hx⟩).trans ((c.mem_zeroSet_iff _).1 hx))
  obtain ⟨z, hz, hl⟩ := Manifold.exists_forall_isLocalCycleAt o hE h.1 h.2
  have hz' : singularChainBoundary M 3 z ∈ singularChainsIn M c'.zeroSetᶜ 2 := by rwa [hzero]
  have h' : HasCompactZeroSet I c' := by rwa [HasCompactZeroSet, hzero]
  rw [c.orientedIndex_eq_chainIndex hE o h hz hl,
    c'.orientedIndex_eq_chainIndex hE o h' hz' (by rwa [hzero]),
    ← c.chainIndex_push c' (ContinuousMap.id M) hU hf (by simpa using hZ) hz',
    push_id]

/-- The inclusion of a manifold at the time `t` of its product with the line. -/
private def timeSlice (t : ℝ) : C(M, ℝ × M) :=
  ⟨fun x => (t, x), by fun_prop⟩

/-- **Homotopy invariance.**  The two ends of a chart on the product with the line, with compact
zero set over the interior, have the same index. -/
theorem orientedIndex_eq_of_family (c₀ c₁ : ZeroSetChart M (Fin 3 → ℝ))
    (C : ZeroSetChart (ℝ × M) (Fin 3 → ℝ)) {K : Set M} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, I.IsInteriorPoint x)
    (hCK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ C.zeroSet → x ∈ K)
    (hU₀ : ∀ x ∈ c₀.nhd, ((0 : ℝ), x) ∈ C.nhd) (hU₁ : ∀ x ∈ c₁.nhd, ((1 : ℝ), x) ∈ C.nhd)
    (hf₀ : ∀ y : c₀.nhd, c₀.toMap y = C.toMap ⟨(0, y), hU₀ y y.2⟩)
    (hf₁ : ∀ y : c₁.nhd, c₁.toMap y = C.toMap ⟨(1, y), hU₁ y y.2⟩)
    (hZ₀ : ∀ x, ((0 : ℝ), x) ∈ C.zeroSet → x ∈ c₀.nhd)
    (hZ₁ : ∀ x, ((1 : ℝ), x) ∈ C.zeroSet → x ∈ c₁.nhd) :
    c₀.orientedIndex hE o = c₁.orientedIndex hE o := by
  obtain ⟨z, hz, hl⟩ := Manifold.exists_forall_isLocalCycleAt o hE hK hKi
  have hsub : ∀ (c : ZeroSetChart M (Fin 3 → ℝ)) (t : ℝ) (hU : ∀ x ∈ c.nhd, (t, x) ∈ C.nhd),
      (∀ y : c.nhd, c.toMap y = C.toMap ⟨(t, y), hU y y.2⟩) → t ∈ Icc (0 : ℝ) 1 →
      (∀ x, (t, x) ∈ C.zeroSet → x ∈ c.nhd) →
      c.orientedIndex hE o = C.chainIndex (singularChainPush 3 (timeSlice t) z) := by
    intro c t hU hf ht hZ
    have hmem : ∀ x, x ∈ c.zeroSet ↔ (t, x) ∈ C.zeroSet := fun x => by
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · exact (C.mem_zeroSet_iff (hU x (c.zeroSet_subset hx))).2
          ((hf ⟨x, c.zeroSet_subset hx⟩).symm.trans ((c.mem_zeroSet_iff _).1 hx))
      · exact (c.mem_zeroSet_iff (hZ x hx)).2
          ((hf ⟨x, hZ x hx⟩).trans ((C.mem_zeroSet_iff _).1 hx))
    have hsK : c.zeroSet ⊆ K := fun x hx => hCK t ht x ((hmem x).1 hx)
    have hz' : singularChainBoundary M 3 z ∈ singularChainsIn M c.zeroSetᶜ 2 :=
      singularChainsIn_mono (compl_subset_compl.2 hsK) 2 hz
    rw [c.orientedIndex_eq_chainIndex hE o
      ⟨hK.of_isClosed_subset c.isClosed_zeroSet hsK, fun x hx => hKi x (hsK hx)⟩ hz'
      fun x hx => hl x (hsK hx)]
    exact (C.chainIndex_push c (timeSlice t) hU hf (fun x hx => hZ x hx) hz').symm
  rw [hsub c₀ 0 hU₀ hf₀ (by simp) hZ₀, hsub c₁ 1 hU₁ hf₁ (by simp) hZ₁]
  let J : C(unitInterval × M, ℝ × M) := ⟨fun p => ((p.1 : ℝ), p.2), by fun_prop⟩
  have hJ0 : homotopySlice J 0 = timeSlice 0 := rfl
  have hJ1 : homotopySlice J 1 = timeSlice 1 := rfl
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      singularChainBoundary (ℝ × M) 3 (singularChainPush 3 (timeSlice t) z) ∈
        singularChainsIn (ℝ × M) C.zeroSetᶜ (3 - 1) := fun t ht => by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn (S := Kᶜ) (T := C.zeroSetᶜ) _ (timeSlice t)
      (fun x (hx : x ∉ K) h => hx (hCK t ht x h)) hz
  refine C.chainIndex_eq_of_homologousRel (hb 0 (by simp)) ?_
  have hP := singularChainBoundary_prismOperator_succ J 2 z
  rw [hJ0, hJ1] at hP
  exact ⟨prismOperator J 3 z, prismOperator J 2 (singularChainBoundary M 3 z),
    prismOperator_mem_singularChainsIn (S := Kᶜ) (T := C.zeroSetᶜ) J 2
      (fun x (hx : x ∉ K) t h => hx (hCK t t.2 x h)) hz, hP⟩

omit [T2Space M] in
/-- A chain in the neighbourhood of a chart of smaller neighbourhood, with the same map, has the
same index for both charts. -/
theorem chainIndex_eq_of_mem (c c' : ZeroSetChart M (Fin 3 → ℝ)) (hU : c'.nhd ⊆ c.nhd)
    (hf : ∀ y : c'.nhd, c'.toMap y = c.toMap ⟨y, hU y.2⟩) {P : singularChain M 3}
    (hP : P ∈ singularChainsIn M c'.nhd 3)
    (hPb : singularChainBoundary M 3 P ∈ singularChainsIn M c.zeroSetᶜ (3 - 1)) :
    c.chainIndex P = c'.chainIndex P := by
  obtain ⟨P₀, hP₀⟩ := hP
  replace hP₀ : singularChainPush 3 c'.incl P₀ = P := hP₀
  let j : C(c'.nhd, c.nhd) := ⟨fun y => ⟨y, hU y.2⟩, by fun_prop⟩
  have hPc : singularChainPush 3 c.incl (singularChainPush 3 j P₀) = P := by
    rw [← singularChainPush_comp, ← hP₀]
    rfl
  have hzero : ∀ y : c'.nhd, y ∈ c'.puncturedNhd ↔ j y ∈ c.puncturedNhd := fun y => by
    refine not_congr ?_
    show (y : M) ∈ c'.zeroSet ↔ (y : M) ∈ c.zeroSet
    rw [c'.mem_zeroSet_iff y.2, c.mem_zeroSet_iff (hU y.2), ← hf y]
  have hb : singularChainBoundary c'.nhd 3 P₀ ∈
      singularChainsIn c'.nhd c'.puncturedNhd (3 - 1) := by
    refine mem_singularChainsIn_of_singularChainPush_mem (f := c'.incl) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hP₀]
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    have h2 : singularChainBoundary M 3 P ∈ singularChainsIn M c'.nhd (3 - 1) :=
      singularChainBoundary_mem_singularChainsIn (n := 3) ⟨P₀, hP₀⟩
    have ht := (mem_singularChainsIn_iff _).1 h2 σ hσ t
    exact ⟨⟨_, ht⟩, (hzero _).2 ((mem_singularChainsIn_iff _).1 hPb σ hσ t), rfl⟩
  have hb' : singularChainBoundary c.nhd 3 (singularChainPush 3 j P₀) ∈
      singularChainsIn c.nhd c.puncturedNhd (3 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ j (fun y hy => (hzero y).1 hy) hb
  have h1 := c.chainIndex_incl hb'
  have h2 := c'.chainIndex_incl hb
  rw [hPc] at h1
  rw [hP₀] at h2
  rw [h1, h2, ← singularChainPush_comp,
    show c.toMap.comp j = c'.toMap from ContinuousMap.ext fun y => (hf y).symm]

/-- **Additivity.**  If the zero set lies in two disjoint open subsets of the neighbourhood, the
index is the sum of the indices of the restrictions. -/
theorem orientedIndex_eq_add (h : HasCompactZeroSet I c) {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hUc : U ⊆ c.nhd) (hVc : V ⊆ c.nhd)
    (hcov : c.zeroSet ⊆ U ∪ V) (cU cV : ZeroSetChart M (Fin 3 → ℝ)) (hnU : cU.nhd = U)
    (hnV : cV.nhd = V)
    (hfU : ∀ y : cU.nhd, cU.toMap y = c.toMap ⟨y, hUc (hnU.le y.2)⟩)
    (hfV : ∀ y : cV.nhd, cV.toMap y = c.toMap ⟨y, hVc (hnV.le y.2)⟩) :
    c.orientedIndex hE o = cU.orientedIndex hE o + cV.orientedIndex hE o := by
  classical
  have hpiece : ∀ (c' : ZeroSetChart M (Fin 3 → ℝ)) (hs : c'.nhd ⊆ c.nhd),
      (∀ y : c'.nhd, c'.toMap y = c.toMap ⟨y, hs y.2⟩) → c'.zeroSet ⊆ c.zeroSet :=
    fun c' hs hf x hx => (c.mem_zeroSet_iff (hs (c'.zeroSet_subset hx))).2
      ((hf ⟨x, c'.zeroSet_subset hx⟩).symm.trans ((c'.mem_zeroSet_iff _).1 hx))
  have hsU := hpiece cU (hnU.le.trans hUc) hfU
  have hsV := hpiece cV (hnV.le.trans hVc) hfV
  obtain ⟨z, hz, hl⟩ := Manifold.exists_forall_isLocalCycleAt o hE h.1 h.2
  -- subdivide until every simplex lies in one of the two sets or misses the zeros
  obtain ⟨z', hz', hsmall, v, hv, w, hw⟩ :=
    exists_small_boundary_eq_sub_sub (𝒰 := ({U, V, c.zeroSetᶜ} : Set (Set M))) (n := 2) (μ := z)
      (eq_univ_of_forall fun x => by
        simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff]
        by_cases hx : x ∈ c.zeroSet
        · rcases hcov hx with hx' | hx'
          · exact ⟨U, Or.inl rfl, by rwa [hU.interior_eq]⟩
          · exact ⟨V, Or.inr (Or.inl rfl), by rwa [hV.interior_eq]⟩
        · exact ⟨c.zeroSetᶜ, Or.inr (Or.inr rfl),
            c.isClosed_zeroSet.isOpen_compl.interior_eq.symm ▸ hx⟩) hz
  have hrel : HomologousRel c.zeroSetᶜ z' z := ⟨w, v, hv, hw⟩
  let p : ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk 3))) → Prop :=
    fun σ => ∀ t, SingularSimplex.toMap σ t ∈ U
  let q : ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk 3))) → Prop :=
    fun σ => ∀ t, SingularSimplex.toMap σ t ∈ V
  set zU : singularChain M 3 := z'.filter p with hzU
  set zV : singularChain M 3 := (z'.filter fun σ => ¬ p σ).filter q with hzV
  set zR : singularChain M 3 := (z'.filter fun σ => ¬ p σ).filter fun σ => ¬ q σ with hzR
  have hsum : z' = zU + (zV + zR) := by
    rw [hzU, hzV, hzR, Finsupp.filter_add_filter_not, Finsupp.filter_add_filter_not]
  have hUin : zU ∈ singularChainsIn M U 3 := (mem_singularChainsIn_iff _).2 fun σ hσ => by
    rw [hzU, Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  have hVin : zV ∈ singularChainsIn M V 3 := (mem_singularChainsIn_iff _).2 fun σ hσ => by
    rw [hzV, Finsupp.support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  have hRin : zR ∈ singularChainsIn M c.zeroSetᶜ 3 := (mem_singularChainsIn_iff _).2 fun σ hσ => by
    rw [hzR, Finsupp.support_filter, Finset.mem_filter, Finsupp.support_filter,
      Finset.mem_filter] at hσ
    obtain ⟨W, hW, hσW⟩ := hsmall σ hσ.1.1
    simp only [mem_insert_iff, mem_singleton_iff] at hW
    rcases hW with rfl | rfl | rfl
    · exact absurd hσW hσ.1.2
    · exact absurd hσW hσ.2
    · exact hσW
  have hbR : singularChainBoundary M 3 zR ∈ singularChainsIn M c.zeroSetᶜ (3 - 1) :=
    singularChainBoundary_mem_singularChainsIn (n := 3) hRin
  -- the boundaries of the two parts miss the zeros
  have hsplit : ∀ (A B : Set M) (P Q : singularChain M 3), Disjoint A B →
      P ∈ singularChainsIn M A 3 → Q ∈ singularChainsIn M B 3 → z' = P + (Q + zR) →
      singularChainBoundary M 3 P ∈ singularChainsIn M c.zeroSetᶜ (3 - 1) := by
    intro A B P Q hAB hP hQ he
    have h1 : singularChainBoundary M 3 P ∈ singularChainsIn M A (3 - 1) :=
      singularChainBoundary_mem_singularChainsIn (n := 3) hP
    have h2 : singularChainBoundary M 3 P =
        singularChainBoundary M 3 z' -
          (singularChainBoundary M 3 Q + singularChainBoundary M 3 zR) := by
      rw [he, map_add, map_add, add_sub_cancel_right]
    have h3 : singularChainBoundary M 3 P ∈ singularChainsIn M (c.zeroSetᶜ ∪ B) (3 - 1) := by
      rw [h2]
      exact Submodule.sub_mem _ (singularChainsIn_mono subset_union_left _ hz')
        (Submodule.add_mem _ (singularChainsIn_mono subset_union_right _
          (singularChainBoundary_mem_singularChainsIn (n := 3) hQ))
          (singularChainsIn_mono subset_union_left _ hbR))
    refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
    exact ((mem_singularChainsIn_iff _).1 h3 σ hσ t).resolve_right
      (disjoint_left.1 hAB ((mem_singularChainsIn_iff _).1 h1 σ hσ t))
  have hbU := hsplit U V zU zV hUV hUin hVin hsum
  have hbV := hsplit V U zV zU hUV.symm hVin hUin (hsum.trans (by abel))
  have hmissU : ∀ (d : ZeroSetChart M (Fin 3 → ℝ)), d.nhd = U → d.zeroSet ⊆ c.zeroSet →
      zV ∈ singularChainsIn M d.zeroSetᶜ 3 := fun d hd _ =>
    singularChainsIn_mono (fun x hx hx' =>
      disjoint_left.1 hUV (hd.le (d.zeroSet_subset hx')) hx) 3 hVin
  have hmissV : ∀ (d : ZeroSetChart M (Fin 3 → ℝ)), d.nhd = V →
      zU ∈ singularChainsIn M d.zeroSetᶜ 3 := fun d hd =>
    singularChainsIn_mono (fun x hx hx' =>
      disjoint_left.1 hUV hx (hd.le (d.zeroSet_subset hx'))) 3 hUin
  have hpart : ∀ (d : ZeroSetChart M (Fin 3 → ℝ)), d.zeroSet ⊆ c.zeroSet →
      d.orientedIndex hE o = d.chainIndex z' ∧
      singularChainBoundary M 3 zU ∈ singularChainsIn M d.zeroSetᶜ (3 - 1) ∧
      singularChainBoundary M 3 zV ∈ singularChainsIn M d.zeroSetᶜ (3 - 1) ∧
      singularChainBoundary M 3 zR ∈ singularChainsIn M d.zeroSetᶜ (3 - 1) ∧
      zR ∈ singularChainsIn M d.zeroSetᶜ 3 := by
    intro d hd
    have hm := compl_subset_compl.2 hd
    refine ⟨?_, singularChainsIn_mono hm _ hbU, singularChainsIn_mono hm _ hbV,
      singularChainsIn_mono hm _ hbR, singularChainsIn_mono hm _ hRin⟩
    rw [d.orientedIndex_eq_chainIndex hE o ⟨h.1.of_isClosed_subset d.isClosed_zeroSet hd,
      fun x hx => h.2 x (hd hx)⟩ (singularChainsIn_mono hm _ hz) fun x hx => hl x (hd hx)]
    exact (d.chainIndex_eq_of_homologousRel (singularChainsIn_mono hm _ hz') (hrel.mono hm)).symm
  have hdec : ∀ (d : ZeroSetChart M (Fin 3 → ℝ)), d.zeroSet ⊆ c.zeroSet →
      d.orientedIndex hE o = d.chainIndex zU + d.chainIndex zV := by
    intro d hd
    obtain ⟨he, h1, h2, h3, h4⟩ := hpart d hd
    rw [he, hsum, d.chainIndex_add h1 (by rw [map_add]; exact Submodule.add_mem _ h2 h3),
      d.chainIndex_add h2 h3, d.chainIndex_eq_zero_of_mem h4, add_zero]
  rw [hdec c subset_rfl, hdec cU hsU, hdec cV hsV,
    cU.chainIndex_eq_zero_of_mem (hmissU cU hnU hsU), cV.chainIndex_eq_zero_of_mem (hmissV cV hnV),
    c.chainIndex_eq_of_mem cU (hnU.le.trans hUc) hfU (hnU ▸ hUin) hbU,
    c.chainIndex_eq_of_mem cV (hnV.le.trans hVc) hfV (hnV ▸ hVin) hbV, add_zero, zero_add]

end ZeroSetChart

end AlgebraicTopology
