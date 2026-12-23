/-
External collars.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Parts

/-!
# External collars

A piecewise-linear manifold with the product of a part of its boundary with an interval attached to
it is a manifold.

## Main results

* `PLTopology.isLocallyCube_collar`, `PLTopology.mem_boundarySet_uIcc_iff`.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {N k : ℕ}

/-- A set at a fixed height. -/
theorem sameGerm_slice {P : Set (Fin N → ℝ)} {x : Fin N → ℝ} (hx : x ∈ P) (m : ℝ) :
    SameGerm (prodSet {m} P) (Fin.cons m x) P x := by
  refine ⟨Fin.tail, fun w => Fin.cons m w, .of_affine ⟨rfl, hx⟩ rfl ⟨univ, univ_mem,
    isPLOn_of_isLinearMap ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _⟩ ⟨univ, univ_mem,
    isPLOn_pi fun i => ?_⟩ (.of_forall fun w hw => ⟨hw.2, ?_⟩)
    (.of_forall fun w hw => ⟨cons_mem_prodSet.2 ⟨rfl, hw⟩, rfl⟩)⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin N → ℝ) m) _
    · exact isPLOn_apply i _
  · rw [← show w 0 = m from hw.1, Fin.cons_self_tail]

theorem sameGerm_line : SameGerm (univ : Set ℝ) 0 (Ici (0 : ℝ)) 1 := by
  refine ⟨fun z => z + 1, fun z => z - 1, .of_affine trivial (zero_add 1)
    ⟨univ, univ_mem, isPLOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ 1) univ⟩
    ⟨univ, univ_mem, isPLOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1) univ⟩ ?_
    (.of_forall fun w _ => ⟨trivial, by simp⟩)⟩
  filter_upwards [lt_mem_nhds (neg_one_lt_zero (R := ℝ))] with z hz _
  exact ⟨by simp only [mem_Ici]; linarith, by simp⟩

omit [FiniteDimensional ℝ V] in
/-- Products with a line in coordinates. -/
theorem SameGerm.prod_univ {Z : Set V} {x : V} {y : Fin k → ℝ} (h : SameGerm Z x (orthant k) y) :
    SameGerm (Z ×ˢ (univ : Set ℝ)) (x, 0) (orthant (k + 1)) (Fin.cons 1 y) := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := sameGerm_line
  exact prodSet_orthant ▸ SameGerm.trans ⟨_, _, h.prodMap h'⟩
    (sameGerm_prod_prodSet h'.mem_right h.mem_right)

omit [FiniteDimensional ℝ V] in
/-- Products with a half line in coordinates. -/
theorem SameGerm.prod_Ici {Z : Set V} {x : V} {y : Fin k → ℝ} (h : SameGerm Z x (orthant k) y) :
    SameGerm (Z ×ˢ Ici (0 : ℝ)) (x, 0) (orthant (k + 1)) (Fin.cons 0 y) := by
  obtain ⟨f, g, h⟩ := h
  exact prodSet_orthant ▸ SameGerm.trans ⟨_, _, h.prodMap (IsGermIso.refl self_mem_Ici)⟩
    (sameGerm_prod_prodSet self_mem_Ici h.mem_right)

/-- Two manifolds glued along a part `Y` of their boundaries are a manifold near the interior points
of `Y`, which become interior points. -/
theorem isLocallyCube_union {A B : Set V} {x : V} (hA : IsClosed A) (hB : IsClosed B)
    (hx : x ∈ A ∩ B) (h : IsLocallyCube (k + 1) A x) (h' : IsLocallyCube (k + 1) B x)
    (hY : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) A ↔ z ∈ A ∩ B)
    (hY' : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) B ↔ z ∈ A ∩ B) :
    IsLocallyCube (k + 1) (A ∪ B) x ∧ x ∉ boundarySet (k + 1) (A ∪ B) := by
  obtain ⟨z, hz⟩ := exists_sameGerm_boundarySet h (hY.self_of_nhds.2 hx)
  have hz' : SameGerm (A ∩ B) x (univ : Set (Fin k → ℝ)) z :=
    (sameGerm_of_eventually hx hY).trans hz
  obtain ⟨y, hy⟩ := exists_sameGerm_orthant (isLocallyCube_of_sameGerm hz'
    (isLocallyCube_of_mem_nhds univ_mem)) hx
  have hy' := notMem_rimSet_of_sameGerm_univ hz'
  rw [mem_rimSet_iff_of_sameGerm hy] at hy'
  have hu := (sameGerm_union hA hB hx h h' hY hY').trans hy.prod_univ
  refine ⟨isLocallyCube_of_sameGerm hu (isLocallyCube_orthant hu.symm.mem), ?_⟩
  rw [mem_boundarySet_iff_of_sameGerm hu, mem_boundarySet_orthant_iff hu.symm.mem,
    Fin.exists_fin_succ]
  simpa using hy'

/-- Two manifolds glued along a part `Y` of their boundaries are a manifold near the boundary points
of `Y`, which become boundary points. -/
theorem isLocallyCube_union_corner {A B R R' Z : Set V} {x : V} (hA : IsClosed A) (hB : IsClosed B)
    (hR : IsClosed R) (hR' : IsClosed R') (hAx : IsLocallyCube (k + 2) A x)
    (hBx : IsLocallyCube (k + 2) B x) (hYx : IsLocallyCube (k + 1) (A ∩ B) x)
    (hRx : IsLocallyCube (k + 1) R x) (hR'x : IsLocallyCube (k + 1) R' x)
    (hAR : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 2) A ↔ z ∈ A ∩ B ∪ R)
    (hBR : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 2) B ↔ z ∈ A ∩ B ∪ R')
    (hYZ : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) (A ∩ B) ↔ z ∈ Z)
    (hRZ : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) R ↔ z ∈ Z)
    (hR'Z : ∀ᶠ z in 𝓝 x, z ∈ boundarySet (k + 1) R' ↔ z ∈ Z) (hZ : A ∩ B ∩ R = Z)
    (hZ' : A ∩ B ∩ R' = Z) (hx : x ∈ Z) :
    IsLocallyCube (k + 2) (A ∪ B) x ∧ x ∈ boundarySet (k + 2) (A ∪ B) := by
  have hu := sameGerm_union_corner hA hB hR hR' hAx hBx hYx hRx hR'x hAR hBR hYZ hRZ hR'Z hZ hZ' hx
  obtain ⟨z, hz⟩ := exists_sameGerm_boundarySet hYx (hYZ.self_of_nhds.2 hx)
  obtain ⟨y, hy⟩ := exists_sameGerm_orthant (isLocallyCube_of_sameGerm
    ((sameGerm_of_eventually hx hYZ).trans hz) (isLocallyCube_of_mem_nhds univ_mem)) hx
  have hu' := hu.trans (.trans (.symm ⟨_, _, isGermIso_assoc hx self_mem_Ici (mem_univ _)⟩)
    hy.prod_Ici.prod_univ)
  refine ⟨isLocallyCube_of_sameGerm hu' (isLocallyCube_orthant hu'.symm.mem),
    (mem_boundarySet_iff_of_sameGerm hu').2 ((mem_boundarySet_orthant_iff hu'.symm.mem).2 ⟨1, ?_⟩)⟩
  rfl

theorem isClosed_prodSet {Q : Set ℝ} {P : Set (Fin N → ℝ)} (hQ : IsClosed Q) (hP : IsClosed P) :
    IsClosed (prodSet Q P) :=
  (hQ.preimage (continuous_apply 0)).inter
    (hP.preimage (continuous_pi fun i => continuous_apply i.succ))

theorem isLocallyCube_slice {P : Set (Fin N → ℝ)} {m : ℝ} {p : Fin (N + 1) → ℝ}
    (hp : p ∈ prodSet {m} P) (h : IsLocallyCube k P (Fin.tail p)) :
    IsLocallyCube k (prodSet {m} P) p := by
  have := sameGerm_slice hp.2 m
  rw [← show p 0 = m from hp.1, Fin.cons_self_tail] at this
  exact hp.1 ▸ isLocallyCube_of_sameGerm this h

theorem mem_rimSet_slice_iff {P : Set (Fin N → ℝ)} {m : ℝ} {p : Fin (N + 1) → ℝ} :
    p ∈ rimSet k (prodSet {m} P) ↔ p 0 = m ∧ Fin.tail p ∈ rimSet k P := by
  cases k with
  | zero => exact iff_of_false id fun h => h.2
  | succ k =>
    by_cases hp : p ∈ prodSet {m} P
    · have := sameGerm_slice hp.2 m
      rw [← show p 0 = m from hp.1, Fin.cons_self_tail] at this
      obtain ⟨hm, hP⟩ := hp
      obtain rfl : p 0 = m := hm
      exact (mem_boundarySet_iff_of_sameGerm this).trans (by simp [rimSet])
    · exact iff_of_false (fun h => hp (boundarySet_subset _ h))
        fun h => hp ⟨h.1, boundarySet_subset _ h.2⟩

theorem isLocallyCube_uIcc {P : Set (Fin N → ℝ)} {m e : ℝ} (hme : m ≠ e) {p : Fin (N + 1) → ℝ}
    (hp : p ∈ prodSet (uIcc m e) P) (h : IsLocallyCube k P (Fin.tail p)) :
    IsLocallyCube (k + 1) (prodSet (uIcc m e) P) p :=
  isLocallyCube_prodSet (inf_lt_sup.2 hme) hp h

theorem mem_boundarySet_uIcc_iff {P : Set (Fin N → ℝ)} {m e : ℝ} (hme : m ≠ e)
    {p : Fin (N + 1) → ℝ} (hp : p ∈ prodSet (uIcc m e) P) (h : IsLocallyCube k P (Fin.tail p)) :
    p ∈ boundarySet (k + 1) (prodSet (uIcc m e) P) ↔
      p 0 = m ∨ p 0 = e ∨ Fin.tail p ∈ rimSet k P := by
  refine (mem_boundarySet_prodSet_iff (inf_lt_sup.2 hme) hp h).trans ?_
  rcases le_total m e with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, or_left_comm]

section Collar

variable {M Y R : Set (Fin N → ℝ)} (hM : ∀ x ∈ M, IsLocallyCube (k + 1) M x) (hMc : IsCompact M)
  (hYM : Y ⊆ boundarySet (k + 1) M) (hYc : IsClosed Y) (hY : ∀ x ∈ Y, IsLocallyCube k Y x)
  (hR : ∀ x ∈ R, IsLocallyCube k R x) (hYR : R = closure (boundarySet (k + 1) M \ Y)) {m e : ℝ}

include hM hMc hYM hYc hY hR hYR

/-- A manifold with an external collar over a part of its boundary is a manifold. -/
theorem isLocallyCube_collar {p : Fin (N + 1) → ℝ} (hp : p ∈ prodSet {m} M ∪ prodSet (uIcc m e) Y) :
    IsLocallyCube (k + 1) (prodSet {m} M ∪ prodSet (uIcc m e) Y) p ∧
      (p ∈ boundarySet (k + 1) (prodSet {m} M ∪ prodSet (uIcc m e) Y) ↔
        p 0 = m ∧ Fin.tail p ∈ R ∨ p 0 = e ∧ Fin.tail p ∈ Y ∨
          p 0 ∈ uIcc m e ∧ Fin.tail p ∈ rimSet k Y) := by
  have hNc : IsClosed (boundarySet (k + 1) M) := (isCompact_boundarySet hMc hM).isClosed
  have hN : ∀ x ∈ boundarySet (k + 1) M, ∃ z,
      SameGerm (boundarySet (k + 1) M) x (univ : Set (Fin k → ℝ)) z := fun x hx =>
    exists_sameGerm_boundarySet (hM x (boundarySet_subset _ hx)) hx
  have hYR' : Y ∩ R = rimSet k Y := inter_eq_rimSet hN hYM hY hYR
  have hYR'' : Y ∩ R = rimSet k R := inter_eq_rimSet_closure hN hNc hYM hYc hY hR hYR
  have hRN : R ⊆ boundarySet (k + 1) M := hYR ▸ closure_minimal sdiff_subset hNc
  have hunion : boundarySet (k + 1) M = Y ∪ R := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset hYM hRN)
    by_cases hxY : x ∈ Y
    · exact .inl hxY
    · exact .inr (hYR ▸ subset_closure ⟨hx, hxY⟩)
  have hRc : IsClosed R := hYR ▸ isClosed_closure
  have hrim := rimSet_subset (k := k) Y
  have hMY : Y ⊆ M := hYM.trans (boundarySet_subset _)
  rcases eq_or_ne m e with rfl | hme
  · have : prodSet {m} M ∪ prodSet (uIcc m m) Y = prodSet {m} M := by
      rw [uIcc_self]
      exact union_eq_left.2 fun q hq => ⟨hq.1, hMY hq.2⟩
    rw [this] at hp ⊢
    refine ⟨isLocallyCube_slice hp (hM _ hp.2), (mem_rimSet_slice_iff (k := k + 1)).trans ?_⟩
    rw [show rimSet (k + 1) M = Y ∪ R from hunion, uIcc_self]
    have := @hrim (Fin.tail p)
    simp only [mem_union, mem_singleton_iff]
    tauto
  have hA : IsClosed (prodSet {m} M) := isClosed_prodSet isClosed_singleton hMc.isClosed
  have hB : IsClosed (prodSet (uIcc m e) Y) := isClosed_prodSet isClosed_Icc hYc
  have hbd : ∀ z, z ∈ boundarySet (k + 1) (prodSet {m} M) ↔ z 0 = m ∧ Fin.tail z ∈ Y ∪ R :=
    fun z => hunion ▸ mem_rimSet_slice_iff (k := k + 1)
  have hbd' : ∀ z ∈ prodSet (uIcc m e) Y, z ∈ boundarySet (k + 1) (prodSet (uIcc m e) Y) ↔
      z 0 = m ∨ z 0 = e ∨ Fin.tail z ∈ rimSet k Y := fun z hz =>
    mem_boundarySet_uIcc_iff hme hz (hY _ hz.2)
  by_cases hpB : p ∈ prodSet (uIcc m e) Y
  swap
  · have hpA := hp.resolve_right hpB
    have hg := (sameGerm_of_eventually hpA (eventually_of_mem (hB.isOpen_compl.mem_nhds hpB)
      fun z hz => or_iff_left hz : ∀ᶠ z in 𝓝 p, z ∈ prodSet {m} M ∪ prodSet (uIcc m e) Y ↔
        z ∈ prodSet {m} M)).symm
    refine ⟨isLocallyCube_of_sameGerm hg (isLocallyCube_slice hpA (hM _ hpA.2)),
      (mem_boundarySet_iff_of_sameGerm hg).trans ((hbd p).trans ?_)⟩
    have hpY : Fin.tail p ∉ Y := fun h => hpB ⟨hpA.1 ▸ left_mem_uIcc, h⟩
    have hpm : p 0 = m := hpA.1
    have := @hrim (Fin.tail p)
    simp only [mem_union]
    tauto
  by_cases hpm : p 0 = m
  swap
  · have hg := (sameGerm_of_eventually hpB (eventually_of_mem (hA.isOpen_compl.mem_nhds
      fun h => hpm h.1) fun z hz => or_iff_right hz : ∀ᶠ z in 𝓝 p,
        z ∈ prodSet {m} M ∪ prodSet (uIcc m e) Y ↔ z ∈ prodSet (uIcc m e) Y)).symm
    refine ⟨isLocallyCube_of_sameGerm hg (isLocallyCube_uIcc hme hpB (hY _ hpB.2)),
      (mem_boundarySet_iff_of_sameGerm hg).trans ((hbd' p hpB).trans ?_)⟩
    have := hpB.1
    have := hpB.2
    tauto
  have hpA : p ∈ prodSet {m} M := ⟨hpm, hMY hpB.2⟩
  have hAB : prodSet {m} M ∩ prodSet (uIcc m e) Y = prodSet {m} Y := by
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hMY h.2⟩, h.1 ▸ left_mem_uIcc, h.2⟩⟩
  have hne : ∀ᶠ z in 𝓝 p, z 0 ≠ e :=
    (continuous_apply 0).continuousAt.eventually_ne (hpm.trans_ne hme)
  by_cases hpr : Fin.tail p ∈ rimSet k Y
  swap
  · have hR' : ∀ᶠ z in 𝓝 p, (Fin.tail z : Fin N → ℝ) ∉ R := by
      have : Continuous (Fin.tail : (Fin (N + 1) → ℝ) → Fin N → ℝ) :=
        continuous_pi fun i => continuous_apply i.succ
      exact (hRc.isOpen_compl.preimage this).mem_nhds fun h => hpr (hYR' ▸ ⟨hpB.2, h⟩)
    have := isLocallyCube_union hA hB ⟨hpA, hpB⟩ (isLocallyCube_slice hpA (hM _ hpA.2))
      (isLocallyCube_uIcc hme hpB (hY _ hpB.2)) ?_ ?_
    · refine ⟨this.1, iff_of_false this.2 ?_⟩
      rintro (h | h | h)
      · exact hpr (hYR' ▸ ⟨hpB.2, h.2⟩)
      · exact hme (hpm.symm.trans h.1)
      · exact hpr h.2
    · filter_upwards [hR'] with z hz
      rw [hbd, hAB]
      exact and_congr_right fun _ => or_iff_left hz
    · filter_upwards [hR', hne] with z hz hze
      rw [hAB]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hzB := boundarySet_subset _ h
        refine ⟨((hbd' z hzB).1 h).resolve_right fun h' => h'.elim hze fun h' => hz ?_, hzB.2⟩
        exact (hYR' ▸ h' : Fin.tail z ∈ Y ∩ R).2
      · exact (hbd' z ⟨h.1 ▸ left_mem_uIcc, h.2⟩).2 (.inl h.1)
  obtain _ | k := k
  · exact hpr.elim
  have hZc : IsClosed (rimSet (k + 1) Y) := hYR' ▸ hYc.inter hRc
  have hZ : ∀ x ∈ rimSet (k + 1) Y, IsLocallyCube k (rimSet (k + 1) Y) x := fun x hx =>
    isLocallyCube_boundarySet (hY x (hrim hx)) hx
  have hZ0 : ∀ x ∈ rimSet (k + 1) Y, x ∉ rimSet k (rimSet (k + 1) Y) := fun x hx =>
    notMem_rimSet_of_sameGerm_univ (exists_sameGerm_boundarySet (hY x (hrim hx)) hx).choose_spec
  have hpR : Fin.tail p ∈ R := (hYR' ▸ hpr : Fin.tail p ∈ Y ∩ R).2
  have := isLocallyCube_union_corner hA hB (R := prodSet {m} R)
    (R' := prodSet (uIcc m e) (rimSet (k + 1) Y)) (Z := prodSet {m} (rimSet (k + 1) Y))
    (isClosed_prodSet isClosed_singleton hRc) (isClosed_prodSet isClosed_Icc hZc)
    (isLocallyCube_slice hpA (hM _ hpA.2)) (isLocallyCube_uIcc hme hpB (hY _ hpB.2))
    (hAB ▸ isLocallyCube_slice ⟨hpm, hpB.2⟩ (hY _ hpB.2))
    (isLocallyCube_slice ⟨hpm, hpR⟩ (hR _ hpR)) (isLocallyCube_uIcc hme ⟨hpB.1, hpr⟩ (hZ _ hpr))
    (.of_forall fun z => ?_) ?_ (.of_forall fun z => ?_) (.of_forall fun z => ?_) ?_ ?_ ?_
    ⟨hpm, hpr⟩
  · exact ⟨this.1, iff_of_true this.2 (.inr (.inr ⟨hpB.1, hpr⟩))⟩
  · rw [hbd, hAB]
    exact and_or_left
  · filter_upwards [hne] with z hz
    rw [hAB]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hzB := boundarySet_subset _ h
      refine ((hbd' z hzB).1 h).imp (fun h' => ⟨h', hzB.2⟩) fun h' => ⟨hzB.1, h'.resolve_left hz⟩
    · rcases h with h | h
      · exact (hbd' z ⟨h.1 ▸ left_mem_uIcc, h.2⟩).2 (.inl h.1)
      · exact (hbd' z ⟨h.1, hrim h.2⟩).2 (.inr (.inr h.2))
  · exact hAB ▸ mem_rimSet_slice_iff (k := k + 1)
  · refine (mem_rimSet_slice_iff (k := k + 1)).trans ?_
    rw [← hYR'', hYR']
    rfl
  · filter_upwards [hne] with z hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hzB := boundarySet_subset _ h
      exact ⟨((mem_boundarySet_uIcc_iff hme hzB (hZ _ hzB.2)).1 h).resolve_right
        fun h' => h'.elim hz (hZ0 _ hzB.2), hzB.2⟩
    · exact (mem_boundarySet_uIcc_iff hme ⟨h.1 ▸ left_mem_uIcc, h.2⟩ (hZ _ h.2)).2 (.inl h.1)
  · rw [hAB, ← hYR']
    ext z
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
  · rw [hAB]
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, hrim h.2⟩, h.1 ▸ left_mem_uIcc, h.2⟩⟩

end Collar

theorem isCompact_prodSet {Q : Set ℝ} {P : Set (Fin N → ℝ)} (hQ : IsCompact Q) (hP : IsCompact P) :
    IsCompact (prodSet Q P) := by
  have hc : Continuous fun q : ℝ × (Fin N → ℝ) => (Fin.cons q.1 q.2 : Fin (N + 1) → ℝ) :=
    continuous_pi fun i => Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
      (fun i => by simp only [Fin.cons_succ]; fun_prop) i
  convert (hQ.prod hP).image hc using 1
  ext p
  exact ⟨fun h => ⟨(p 0, Fin.tail p), h, Fin.cons_self_tail p⟩, by rintro ⟨q, hq, rfl⟩; exact hq⟩

/-- The image of a manifold under an embedding is a manifold. -/
theorem isLocallyCube_image {X : Manifold k} {Q : Set V} {i : X → Q} (hi : IsPL i)
    (hinj : Function.Injective i) {x : V} (hx : x ∈ Subtype.val '' range i) :
    IsLocallyCube k (Subtype.val '' range i) x := by
  obtain ⟨e, -⟩ := exists_plHomeo_range hi hinj
  exact IsLocallyCube.of_germ subset_rfl self_mem_nhdsWithin e.symm hx subset_rfl
    self_mem_nhdsWithin (X.isLocallyCube _ (Subtype.coe_prop _))

end PLTopology
