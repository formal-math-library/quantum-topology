import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Sphere

/-!
# Degrees and indices of fields on chains

A field is carried along the chains on whose simplices it is continuous. On a two-cycle bounding
in its domain the degree of a field is the sum of the indices of its zeros, each as often as the
cycle encloses it.

## Main definitions

* `Canon.FieldDegree.fieldPush`, `Canon.FieldDegree.fieldDegree`
* `Canon.FieldDegree.fieldIndex`

## Main results

* `Canon.FieldDegree.fieldIndex_eq`
* `Canon.FieldDegree.fieldDegree_eq_sum_index`
-/

noncomputable section

open Set Metric Topology Filter

namespace Canon.FieldDegree

open scoped Classical in
/-- The image of a chain under a field, the simplices on which it is discontinuous forgotten. -/
def fieldPush (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (n : ℕ) :
    singularChains (EuclideanSpace ℝ (Fin 3)) n →+ singularChains (EuclideanSpace ℝ (Fin 3)) n :=
  evalChain fun σ => if h : Continuous (g ∘ σ) then SingularSimplex.toChain ⟨g ∘ σ, h⟩ else 0

variable {E : Set (EuclideanSpace ℝ (Fin 3))} {g g' : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {n : ℕ}

theorem fieldPush_eq_pushChain (hg : ContinuousOn g E) (c : singularChains E n) :
    fieldPush g n (pushChain (subtypeInclusion E) n c) =
      pushChain (⟨E.domRestrict g, hg.domRestrict⟩ : C(E, (EuclideanSpace ℝ (Fin 3)))) n c := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (fieldPush g n).comp (pushChain (subtypeInclusion E) n)) fun σ => ?_) c
  rw [AddMonoidHom.comp_apply, pushChain_toChain, pushChain_toChain, fieldPush, evalChain_toChain,
    dif_pos (show Continuous (g ∘ ((subtypeInclusion E).comp σ)) from
      hg.domRestrict.comp σ.continuous)]
  rfl

theorem singularBoundary_fieldPush (hg : ContinuousOn g E)
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (hc : c ∈ chainsWithin E (n + 1)) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) n (fieldPush g (n + 1) c) = fieldPush g n
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) n c) := by
  obtain ⟨c', rfl⟩ := exists_pushChain_eq hc
  rw [fieldPush_eq_pushChain hg, ← pushChain_singularBoundary, ← pushChain_singularBoundary,
    fieldPush_eq_pushChain hg]

theorem fieldPush_mem (hg : ContinuousOn g E) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : MapsTo g E B)
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) n} (hc : c ∈ chainsWithin E n) :
    fieldPush g n c ∈ chainsWithin B n := by
  obtain ⟨c', rfl⟩ := exists_pushChain_eq hc
  rw [fieldPush_eq_pushChain hg]
  exact pushChain_mem _ (fun x => hB x.2) _

theorem fieldPush_congr (h : EqOn g g' E) {c : singularChains (EuclideanSpace ℝ (Fin 3)) n}
    (hc : c ∈ chainsWithin E n) :
    fieldPush g n c = fieldPush g' n c := by
  refine chainsOf_le (H := (fieldPush g n).eqLocus (fieldPush g' n)) (fun σ hσ => ?_) hc
  show fieldPush g n σ.toChain = fieldPush g' n σ.toChain
  have e : g ∘ σ = g' ∘ σ := funext fun t => h (hσ ⟨t, rfl⟩)
  simp only [fieldPush, evalChain_toChain]
  split_ifs with h1 h2 h2
  · exact congrArg _ (ContinuousMap.ext (congrFun e))
  · exact absurd (e ▸ h1) h2
  · exact absurd (e ▸ h2) h1
  · rfl

/-- The degree of a field on a two-cycle. -/
def fieldDegree (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (z : singularChains (EuclideanSpace ℝ (Fin 3)) 2) : ℤ := sphereDegree (fieldPush g 2 z)

/-- Fields joined by a homotopy without zeros have the same degree on a cycle. -/
theorem fieldDegree_eq_of_homotopy {z : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hz : z ∈ chainsWithin E 2)
    (hz0 : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 z = 0)
        (H : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (hH : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => H q.1 q.2) (Icc 0 1 ×ˢ E))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ E, H t x ≠ 0) :
    fieldDegree (H 0) z = fieldDegree (H 1) z := by
  obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
  have hz'0 : singularBoundary E 1 z' = 0 := pushChain_subtypeInclusion_injective E (by
    rw [pushChain_singularBoundary, hz0, map_zero])
  have hHt : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (H t) E := fun t ht =>
    hH.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht, hx⟩
  rw [fieldDegree, fieldDegree,
    fieldPush_eq_pushChain (hHt 0 (left_mem_Icc.2 zero_le_one)),
    fieldPush_eq_pushChain (hHt 1 (right_mem_Icc.2 zero_le_one))]
  exact sphereDegree_pushChain_eq_of_homotopy (A := univ) (by simp [chainsWithin_univ]) hz'0
    ⟨fun q => H q.1 q.2, hH.comp_continuous
      (by fun_prop : Continuous fun q : unitInterval × E => ((q.1 : ℝ), (q.2 : (EuclideanSpace ℝ (Fin 3)))))
      fun q => ⟨q.1.2, q.2.2⟩⟩
    (fun x _ => rfl) (fun x _ => rfl) fun t x _ => hne t t.2 x x.2

/-- A small positive tetrahedron about a point. -/
def tetrahedronAt (p : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) : singularChains
    (EuclideanSpace ℝ (Fin 3)) 3 :=
  pushChain ⟨fun x => p + r • x, continuous_const.add (continuous_id.const_smul r)⟩ 3 tetrahedron

theorem norm_tetrahedronVertices_le (k : Fin 4) : ‖tetrahedronVertices k‖ ≤ 6 := by
  have h : ‖tetrahedronVertices k‖ ^ 2 ≤ 36 := by
    fin_cases k <;> simp [tetrahedronVertices, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;>
      norm_num
  nlinarith [norm_nonneg (tetrahedronVertices k)]

theorem tetrahedron_mem : tetrahedron ∈ chainsWithin
    (closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 6) 3 := by
  refine toChain_mem_chainsOf ?_
  rintro _ ⟨t, rfl⟩
  exact straightSimplex_mem (convex_closedBall _ _)
    (fun k => mem_closedBall_zero_iff.2 (norm_tetrahedronVertices_le k)) t

theorem tetrahedronAt_mem (p : (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : 0 ≤ r) :
    tetrahedronAt p r ∈ chainsWithin (closedBall p (6 * r)) 3 := by
  refine pushChain_mem_chainsWithin _ (B := closedBall p (6 * r)) (fun x hx => ?_) tetrahedron_mem
  show dist (p + r • x) p ≤ 6 * r
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, mul_comm]
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hx) hr

theorem isCycleAway_tetrahedronAt (p : (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : r ≠ 0) :
    IsCycleAway ({p} : Set (EuclideanSpace ℝ (Fin 3))) (tetrahedronAt p r) :=
  isCycleAway_tetrahedron.pushChain _ fun _ hx h => hx ((smul_eq_zero.1
    (add_eq_left.1 h)).resolve_left hr)

/-- A small tetrahedron about a point has degree one there. -/
theorem chainDegree_tetrahedronAt (p : (EuclideanSpace ℝ (Fin 3))) {r : ℝ} (hr : 0 < r) :
    chainDegree p (tetrahedronAt p r) = 1 := by
  rw [← chainDegree_translation (isCycleAway_tetrahedronAt p hr.ne'), tetrahedronAt,
    ← pushChain_comp, ← chainDegree_pushChain_eq_of_homotopy
      (B := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) (isCycleAway_succ.1 isCycleAway_tetrahedron)
      (f := ContinuousMap.id (EuclideanSpace ℝ (Fin 3)))
      ⟨fun q => ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * r) • q.2, by fun_prop⟩
      (fun x _ => by simp) (fun x _ => by simp [translation]) fun t x hx => ?_,
    pushChain_id, chainDegree_tetrahedron]
  refine smul_ne_zero (ne_of_gt ?_) hx
  rcases eq_or_lt_of_le t.2.1 with h | h
  · simp [← h]
  · nlinarith [t.2.2, mul_pos h hr]

open scoped Classical in
/-- The index of a field at a point: its degree on the small tetrahedra about it. -/
def fieldIndex (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    (p : (EuclideanSpace ℝ (Fin 3))) : ℤ :=
  if h : ∃ k, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) = k
    then h.choose else 0

theorem fieldDegree_tetrahedronAt_eq {p : (EuclideanSpace ℝ (Fin 3))} {R : ℝ}
    (hg : ContinuousOn g (closedBall p R))
    (h0 : ∀ x ∈ closedBall p R, x ≠ p → g x ≠ 0) {r r' : ℝ} (hr : 0 < r) (hrR : 6 * r ≤ R)
    (hr' : 0 < r') (hrR' : 6 * r' ≤ R) :
    fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) =
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r')) := by
  let A : Set (EuclideanSpace ℝ (Fin 3)) := closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 6 ∩ {0}ᶜ
  obtain ⟨z', hz'⟩ := exists_pushChain_eq (mem_chainsWithin_inter
    (singularBoundary_mem_chainsWithin tetrahedron_mem)
    (isCycleAway_succ.1 isCycleAway_tetrahedron) : _ ∈ chainsWithin A 2)
  have hz'0 : singularBoundary A 1 z' = 0 := pushChain_subtypeInclusion_injective A (by
    rw [pushChain_singularBoundary, hz', singularBoundary_boundary, map_zero])
  have hmem : ∀ (s : ℝ), 0 < s → 6 * s ≤ R → ∀ x : A, p + s • (x : (EuclideanSpace ℝ (Fin 3))) ∈
      closedBall p R := by
    intro s hs hsR x
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    exact le_trans (by nlinarith [mem_closedBall_zero_iff.1 x.2.1]) hsR
  have key : ∀ (s : ℝ) (hs : 0 < s) (hsR : 6 * s ≤ R),
      fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p s)) = pushChain
        (⟨fun x => g (p + s • (x : (EuclideanSpace ℝ (Fin 3)))), hg.comp_continuous (by fun_prop) (hmem s hs hsR)⟩ :
          C(A, (EuclideanSpace ℝ (Fin 3)))) 2 z' := fun s hs hsR => by
    let j : C(A, closedBall p R) := ⟨fun x => ⟨p + s • (x : (EuclideanSpace ℝ (Fin 3))), hmem s hs hsR x⟩, by fun_prop⟩
    have e : (⟨fun x => p + s • x, continuous_const.add (continuous_id.const_smul s)⟩ :
        C((EuclideanSpace ℝ (Fin 3)), (EuclideanSpace ℝ (Fin 3)))).comp (subtypeInclusion A) =
            (subtypeInclusion (closedBall p R)).comp j :=
      ContinuousMap.ext fun _ => rfl
    rw [tetrahedronAt, ← pushChain_singularBoundary, ← hz', ← pushChain_comp, e, pushChain_comp,
      fieldPush_eq_pushChain hg, ← pushChain_comp]
    rfl
  let s : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * r + (t : ℝ) * r'
  have hs : ∀ t, 0 < s t ∧ 6 * s t ≤ R := fun t => by
    constructor <;> rcases eq_or_lt_of_le t.2.1 with h | h <;>
      simp only [s] <;> nlinarith [t.2.2, mul_pos hr' hr]
  rw [fieldDegree, fieldDegree, key r hr hrR, key r' hr' hrR']
  exact sphereDegree_pushChain_eq_of_homotopy (A := univ) (by simp [chainsWithin_univ]) hz'0
    ⟨fun q => g (p + s q.1 • (q.2 : (EuclideanSpace ℝ (Fin 3)))),
      hg.comp_continuous (by fun_prop) fun q => hmem _ (hs _).1 (hs _).2 _⟩
    (fun x _ => by simp [s]) (fun x _ => by simp [s]) fun t x _ =>
      h0 _ (hmem _ (hs t).1 (hs t).2 x) fun h => x.2.2
        ((smul_eq_zero.1 (add_eq_left.1 h)).resolve_left (hs t).1.ne')

/-- The degree on every small enough tetrahedron about a point is the index. -/
theorem fieldIndex_eq {p : (EuclideanSpace ℝ (Fin 3))} {R : ℝ}
    (hg : ContinuousOn g (closedBall p R))
    (h0 : ∀ x ∈ closedBall p R, x ≠ p → g x ≠ 0) {r : ℝ} (hr : 0 < r) (hrR : 6 * r ≤ R) :
    fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) = fieldIndex
        g p := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
      (tetrahedronAt p s)) =
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p r)) := by
    filter_upwards [Ioc_mem_nhdsGT hr] with s hs
    exact fieldDegree_tetrahedronAt_eq hg h0 hs.1 (by linarith [hs.2]) hr hrR
  have h : ∃ k, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p s)) = k :=
          ⟨_, hev⟩
  rw [fieldIndex, dif_pos h]
  obtain ⟨s, h1, h2⟩ := (hev.and h.choose_spec).exists
  exact h1.symm.trans h2

/-- A singular field on an open set, with finitely many possible zeros. -/
structure IsSingularField (E : Set (EuclideanSpace ℝ (Fin 3)))
    (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (P : Finset (EuclideanSpace ℝ (Fin 3))) : Prop where
  isOpen : IsOpen E
  continuousOn : ContinuousOn g E
  subset : ↑P ⊆ E
  ne_zero : ∀ x ∈ E, x ∉ P → g x ≠ 0

/-- Degrees add up along sums of multiples of cycles. -/
theorem sphereDegree_sum {ι : Type} (s : Finset ι) (k : ι → ℤ)
    (z : ι → singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    (hz : ∀ i ∈ s, z i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hz0 : ∀ i ∈ s, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (z i) = 0) :
    sphereDegree (∑ i ∈ s, k i • z i) = ∑ i ∈ s, k i * sphereDegree (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereDegree_zero]
  | @insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hz hz0
    obtain ⟨c, hc⟩ := exists_boundary_eq_of_cycle hz0.1
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sphereDegree_add (zsmul_mem hz.1 _)
        (by rw [map_zsmul, hz0.1, zsmul_zero]) (sum_mem fun i hi => zsmul_mem (hz.2 i hi) _)
        (by
          rw [map_sum]
          exact Finset.sum_eq_zero fun i hi => by rw [map_zsmul, hz0.2 i hi, zsmul_zero]),
      ih hz.2 hz0.2, sphereDegree_eq (zsmul_mem hz.1 _) (c := k a • c) (by rw [map_zsmul, hc]),
      chainDegree_zsmul (isCycleAway_of_boundary hz.1 hc), ← sphereDegree_eq hz.1 hc]

/-- On a cycle bounding in the domain the degree is the sum of the indices of the zeros, each as
often as the cycle encloses it. -/
theorem fieldDegree_eq_sum_index {P : Finset (EuclideanSpace ℝ (Fin 3))}
    (hg : IsSingularField E g P)
    {c : singularChains (EuclideanSpace ℝ (Fin 3)) 3} (hc : c ∈ chainsWithin E 3)
    (hz : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c ∈ chainsWithin (E \ ↑P) 2) :
    fieldDegree g (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c) =
      ∑ p ∈ P, fieldIndex g p * windingNumber (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c) p
          := by
  classical
  have hball : ∀ p ∈ P, ∃ r > 0, closedBall p (6 * r) ⊆ E ∧
      ∀ q ∈ P, q ≠ p → q ∉ closedBall p (6 * r) := fun p hp => by
    have hU : E \ ↑(P.erase p) ∈ 𝓝 p := (hg.isOpen.sdiff (P.erase p).finite_toSet.isClosed).mem_nhds
      ⟨hg.subset hp, by simp⟩
    obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 hU
    refine ⟨R / 6, by positivity, ?_, fun q hq hqp h => ?_⟩
    · rw [mul_div_cancel₀ R (by norm_num)]
      exact fun x hx => (hRU hx).1
    · rw [mul_div_cancel₀ R (by norm_num)] at h
      exact (hRU h).2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hqp, hq⟩))
  choose! r hr hrE hrP using hball
  have hoff : ∀ {B : Set (EuclideanSpace ℝ (Fin 3))} {p : (EuclideanSpace ℝ (Fin 3))}, p ∉ B → B ⊆
      {p}ᶜ := fun hp x hx h => hp (h ▸ hx)
  have hcq : ∀ q ∈ P, IsCycleAway ({q} : Set (EuclideanSpace ℝ (Fin 3))) c := fun q hq =>
    isCycleAway_succ.2 (chainsWithin_mono (hoff fun h => h.2 hq) hz)
  have htq : ∀ q ∈ P, ∀ p ∈ P, IsCycleAway ({q} : Set (EuclideanSpace ℝ (Fin 3)))
      (tetrahedronAt p (r p)) ∧
      chainDegree q (tetrahedronAt p (r p)) = if p = q then 1 else 0 := fun q hq p hp => by
    split_ifs with h
    · subst h
      exact ⟨isCycleAway_tetrahedronAt p (hr p hp).ne', chainDegree_tetrahedronAt p (hr p hp)⟩
    · have hm := chainsWithin_mono (hoff (hrP p hp q hq (Ne.symm h)))
        (tetrahedronAt_mem p (hr p hp).le)
      exact ⟨isCycleAway_succ.2 (singularBoundary_mem_chainsWithin hm),
        chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem hm)⟩
  let k : (EuclideanSpace ℝ (Fin 3)) → ℤ := fun p => windingNumber
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 c) p
  let d := c - ∑ p ∈ P, k p • tetrahedronAt p (r p)
  have hsum : ∀ q ∈ P, ∀ s ⊆ P, IsCycleAway ({q} : Set (EuclideanSpace ℝ (Fin 3)))
      (∑ p ∈ s, k p • tetrahedronAt p (r p)) ∧
      chainDegree q (∑ p ∈ s, k p • tetrahedronAt p (r p)) =
        ∑ p ∈ s, k p * if p = q then 1 else 0 := fun q hq s => by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨isCycleAway_succ.2 (by rw [map_zero]; exact zero_mem _),
        chainDegree_eq_zero_of_isNullAway (isNullAway_of_mem (zero_mem _))⟩
    | @insert a t ha ih =>
      intro hs
      rw [Finset.insert_subset_iff] at hs
      obtain ⟨h1, h2⟩ := htq q hq a hs.1
      obtain ⟨h3, h4⟩ := ih hs.2
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨?_, by rw [chainDegree_add (h1.zsmul _) h3, chainDegree_zsmul h1, h2, h4]⟩
      rw [IsCycleAway, map_add]
      exact add_mem (h1.zsmul _) h3
  have hdq : ∀ q ∈ P, IsNullAway ({q} : Set (EuclideanSpace ℝ (Fin 3))) d := fun q hq => by
    obtain ⟨h1, h2⟩ := hsum q hq P subset_rfl
    refine isNullAway_of_chainDegree_eq_zero (isCycleAway_sub (hcq q hq) h1) ?_
    rw [chainDegree_sub (hcq q hq) h1, h2, ← windingNumber_eq_chainDegree
      (chainsWithin_mono (hoff fun h => h.2 hq) hz) rfl]
    simp [k, hq]
  have htE : ∀ p ∈ P, tetrahedronAt p (r p) ∈ chainsWithin E 3 := fun p hp =>
    chainsWithin_mono (hrE p hp) (tetrahedronAt_mem p (hr p hp).le)
  obtain ⟨d', hd'⟩ := exists_pushChain_eq
    (show d ∈ chainsWithin E 3 from sub_mem hc (sum_mem fun p hp => zsmul_mem (htE p hp) _))
  have ht0 : ∀ p ∈ P, singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 (tetrahedronAt p (r p)) ∈
      chainsWithin (E \ ↑P) 2 := by
    intro p hp
    have h1 := singularBoundary_mem_chainsWithin (tetrahedronAt_mem p (hr p hp).le)
    have hsub : closedBall p (6 * r p) ∩ {p}ᶜ ⊆ E \ ↑P := fun x hx =>
      ⟨hrE p hp hx.1, fun hxP => hrP p hp x hxP hx.2 hx.1⟩
    exact chainsWithin_mono hsub
      (mem_chainsWithin_inter h1 (isCycleAway_succ.1 (htq p hp p hp).1))
  have hd'c : IsCycleAway (Subtype.val ⁻¹' (P : Set (EuclideanSpace ℝ (Fin 3))) : Set E) d' := by
    rw [isCycleAway_succ]
    have hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 d ∈ chainsWithin (E \ ↑P) 2 := by
      simp only [d, map_sub, map_sum, map_zsmul]
      exact sub_mem hz (sum_mem fun p hp => zsmul_mem (ht0 p hp) _)
    rw [← hd', ← pushChain_singularBoundary] at hb
    have h := chainRestriction_mem_preimage (U := E) hb
    rw [chainRestriction_pushChain] at h
    exact chainsWithin_mono (fun x hx => hx.2) h
  have hnull : IsNullAway (Subtype.val ⁻¹' (P : Set (EuclideanSpace ℝ (Fin 3))) : Set E) d' :=
    IsNullAway.of_pushChain P.finite_toSet.isClosed (hg.subset.trans hg.isOpen.interior_eq.ge)
      hd'c (by rw [hd']; exact IsNullAway.of_finite P.finite_toSet hdq)
  obtain ⟨a, ha⟩ := hnull
  let G : C(E, (EuclideanSpace ℝ (Fin 3))) := ⟨E.domRestrict g, hg.continuousOn.domRestrict⟩
  have hG : MapsTo G (Subtype.val ⁻¹' (P : Set (EuclideanSpace ℝ (Fin 3))))ᶜ
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx =>
    hg.ne_zero x x.2 hx
  have hd0 : sphereDegree (fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 d)) = 0 :=
      by
    rw [← hd', ← pushChain_singularBoundary, fieldPush_eq_pushChain hg.continuousOn,
      show singularBoundary E 2 d' = singularBoundary E 2 (d' - singularBoundary E 3 a) by
        rw [map_sub, singularBoundary_boundary, sub_zero], pushChain_singularBoundary]
    exact sphereDegree_boundary (pushChain_mem_chainsWithin G hG ha)
  have hz' : ∀ {w : singularChains (EuclideanSpace ℝ (Fin 3)) 3}, singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 2 w ∈ chainsWithin (E \ ↑P) 2 →
      fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 w) ∈ chainsWithin
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 ∧
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 1
          (fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2 w)) = 0 := fun hw =>
    ⟨fieldPush_mem (hg.continuousOn.mono sdiff_subset) (fun x hx => hg.ne_zero x hx.1 hx.2) hw,
      by rw [singularBoundary_fieldPush (hg.continuousOn.mono sdiff_subset) hw,
        singularBoundary_boundary, map_zero]⟩
  have hS : ∑ p ∈ P, k p • fieldPush g 2 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 2
      (tetrahedronAt p (r p))) ∈
      chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2 := sum_mem fun p hp => zsmul_mem
          (hz' (ht0 p hp)).1 _
  simp only [d, map_sub, map_sum, map_zsmul] at hd0
  rw [sphereDegree_sub (hz' hz).1 (hz' hz).2 hS (by
      rw [map_sum]
      exact Finset.sum_eq_zero fun p hp => by rw [map_zsmul, (hz' (ht0 p hp)).2, zsmul_zero]),
    sub_eq_zero, sphereDegree_sum _ _ _ (fun p hp => (hz' (ht0 p hp)).1)
      fun p hp => (hz' (ht0 p hp)).2] at hd0
  rw [fieldDegree, hd0]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← fieldIndex_eq (hg.continuousOn.mono (hrE p hp)) (fun x hx hxp => hg.ne_zero x (hrE p hp hx)
    fun hxP => hrP p hp x hxP hxp hx) (hr p hp) le_rfl, mul_comm]
  rfl

end Canon.FieldDegree

end
