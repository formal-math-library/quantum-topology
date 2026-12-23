/-
The intersection form of the triply periodic domains of a triple is symmetric.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.TripleShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CurveBalance
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry.Basic

/-!
# Symmetry of the intersection form of a triple

The boundary of a triply periodic domain has intersection number zero with every circle of the
triple.  Used for the circles of each of the three families this makes the pairing of the `b`-part
of one boundary with the `c`-part of another symmetric.

## Main results

* `FloerAnalysis.CurveBalance.boundary_balance`: the boundary of a domain against one circle.
* `FloerAnalysis.HasIntersectionPairing.symm`: **the intersection form is symmetric**.
-/

noncomputable section

open Set Filter Topology Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open BorderedFloer.IndexAdditivity
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b c : Fin d → Circle → S}

variable [RiemannSurface S]

namespace CurveBalance

/-- An embedded curve that is all of a set near one of its points is a branch there. -/
theorem isBranch_of_isCurveFamily (ha : IsCurveFamily a) (i : Fin d) {A : Set S}
    (hA : range (a i) ⊆ A) {R : Set S} (hR : IsClosed R) (hsub : A ⊆ range (a i) ∪ R) {θ : ℝ}
    (hθ : a i (Circle.exp θ) ∉ R) : IsBranch A (a i) θ where
  smooth := Eventually.of_forall fun t => ha.contMDiff i t
  velocity_ne := ha.velocity_ne_zero i _
  subset := hA
  near ρ hρ := by
    have hK : IsClosed (a i '' (Circle.exp '' Ioo (θ - ρ) (θ + ρ))ᶜ) :=
      ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo).isClosed_compl.isCompact
        |>.image (ha.continuous i)).isClosed
    have hnot : a i (Circle.exp θ) ∉ a i '' (Circle.exp '' Ioo (θ - ρ) (θ + ρ))ᶜ := by
      rintro ⟨s, hs, e⟩
      exact hs ⟨θ, ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩, (ha.injective i e).symm⟩
    filter_upwards [hK.isOpen_compl.mem_nhds hnot, hR.isOpen_compl.mem_nhds hθ] with x hx hxR hxA
    obtain ⟨s, rfl⟩ := (hsub hxA).resolve_right hxR
    obtain ⟨t, ht, rfl⟩ : s ∈ Circle.exp '' Ioo (θ - ρ) (θ + ρ) :=
      by_contra fun hs => hx ⟨s, hs, rfl⟩
    exact ⟨t, abs_lt.2 ⟨lt_sub_iff_add_lt'.2 ht.1, sub_lt_iff_lt_add'.2 ht.2⟩, rfl⟩

/-- The other circles of a family form a closed set with a closed one. -/
theorem isClosed_otherCircles (ha : IsCurveFamily a) {T : Set S} (hT : IsClosed T) (i : Fin d) :
    IsClosed (otherCircles a T i) :=
  hT.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (ha.continuous j)).isClosed)

/-- The circles of a family form a closed set. -/
theorem isClosed_circleSet (ha : IsCurveFamily a) : IsClosed (circleSet a) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (ha.continuous i)).isClosed

/-- **A boundary has intersection number zero with a circle.** -/
theorem boundary_balance (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hac : Crosses a c)
    (htri : circleSet a ∩ circleSet b ∩ circleSet c = ∅) {P : S → ℤ} {jb jc : Fin d → ℤ}
    (hP : ∀ x ∈ offTriple a b c, ∀ y ∈ connectedComponentIn (offTriple a b c) x, P y = P x)
    (hjb : ∀ j, HasCircleJump P (otherCircles b (circleSet a ∪ circleSet c) j) (b j) (jb j))
    (hjc : ∀ j, HasCircleJump P (otherCircles c (circleSet a ∪ circleSet b) j) (c j) (jc j))
    (i : Fin d) :
    ∑ j, jb j * algebraicIntersection (a i) (b j) +
      ∑ j, jc j * algebraicIntersection (a i) (c j) = 0 := by
  set B := otherCircles a (circleSet b ∪ circleSet c) i
  have hunion : (range (a i) ∪ B)ᶜ = offTriple a b c := by
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro x (h | (h | h) | h)
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h
        exact Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
    · rintro x ((h | h) | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
  have hai : ∀ s, a i s ∈ circleSet a := fun s => mem_iUnion.2 ⟨i, mem_range_self s⟩
  have hoth : ∀ s, a i s ∉ ⋃ j ∈ {j | j ≠ i}, range (a j) := fun s h => by
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (ha.disjoint hji) hj (mem_range_self s)
  -- one of the two families at a crossing with `a i`
  have hside : ∀ {g h : Fin d → Circle → S} {jg : Fin d → ℤ}, IsCurveFamily g → IsCurveFamily h →
      (∀ x, x ∈ circleSet a → x ∈ circleSet g → x ∉ circleSet h) →
      B = otherCircles a (circleSet g ∪ circleSet h) i →
      (∀ j, HasCircleJump P (otherCircles g (circleSet a ∪ circleSet h) j) (g j) (jg j)) →
      ∀ j φ, g j (Circle.exp φ) ∈ range (a i) → IsBranch B (g j) φ ∧
        ∀ᶠ t in 𝓝 φ, g j (Circle.exp t) ∉ range (a i) →
          HasJump P (g j) t (jg j) := by
    intro g h jg hg hh hex hBeq hjg j φ hmem
    have hma : g j (Circle.exp φ) ∈ circleSet a := by
      obtain ⟨s, hs⟩ := hmem
      exact hs ▸ hai s
    set R := otherCircles g (circleSet h ∪ ⋃ k ∈ {k | k ≠ i}, range (a k)) j
    have hR : IsClosed R := isClosed_otherCircles hg ((isClosed_circleSet hh).union
      ((Set.toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_range (ha.continuous k)).isClosed)) j
    have hnot : g j (Circle.exp φ) ∉ R := by
      rintro ((h' | h') | h')
      · exact hex _ hma (mem_iUnion.2 ⟨j, mem_range_self _⟩) h'
      · obtain ⟨s, hs⟩ := hmem
        exact hoth s (hs ▸ h')
      · obtain ⟨k, hkj, hk⟩ := mem_iUnion₂.1 h'
        exact disjoint_left.1 (hg.disjoint hkj) hk (mem_range_self _)
    refine ⟨isBranch_of_isCurveFamily hg j ?_ hR ?_ hnot, ?_⟩
    · rw [hBeq]
      exact fun x hx => Or.inl (Or.inl (mem_iUnion.2 ⟨j, hx⟩))
    · rw [hBeq]
      rintro x ((hx | hx) | hx)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        by_cases hkj : k = j
        · exact Or.inl (hkj ▸ hk)
        · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨k, hkj, hk⟩))
      · exact Or.inr (Or.inl (Or.inl hx))
      · exact Or.inr (Or.inl (Or.inr hx))
    · filter_upwards [((hg.continuous j).comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
        (hR.isOpen_compl.mem_nhds hnot)] with t ht hta
      have h1 : g j (Circle.exp t) ∉ otherCircles g (circleSet a ∪ circleSet h) j := by
        rintro ((h' | h') | h')
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h'
          by_cases hki : k = i
          · exact hta (hki ▸ hk)
          · exact ht (Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩)))
        · exact ht (Or.inl (Or.inl h'))
        · exact ht (Or.inr h')
      refine (hjg j _ h1).mono fun ε hε => ?_
      simpa [sidePoint, sub_eq_add_neg] using hε
  have hnt : ∀ x, x ∈ circleSet a → x ∈ circleSet b → x ∉ circleSet c := fun x h1 h2 h3 =>
    (htri.subset ⟨⟨h1, h2⟩, h3⟩ : x ∈ (∅ : Set S))
  have h := sum_mul_algebraicIntersection_eq_zero (f := P) (c := a i) (B := B)
    (g := Sum.elim b c) (k := Sum.elim jb jc) ?_ (isClosed_otherCircles ha
      ((isClosed_circleSet hb).union (isClosed_circleSet hc)) i)
    (fun θ => isBranch_of_isCurveFamily ha i subset_rfl isClosed_empty subset_union_left
      (notMem_empty _)) ?_ ?_ ?_ ?_ ?_
  · rw [Fintype.sum_sum_type] at h
    exact h
  · intro x hx y hy
    rw [hunion] at hy
    exact hP x (hunion ▸ hx) y hy
  · rintro s ((h | h) | h)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
      exact ⟨Sum.inl j, t, ht⟩
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
      exact ⟨Sum.inr j, t, ht⟩
    · exact absurd h (hoth s)
  · rintro (j | j) (j' | j') t t' he ⟨s, hs⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr] at he hs
    · obtain rfl : j = j' := by_contra fun hne =>
        disjoint_left.1 (hb.disjoint hne) (mem_range_self t) ⟨t', he.symm⟩
      exact ⟨rfl, hb.injective j he⟩
    · exact absurd (mem_iUnion.2 ⟨j', ⟨t', he.symm⟩⟩ : b j t ∈ circleSet c)
        (hnt _ (hs ▸ hai s) (mem_iUnion.2 ⟨j, mem_range_self t⟩))
    · exact absurd (mem_iUnion.2 ⟨j, mem_range_self t⟩)
        (hnt _ (hs ▸ hai s) (mem_iUnion.2 ⟨j', t', he.symm⟩))
    · obtain rfl : j = j' := by_contra fun hne =>
        disjoint_left.1 (hc.disjoint hne) (mem_range_self t) ⟨t', he.symm⟩
      exact ⟨rfl, hc.injective j he⟩
  · rintro (j | j)
    exacts [finite_crossings ha hb hab i j, finite_crossings ha hc hac i j]
  · rintro (j | j) φ hφ
    · exact hside hb hc hnt rfl hjb j φ hφ
    · exact hside hc hb (fun x h1 h2 h3 => hnt x h1 h3 h2)
        (by rw [union_comm (circleSet c)]) hjc j φ hφ
  · rintro (j | j) s t he
    · rcases lt_or_gt_of_ne (hab i j s t he) with h | h
      · simp only [crossingSign, Sum.elim_inl, sign_neg h]; decide
      · simp only [crossingSign, Sum.elim_inl, sign_pos h]; decide
    · rcases lt_or_gt_of_ne (hac i j s t he) with h | h
      · simp only [crossingSign, Sum.elim_inr, sign_neg h]; decide
      · simp only [crossingSign, Sum.elim_inr, sign_pos h]; decide

end CurveBalance

open CurveBalance

/-- **The intersection form is symmetric.** -/
theorem HasIntersectionPairing.symm {z : S} (hT : IsPointedTriple a b c z) {P P' : S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) : HasIntersectionPairing a b c z P' P q := by
  obtain ⟨-, ⟨ae, ad, -⟩, ⟨be, bd, -⟩, ⟨ce, cd, -⟩, hab, hac, hbc, htri⟩ := hT
  have fa := Diag.isCurveFamily_of_isSmoothEmbedding ae ad
  have fb := Diag.isCurveFamily_of_isSmoothEmbedding be bd
  have fc := Diag.isCurveFamily_of_isSmoothEmbedding ce cd
  have hx : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun h i j s t e h0 => h i j s t e (by simp [crossingSign, h0])
  have hx' : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g' g :=
    fun h i j s t e h0 => h j i t s e.symm (by
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap]; simp [crossingSign, h0])
  obtain ⟨ja, jb, jc, ja', jb', jc', hP, hP', rfl⟩ := h
  refine ⟨_, _, _, _, _, _, hP', hP, ?_⟩
  -- the three relations
  have rA : ∀ {Q : S → ℤ} {ka kb kc : Fin d → ℤ}, HasPeriodicBoundary a b c z Q ka kb kc → ∀ i,
      ∑ j, kb j * algebraicIntersection (a i) (b j) +
        ∑ j, kc j * algebraicIntersection (a i) (c j) = 0 := fun h => by
    obtain ⟨hcon, -, -, hb, hc⟩ := h
    exact boundary_balance fa fb fc (hx hab) (hx hac) htri hcon hb hc
  have rB : ∀ i, ∑ j, ja' j * algebraicIntersection (b i) (a j) +
      ∑ j, jc' j * algebraicIntersection (b i) (c j) = 0 := by
    obtain ⟨hcon, -, ha, -, hc⟩ := hP'
    have e : offTriple b a c = offTriple a b c := by
      simp only [offTriple, union_comm (circleSet b) (circleSet a)]
    refine boundary_balance fb fa fc (hx' hab) (hx hbc) ?_ (e ▸ hcon) ?_ ?_
    · rw [inter_comm (circleSet b)]; exact htri
    · exact ha
    · intro j; rw [union_comm (circleSet b)]; exact hc j
  have rC : ∀ i, ∑ j, ja' j * algebraicIntersection (c i) (a j) +
      ∑ j, jb' j * algebraicIntersection (c i) (b j) = 0 := by
    obtain ⟨hcon, -, ha, hb, -⟩ := hP'
    have e : offTriple c a b = offTriple a b c := by
      simp only [offTriple, union_comm (circleSet c), union_assoc]
    refine boundary_balance fc fa fb (hx' hac) (hx' hbc) ?_ (e ▸ hcon) ?_ ?_
    · rw [inter_assoc, inter_comm]; exact htri
    · intro j; rw [union_comm (circleSet c)]; exact ha j
    · intro j; rw [union_comm (circleSet c)]; exact hb j
  have e₁ : ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) =
      -∑ k, ∑ j, ja' k * jc j * algebraicIntersection (a k) (c j) := by
    calc ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j)
        = ∑ i, jb i * ∑ j, jc' j * algebraicIntersection (b i) (c j) :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = ∑ i, jb i * -∑ k, ja' k * algebraicIntersection (b i) (a k) :=
          Finset.sum_congr rfl fun i _ => by rw [eq_neg_of_add_eq_zero_right (rB i)]
      _ = ∑ k, ja' k * ∑ i, jb i * algebraicIntersection (a k) (b i) := by
          simp only [algebraicIntersection_swap (a _) (b _), Finset.mul_sum,
            Finset.sum_neg_distrib, mul_neg, neg_neg]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = _ := by
          simp only [eq_neg_of_add_eq_zero_left (rA hP _), mul_neg, Finset.mul_sum,
            Finset.sum_neg_distrib, mul_assoc]
  have e₂ : ∑ i, ∑ j, jb' i * jc j * algebraicIntersection (b i) (c j) =
      -∑ k, ∑ j, ja' k * jc j * algebraicIntersection (a k) (c j) := by
    calc ∑ i, ∑ j, jb' i * jc j * algebraicIntersection (b i) (c j)
        = ∑ j, jc j * -∑ i, jb' i * algebraicIntersection (c j) (b i) := by
          simp only [algebraicIntersection_swap (b _) (c _), Finset.mul_sum,
            Finset.sum_neg_distrib, mul_neg, neg_neg]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, jc j * ∑ k, ja' k * algebraicIntersection (c j) (a k) :=
          Finset.sum_congr rfl fun j _ => by rw [← eq_neg_of_add_eq_zero_left (rC j)]
      _ = _ := by
          simp only [algebraicIntersection_swap (a _) (c _), Finset.mul_sum, mul_neg,
            Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun i _ => by ring)
  rw [e₁, e₂]

/-- The matrix of intersection numbers of periodic domains of a triple is symmetric. -/
theorem HasIntersectionPairing.isSymm_matrix {z : S} (hT : IsPointedTriple a b c z) {ι : Type*}
    {P : ι → S → ℤ} {M : Matrix ι ι ℤ} (hS : HasFreeSides a b c)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) : M.IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have h := (hM i j).symm hT
  obtain ⟨_, _, _, _, _, _, h₁, h₂, -⟩ := id h
  rw [(hM j i).eq_sum hS h₁ h₂ (fun _ _ => rfl) fun _ _ => rfl,
    h.eq_sum hS h₁ h₂ (fun _ _ => rfl) fun _ _ => rfl]

end FloerAnalysis

end
