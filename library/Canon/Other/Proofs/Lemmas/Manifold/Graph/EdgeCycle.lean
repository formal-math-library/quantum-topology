import Canon.Other.Proofs.Lemmas.Manifold.Graph.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutProfile

/-!
# Classes of the cycles of a graph

A cycle of distinct arcs of a closed ribbon graph in space, each with a direction and each meeting
the next in a coupon, is followed by a continuously differentiable closed curve in the graph. So
it gives a class on the complement of the graph in the sphere that takes `1` or `-1` on the
meridians of its arcs and `0` on those of all other strands. So does a closed strand.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_hom_edgeCycle`
* `Canon.EmbeddedRibbonGraph.exists_hom_loopCycle`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real Fin.CommRing

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parameter on one piece of a chain: still at both ends. -/
private def step (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

/-- The curve that follows the pieces `F` one after the other, `N` of them in unit time. -/
private def chain (N : ℕ) (F : ℤ → ℝ → E3) (t : ℝ) : E3 :=
  F ⌊(N : ℝ) * t⌋ (step (Int.fract ((N : ℝ) * t)))

private lemma step_mem (x : ℝ) : step x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma periodic_chain {N : ℕ} {F : ℤ → ℝ → E3} (hF : Periodic F (N : ℤ)) :
    Periodic (chain N F) 1 := fun t => by
  have h : (N : ℝ) * (t + 1) = (N : ℝ) * t + ((N : ℤ) : ℝ) := by push_cast; ring
  rw [chain, chain, h, Int.floor_add_intCast, Int.fract_add_intCast, hF]

private lemma contDiff_chain {N : ℕ} {F : ℤ → ℝ → E3}
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (Icc 0 1)) (hjoin : ∀ i, F i 1 = F (i + 1) 0) :
    ContDiff ℝ 1 (chain N F) := by
  have hstep : ContDiff ℝ 1 step :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro t
  have hlin : ContDiff ℝ 1 fun s : ℝ => (N : ℝ) * s := contDiff_const.mul contDiff_id
  set x := (N : ℝ) * t
  by_cases hx : Int.fract x = 0
  · -- near a joint the chain rests
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 hx
    refine (contDiffAt_const (c := F m 0)).congr_of_eventuallyEq ?_
    filter_upwards [hlin.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (show x - 1 / 4 < x by linarith) (show x < x + 1 / 4 by linarith))] with s hs
    obtain ⟨h1, h2⟩ := hs
    rw [← hm] at h1 h2
    rcases lt_or_ge ((N : ℝ) * s) m with hlt | hge
    · have hfl : ⌊(N : ℝ) * s⌋ = m - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
        push_cast; linarith⟩
      rw [chain, hfl, step, Real.smoothTransition.one_of_one_le, hjoin, sub_add_cancel]
      rw [Int.fract, hfl]
      push_cast
      linarith
    · have hfl : ⌊(N : ℝ) * s⌋ = m := Int.floor_eq_iff.2 ⟨hge, by linarith⟩
      rw [chain, hfl, step, Real.smoothTransition.zero_of_nonpos]
      rw [Int.fract, hfl]
      linarith
  · have h0 : (⌊x⌋ : ℝ) < x := by
      rw [← sub_pos]
      exact lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
    have h1 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
    have hG : ContDiff ℝ 1 fun s : ℝ => step ((N : ℝ) * s - ⌊x⌋) :=
      hstep.comp (hlin.sub contDiff_const)
    refine ((hF ⌊x⌋).comp_contDiff hG fun s => step_mem _).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hlin.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h0 h1)] with s hs
    have hfl : ⌊(N : ℝ) * s⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩
    rw [chain, Int.fract, hfl]
    rfl

/-- The time at which a piece has the parameter `y`. -/
private def timeAt (y : ℝ) : ℝ := (transitionInv y + 1) / 3

private lemma step_timeAt {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : step (timeAt y) = y := by
  rw [step, timeAt, show 3 * ((transitionInv y + 1) / 3) - 1 = transitionInv y by ring]
  exact (transitionInv_spec hy).2

private lemma timeAt_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : timeAt y ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h, -⟩ := transitionInv_spec hy
  constructor <;> rw [timeAt] <;> linarith [h.1, h.2]

private lemma eq_timeAt {x y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (h : step x = y) : x = timeAt y := by
  have h0 : 0 < 3 * x - 1 := by
    by_contra hle
    rw [step, Real.smoothTransition.zero_of_nonpos (not_lt.1 hle)] at h
    linarith [hy.1]
  have h1 : 3 * x - 1 < 1 := by
    by_contra hle
    rw [step, Real.smoothTransition.one_of_one_le (not_lt.1 hle)] at h
    linarith [hy.2]
  obtain ⟨hm, he⟩ := transitionInv_spec (Ioo_subset_Icc_self hy)
  have := smoothTransition_strictMonoOn.injOn hm ⟨h0.le, h1.le⟩ (he.trans h.symm)
  rw [timeAt]
  linarith

private lemma strictMonoOn_transitionInv : StrictMonoOn transitionInv (Icc 0 1) := by
  intro a ha b hb hab
  by_contra hle
  have := Real.smoothTransition.monotone (not_lt.1 hle)
  rw [(transitionInv_spec ha).2, (transitionInv_spec hb).2] at this
  linarith

namespace EmbeddedRibbonGraph

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) E3)

/-- The cores of the arcs are smooth in the parameter. -/
private lemma contDiffOn_curve_edge (i : Fin T.numEdges) :
    ContDiffOn ℝ 1 (T.curve (.inr i)) (Icc 0 1) :=
  ((contMDiffOn_iff_contDiffOn.1
    ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)).comp_contMDiffOn
      (T.smooth_edge i))).of_le (by simp))

/-- The parameter of an arc in a given direction. -/
private def along (fwd : Bool) (t : ℝ) : ℝ := if fwd then t else 1 - t

/-- A closed strand gives a class that is `1` on its meridians and `0` on those of the others. -/
theorem exists_hom_loopCycle (i : Fin T.numLoops) :
    ∃ χ : singularHomology 1 ↥(toSphereThree '' T.image)ᶜ →+ ℤ,
      (∀ (γ₀ : ℝ → E3) (γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ))
        (h : AreDisjointLoops γ₀ (T.curve (.inl i))),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
          χ (loopHomologyClass γ) = Canon.linkingNumber h) ∧
      ∀ (e : T.Strand) (γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' T.image)
          (fun t => toSphereThree (T.curve e t)) (T.domain e) γ →
        χ (loopHomologyClass γ) = if e = .inl i then 1 else 0 := by
  obtain ⟨χ, hlk, hval⟩ := T.exists_hom_cycle
    (α := T.curve (.inl i))
    ((T.isFramedLinkBand.contMDiff_proj i).contDiff.of_le (by simp))
    (fun t => congrArg (fun q : TangentBundle (𝓡 3) E3 => q.proj)
      (T.isFramedLinkBand.periodic i t))
    (fun t => Or.inl (mem_iUnion.2 ⟨.inl i, t, mem_univ _, rfl⟩))
  refine ⟨χ, hlk, fun e γ hγ => ?_⟩
  split_ifs with he
  · subst he
    refine (hval _ γ hγ).2 true id continuousOn_id (if_pos rfl ▸ strictMonoOn_id)
      fun τ _ => ⟨rfl, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := (T.isFramedLinkBand.injective i i τ t ht.symm).2
    exact ⟨k, hk⟩
  · refine (hval e γ hγ).1 fun τ hτ ⟨t, ht⟩ => ?_
    rcases e with j | j
    · exact he (congrArg Sum.inl (T.isFramedLinkBand.injective i j t τ ht).1.symm)
    · exact T.loop_ne_edge i j t τ (interior_subset hτ) ht

/-- **The class of a cycle of arcs.** Distinct arcs, each run forwards for `true` and backwards
for `false`, each ending in a coupon in which the next starts, give a class on the complement of
the graph in the sphere: the linking number with a closed curve along them. It takes `1` on the
meridians of an arc run forwards, `-1` if backwards and `0` on those of all other strands. -/
theorem exists_hom_edgeCycle {n : ℕ} [NeZero n] (edge : Fin n → Fin T.numEdges)
    (fwd : Fin n → Bool) (hinj : Injective edge)
    (hjoin : ∀ k : Fin n, ∃ c, ∃ p ∈ Icc (0 : ℝ × ℝ) 1, ∃ q ∈ Icc (0 : ℝ × ℝ) 1,
      T.coupon c p = T.curve (.inr (edge k)) (if fwd k then 1 else 0) ∧
      T.coupon c q = T.curve (.inr (edge (k + 1))) (if fwd (k + 1) then 0 else 1)) :
    ∃ (α : ℝ → E3) (χ : singularHomology 1 ↥(toSphereThree '' T.image)ᶜ →+ ℤ),
      ContDiff ℝ 1 α ∧ Periodic α 1 ∧
      range α ⊆ (⋃ k, T.curve (.inr (edge k)) '' Icc 0 1) ∪
        ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1 ∧
      (∀ (γ₀ : ℝ → E3) (γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)) (h : AreDisjointLoops γ₀ α),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (γ₀ t)) →
          χ (loopHomologyClass γ) = Canon.linkingNumber h) ∧
      (∀ (e : T.Strand) (γ : C(Circle, ↥(toSphereThree '' T.image)ᶜ)),
        IsMeridianLoop (ManifoldOrientation.sphere 3) (toSphereThree '' T.image)
          (fun t => toSphereThree (T.curve e t)) (T.domain e) γ →
        (∀ k, e = .inr (edge k) → χ (loopHomologyClass γ) = if fwd k then 1 else -1) ∧
          ((∀ k, e ≠ .inr (edge k)) → χ (loopHomologyClass γ) = 0)) ∧
      ∀ k, ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ u : ℝ, α u = T.curve (.inr (edge k)) τ ∧
        ∀ t, α t = T.curve (.inr (edge k)) τ → ∃ j : ℤ, t = u + j := by
  classical
  choose c p hp q hq hcp hcq using hjoin
  -- the pieces: arcs at even times, segments in the coupons at odd times
  let piece : Fin n ⊕ Fin n → ℝ → E3 := Sum.elim
    (fun k x => T.curve (.inr (edge k)) (along (fwd k) x))
    (fun k x => T.coupon (c k) (AffineMap.lineMap (p k) (q k) x))
  let slot : ℤ → Fin n ⊕ Fin n := fun i =>
    if Even i then .inl ((i / 2 : ℤ) : Fin n) else .inr ((i / 2 : ℤ) : Fin n)
  let F : ℤ → ℝ → E3 := fun i => piece (slot i)
  have hC : ∀ i, ContDiffOn ℝ 1 (F i) (Icc 0 1) := fun i => by
    rcases hi : slot i with k | k <;> simp only [F, hi, piece, Sum.elim_inl, Sum.elim_inr]
    · refine (T.contDiffOn_curve_edge (edge k)).comp
        (g := T.curve (.inr (edge k))) (f := along (fwd k)) ?_ ?_
      · cases fwd k
        · exact ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffOn.congr
            fun x _ => by simp [along]
        · exact contDiff_id.contDiffOn.congr fun x _ => by simp [along]
      · intro x hx
        rw [along]
        split_ifs
        exacts [hx, ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    · exact (((T.smooth_coupon (c k)).contDiff.of_le (by simp)).comp
        (show ContDiff ℝ 1 fun x : ℝ => AffineMap.lineMap (p k) (q k) x by
          simp only [AffineMap.lineMap_apply_module]
          fun_prop)).contDiffOn
  have hdiv : ∀ i : ℤ, (Even i → (i + 1) / 2 = i / 2 ∧ ¬ Even (i + 1)) ∧
      (¬ Even i → (i + 1) / 2 = i / 2 + 1 ∧ Even (i + 1)) := fun i => by
    simp only [Int.even_iff]
    omega
  have hJ : ∀ i, F i 1 = F (i + 1) 0 := fun i => by
    by_cases hi : Even i
    · obtain ⟨h1, h2⟩ := (hdiv i).1 hi
      simp only [F, slot, if_pos hi, if_neg h2, h1, piece, Sum.elim_inl, Sum.elim_inr,
        AffineMap.lineMap_apply_zero, hcp]
      cases fwd _ <;> simp [along]
    · obtain ⟨h1, h2⟩ := (hdiv i).2 hi
      simp only [F, slot, if_neg hi, if_pos h2, h1, piece, Sum.elim_inl, Sum.elim_inr,
        AffineMap.lineMap_apply_one, hcq, Int.cast_add, Int.cast_one]
      cases fwd _ <;> simp [along]
  have hP : Periodic F ((2 * n : ℕ) : ℤ) := fun i => by
    have h1 : (i + ((2 * n : ℕ) : ℤ)) / 2 = i / 2 + (n : ℤ) := by push_cast; omega
    have h2 : Even (i + ((2 * n : ℕ) : ℤ)) ↔ Even i := by simp [Int.even_add]
    simp only [F, slot, h1, h2, Int.cast_add, Int.cast_natCast, Fin.natCast_self, add_zero]
  set α := chain (2 * n) F
  have hαC : ContDiff ℝ 1 α := contDiff_chain hC hJ
  have hαP : Periodic α 1 := periodic_chain hP
  have hconv : Convex ℝ (Icc (0 : ℝ × ℝ) 1) := by
    rw [show Icc (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from (Icc_prod_Icc ..).symm]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hseg : ∀ k : Fin n, ∀ x ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (p k) (q k) x ∈ Icc (0 : ℝ × ℝ) 1 := fun k x hx =>
    hconv.lineMap_mem (hp k) (hq k) hx
  have hcases : ∀ t, (∃ k, ∃ x ∈ Icc (0 : ℝ) 1, α t = T.curve (.inr (edge k)) (along (fwd k) x) ∧
      Even ⌊((2 * n : ℕ) : ℝ) * t⌋ ∧ ((⌊((2 * n : ℕ) : ℝ) * t⌋ / 2 : ℤ) : Fin n) = k ∧
      x = step (Int.fract (((2 * n : ℕ) : ℝ) * t))) ∨
      α t ∈ ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1 := fun t => by
    by_cases hi : Even ⌊((2 * n : ℕ) : ℝ) * t⌋
    · refine Or.inl ⟨_, _, step_mem _, ?_, hi, rfl, rfl⟩
      simp only [α, chain, F, slot, if_pos hi, piece, Sum.elim_inl]
    · set k : Fin n := ((⌊((2 * n : ℕ) : ℝ) * t⌋ / 2 : ℤ) : Fin n)
      refine Or.inr (mem_iUnion.2 ⟨c k, _,
        hseg k _ (step_mem (Int.fract (((2 * n : ℕ) : ℝ) * t))), ?_⟩)
      simp only [α, chain, F, slot, if_neg hi, piece, Sum.elim_inr]
      rfl
  have halong : ∀ (b : Bool) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → along b x ∈ Icc (0 : ℝ) 1 :=
    fun b x hx => by
      rw [along]
      split_ifs
      exacts [hx, ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  have hrange : range α ⊆ (⋃ k, T.curve (.inr (edge k)) '' Icc 0 1) ∪
      ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
    rintro _ ⟨t, rfl⟩
    rcases hcases t with ⟨k, x, hx, h, -⟩ | h
    · exact Or.inl (mem_iUnion.2 ⟨k, _, halong _ hx, h.symm⟩)
    · exact Or.inr h
  have hαT : ∀ t, α t ∈ T.image := fun t => by
    rcases hrange ⟨t, rfl⟩ with h | h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨.inr (edge k), hk⟩)
    · exact Or.inr h
  -- an interior point of an arc is reached at one time only
  let u : Fin n → ℝ → ℝ := fun k τ => (2 * (k : ℕ) + timeAt (along (fwd k) τ)) / (2 * n : ℕ)
  have hn : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by
    have := NeZero.pos n
    positivity
  have hu : ∀ k, ∀ τ ∈ Ioo (0 : ℝ) 1, α (u k τ) = T.curve (.inr (edge k)) τ ∧
      ∀ t, α t = T.curve (.inr (edge k)) τ → ∃ j : ℤ, t = u k τ + j := by
    intro k τ hτ
    have hy : along (fwd k) τ ∈ Ioo (0 : ℝ) 1 := by
      rw [along]
      split_ifs
      exacts [hτ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
    have hback : along (fwd k) (along (fwd k) τ) = τ := by cases fwd k <;> simp [along]
    constructor
    · have hx : ((2 * n : ℕ) : ℝ) * u k τ = ((2 * (k : ℕ) : ℤ) : ℝ) + timeAt (along (fwd k) τ) := by
        simp only [u]
        rw [mul_div_cancel₀ _ hn.ne']
        push_cast
        ring
      obtain ⟨h0, h1⟩ := timeAt_mem (Ioo_subset_Icc_self hy)
      have hfl : ⌊((2 * n : ℕ) : ℝ) * u k τ⌋ = (2 * (k : ℕ) : ℤ) := by
        rw [hx, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩, add_zero]
      have he : Even (2 * (k : ℕ) : ℤ) := ⟨_, two_mul _⟩
      have hk2 : (((2 * (k : ℕ) : ℤ) / 2 : ℤ) : Fin n) = k := by
        rw [Int.mul_ediv_cancel_left _ two_ne_zero, Int.cast_natCast, Fin.cast_val_eq_self]
      simp only [α, chain, F, slot, piece, Int.fract, hfl, if_pos he, hk2, Sum.elim_inl]
      rw [hx, add_sub_cancel_left, step_timeAt (Ioo_subset_Icc_self hy), hback]
    · intro t ht
      rcases hcases t with ⟨k', x, hx, h, hev, hk', hxs⟩ | h
      swap
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        rw [ht] at hc'
        exact absurd hc' (T.edge_notMem_coupon (edge k) τ hτ c')
      have hkk := T.injOn_edge (x₁ := (edge k', along (fwd k') x)) (x₂ := (edge k, τ))
        (halong _ hx) (Ioo_subset_Icc_self hτ) (h.symm.trans ht)
      simp only [Prod.mk.injEq] at hkk
      obtain ⟨hk1, hk3⟩ := hkk
      obtain rfl := hinj hk1
      have hxy : x = along (fwd k') τ := by
        rw [← hk3]; cases fwd k' <;> simp [along]
      have hfract := eq_timeAt hy (hxs.symm.trans hxy)
      obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hev
      rw [hj, Int.mul_ediv_cancel_left _ two_ne_zero] at hk'
      obtain ⟨a, ha⟩ : (n : ℤ) ∣ j - ((k' : ℕ) : ℤ) := by
        rw [← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        show (((k' : ℕ) : ℤ) : Fin (m + 1)) = (j : Fin (m + 1))
        rw [hk', Int.cast_natCast, Fin.cast_val_eq_self]
      refine ⟨a, ?_⟩
      simp only [u]
      have hN : ((2 * n : ℕ) : ℝ) * t = 2 * (j : ℝ) + timeAt (along (fwd k') τ) := by
        rw [← hfract, Int.fract, hj]
        push_cast
        ring
      have hj' : (j : ℝ) = ((k' : ℕ) : ℝ) + (n : ℝ) * a := by
        exact_mod_cast (show j = ((k' : ℕ) : ℤ) + (n : ℤ) * a by omega)
      rw [hj'] at hN
      field_simp
      push_cast at hN ⊢
      linarith
  obtain ⟨χ, hlk, hval⟩ := T.exists_hom_cycle hαC hαP hαT
  refine ⟨α, χ, hαC, hαP, hrange, hlk, fun e γ hγ => ⟨fun k he => ?_, fun hne => ?_⟩,
    fun k τ hτ => ⟨u k τ, hu k τ hτ⟩⟩
  · subst he
    have hint : interior (T.domain (.inr (edge k))) = Ioo 0 1 := interior_Icc
    have hta : StrictMonoOn timeAt (Icc 0 1) := fun a ha b hb hab => by
      have := strictMonoOn_transitionInv ha hb hab
      simp only [timeAt]
      linarith
    have htc : ContinuousOn timeAt (Icc 0 1) :=
      (continuousOn_transitionInv.add continuousOn_const).div_const _
    refine (hval _ γ hγ).2 (fwd k) (u k) ?_ ?_ fun τ hτ => hu k τ (hint ▸ hτ)
    · refine (continuousOn_const.add (htc.comp ?_ fun τ hτ => halong _ ?_)).div_const _
      · cases fwd k
        · exact ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).congr
            fun x _ => by simp [along]
        · exact continuousOn_id.congr fun x _ => by simp [along]
      · exact Ioo_subset_Icc_self (hint ▸ hτ)
    · rw [hint]
      cases hk : fwd k <;> simp only [Bool.false_eq_true, if_false, if_true]
      · intro a ha b hb hab
        have := hta (halong false (Ioo_subset_Icc_self hb)) (halong false (Ioo_subset_Icc_self ha))
          (by simp only [along, Bool.false_eq_true, if_false]; linarith)
        simp only [u, hk]
        gcongr
      · intro a ha b hb hab
        have := hta (halong true (Ioo_subset_Icc_self ha)) (halong true (Ioo_subset_Icc_self hb))
          (by simpa [along] using hab)
        simp only [u, hk]
        gcongr
  · refine (hval e γ hγ).1 fun τ hτ h => ?_
    rcases e with i | i
    · rcases hrange h with h | h
      · obtain ⟨k, t, ht, h⟩ := mem_iUnion.1 h
        exact T.loop_ne_edge i (edge k) τ t ht h.symm
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        exact T.loop_notMem_coupon i τ c' hc'
    · have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by rwa [← interior_Icc]
      rcases hrange h with h | h
      · obtain ⟨k, t, ht, h⟩ := mem_iUnion.1 h
        exact hne k (congrArg Sum.inr (congrArg Prod.fst (T.injOn_edge (x₁ := (i, τ))
          (x₂ := (edge k, t)) (Ioo_subset_Icc_self hτ') ht h.symm)))
      · obtain ⟨c', hc'⟩ := mem_iUnion.1 h
        exact T.edge_notMem_coupon i τ hτ' c' hc'

end EmbeddedRibbonGraph

end Canon

end
