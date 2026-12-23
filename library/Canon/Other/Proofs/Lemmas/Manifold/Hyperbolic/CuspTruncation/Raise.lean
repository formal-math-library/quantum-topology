import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEmbedding

/-!
# Truncating higher

A horoball truncation can be pushed along the cusps to any greater heights, by a homotopy of the
inclusion in the quotient, with the same tori.

## Main results

* `Canon.IsHoroballTruncationBy.exists_raise`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

/-- The part of an end above a height is the image of that horoball. -/
theorem IsCuspEnds.image_lt_eq {η : ι → ℝ}
    {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    (hE : IsCuspEnds g h a b j e η E) {i : ι} (hab : LinearIndependent ℝ ![a i, b i]) {c : ℝ}
    (hc : η i ≤ c) : E i '' {p | c < p.2} =
      Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) ''
        ((fun p => g i • p) '' {p : UpperHalfSpace3 | c < p.height}) := by
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨z, w⟩, t⟩, ht, rfl⟩
    change c < t at ht
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨u, rfl⟩ := Circle.exp_surjective w
    refine ⟨⟨(s / (2 * Real.pi) : ℝ) * a i + (u / (2 * Real.pi) : ℝ) * b i, t,
      ((hE.eta_pos i).trans_le hc).trans ht⟩, ht, ?_⟩
    refine ((hE.apply_eq i _ _ _ (hc.trans_lt ht) rfl).symm.trans ?_)
    congr 2
    refine Prod.ext ?_ ?_ <;> congr 1 <;> field_simp
  · rintro _ ⟨p, hp, rfl⟩
    let B := basisOfLinearIndependentOfCardEqFinrank hab (by simp [Complex.finrank_real_complex])
    have hB : ⇑B = ![a i, b i] := coe_basisOfLinearIndependentOfCardEqFinrank hab _
    refine ⟨((Circle.exp (2 * Real.pi * B.repr p.base 0),
      Circle.exp (2 * Real.pi * B.repr p.base 1)), p.height), hp,
      hE.apply_eq i _ _ p (hc.trans_lt hp) ?_⟩
    conv_lhs => rw [← B.sum_repr p.base]
    simp [Fin.sum_univ_two, hB, Complex.real_smul]

namespace IsHoroballTruncationBy

/-- A truncation can be raised to any greater heights by a homotopy of the inclusion. -/
theorem exists_raise [Finite ι] (H : IsHoroballTruncationBy Γ g h a b j e) {h' : ι → ℝ}
    (hh : ∀ i, h i ≤ h' i) : ∃ j' : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3,
      IsHoroballTruncationBy Γ g h' a b j' e ∧
      ∃ G : C(M × I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3),
        ∀ x, G (x, 0) = j x ∧ G (x, 1) = j' x := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.compactSpace
  have hinj := hE.isOpenEmbedding.injective
  set c : ι → ℝ := fun i => (η i + h i) / 2 with hc
  have hc1 : ∀ i, η i < c i := fun i => by simp only [hc]; linarith [hE.eta_lt i]
  have hc2 : ∀ i, c i < h i := fun i => by simp only [hc]; linarith [hE.eta_lt i]
  set ν : ι → ℝ := fun i => (h' i - h i) / (h i - c i)
  have hν : ∀ i, 0 ≤ ν i := fun i => div_nonneg (sub_nonneg.2 (hh i)) (sub_nonneg.2 (hc2 i).le)
  set f : ℝ → ι → ℝ → ℝ := fun s i t => t + s * (max (t - c i) 0 * ν i)
  have hfid : ∀ s i t, η i < t → t ≤ c i → f s i t = t := fun s i t _ ht => by
    simp [f, max_eq_right (sub_nonpos.2 ht)]
  have hfh : ∀ i, f 1 i (h i) = h' i := fun i => by
    simp only [f, ν, max_eq_left (sub_nonneg.2 (hc2 i).le), one_mul]
    rw [mul_div_cancel₀ _ (sub_ne_zero.2 (hc2 i).ne'), add_sub_cancel]
  have hmono : ∀ i, StrictMono (f 1 i) := fun i t u htu => by
    simp only [f, one_mul]
    have := mul_le_mul_of_nonneg_right
      (max_le_max (sub_le_sub_right htu.le (c i)) (le_refl (0 : ℝ))) (hν i)
    linarith
  have hfη : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t, η i < t → η i < f s i t := fun s hs i t ht => by
    have := mul_nonneg hs.1 (mul_nonneg (le_max_right (t - c i) 0) (hν i))
    simp only [f]
    linarith
  have hcont : ContinuousOn (fun x : ℝ × _ => changeHeight η E (f x.1) x.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_changeHeight_family hE.isOpenEmbedding hc1
      (fun i => hE.isClosed_image i (c i) (hc1 i)) hfid
      (fun s i p _ _ => by simp only [f]; fun_prop)
      (fun s i p hp hS => hfη s hS.1 i p.2 hp)
  let G : C(M × I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => changeHeight η E (f x.2) (j x.1), hcont.comp_continuous
      (f := fun x : M × I => ((x.2 : ℝ), j x.1))
      (by have := H.isEmbedding.continuous; fun_prop) fun x => ⟨x.2.2, trivial⟩⟩
  -- the raised map is injective
  have hS : ∀ x y, changeHeight η E (f 1) (j x) = changeHeight η E (f 1) (j y) → x = y :=
      fun x y hxy => H.isEmbedding.injective <| by
    by_cases hx : ∃ i p, η i < p.2 ∧ E i p = j x
    · obtain ⟨i, p, hp, hxp⟩ := hx
      have h1 := hfη 1 ⟨zero_le_one, le_rfl⟩ i p.2 hp
      rw [← hxp, changeHeight_apply (f 1) hinj hp] at hxy
      by_cases hy : ∃ k q, η k < q.2 ∧ E k q = j y
      · obtain ⟨k, q, hq, hyq⟩ := hy
        have h2 := hfη 1 ⟨zero_le_one, le_rfl⟩ k q.2 hq
        rw [← hyq, changeHeight_apply (f 1) hinj hq] at hxy
        have := hinj (a₁ := ⟨i, (p.1, f 1 i p.2), h1⟩) (a₂ := ⟨k, (q.1, f 1 k q.2), h2⟩) hxy
        obtain rfl : i = k := congrArg Sigma.fst this
        obtain ⟨hz, ht⟩ := Prod.ext_iff.1 (congrArg Subtype.val
          (eq_of_heq (Sigma.mk.inj_iff.1 this).2))
        rw [← hxp, ← hyq, show p = q from Prod.ext hz ((hmono i).injective ht)]
      · simp only [not_exists, not_and] at hy
        rw [changeHeight_of_notMem (f 1) hy] at hxy
        exact absurd hxy (hy i (p.1, f 1 i p.2) h1)
    · simp only [not_exists, not_and] at hx
      rw [changeHeight_of_notMem (f 1) hx] at hxy
      by_cases hy : ∃ k q, η k < q.2 ∧ E k q = j y
      · obtain ⟨k, q, hq, hyq⟩ := hy
        rw [← hyq, changeHeight_apply (f 1) hinj hq] at hxy
        exact absurd hxy.symm
          (hx k (q.1, f 1 k q.2) (hfη 1 ⟨zero_le_one, le_rfl⟩ k q.2 hq))
      · simp only [not_exists, not_and] at hy
        rwa [changeHeight_of_notMem (f 1) hy] at hxy
  have hGS : ∀ x, G (x, 1) = changeHeight η E (f 1) (j x) := fun x => rfl
  refine ⟨fun x => G (x, 1), { H with
    isEmbedding := ((show Continuous fun x => G (x, 1) by fun_prop).isClosedEmbedding
      fun x y hxy => hS x y hxy).isEmbedding
    height_pos := fun i => (H.height_pos i).trans_le (hh i)
    eq_of_inter_nonempty := fun i k γ hγ => ?_
    range_eq := ?_
    apply_torus := fun i s t p hb hp => ?_ }, G, fun x => ⟨?_, rfl⟩⟩
  · obtain ⟨q, ⟨r, hr, hrq⟩, hq⟩ := hγ
    have hr1 : (1 : Γ) • r ∈ horoball g h i := by
      rw [one_smul, mem_horoball]
      exact (hh i).trans_lt (mem_horoball.1 (hr : r ∈ horoball g h' i))
    have hr2 : γ • r ∈ horoball g h k := by
      rw [show γ • r = q from hrq, mem_horoball]
      exact (hh k).trans_lt (mem_horoball.1 (hq : q ∈ horoball g h' k))
    obtain ⟨rfl, heq⟩ := H.eq_of_mem hr1 hr2
    rw [inv_one, mul_one] at heq
    obtain ⟨m, n, rfl⟩ := H.exists_eq_translation heq
    refine ⟨rfl, ext fun p => ?_⟩
    show p ∈ (fun q => H.translation i m n • q) '' horoball g h' i ↔ p ∈ horoball g h' i
    refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun hp => ⟨(H.translation i m n)⁻¹ • p, ?_, smul_inv_smul _ _⟩⟩
    · rw [← hqp, mem_horoball, H.height_translation_smul]
      exact mem_horoball.1 hq
    · rw [mem_horoball, ← H.height_translation_smul i m n, smul_inv_smul]
      exact mem_horoball.1 hp
  · rw [show (⋃ i, Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) ''
        ((fun p => g i • p) '' {p : UpperHalfSpace3 | h' i < p.height})) =
        ⋃ i, E i '' {p | h' i < p.2} from iUnion_congr fun i =>
      (hE.image_lt_eq (H.linearIndependent i) ((hE.eta_lt i).le.trans (hh i))).symm]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, rfl⟩ hmem
      obtain ⟨i, q, hq, hqx⟩ := mem_iUnion.1 hmem
      change h' i < q.2 at hq
      change E i q = G (x, 1) at hqx
      rw [hGS] at hqx
      by_cases hx : ∃ k p, η k < p.2 ∧ E k p = j x
      · obtain ⟨k, p, hp, hxp⟩ := hx
        have hle : p.2 ≤ h k := by
          by_contra hlt
          exact (hE.range_eq ▸ mem_range_self x : j x ∈ (⋃ i, E i '' {p | h i < p.2})ᶜ)
            (mem_iUnion.2 ⟨k, p, lt_of_not_ge hlt, hxp⟩)
        rw [← hxp, changeHeight_apply (f 1) hinj hp] at hqx
        have := hinj (a₁ := ⟨i, q, ((hE.eta_lt i).trans_le (hh i)).trans hq⟩)
          (a₂ := ⟨k, (p.1, f 1 k p.2), hfη 1 ⟨zero_le_one, le_rfl⟩ k p.2 hp⟩) hqx
        obtain rfl : i = k := congrArg Sigma.fst this
        obtain rfl : q = (p.1, f 1 i p.2) := congrArg Subtype.val
          (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
        exact (((hmono i).monotone hle).trans (hfh i).le).not_gt hq
      · simp only [not_exists, not_and] at hx
        rw [changeHeight_of_notMem (f 1) hx] at hqx
        exact hx i q (((hE.eta_lt i).trans_le (hh i)).trans hq) hqx
    · simp only [mem_compl_iff, mem_iUnion, not_exists] at hq
      by_cases hq' : ∃ i p, η i < p.2 ∧ E i p = q
      · obtain ⟨i, ⟨z, u⟩, hp, rfl⟩ := hq'
        change η i < u at hp
        have hu : u ≤ f 1 i (h i) := (hfh i).symm ▸ le_of_not_gt fun hlt =>
          hq i (mem_image_of_mem _ (show h' i < u from hlt))
        obtain ⟨t, ht, htu⟩ : ∃ t ∈ Ioc (η i) (h i), f 1 i t = u := by
          rcases le_or_gt u (c i) with hu' | hu'
          · exact ⟨u, ⟨hp, hu'.trans (hc2 i).le⟩, hfid 1 i u hp hu'⟩
          · obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (hc2 i).le
              (show ContinuousOn (f 1 i) (Icc (c i) (h i)) by simp only [f]; fun_prop)
              ⟨(hfid 1 i _ (hc1 i) le_rfl).le.trans hu'.le, hu⟩
            exact ⟨t, ⟨(hc1 i).trans_le ht.1, ht.2⟩, htu⟩
        have hr : E i (z, t) ∈ range j := by
          rw [hE.range_eq, mem_compl_iff, mem_iUnion]
          rintro ⟨k, q, hq', hqt⟩
          have := hinj (a₁ := ⟨k, q, (hE.eta_lt k).trans hq'⟩) (a₂ := ⟨i, (z, t), ht.1⟩) hqt
          obtain rfl : k = i := congrArg Sigma.fst this
          obtain rfl : q = (z, t) := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 this).2)
          exact (show h k < t from hq').not_ge ht.2
        obtain ⟨x, hx⟩ := hr
        exact ⟨x, show changeHeight η E (f 1) (j x) = _ by
          rw [hx]
          refine (changeHeight_apply (f 1) hinj (p := (z, t)) ht.1).trans ?_
          rw [htu]⟩
      · simp only [not_exists, not_and] at hq'
        have hr : q ∈ range j := by
          rw [hE.range_eq, mem_compl_iff, mem_iUnion]
          rintro ⟨k, p, hp, hpq⟩
          exact hq' k p ((hE.eta_lt k).trans hp) hpq
        obtain ⟨x, rfl⟩ := hr
        exact ⟨x, show changeHeight η E (f 1) (j x) = _ from changeHeight_of_notMem (f 1) hq'⟩
  · show changeHeight η E (f 1) (j (e i _)) = _
    rw [hE.apply_torus]
    refine (changeHeight_apply (f 1) hinj (p := (_, h i)) (hE.eta_lt i)).trans ?_
    rw [hfh, ← hp]
    exact hE.apply_eq i s t p (hp ▸ (hE.eta_lt i).trans_le (hh i)) hb
  · show changeHeight η E (f (0 : ℝ)) (j x) = j x
    by_cases hx : ∃ i p, η i < p.2 ∧ E i p = j x
    · obtain ⟨i, p, hp, hxp⟩ := hx
      rw [← hxp, changeHeight_apply (f 0) hinj hp]
      simp [f]
    · simp only [not_exists, not_and] at hx
      exact changeHeight_of_notMem (f 0) hx

end IsHoroballTruncationBy

end Canon

end
