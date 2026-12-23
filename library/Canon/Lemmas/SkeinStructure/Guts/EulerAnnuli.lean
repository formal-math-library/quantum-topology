/-
The Euler characteristic of a space with annuli attached along their two circles.
-/
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.SingularHomology.EulerParts
import Mathlib.Analysis.Convex.Contractible

/-!
# Annuli attached along their circles

A compact space made of a closed set and of finitely many disjoint annuli that meet it in their
two circles has the Euler characteristic of the closed set: without the middles of the annuli it
shrinks onto the set, and the open annuli and the open halves of annuli count for nothing.

## Main results

* `SkeinStructure.Guts.eulerCharacteristic_eq_of_annuli`
-/

open Set Topology AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A compact space made of a closed set and disjoint annuli with their circles in it has the Euler
characteristic of the closed set. -/
theorem eulerCharacteristic_eq_of_annuli {B : Type} [TopologicalSpace B] [T2Space B] {P : Set B}
    (hP : IsClosed P) {k : ℕ} (A : Fin k → C(Circle × I, B)) (hA : ∀ i, IsEmbedding (A i))
    (hd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hcov : P ∪ ⋃ i, range (A i) = univ) (hAP : ∀ i p, A i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) {N : ℕ}
    (hN : IsHomologyFinite ↥P N) : eulerCharacteristic B = eulerCharacteristic ↥P := by
  classical
  have huniq : ∀ {i j p q}, A i p = A j q → i = j ∧ p = q := fun {i j p q} h => by
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self p) (h ▸ mem_range_self q)
    exact ⟨rfl, (hA i).injective h⟩
  have hc : ∀ i {K : Set (Circle × I)}, IsClosed K → IsClosed (A i '' K) := fun i K hK =>
    (hK.isCompact.image (A i).continuous).isClosed
  -- parts of annuli off the circles are open and count for nothing
  have hpart : ∀ i (J : Set I), IsOpen J → (∀ t ∈ J, t ≠ 0 ∧ t ≠ 1) → Convex ℝ (Subtype.val '' J) →
      J.Nonempty → IsOpen (A i '' (univ ×ˢ J)) ∧ IsHomologyFinite ↥(A i '' (univ ×ˢ J)) 3 ∧
        eulerCharacteristic ↥(A i '' (univ ×ˢ J)) = 0 := by
    intro i J hJ hJ01 hconv hne
    refine ⟨?_, ?_⟩
    · rw [show A i '' (univ ×ˢ J) = (P ∪ (⋃ j : {j // j ≠ i}, range (A j)) ∪
          A i '' (univ ×ˢ Jᶜ))ᶜ from Subset.antisymm (fun x => ?_) (fun x => ?_)]
      · exact ((hP.union (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
          (isCompact_range (A j).continuous).isClosed)).union
            (hc i (isClosed_univ.prod hJ.isClosed_compl))).isOpen_compl
      · rintro ⟨p, hp, rfl⟩ ((h | h) | ⟨q, hq, hqp⟩)
        · exact ((hAP i p).1 h).elim (hJ01 _ hp.2).1 (hJ01 _ hp.2).2
        · obtain ⟨j, q, hq⟩ := mem_iUnion.1 h
          exact j.2 (huniq hq).1
        · exact hq.2 ((huniq hqp).2 ▸ hp.2)
      · intro h
        rcases (hcov.ge (mem_univ x)) with hx | hx
        · exact (h (Or.inl (Or.inl hx))).elim
        · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hx
          by_cases hji : j = i
          · subst hji
            exact ⟨p, ⟨trivial, by_contra fun hp => h (Or.inr ⟨p, ⟨trivial, hp⟩, rfl⟩)⟩, rfl⟩
          · exact (h (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, p, rfl⟩)))).elim
    · have : ContractibleSpace ↥J := by
        have := hconv.contractibleSpace (hne.image _)
        exact (IsEmbedding.subtypeVal.homeomorphImage J).contractibleSpace
      obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
        (isHomologyFinite_of_contractibleSpace (X := ↥J))
      let e : Circle × ↥J ≃ₜ ↥(A i '' (univ ×ˢ J)) :=
        (((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl J)).trans
          (Homeomorph.Set.prod univ J).symm).trans ((hA i).homeomorphImage _)
      exact ⟨h1.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans h2⟩
  let mid : Set B := ⋃ i, A i '' (univ ×ˢ {t : I | (t : ℝ) = 1 / 2})
  have hmid : IsClosed mid := isClosed_iUnion_of_finite fun i =>
    hc i (isClosed_univ.prod (isClosed_eq continuous_subtype_val continuous_const))
  have hmidP : ∀ x ∈ mid, x ∉ P := by
    intro x hx hxP
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    have h2 : (p.2 : ℝ) = 1 / 2 := hp.2
    rcases (hAP i p).1 hxP with h | h <;> norm_num [h] at h2
  have hAmid : ∀ {i p}, A i p ∉ mid → (p.2 : ℝ) ≠ 1 / 2 := fun {i p} h hp =>
    h (mem_iUnion.2 ⟨i, p, ⟨trivial, hp⟩, rfl⟩)
  -- the open annuli
  let W : Fin k → Set B := fun i => A i '' (univ ×ˢ {t : I | t ≠ 0 ∧ t ≠ 1})
  have hW : Pᶜ = ⋃ i ∈ (Finset.univ : Finset (Fin k)), W i := by
    ext x
    simp only [mem_compl_iff, Finset.mem_univ, iUnion_true, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i, p, rfl⟩ := mem_iUnion.1 ((hcov.ge (mem_univ x)).resolve_left hx)
      exact ⟨i, p, ⟨trivial, not_or.1 (mt (hAP i p).2 hx)⟩, rfl⟩
    · rintro ⟨i, p, hp, rfl⟩ h
      exact ((hAP i p).1 h).elim hp.2.1 hp.2.2
  have himage : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
      Subtype.val '' {t : I | a < t ∧ (t : ℝ) < b} = Ioo a b := fun a b ha hb => by
    ext r
    exact ⟨fun ⟨t, ht, e⟩ => e ▸ ht, fun hr =>
      ⟨⟨r, by linarith [hr.1], by linarith [hr.2]⟩, hr, rfl⟩⟩
  have hopen01 : {t : I | t ≠ 0 ∧ t ≠ 1} = {t : I | (0 : ℝ) < t ∧ (t : ℝ) < 1} := by
    ext t
    exact ⟨fun h => ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩,
      fun h => ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩⟩
  have hWp : ∀ i, IsOpen (W i) ∧ IsHomologyFinite ↥(W i) 3 ∧ eulerCharacteristic ↥(W i) = 0 :=
    fun i => by
    refine hpart i _ (isOpen_ne.inter isOpen_ne) (fun t ht => ht) ?_ ?_
    · rw [hopen01, himage 0 1 le_rfl le_rfl]
      exact convex_Ioo _ _
    · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by
        simp [Subtype.ext_iff], by simp [Subtype.ext_iff]⟩
  -- their halves
  let H : Fin k × Bool → Set B := fun a => A a.1 '' (univ ×ˢ
    {t : I | (cond a.2 0 (1 / 2) : ℝ) < t ∧ (t : ℝ) < cond a.2 (1 / 2) 1})
  have hHp : ∀ a, IsOpen (H a) ∧ IsHomologyFinite ↥(H a) 3 ∧ eulerCharacteristic ↥(H a) = 0 := by
    rintro ⟨i, β⟩
    refine hpart i _ ((isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)) (fun t ht => ?_) ?_ ?_
    · obtain ⟨h1, h2⟩ := ht
      exact ⟨fun e => by cases β <;> norm_num [e] at h1,
        fun e => by cases β <;> norm_num [e] at h2⟩
    · rw [himage _ _ (by cases β <;> norm_num) (by cases β <;> norm_num)]
      exact convex_Ioo _ _
    · cases β
      exacts [⟨⟨3 / 4, by norm_num, by norm_num⟩,
          show (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 by norm_num⟩,
        ⟨⟨1 / 4, by norm_num, by norm_num⟩,
          show (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 by norm_num⟩]
  have hinter : midᶜ ∩ Pᶜ = ⋃ a ∈ (Finset.univ : Finset (Fin k × Bool)), H a := by
    ext x
    simp only [hW, mem_inter_iff, mem_compl_iff, Finset.mem_univ, iUnion_true, mem_iUnion]
    constructor
    · rintro ⟨hm, i, p, hp, rfl⟩
      have h01 := hopen01.subset hp.2
      rcases (hAmid hm).lt_or_gt with h | h
      exacts [⟨(i, true), p, ⟨trivial, h01.1, h⟩, rfl⟩, ⟨(i, false), p, ⟨trivial, h, h01.2⟩, rfl⟩]
    · rintro ⟨⟨i, β⟩, p, ⟨-, h1, h2⟩, rfl⟩
      refine ⟨fun hm => ?_, i, p, ⟨trivial, hopen01.superset ?_⟩, rfl⟩
      · obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 hm
        obtain ⟨-, rfl⟩ := huniq hqp
        have h3 : (q.2 : ℝ) = 1 / 2 := hq.2
        cases β <;> simp only [cond_true, cond_false] at h1 h2 <;> linarith
      · cases β <;> simp only [cond_true, cond_false] at h1 h2 <;> constructor <;> linarith
  -- off the middles the space shrinks onto the set
  let U : Set B := midᶜ
  have hUP : ∀ x : ↥P, (x : B) ∈ U := fun x hx => hmidP _ hx x.2
  let tgt : ℝ → ℝ := fun t => ((t - 1 / 2) / |t - 1 / 2| + 1) / 2
  have htgt : ∀ t : ℝ, (t < 1 / 2 → tgt t = 0) ∧ (1 / 2 < t → tgt t = 1) := fun t =>
    ⟨fun h => by
      have hn : t - 1 / 2 < 0 := by linarith
      simp only [tgt]
      rw [abs_of_neg hn, div_neg, div_self hn.ne]
      norm_num,
     fun h => by
      have hp : 0 < t - 1 / 2 := by linarith
      simp only [tgt]
      rw [abs_of_pos hp, div_self hp.ne']
      norm_num⟩
  let slide : I → ℝ → ℝ := fun s t => (1 - (s : ℝ)) * t + s * tgt t
  have hslide : ∀ s t, (t : ℝ) ∈ Icc (0 : ℝ) 1 → t ≠ 1 / 2 →
      slide s t ∈ Icc (0 : ℝ) 1 ∧ slide s t ≠ 1 / 2 ∧ (s = 1 → slide s t = 0 ∨ slide s t = 1) := by
    intro s t ⟨t0, t1⟩ ht
    obtain ⟨s0, s1⟩ := s.2
    rcases ht.lt_or_gt with h | h
    · simp only [slide, (htgt t).1 h]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, fun e => Or.inl (by simp [e])⟩
    · simp only [slide, (htgt t).2 h]
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, fun e => Or.inr (by simp [e])⟩
  let g : Fin k → I → Circle × I → B := fun i s p =>
    A i (p.1, projIcc 0 1 zero_le_one (slide s p.2))
  have hg : ∀ i s p, (p.2 : ℝ) ≠ 1 / 2 → g i s p ∈ U ∧ g i 0 p = A i p ∧ g i 1 p ∈ P := by
    intro i s p hp
    refine ⟨fun hm => ?_, by simp [g, slide], ?_⟩
    · obtain ⟨j, q, hq, hqp⟩ := mem_iUnion.1 hm
      obtain ⟨-, rfl⟩ := huniq hqp
      have hq' : (projIcc (0 : ℝ) 1 zero_le_one (slide s p.2) : ℝ) = 1 / 2 := hq.2
      rw [projIcc_of_mem zero_le_one (hslide s _ p.2.2 hp).1] at hq'
      exact (hslide s _ p.2.2 hp).2.1 hq'
    · refine (hAP i _).2 ?_
      simp only [Subtype.ext_iff, projIcc_of_mem zero_le_one (hslide 1 _ p.2.2 hp).1]
      exact (hslide 1 _ p.2.2 hp).2.2 rfl
  let f : I × ↥U → B := fun a =>
    if h : ∃ i, (a.2 : B) ∈ range (A i) then g h.choose a.1 h.choose_spec.choose else a.2
  have hfA : ∀ s (x : ↥U) i p, A i p = x → f (s, x) = g i s p := by
    intro s x i p h
    have hex : ∃ i, (x : B) ∈ range (A i) := ⟨i, p, h⟩
    obtain ⟨h1, h2⟩ := huniq (hex.choose_spec.choose_spec.trans h.symm)
    simp only [f, dif_pos hex]
    rw [h2, h1]
  have hfP : ∀ s (x : ↥U), (x : B) ∈ P → f (s, x) = x := by
    intro s x hx
    by_cases hex : ∃ i, (x : B) ∈ range (A i)
    · obtain ⟨i, p, hp⟩ := hex
      rw [hfA s x i p hp, ← hp]
      refine congrArg (A i) (Prod.ext rfl (Subtype.ext ?_))
      rcases (hAP i p).1 (hp ▸ hx) with h | h
      · simp [slide, h, (htgt 0).1 (by norm_num)]
      · simp [slide, h, (htgt 1).2 (by norm_num)]
    · simp only [f, dif_neg hex]
  have hfU : ∀ a, f a ∈ U ∧ f (0, a.2) = a.2 ∧ f (1, a.2) ∈ P := by
    rintro ⟨s, x⟩
    rcases hcov.ge (mem_univ (x : B)) with hx | hx
    · simp only [hfP _ x hx]
      exact ⟨x.2, trivial, hx⟩
    · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hx
      simp only [hfA _ x i p hp]
      have := hg i s p (hAmid (hp ▸ x.2))
      exact ⟨this.1, this.2.1.trans hp, this.2.2⟩
  have hfc : Continuous f := by
    let K : Option (Fin k) → Set (I × ↥U) := fun o =>
      o.elim {a | (a.2 : B) ∈ P} fun i => {a | (a.2 : B) ∈ range (A i)}
    refine (locallyFinite_of_finite K).continuous (eq_univ_of_forall fun a => ?_) (fun o => ?_)
      fun o => ?_
    · rcases hcov.ge (mem_univ (a.2 : B)) with hx | hx
      · exact mem_iUnion.2 ⟨none, hx⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨some i, hi⟩
    · cases o
      exacts [hP.preimage (by fun_prop),
        (isCompact_range (A _).continuous).isClosed.preimage (by fun_prop)]
    · cases o with
      | none =>
        exact ContinuousOn.congr (f := fun a : I × ↥U => (a.2 : B)) (by fun_prop)
          fun a ha => hfP a.1 a.2 ha
      | some i =>
        let e := (hA i).toHomeomorph
        rw [continuousOn_iff_continuous_domRestrict]
        let pc : ↥(K (some i)) → Circle × I := fun a => e.symm ⟨_, a.2⟩
        have hpc : Continuous pc := e.symm.continuous.comp (by fun_prop)
        have hne : ∀ a, ((pc a).2 : ℝ) - 1 / 2 ≠ 0 := fun a =>
          sub_ne_zero.2 (hAmid (i := i) (p := pc a) (by
            rw [show A i (pc a) = (a.1.2 : B) from congrArg Subtype.val (e.apply_symm_apply _)]
            exact a.1.2.2))
        have hs : Continuous fun a : ↥(K (some i)) => slide a.1.1 ((pc a).2 : ℝ) := by
          have ht : Continuous fun a : ↥(K (some i)) => tgt ((pc a).2 : ℝ) :=
            ((Continuous.div₀ (by fun_prop) (by fun_prop) fun a => abs_ne_zero.2 (hne a)).add
              continuous_const).div_const 2
          have h1 : Continuous fun a : ↥(K (some i)) => (a.1.1 : ℝ) := by fun_prop
          exact ((continuous_const.sub h1).mul (by fun_prop)).add (h1.mul ht)
        have : Continuous fun a : ↥(K (some i)) => g i a.1.1 (pc a) :=
          (A i).continuous.comp ((by fun_prop : Continuous fun a => (pc a).1).prodMk
            (continuous_projIcc.comp hs))
        exact this.congr fun a =>
          (hfA a.1.1 a.1.2 i (pc a) (congrArg Subtype.val (e.apply_symm_apply ⟨_, a.2⟩) :)).symm
  let F : C(I × ↥U, ↥U) := ⟨fun a => ⟨f a, (hfU a).1⟩, hfc.subtype_mk _⟩
  let E : ContinuousMap.HomotopyEquiv ↥U ↥P :=
    { toFun := ⟨fun x => ⟨f (1, x), (hfU (1, x)).2.2⟩, by fun_prop⟩
      invFun := ⟨fun x => ⟨x, hUP x⟩, by fun_prop⟩
      left_inv := ContinuousMap.Homotopic.symm
        ⟨⟨F, fun x => Subtype.ext (hfU (0, x)).2.1, fun x => rfl⟩⟩
      right_inv := by
        convert ContinuousMap.Homotopic.refl (ContinuousMap.id ↥P)
        ext x
        exact hfP 1 ⟨x, hUP x⟩ x.2 }
  -- the cover
  obtain ⟨N₁, -, hVf, hVχ⟩ := exists_isHomologyFinite_of_parts W (fun i => (hWp i).1)
    (fun i j hij => (hd hij).mono (image_subset_range _ _) (image_subset_range _ _)) Finset.univ
    fun i _ => (hWp i).2.1
  obtain ⟨N₂, -, hIf, hIχ⟩ := exists_isHomologyFinite_of_parts H (fun a => (hHp a).1)
    (fun a b hab => by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      obtain ⟨h1, rfl⟩ := huniq hqp
      obtain ⟨i, β⟩ := a
      obtain ⟨j, γ⟩ := b
      have hβγ : β ≠ γ := fun h => hab (by rw [h, show i = j from h1.symm])
      have := hp.2.1
      have := hp.2.2
      have := hq.2.1
      have := hq.2.2
      cases β <;> cases γ <;> simp only [cond_true, cond_false, ne_eq, not_true] at * <;> linarith)
    Finset.univ fun a _ => (hHp a).2.1
  obtain ⟨-, h⟩ := ((hN.of_homotopyEquiv E).mono (le_max_left N (max N₁ N₂))).union_of_isOpen
    hmid.isOpen_compl hP.isOpen_compl
    ((hW ▸ hVf).mono ((le_max_left N₁ N₂).trans (le_max_right N _)))
    ((hinter ▸ hIf).mono ((le_max_right N₁ N₂).trans (le_max_right N _)))
  rw [show midᶜ ∪ Pᶜ = (univ : Set B) from eq_univ_of_forall fun x =>
      (em (x ∈ mid)).elim (fun hx => Or.inr (hmidP x hx)) Or.inl,
    eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ B),
    eulerCharacteristic_eq_of_homotopyEquiv E, hinter, hW, hVχ, hIχ] at h
  simpa [(hWp _).2.2, (hHp _).2.2] using h

end SkeinStructure.Guts

end
