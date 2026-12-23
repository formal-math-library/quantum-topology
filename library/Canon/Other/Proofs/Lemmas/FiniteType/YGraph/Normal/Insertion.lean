import Canon.Other.Proofs.Lemmas.Braid.Word.FlipPairs
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SwitchWord
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.InsertionSpan

/-!
# Switch pairs give insertion brackets

If every switching of the pairs on one link presents, with one choice of framing numbers, a member
of a family of homology spheres, the alternating sum of the family is a combination of insertion
brackets.

## Main results

* `Canon.Link.SwitchPairs.surgeryAlternatingSum_mem_span`
-/

noncomputable section

open scoped ContDiff Manifold

namespace Canon

open BraidGroup

/-- The product of the factors minus one as a signed sum over the sets of factors kept. -/
theorem prod_map_of_sub_one {G ι : Type*} [Group G] [DecidableEq ι] (k : ι → G) :
    ∀ {l : List ι}, l.Nodup →
      (l.map fun i => MonoidAlgebra.of ℚ G (k i) - 1).prod =
        ∑ U ∈ l.toFinset.powerset, (-1 : ℚ) ^ (l.toFinset \ U).card •
          MonoidAlgebra.of ℚ G (l.map fun i => if i ∈ U then k i else 1).prod
  | [], _ => by simp [← MonoidAlgebra.one_def]
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 h
    have ha' : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.1 h)
    rw [List.map_cons, List.prod_cons, prod_map_of_sub_one k hl, List.toFinset_cons,
      Finset.sum_powerset_insert ha', sub_mul, one_mul, Finset.mul_sum, sub_eq_neg_add,
      ← Finset.sum_neg_distrib]
    have hmap : ∀ U, (∀ i ∈ l, i ≠ a) → (l.map fun i => if i ∈ insert a U then k i else 1) =
        l.map fun i => if i ∈ U then k i else 1 := fun U hne =>
      List.map_congr_left fun i hi =>
        if_congr (Finset.mem_insert.trans (or_iff_right (hne i hi))) rfl rfl
    have hne : ∀ i ∈ l, i ≠ a := fun i hi e => ha (e ▸ hi)
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun U hU => ?_)
      (Finset.sum_congr rfl fun U hU => ?_)
    · have haU : a ∉ U := fun h => ha' (Finset.mem_powerset.1 hU h)
      rw [List.map_cons, List.prod_cons, if_neg haU, one_mul, Finset.insert_sdiff_of_notMem _ haU,
        Finset.card_insert_of_notMem fun h => ha' (Finset.mem_sdiff.1 h).1, pow_succ,
        mul_neg_one, neg_smul]
    · have haU : a ∉ U := fun h => ha' (Finset.mem_powerset.1 hU h)
      rw [List.map_cons, List.prod_cons, if_pos (Finset.mem_insert_self a U), hmap U hne, map_mul,
        Finset.insert_sdiff_insert, show (l.toFinset \ insert a U) = l.toFinset \ U by
          rw [Finset.sdiff_insert, Finset.erase_eq_of_notMem fun h => ha' (Finset.mem_sdiff.1 h).1],
        mul_smul_comm]

/-- A family of homology spheres presented by the switchings of the pairs on one link, with one
choice of framing numbers, has an alternating sum spanned by insertion brackets. -/
theorem Link.SwitchPairs.surgeryAlternatingSum_mem_span {L : Link} {d : ℕ} (P : L.SwitchPairs d)
    (hg : L.IsGeneric) (hc : L.IsCentred) (φ : Fin L.numComponents → ℤ)
    (N : Finset (Fin d) → OrientedHomologySphere)
    (hN : ∀ S, ∃ (f : Fin L.numComponents → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
      (hp : ∀ i, Function.Periodic (f i) 1) (hsep : L.SeparatesDoublePoints f)
      (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ i, IsFraming ((L.withHeight hg f hf hp hsep).curve i) (v i))
      (M : OrientedHomologySphere),
      P.IsSwitching S f ∧
      (∀ i, SpatialFramedLink.framingNumber ⟨L.withHeight hg f hf hp hsep, v, hv⟩ i = φ i) ∧
      SpatialFramedLink.IsSurgeryPresentation ⟨L.withHeight hg f hf hp hsep, v, hv⟩
        M.orientation ∧
      M.toClass = (N S).toClass) :
    surgeryAlternatingSum ℚ N ∈ Submodule.span ℚ (insertionBrackets d) := by
  classical
  obtain ⟨n, w, ℓ, label, hlt, hsep, hsign, hpair, hclass⟩ := P.exists_switchWord hg hc
  obtain ⟨l, hnd, hmem, hflip⟩ := w.exists_ofWord_flipAt_pairs ℓ hlt hsep
  set W := ofWord w
  set k : Fin d → BraidGroup n := fun i =>
    W⁻¹ * w.flipChange {ℓ (i, false), ℓ (i, true)} * W with hk
  have hkmem : ∀ i, k i ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := fun i => by
    have : (pureBraidGroup n).Normal := MonoidHom.normal_ker _
    have h := w.flipChange_pair_mem_commutator (hlt i).ne (hsign i) (hpair i)
    have := (Subgroup.commutator_normal (pureBraidGroup n) (pureBraidGroup n)).conj_mem _ h W⁻¹
    rwa [inv_inv] at this
  have hU : ∀ U : Finset (Fin d),
      classMap n (φ ∘ label) (MonoidAlgebra.of ℚ _
        (W * (l.map fun i => if i ∈ U then k i else 1).prod)) =
          Finsupp.single (N Uᶜ).toClass 1 := fun U => by
    obtain ⟨f, hf, hp, hsp, v, hv, M, hsw, hφ, hM, hMc⟩ := hN Uᶜ
    have h := hclass Uᶜ f hf hp hsp v hv φ M hsw hφ hM
    rw [compl_compl, hflip U] at h
    have e : W * (l.map fun i => if i ∈ U then k i else 1).prod =
        (l.map fun i => if i ∈ U then w.flipChange {ℓ (i, false), ℓ (i, true)} else 1).prod *
          W := by
      have h₁ : (l.map fun i => if i ∈ U then k i else 1) =
          (l.map fun i => if i ∈ U then w.flipChange {ℓ (i, false), ℓ (i, true)} else 1).map
            (MulAut.conj W⁻¹).toMonoidHom := by
        rw [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        by_cases hi : i ∈ U <;> simp [hi, hk]
      rw [h₁, ← map_list_prod]
      show W * (W⁻¹ * _ * W⁻¹⁻¹) = _
      group
    rw [e, classMap_of, h.closureClass_eq, hMc]
  have hlen : l.length = d := by
    rw [← List.toFinset_card_of_nodup hnd, Finset.eq_univ_iff_forall.2 fun i =>
      List.mem_toFinset.2 (hmem i), Finset.card_univ, Fintype.card_fin]
  have h := classMap_mul_prod_mem_span (φ ∘ label) W (l.map k) fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hkmem i
  rw [List.length_map, hlen, List.map_map, show ((fun x => MonoidAlgebra.of ℚ _ x - 1) ∘ k) =
    fun i => MonoidAlgebra.of ℚ _ (k i) - 1 from rfl, prod_map_of_sub_one k hnd,
    Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hmem i), Finset.powerset_univ,
    Finset.mul_sum, map_sum] at h
  refine (congrArg (· ∈ Submodule.span ℚ (insertionBrackets d)) ?_).mp h
  rw [surgeryAlternatingSum]
  refine Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ fun U => ?_
  rw [mul_smul_comm, ← map_mul, map_smul, hU, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finset.compl_eq_univ_sdiff]
  rfl

end Canon

end
