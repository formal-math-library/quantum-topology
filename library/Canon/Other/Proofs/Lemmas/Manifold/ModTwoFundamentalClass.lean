import Canon.Other.Proofs.LinkHomology.Spectrum.ModTwoCohomology
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop

/-!
# Cochains of top degree modulo two

On a closed connected oriented 3-manifold a fundamental cycle is, modulo two, nonzero at every
point and the only top class: a chain whose boundary is even is, modulo two and boundaries, zero
or the fundamental cycle. So a three-cocycle modulo two is a coboundary exactly when its value on
the fundamental cycle is zero.

## Main results

* `Canon.IsFundamentalCycle.not_isNullAwayMod_two`
* `Canon.IsFundamentalCycle.isNullAwayMod_two_of_forall`
* `Canon.IsFundamentalCycle.exists_modTwoCoboundary_eq_iff`
-/

noncomputable section

open Set Filter Module
open scoped Topology Manifold

namespace Canon

open LinkHomology
open SingularChainsOver (repr repr_simplexChain)

section Algebra

variable {X : Type} [TopologicalSpace X] {n : ℕ} {f : SingularSimplex X n → ZMod 2}

/-- A cochain modulo two kills even chains. -/
theorem evalChain_two_zsmul (f : SingularSimplex X n → ZMod 2) (w : singularChains X n) :
    evalChain f ((2 : ℤ) • w) = 0 := by
  rw [map_zsmul]
  generalize evalChain f w = u
  revert u; decide

/-- A coboundary on a chain is the cochain on the boundary. -/
theorem evalChain_modTwoCoboundary (b : SingularSimplex X n → ZMod 2)
    (z : singularChains X (n + 1)) :
    evalChain (modTwoCoboundary X n b) z = evalChain b (singularBoundary X n z) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (g := (evalChain b).comp (singularBoundary X n)) fun σ => by
      simp only [evalChain_toChain, modTwoCoboundary_apply, AddMonoidHom.comp_apply,
        singularBoundary_toChain, map_sum, map_zsmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize b (σ.face i) = u
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;> rw [e] <;> revert u <;> decide) z

/-- A cochain that kills boundaries and the simplices missing a set kills the chains that are null
modulo two away from the set. -/
theorem evalChain_eq_zero_of_isNullAwayMod
    (hb : ∀ w : singularChains X (n + 1), evalChain f (singularBoundary X n w) = 0) {K : Set X}
    (hK : ∀ σ : SingularSimplex X n, range σ ⊆ Kᶜ → f σ = 0) {z : singularChains X n}
    (hz : IsNullAwayMod 2 K z) : evalChain f z = 0 := by
  obtain ⟨w, a, ha⟩ := hz
  have h : evalChain f (z + (2 : ℤ) • w - singularBoundary X n a) = 0 :=
    AddSubgroup.mem_bot.1 (map_mem_of_mem_chainsOf (evalChain f) (H := ⊥)
      (fun σ hσ ↦ AddSubgroup.mem_bot.2 (by rw [evalChain_toChain, hK σ hσ])) ha)
  rwa [map_sub, map_add, evalChain_two_zsmul, hb, add_zero, sub_zero] at h

/-- A chain cycle away from a set that is null there modulo two is corrected by a cycle away from
the set. -/
theorem IsNullAwayMod.exists_isCycleAway {A : Set X} {z : singularChains X (n + 1)}
    (hz : IsCycleAway A z) (h : IsNullAwayMod 2 A z) :
    ∃ w, IsCycleAway A w ∧ IsNullAway A (z + (2 : ℤ) • w) := by
  obtain ⟨w, a, ha⟩ := h
  refine ⟨w, mem_chainsOf_of_zsmul_mem (p := 2) two_ne_zero ?_, a, ha⟩
  show (2 : ℤ) • singularBoundary X n w ∈ chainsWithin Aᶜ n
  have h1 := singularBoundary_mem_chainsWithin ha
  rw [map_sub, map_add, map_zsmul, singularBoundary_boundary, sub_zero] at h1
  simpa using sub_mem h1 (isCycleAway_succ.1 hz)

/-- A cochain that kills every chain with even boundary is a coboundary. -/
theorem exists_modTwoCoboundary_eq_of_evalChain {g : SingularSimplex X (n + 1) → ZMod 2}
    (h : ∀ (z : singularChains X (n + 1)) (w : singularChains X n),
      singularBoundary X n z = (2 : ℤ) • w → evalChain g z = 0) :
    ∃ b, modTwoCoboundary X n b = g := by
  classical
  let d : (SingularSimplex X (n + 1) →₀ ZMod 2) →ₗ[ZMod 2] (SingularSimplex X n →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun σ => ∑ i : Fin (n + 2), Finsupp.single (σ.face i) 1
  let G : (SingularSimplex X (n + 1) →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) g
  let red : ∀ k, singularChains X k →+ (SingularSimplex X k →₀ ZMod 2) := fun k =>
    (repr (ZMod 2) X k).toLinearMap.toAddMonoidHom.comp (coeffChain (ZMod 2) k)
  have hred : ∀ (k : ℕ) (σ : SingularSimplex X k), red k σ.toChain = Finsupp.single σ 1 :=
    fun k σ => by
      simp only [red, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
        coeffChain, evalChain_toChain, repr_simplexChain]
  have hd : ∀ z, d (red (n + 1) z) = red n (singularBoundary X n z) := fun z => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := d.toAddMonoidHom.comp (red (n + 1))) (g := (red n).comp (singularBoundary X n))
      fun σ => ?_) z
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hred,
      singularBoundary_toChain, map_sum, map_zsmul, d, Finsupp.linearCombination_single, one_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;> rw [e]
    · rw [one_zsmul]
    · rw [neg_one_zsmul, ← Finsupp.single_neg, ZMod.neg_eq_self_mod_two]
  have hG : ∀ z, G (red (n + 1) z) = evalChain g z := fun z => by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := G.toAddMonoidHom.comp (red (n + 1))) (g := evalChain g) fun σ => ?_) z
    simp [G, hred]
  have hker : LinearMap.ker d ≤ LinearMap.ker G := fun u hu => by
    obtain ⟨z, hz⟩ := coeffChain_zmod_surjective (X := X) (m := 2)
      ((repr (ZMod 2) X (n + 1)).symm u)
    have hu' : red (n + 1) z = u := by
      show repr (ZMod 2) X (n + 1) (coeffChain (ZMod 2) (n + 1) z) = u
      rw [hz, LinearEquiv.apply_symm_apply]
    rw [LinearMap.mem_ker, ← hu', hd] at hu
    obtain ⟨w, hw⟩ := exists_eq_nsmul_of_coeffChain_eq_zero
      ((repr (ZMod 2) X n).injective (hu.trans (map_zero _).symm))
    rw [LinearMap.mem_ker, ← hu', hG]
    exact h z w (by rw [hw]; exact (natCast_zsmul w 2).symm)
  obtain ⟨B, hB⟩ := LinearMap.exists_extend
    ((Submodule.liftQ _ G hker).comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨fun τ => B (Finsupp.single τ 1), funext fun σ => ?_⟩
  have h2 : d.quotKerEquivRange.symm ⟨d (Finsupp.single σ 1), LinearMap.mem_range_self _ _⟩ =
      Submodule.Quotient.mk (Finsupp.single σ 1) :=
    d.quotKerEquivRange_symm_apply_image _ _
  have e : B (d (Finsupp.single σ 1)) = G (Finsupp.single σ 1) :=
    (DFunLike.congr_fun hB ⟨d (Finsupp.single σ 1), LinearMap.mem_range_self _ _⟩).trans
      ((congrArg (Submodule.liftQ _ G hker) h2).trans (Submodule.liftQ_apply _ _ _))
  simp only [G, d, Finsupp.linearCombination_single, one_smul, map_sum] at e
  rw [modTwoCoboundary_apply]
  exact e

private theorem regroup {G : Type*} [AddCommGroup G] (c z w g : G) (l j : ℤ) :
    c + (2 : ℤ) • (l • w + (l * j) • g) =
      c - l • g + l • (z + (2 : ℤ) • w - (z - (2 * j + 1) • g)) := by
  module

end Algebra

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {c : singularChains M 3}

/-- A fundamental cycle is nowhere null modulo two. -/
theorem IsFundamentalCycle.not_isNullAwayMod_two (hc : IsFundamentalCycle o c) (x : M) :
    ¬IsNullAwayMod 2 {x} c := fun h => by
  obtain ⟨σ, s, b, hσ, hb⟩ := hc.2 x (BoundarylessManifold.isInteriorPoint)
  have hcyc : IsCycleAway {x} c := by
    rw [IsCycleAway, show (singularChainComplex M).d 3 (3 - 1) c = 0 from hc.isSingularCycle]
    exact zero_mem _
  obtain ⟨w, hw, hnull⟩ := h.exists_isCycleAway hcyc
  have h0 : IsNullAway {x} (s • σ.toChain - (2 : ℤ) • (-w)) := by
    have := hnull.sub (⟨b, hb⟩ : IsNullAway {x} (c - s • σ.toChain))
    rw [add_sub_sub_cancel] at this
    rwa [zsmul_neg, sub_neg_eq_add, add_comm]
  have hneg : IsCycleAway {x} (-w) := by
    rw [isCycleAway_succ, map_neg]
    exact neg_mem (isCycleAway_succ.1 hw)
  have hdvd := hσ.dvd_of_isNullAway_sub (m := 2) hneg h0
  obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> omega

/-- At a point, a chain that is a cycle away from it is null modulo two or differs from the
fundamental cycle by such a chain. -/
theorem IsFundamentalCycle.isNullAwayMod_two_or (hc : IsFundamentalCycle o c) {x : M}
    {z : singularChains M 3} (hz : IsCycleAway {x} z) :
    IsNullAwayMod 2 {x} z ∨ IsNullAwayMod 2 {x} (z - c) := by
  obtain ⟨K, hK, g, -, hgen⟩ := exists_nhds_generator (m := 2) x
  have hcyc : IsCycleAway {x} c := by
    rw [IsCycleAway, show (singularChainComplex M).d 3 (3 - 1) c = 0 from hc.isSingularCycle]
    exact zero_mem _
  obtain ⟨k, hk⟩ := hgen x (mem_of_mem_nhds hK) z hz
  obtain ⟨l, hl⟩ := hgen x (mem_of_mem_nhds hK) c hcyc
  have hl2 : l % 2 = 1 := by
    by_contra hl2
    refine hc.not_isNullAwayMod_two x ⟨-(l / 2) • g, ?_⟩
    rwa [← mul_zsmul, show (2 : ℤ) * -(l / 2) = -l by omega, neg_zsmul, ← sub_eq_add_neg]
  by_cases hk2 : k % 2 = 0
  · refine Or.inl ⟨-(k / 2) • g, ?_⟩
    rwa [← mul_zsmul, show (2 : ℤ) * -(k / 2) = -k by omega, neg_zsmul, ← sub_eq_add_neg]
  · refine Or.inr ⟨-((k - l) / 2) • g, ?_⟩
    rw [← mul_zsmul, show (2 : ℤ) * -((k - l) / 2) = -(k - l) by omega, neg_zsmul, sub_zsmul]
    convert hk.sub hl using 1
    abel

/-- A chain that is a cycle away from a compact set and null modulo two at each of its points is
null modulo two away from the set. -/
theorem IsFundamentalCycle.isNullAwayMod_two_of_forall (hc : IsFundamentalCycle o c) {A : Set M}
    (hA : IsCompact A) {z : singularChains M 3} (hz : IsCycleAway A z)
    (h : ∀ x ∈ A, IsNullAwayMod 2 {x} z) : IsNullAwayMod 2 A z := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hloc : ∀ x ∈ A, ∃ K ∈ 𝓝 x, IsCompact K ∧ IsNullAwayMod 2 (A ∩ K) z := fun x hx => by
    obtain ⟨W, hW, g, hg, hgen⟩ := exists_nhds_generator (m := 2) x
    have hxW := mem_of_mem_nhds hW
    obtain ⟨k, hk⟩ := hgen x hxW z (hz.mono (singleton_subset_iff.2 hx))
    obtain ⟨l, hl⟩ := hgen x hxW c (by
      rw [IsCycleAway, show (singularChainComplex M).d 3 (3 - 1) c = 0 from hc.isSingularCycle]
      exact zero_mem _)
    have hk2 : k % 2 = 0 := by
      by_contra hk2
      obtain ⟨w, hw⟩ := h x hx
      -- an odd multiple of the generator null modulo two makes the fundamental cycle null
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      refine hc.not_isNullAwayMod_two x ⟨l • w + (l * j) • g, ?_⟩
      convert hl.add ((hw.sub hk).zsmul l) using 1
      exact regroup c z w g l j
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (Filter.inter_mem hW hk.eventually_singleton)
    have hP : IsCompact (A ∩ K) := hA.inter_right hKc.isClosed
    have hPz : IsCycleAway (A ∩ K) (z - k • g) :=
      (hz.mono inter_subset_left).sub
        ((hg.mono (inter_subset_right.trans (hKs.trans inter_subset_left))).zsmul k)
    have hnull := isTopExact_of_isCompact_manifold (n := 3) (by norm_num) hP 3 _ le_rfl hPz
      fun _ y hy => (hKs hy.2).2
    refine ⟨K, hK, hKc, -(k / 2) • g, ?_⟩
    rwa [← mul_zsmul, show (2 : ℤ) * -(k / 2) = -k by omega, neg_zsmul, ← sub_eq_add_neg]
  choose! K hK hKc hKnull using hloc
  obtain ⟨t, htA, ht⟩ := hA.elim_nhds_subcover K hK
  refine IsNullAwayMod.mono (B := ⋃ x ∈ t, A ∩ K x) (fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, hx, hy, hyx⟩) ?_
  clear ht
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simpa using isNullAway_empty _⟩
  | insert x s _ ih =>
    have hs : ∀ y ∈ s, y ∈ A := fun y hy => htA y (Finset.mem_insert_of_mem hy)
    rw [Finset.set_biUnion_insert]
    exact (hKnull x (htA x (Finset.mem_insert_self x s))).union (m := 1) two_ne_zero
      (hA.inter_right (hKc x (htA x (Finset.mem_insert_self x s))).isClosed)
      (s.isCompact_biUnion fun y hy => hA.inter_right (hKc y (hs y hy)).isClosed) (ih hs)

/-- A three-cocycle modulo two of a closed connected oriented 3-manifold is a coboundary exactly
when it vanishes on a fundamental cycle. -/
theorem IsFundamentalCycle.exists_modTwoCoboundary_eq_iff [CompactSpace M] [ConnectedSpace M]
    (hc : IsFundamentalCycle o c) {f : SingularSimplex M 3 → ZMod 2}
    (hf : ∀ w : singularChains M 4, evalChain f (singularBoundary M 3 w) = 0) :
    (∃ b, modTwoCoboundary M 2 b = f) ↔ evalChain f c = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [evalChain_modTwoCoboundary, show singularBoundary M 2 c = 0 from hc.isSingularCycle,
      map_zero]
  intro h0
  refine exists_modTwoCoboundary_eq_of_evalChain fun z w hzw => ?_
  have hdich : ∀ x, IsNullAwayMod 2 {x} z ∨ IsNullAwayMod 2 {x} (z - c) := fun x => by
    have hw0 : singularBoundary M 1 w = 0 := by
      have h := congrArg (singularBoundary M 1) hzw
      rw [singularBoundary_boundary, map_zsmul] at h
      exact eq_zero_of_nsmul_eq_zero (m := 2) (c := singularBoundary M 1 w)
        (by rw [← natCast_zsmul, Nat.cast_ofNat]; exact h.symm)
    obtain ⟨e, he⟩ := isNullAway_singleton_of_manifold (m := 2) (i := 1) (y := x) (by norm_num)
      (z := w) (by rw [isCycleAway_succ, hw0]; exact zero_mem _)
    have hcyc : IsCycleAway {x} (z - (2 : ℤ) • e) := by
      rw [isCycleAway_succ, map_sub, map_zsmul, hzw, ← zsmul_sub]
      exact zsmul_mem he 2
    refine (hc.isNullAwayMod_two_or hcyc).imp ?_ ?_ <;>
    · rintro ⟨v, hv⟩
      refine ⟨v - e, ?_⟩
      convert hv using 1
      rw [zsmul_sub]
      abel
  have hzc : singularBoundary M 2 (z - c) = (2 : ℤ) • w := by
    rw [map_sub, hzw, show singularBoundary M 2 c = 0 from hc.isSingularCycle, sub_zero]
  choose K₁ hK₁ hK₁c hK₁n using
    fun x => exists_nhds_isNullAwayMod (m := 1) (M := M) two_ne_zero hzw x
  choose K₂ hK₂ hK₂c hK₂n using
    fun x => exists_nhds_isNullAwayMod (m := 1) (M := M) two_ne_zero hzc x
  have hboth : ∀ x, IsNullAwayMod 2 {x} z → ¬IsNullAwayMod 2 {x} (z - c) := fun x ⟨u, hu⟩ ⟨v, hv⟩ =>
    hc.not_isNullAwayMod_two x ⟨u - v, by
      convert hu.sub hv using 1
      rw [zsmul_sub]; abel⟩
  let S : Set M := {x | IsNullAwayMod 2 {x} z}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset (hK₁ x) fun y hy =>
      (hK₁n x x (mem_of_mem_nhds (hK₁ x)) hx).mono (singleton_subset_iff.2 hy)
  have hclosed : IsClosed S := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx =>
    mem_of_superset (hK₂ x) fun y hy hyS => hboth y hyS
      ((hK₂n x x (mem_of_mem_nhds (hK₂ x)) ((hdich x).resolve_left hx)).mono
        (singleton_subset_iff.2 hy)))
  have hnull : IsNullAwayMod 2 univ z ∨ IsNullAwayMod 2 univ (z - c) := by
    have cover : ∀ (u : singularChains M 3) (L : M → Set M), (∀ x, L x ∈ 𝓝 x) →
        (∀ x, IsCompact (L x)) → (∀ x, IsNullAwayMod 2 (L x) u) → IsNullAwayMod 2 univ u :=
      fun u L hL hLc hLn => by
        obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover L fun x _ => hL x
        refine IsNullAwayMod.mono ht ?_
        clear ht
        classical
        induction t using Finset.induction with
        | empty => exact ⟨0, by simpa using isNullAway_empty _⟩
        | insert x s _ ih =>
          rw [Finset.set_biUnion_insert]
          exact (hLn x).union (m := 1) two_ne_zero (hLc x) (s.isCompact_biUnion fun y _ => hLc y) ih
    rcases isClopen_iff.1 (⟨hclosed, hopen⟩ : IsClopen S) with hS | hS
    · exact Or.inr (cover _ K₂ hK₂ hK₂c fun x => hK₂n x x (mem_of_mem_nhds (hK₂ x))
        ((hdich x).resolve_left (eq_empty_iff_forall_notMem.1 hS x)))
    · exact Or.inl (cover _ K₁ hK₁ hK₁c fun x => hK₁n x x (mem_of_mem_nhds (hK₁ x))
        (eq_univ_iff_forall.1 hS x))
  have hvac : ∀ σ : SingularSimplex M 3, range σ ⊆ (univ : Set M)ᶜ → f σ = 0 := fun σ hσ =>
    absurd (mem_univ _) (hσ (mem_range_self (simplexVertex 0)))
  rcases hnull with h | h
  · exact evalChain_eq_zero_of_isNullAwayMod hf hvac h
  · have := evalChain_eq_zero_of_isNullAwayMod hf hvac h
    rwa [map_sub, h0, sub_zero] at this

end Canon

end
