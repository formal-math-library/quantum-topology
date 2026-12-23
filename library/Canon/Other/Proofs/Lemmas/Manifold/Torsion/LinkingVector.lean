import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EquivariantChains
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Linking vectors of compact pairs in the maximal abelian covering

An integer function on three-chains that is additive on cycles away from a compact set `Y`, zero
on cycles away from a larger compact set `A` and on chains missing `Y` is given on cellular chains
by one vector of `2`-chains paired with their boundary, provided every `2`-cycle away from `A` is
null away from it.

## Main results

* `CellularChainComplex.exists_dotProduct_coeff_eq`: the vector.
-/

noncomputable section

namespace Canon

open Set Topology Matrix

/-- A linear form on the kernel of a map into a finite free module extends to the whole module. -/
theorem exists_extend_from_ker {R V W : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module.Free R W]
    [Module.Finite R W] (f : V →ₗ[R] W) (ψ : LinearMap.ker f →ₗ[R] R) :
    ∃ φ : V →ₗ[R] R, ∀ a : LinearMap.ker f, φ a = ψ a := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  let π : V →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - s.comp f.rangeRestrict).codRestrict _ fun v ↦ by
      have h : (f (s (f.rangeRestrict v)) : W) = f v :=
        congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))
      simp [LinearMap.mem_ker, h]
  refine ⟨ψ.comp π, fun a ↦ congrArg ψ (Subtype.ext ?_)⟩
  have : f.rangeRestrict (a : V) = 0 := Subtype.ext a.2
  simp [π, this]

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : MaximalAbelianCover X x}

namespace CellularChainComplex

variable (K : CellularChainComplex P) {n : ℕ}

/-- A combination of cells whose coefficients vanish at every translate meeting a set, misses
that set. -/
theorem combinedChain_mem_compl {base : Fin (K.complex.rank n) → singularChains P.Total n}
    {C : Fin (K.complex.rank n) → Set P.Total} (hC : ∀ k, base k ∈ chainsWithin (C k) n)
    {A : Set P.Total} {v : K.complex.Chains n}
    (hv : ∀ k (g : Abelianization (FundamentalGroup X x)),
      ((g • ·) '' C k ∩ A).Nonempty → (v k).coeff g = 0) :
    K.combinedChain n base v ∈ chainsWithin Aᶜ n := by
  rw [combinedChain_apply]
  refine sum_mem fun k _ ↦ ?_
  rw [MaximalAbelianCover.chainAction, MonoidAlgebra.lift_apply, Finsupp.sum]
  show (∑ g ∈ (v k).coeff.support, (v k).coeff g • _ : AddMonoid.End _) (base k) ∈ _
  erw [AddMonoidHom.finsetSum_apply]
  refine sum_mem fun g hg ↦ ?_
  refine zsmul_mem (pushChain_mem_chainsWithin (MaximalAbelianCover.deckMap P g) ?_ (hC k)) _
  exact fun e he hA ↦ Finsupp.mem_support_iff.1 hg (hv k g ⟨_, ⟨e, he, rfl⟩, hA⟩)

variable [RelCWComplex.Finite (univ : Set X)]

/-- An integer function on three-chains that is additive on cycles away from a compact set `Y`
off the two-skeleton and vanishes on cycles away from a larger compact `A` and on chains missing
`Y`, pairs on cellular chains with their boundaries through one vector, if two-cycles away from
`A` are null away from it. -/
theorem exists_dotProduct_coeff_eq {A Y : Set P.Total} (hA : IsCompact A) (hYA : Y ⊆ A)
    (hY : Disjoint Y (P.skeletonPreimage 3))
    (hH2 : ∀ s : singularChains P.Total 2, IsCycleAway A s → IsNullAway A s)
    (deg : singularChains P.Total 3 → ℤ)
    (hadd : ∀ z z', IsCycleAway Y z → IsCycleAway Y z' → deg (z + z') = deg z + deg z')
    (hA0 : ∀ z, IsCycleAway A z → deg z = 0)
    (hY0 : ∀ z, z ∈ chainsWithin Yᶜ 3 → deg z = 0) :
    ∃ u : Fin (K.complex.rank 2) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
      ∀ v : K.complex.Chains 3, (u ⬝ᵥ (K.complex.differential 2 *ᵥ v)).coeff 1
        = deg (K.liftedChain 3 v) := by
  classical
  obtain ⟨b₁, b₂, h21, -, h2⟩ := K.exists_exact_chains
  have hYs : ∀ {i : ℕ}, i ≤ 3 → P.skeletonPreimage i ⊆ Yᶜ := fun {i} hi e he hy ↦
    disjoint_left.1 hY hy (preimage_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 hi)) he)
  -- every chain is carried by a compact set
  have hcpt : ∀ {i : ℕ} (c : singularChains P.Total i),
      ∃ C, IsCompact C ∧ c ∈ chainsWithin C i := fun {i} c ↦ by
    obtain ⟨C, hC, -, hc⟩ := exists_isCompact_chainsWithin (A := univ) (z := c)
      (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top c)
    exact ⟨C, hC, hc⟩
  choose C₁ hC₁ hC₁' using fun k ↦ hcpt (b₁ k)
  choose C₂ hC₂ hC₂' using fun k ↦ hcpt (b₂ k)
  -- the translated cells meeting `A`, and those having such a cell in their boundary
  have hfin₁ : {p : Fin (K.complex.rank 1) × Abelianization (FundamentalGroup X x) |
      ((p.2 • ·) '' C₁ p.1 ∩ A).Nonempty}.Finite :=
    (Set.finite_iUnion fun k ↦ (P.finite_smul_inter_nonempty hA (hC₁ k)).image (Prod.mk k)).subset
      fun p hp ↦ mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩
  have hfin₂ : {p : Fin (K.complex.rank 2) × Abelianization (FundamentalGroup X x) |
      ((p.2 • ·) '' C₂ p.1 ∩ A).Nonempty}.Finite :=
    (Set.finite_iUnion fun k ↦ (P.finite_smul_inter_nonempty hA (hC₂ k)).image (Prod.mk k)).subset
      fun p hp ↦ mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩
  let S : Finset (Fin (K.complex.rank 2) × Abelianization (FundamentalGroup X x)) :=
    hfin₂.toFinset ∪ hfin₁.toFinset.biUnion fun p ↦ Finset.univ.biUnion fun k ↦
      ((K.complex.differential 1 p.1 k).coeff.support).image fun h ↦ (k, h⁻¹ * p.2)
  have hinc : ∀ w : K.complex.Chains 2, (∀ q ∈ S, (w q.1).coeff q.2 = 0) →
      ∀ p ∈ hfin₁.toFinset, (K.complex.d 1 w p.1).coeff p.2 = 0 := by
    intro w hw p hp
    rw [BasedChainComplex.d, Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec, dotProduct, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with h
    · have ht : t = s⁻¹ * p.2 := by rw [← h]; group
      have := hw (k, t) (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp,
        Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image.2 ⟨s, hs, by rw [ht]⟩⟩⟩))
      rw [this, mul_zero]
    · rfl
  -- finitely many coefficients as a chain, and its boundary coefficients
  let ι : (S → ℤ) →+ K.complex.Chains 2 :=
    AddMonoidHom.mk' (fun a ↦ ∑ q : S, Pi.single q.1.1 (MonoidAlgebra.single q.1.2 (a q)))
      fun a b ↦ by simp [Pi.single_add, Finset.sum_add_distrib]
  have hιcoeff : ∀ (a : S → ℤ) (k : Fin (K.complex.rank 2))
      (g : Abelianization (FundamentalGroup X x)),
      (ι a k).coeff g = ∑ q : S, if q.1 = (k, g) then a q else 0 := fun a k g ↦ by
    show ((∑ q : S, Pi.single (M := fun _ ↦ MonoidAlgebra ℤ _) q.1.1
      (MonoidAlgebra.single q.1.2 (a q))) k).coeff g = _
    rw [Finset.sum_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : r.1.1 = k
    · subst h
      rw [Pi.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_congr (by simp [Prod.ext_iff]) rfl rfl
    · rw [Pi.single_eq_of_ne (Ne.symm h), if_neg (fun e ↦ h (congrArg Prod.fst e))]
      simp
  have hι : ∀ (a : S → ℤ) (q : S), (ι a q.1.1).coeff q.1.2 = a q := fun a q ↦ by
    rw [hιcoeff, Finset.sum_eq_single q (fun r _ hr ↦ if_neg fun h ↦ hr (Subtype.ext h))
      (by simp), if_pos rfl]
  let f : (S → ℤ) →ₗ[ℤ] (hfin₁.toFinset → ℤ) := (AddMonoidHom.mk'
    (fun (a : S → ℤ) (p : hfin₁.toFinset) ↦ (K.complex.d 1 (ι a) p.1.1).coeff p.1.2)
    fun a b ↦ by ext p; simp).toIntLinearMap
  -- the value of a coefficient vector with boundary missing `A`
  have hs : ∀ a : LinearMap.ker f, ∃ ξ : singularChains P.Total 3,
      K.combinedChain 2 b₂ (ι a) - singularBoundary P.Total 2 ξ ∈ chainsWithin Aᶜ 2 := fun a ↦ by
    refine hH2 _ ?_
    rw [isCycleAway_succ, h21]
    refine K.combinedChain_mem_compl hC₁' fun k g hg ↦ ?_
    exact congrFun a.2 ⟨(k, g), hfin₁.mem_toFinset.2 hg⟩
  choose ξ hξ using hs
  have hb₂ : ∀ w : K.complex.Chains 2, K.combinedChain 2 b₂ w ∈ chainsWithin Yᶜ 2 := fun w ↦ by
    have := add_mem (chainsWithin_mono (hYs (by norm_num)) (h2 w))
      (chainsWithin_mono (hYs le_rfl) (K.liftedChain_mem w))
    rwa [sub_add_cancel] at this
  have hξY : ∀ a, IsCycleAway Y (ξ a) := fun a ↦ by
    rw [isCycleAway_succ]
    have := sub_mem (hb₂ (ι a)) (chainsWithin_mono (compl_subset_compl.2 hYA) (hξ a))
    rwa [sub_sub_cancel] at this
  have hdiff : ∀ z z' : singularChains P.Total 3, IsCycleAway Y z' →
      IsCycleAway A (z - z') → deg z = deg z' := fun z z' hz' hzz ↦ by
    have := hadd (z - z') z' (hzz.mono hYA) hz'
    rwa [hA0 _ hzz, zero_add, sub_add_cancel] at this
  let ψ : LinearMap.ker f →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun a ↦ deg (ξ a)) fun a b ↦ by
    rw [← hadd _ _ (hξY a) (hξY b)]
    refine hdiff _ _ (isCycleAway_succ.2 ?_) (isCycleAway_succ.2 ?_)
    · rw [map_add]; exact add_mem (isCycleAway_succ.1 (hξY a)) (isCycleAway_succ.1 (hξY b))
    · have := sub_mem (add_mem (hξ a) (hξ b)) (hξ (a + b))
      convert this using 1
      simp only [Submodule.coe_add, map_add, map_sub]
      abel).toIntLinearMap
  obtain ⟨φ, hφ⟩ := exists_extend_from_ker f ψ
  refine ⟨fun k ↦ ∑ q : S, if q.1.1 = k then
    MonoidAlgebra.single q.1.2⁻¹ (φ (Pi.single q 1)) else 0, fun v ↦ ?_⟩
  set w : K.complex.Chains 2 := K.complex.d 2 v
  let a : S → ℤ := fun q ↦ (w q.1.1).coeff q.1.2
  have hd : K.complex.d 1 w = 0 := by
    simp [w, BasedChainComplex.d, Matrix.mulVec_mulVec, K.complex.differential_mul]
  have hwa : ∀ q ∈ S, ((w - ι a) q.1).coeff q.2 = 0 := fun q hq ↦ by
    rw [Pi.sub_apply, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    exact sub_eq_zero.2 (hι a ⟨q, hq⟩).symm
  have ha : a ∈ LinearMap.ker f := LinearMap.mem_ker.2 (funext fun p ↦ by
    have h := hinc _ hwa p.1 p.2
    rw [map_sub, Pi.sub_apply, hd, Pi.zero_apply, zero_sub, MonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, neg_eq_zero] at h
    exact h)
  -- correct the chain of `v` so that its boundary is the exact chain of `w`
  obtain ⟨W, hW, hdW⟩ := K.exists_d_liftedChain_sub_mem v
  obtain ⟨U, hU, hdU⟩ : ∃ U ∈ chainsWithin (P.skeletonPreimage 2) 3,
      singularBoundary P.Total 2 U = singularBoundary P.Total 2 (K.liftedChain 3 v) -
        K.combinedChain 2 b₂ w - singularBoundary P.Total 2 W := by
    refine exists_boundary_eq_of_mem_preimage_skeletonLT
      P.isQuotientCoveringMap.isCoveringMap le_rfl ?_ ?_
    · have := sub_mem hdW (h2 w)
      have key : ∀ a b c d : singularChains P.Total 2, a - b - c - (d - b) = a - d - c := by
        intros; abel
      exact key _ _ _ _ ▸ this
    · change singularBoundary P.Total 1 (singularBoundary P.Total 2 (K.liftedChain 3 v) -
        K.combinedChain 2 b₂ w - singularBoundary P.Total 2 W) = 0
      rw [map_sub, map_sub, singularBoundary_boundary, singularBoundary_boundary, h21, hd]
      simp
  set z := K.liftedChain 3 v - W - U
  have hz : singularBoundary P.Total 2 z = K.combinedChain 2 b₂ w := by
    simp only [z, map_sub, hdU]; abel
  have hzY : IsCycleAway Y z := isCycleAway_succ.2 (hz ▸ hb₂ w)
  have hUW : W + U ∈ chainsWithin Yᶜ 3 :=
    add_mem (chainsWithin_mono (hYs le_rfl) hW) (chainsWithin_mono (hYs (by norm_num)) hU)
  have hdeg : deg (K.liftedChain 3 v) = deg z := by
    have := hadd z (W + U) hzY (isCycleAway_succ.2 (singularBoundary_mem_chainsWithin hUW))
    rwa [hY0 _ hUW, add_zero, show z + (W + U) = K.liftedChain 3 v by simp only [z]; abel] at this
  have hzξ : deg z = φ a := by
    rw [hφ ⟨a, ha⟩]
    refine hdiff _ _ (hξY _) (isCycleAway_succ.2 ?_)
    have hrest : K.combinedChain 2 b₂ (w - ι a) ∈ chainsWithin Aᶜ 2 :=
      K.combinedChain_mem_compl hC₂' fun k g hg ↦
        hwa (k, g) (Finset.mem_union_left _ (hfin₂.mem_toFinset.2 hg))
    convert add_mem hrest (hξ ⟨a, ha⟩) using 1
    rw [map_sub, hz, map_sub]
    abel
  rw [hdeg, hzξ]
  have hφa : φ a = ∑ q : S, a q * φ (Pi.single q 1) := by
    conv_lhs => rw [pi_eq_sum_univ' a]
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hφa]
  simp only [dotProduct, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [MonoidAlgebra.coeff_single_mul_apply, inv_inv, mul_one, mul_comm]
  rfl

end CellularChainComplex

end Canon

end
