import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverHomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains

/-!
# Exact cell chains in the maximal abelian covering

The group ring acts on the singular chains of the maximal abelian covering through the deck
transformations. The lifted cells can be corrected, equivariantly and over their skeleta, so that
in degrees at most two their boundaries are exactly the chains of the cellular boundaries. A
compact set meets only finitely many translates of a compact set.
-/

noncomputable section

namespace Canon

open Set Topology

variable {X : Type} [TopologicalSpace X] {x : X} (P : MaximalAbelianCover X x)

namespace MaximalAbelianCover

/-- The group ring acting on singular chains of the covering by deck transformations. -/
def chainAction (n : ℕ) :
    MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →ₐ[ℤ]
      AddMonoid.End (singularChains P.Total n) :=
  MonoidAlgebra.lift ℤ _ _
    { toFun := fun g ↦ pushChain (deckMap P g) n
      map_one' := by
        refine (congrArg (fun f ↦ pushChain f n) (ContinuousMap.ext fun e ↦ ?_)).trans
          (AddMonoidHom.ext fun c ↦ pushChain_id c)
        exact one_smul _ e
      map_mul' := fun g h ↦ by
        refine AddMonoidHom.ext fun c ↦ Eq.trans ?_ (pushChain_comp (deckMap P g) (deckMap P h) c)
        exact congrArg (fun f ↦ pushChain f n c) (ContinuousMap.ext fun e ↦ mul_smul g h e) }

/-- The action of a monomial is a multiple of a deck transformation. -/
theorem chainAction_single {n : ℕ} (g : Abelianization (FundamentalGroup X x)) (m : ℤ)
    (c : singularChains P.Total n) :
    P.chainAction n (MonoidAlgebra.single g m) c = m • pushChain (deckMap P g) n c := by
  rw [chainAction, MonoidAlgebra.lift_single]
  rfl

/-- The boundary commutes with the action of the group ring. -/
theorem singularBoundary_chainAction {n : ℕ}
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
    (c : singularChains P.Total (n + 1)) :
    singularBoundary P.Total n (P.chainAction (n + 1) a c) =
      P.chainAction n a (singularBoundary P.Total n c) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add]
    exact (map_add (singularBoundary P.Total n) _ _).trans (congrArg₂ (· + ·) ha hb)
  | single g m =>
    rw [chainAction_single, chainAction_single, map_zsmul, pushChain_singularBoundary]

/-- The action of the group ring keeps the chains over a part of the space. -/
theorem chainAction_mem {n : ℕ} {A : Set X}
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) {c : singularChains P.Total n}
    (hc : c ∈ chainsWithin (P.proj ⁻¹' A) n) :
    P.chainAction n a c ∈ chainsWithin (P.proj ⁻¹' A) n := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single g m =>
    rw [chainAction_single]
    exact zsmul_mem (pushChain_mem_chainsWithin _ (fun e he ↦ mem_preimage.2
      ((P.isQuotientCoveringMap.map_smul (e := e) g).symm ▸ he)) hc) m

/-- A compact set meets only finitely many translates of a compact set. -/
theorem finite_smul_inter_nonempty [T2Space X] {A C : Set P.Total} (hA : IsCompact A)
    (hC : IsCompact C) :
    {g : Abelianization (FundamentalGroup X x) | ((g • ·) '' C ∩ A).Nonempty}.Finite := by
  have hq := P.isQuotientCoveringMap
  have := hq.toContinuousConstSMul
  have hloc : ∀ p : P.Total × P.Total, ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2,
      {g : Abelianization (FundamentalGroup X x) | ((g • ·) '' V ∩ U).Nonempty}.Finite := by
    rintro ⟨a, c⟩
    by_cases h : P.proj a = P.proj c
    · obtain ⟨g₀, hg₀⟩ := hq.apply_eq_iff_mem_orbit.1 h
      obtain ⟨V, hV, hdisj⟩ := hq.disjoint c
      refine ⟨(g₀⁻¹ • ·) ⁻¹' V, ?_, V, hV, (finite_singleton g₀).subset ?_⟩
      · refine (continuous_const_smul g₀⁻¹).continuousAt.preimage_mem_nhds ?_
        rwa [← hg₀, inv_smul_smul]
      · rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
        have : g₀⁻¹ * g = 1 := hdisj _ ⟨_, ⟨y, hy, rfl⟩, by simpa [mul_smul] using hy'⟩
        exact (inv_mul_eq_one.1 this).symm
    · obtain ⟨U, V, hU, hV, ha, hc, hUV⟩ := t2_separation h
      refine ⟨P.proj ⁻¹' U, (hU.preimage hq.continuous).mem_nhds ha,
        P.proj ⁻¹' V, (hV.preimage hq.continuous).mem_nhds hc, finite_empty.subset ?_⟩
      rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
      exact disjoint_left.1 hUV hy' (by simpa [mem_preimage, hq.map_smul] using hy)
  choose U hU V hV hfin using hloc
  obtain ⟨t, -, ht⟩ := (hA.prod hC).elim_nhds_subcover (fun p ↦ U p ×ˢ V p)
    fun p _ ↦ prod_mem_nhds (hU p) (hV p)
  refine (t.finite_toSet.biUnion fun p _ ↦ hfin p).subset ?_
  rintro g ⟨_, ⟨y, hy, rfl⟩, hy'⟩
  obtain ⟨p, hp, hU', hV'⟩ := mem_iUnion₂.1 (ht (mk_mem_prod hy' hy))
  exact mem_biUnion hp ⟨_, ⟨y, hV', rfl⟩, hU'⟩

end MaximalAbelianCover

namespace CellularChainComplex

variable {P} [T2Space X] [CWComplex (univ : Set X)] (K : CellularChainComplex P) {n : ℕ}

/-- The chain of a cellular chain for given chains of the basis cells, extended linearly over the
group ring. -/
def combinedChain (n : ℕ) (base : Fin (K.complex.rank n) → singularChains P.Total n) :
    K.complex.Chains n →+ singularChains P.Total n :=
  AddMonoidHom.mk' (fun v ↦ ∑ k, P.chainAction n (v k) (base k)) fun v w ↦ by
    simp only [Pi.add_apply, map_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ rfl

/-- The combined chain of cells, cell by cell. -/
theorem combinedChain_apply (base : Fin (K.complex.rank n) → singularChains P.Total n)
    (v : K.complex.Chains n) :
    K.combinedChain n base v = ∑ k, P.chainAction n (v k) (base k) := rfl

/-- The combined chain commutes with the group ring. -/
theorem combinedChain_smul (base : Fin (K.complex.rank n) → singularChains P.Total n)
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) (v : K.complex.Chains n) :
    K.combinedChain n base (a • v) = P.chainAction n a (K.combinedChain n base v) := by
  rw [combinedChain_apply, combinedChain_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  rfl

/-- The combined chain lies over a part of the space when those of the basis do. -/
theorem combinedChain_mem {A : Set X} {base : Fin (K.complex.rank n) → singularChains P.Total n}
    (h : ∀ k, base k ∈ chainsWithin (P.proj ⁻¹' A) n) (v : K.complex.Chains n) :
    K.combinedChain n base v ∈ chainsWithin (P.proj ⁻¹' A) n := by
  rw [combinedChain_apply]
  exact sum_mem fun k _ ↦ P.chainAction_mem _ (h k)

/-- The lifted chain is the combination of the oriented lifted cells. -/
theorem liftedChain_eq_combinedChain (v : K.complex.Chains n) :
    K.liftedChain n v = K.combinedChain n
      (fun k ↦ (K.orientation n k : ℤ) • SingularSimplex.toChain (K.lift n k).simplex) v := by
  rw [liftedChain_apply, combinedChain_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  induction v k using MonoidAlgebra.induction_linear with
  | zero => rw [zsmul_zero, MaximalAbelianCover.cellChain_zero, map_zero, map_zero]; rfl
  | add a b ha hb =>
    rw [zsmul_add, MaximalAbelianCover.cellChain_add, map_add, map_add, ha, hb]; rfl
  | single g m =>
    rw [MonoidAlgebra.smul_single, MaximalAbelianCover.cellChain_single, map_zsmul,
      toIntChain_simplexChain, MaximalAbelianCover.chainAction_single, map_zsmul,
      pushChain_toChain, smul_smul, smul_eq_mul, mul_comm]
    rfl

/-- Two maps of cellular chains that commute with the group ring agree when they do on the
basis. -/
theorem combinedChain_boundary {m : ℕ}
    {base : Fin (K.complex.rank (m + 1)) → singularChains P.Total (m + 1)}
    {base' : Fin (K.complex.rank m) → singularChains P.Total m}
    (h : ∀ k, singularBoundary P.Total m (base k) =
      K.combinedChain m base' (fun j ↦ K.complex.differential m j k))
    (v : K.complex.Chains (m + 1)) :
    singularBoundary P.Total m (K.combinedChain (m + 1) base v) =
      K.combinedChain m base' (K.complex.d m v) := by
  have hd : K.complex.d m v = ∑ k, v k • fun j ↦ K.complex.differential m j k := by
    ext1 j
    simp [BasedChainComplex.d, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [combinedChain_apply, map_sum, hd, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [P.singularBoundary_chainAction, h, combinedChain_smul]

variable [RelCWComplex.Finite (univ : Set X)]

/-- In degrees one and two the lifted cells can be corrected over the skeleton below them so that
the boundary of a chain of cells is exactly the chain of its cellular boundary. -/
theorem exists_exact_chains :
    ∃ (b₁ : Fin (K.complex.rank 1) → singularChains P.Total 1)
      (b₂ : Fin (K.complex.rank 2) → singularChains P.Total 2),
      (∀ v, singularBoundary P.Total 1 (K.combinedChain 2 b₂ v) =
        K.combinedChain 1 b₁ (K.complex.d 1 v)) ∧
      (∀ w, singularBoundary P.Total 0 (K.combinedChain 1 b₁ w) =
        K.liftedChain 0 (K.complex.d 0 w)) ∧
      ∀ v, K.combinedChain 2 b₂ v - K.liftedChain 2 v ∈ chainsWithin (P.skeletonPreimage 2) 2 := by
  have hp := P.isQuotientCoveringMap.isCoveringMap
  let o : ∀ i, Fin (K.complex.rank i) → singularChains P.Total i := fun i k ↦
    (K.orientation i k : ℤ) • SingularSimplex.toChain (K.lift i k).simplex
  let e : ∀ i, Fin (K.complex.rank (i + 1)) → K.complex.Chains (i + 1) := fun i k ↦
    Pi.single k 1
  have hde : ∀ i k, K.complex.d i (e i k) = fun j ↦ K.complex.differential i j k := fun i k ↦ by
    ext1 j
    simp [e, BasedChainComplex.d, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hoe : ∀ i k, K.liftedChain (i + 1) (e i k) = o (i + 1) k := fun i k ↦ by
    rw [K.liftedChain_eq_combinedChain, combinedChain_apply,
      Finset.sum_eq_single k (fun j _ hj ↦ by simp [e, Pi.single_eq_of_ne hj]) (by simp)]
    simp [e, o]
  -- degree one
  choose w₁ hw₁ hd₁ using fun k ↦ K.exists_d_liftedChain_sub_mem (e 0 k)
  have hb₁ : ∀ k, singularBoundary P.Total 0 (o 1 k - w₁ k) =
      K.combinedChain 0 (o 0) (fun j ↦ K.complex.differential 0 j k) := fun k ↦ by
    have h := hd₁ k
    rw [MaximalAbelianCover.skeletonPreimage, Nat.cast_zero,
      CWComplex.skeletonLT_zero_eq_empty, preimage_empty, chainsWithin_empty,
      AddSubgroup.mem_bot, sub_right_comm, sub_eq_zero, hoe, ← map_sub, hde,
      K.liftedChain_eq_combinedChain] at h
    exact h
  set b₁ := fun k ↦ o 1 k - w₁ k
  have hL1 : ∀ w, singularBoundary P.Total 0 (K.combinedChain 1 b₁ w) =
      K.liftedChain 0 (K.complex.d 0 w) := fun w ↦ by
    rw [K.combinedChain_boundary hb₁, K.liftedChain_eq_combinedChain]
  have hsub₁ : ∀ w, K.combinedChain 1 b₁ w - K.liftedChain 1 w ∈
      chainsWithin (P.skeletonPreimage 1) 1 := fun w ↦ by
    have : K.combinedChain 1 b₁ w - K.liftedChain 1 w =
        -K.combinedChain 1 w₁ w := by
      simp only [K.liftedChain_eq_combinedChain, combinedChain_apply, b₁, o, map_sub,
        Finset.sum_sub_distrib]
      abel
    rw [this]
    exact neg_mem (K.combinedChain_mem hw₁ w)
  -- degree two
  choose w₂ hw₂ hd₂ using fun k ↦ K.exists_d_liftedChain_sub_mem (e 1 k)
  have hz : ∀ k, ∃ u ∈ chainsWithin (P.skeletonPreimage 1) 2,
      singularBoundary P.Total 1 u = singularBoundary P.Total 1 (o 2 k) -
        K.combinedChain 1 b₁ (K.complex.d 1 (e 1 k)) - singularBoundary P.Total 1 (w₂ k) := by
    intro k
    refine exists_boundary_eq_of_mem_preimage_skeletonLT hp le_rfl ?_ ?_
    · have := sub_mem (hd₂ k) (hsub₁ (K.complex.d 1 (e 1 k)))
      rw [hoe] at this
      have key : ∀ a b c d : singularChains P.Total 1, a - b - c - (d - b) = a - d - c := by
        intros; abel
      exact key _ _ _ _ ▸ this
    · change singularBoundary P.Total 0 (singularBoundary P.Total 1 (o 2 k) -
        K.combinedChain 1 b₁ (K.complex.d 1 (e 1 k)) -
        singularBoundary P.Total 1 (w₂ k)) = 0
      rw [map_sub, map_sub, singularBoundary_boundary, singularBoundary_boundary, hL1,
        show K.complex.d 0 (K.complex.d 1 (e 1 k)) = 0 by
          simp [BasedChainComplex.d, Matrix.mulVec_mulVec, K.complex.differential_mul],
        map_zero]
      simp
  choose u hu hdu using hz
  refine ⟨b₁, fun k ↦ o 2 k - w₂ k - u k, fun v ↦ K.combinedChain_boundary (fun k ↦ ?_) v, hL1,
    fun v ↦ ?_⟩
  · rw [map_sub, map_sub, hdu, hde]
    abel
  · have : K.combinedChain 2 (fun k ↦ o 2 k - w₂ k - u k) v - K.liftedChain 2 v =
        -K.combinedChain 2 w₂ v - K.combinedChain 2 u v := by
      simp only [K.liftedChain_eq_combinedChain, combinedChain_apply, o, map_sub,
        Finset.sum_sub_distrib]
      abel
    rw [this]
    refine sub_mem (neg_mem (K.combinedChain_mem hw₂ v)) (K.combinedChain_mem (fun k ↦ ?_) v)
    exact chainsWithin_mono (preimage_mono
      (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (Nat.le_succ 1)))) (hu k)

end CellularChainComplex

end Canon

end
