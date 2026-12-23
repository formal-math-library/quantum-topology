import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingCut

/-!
# The homology of the cells off the circles of a linking cut

In a complex cut along circles that generate the first homology, with surfaces bounded by the
circles as a symmetric matrix says, the other cells have as homology arcs between the circles, the
surfaces and the top class.

## Main results

* `Canon.BasedChainComplex.exists_basis_of_cycle_family`
* `Canon.BasedChainComplex.exists_restBasis_of_linkingCut`
-/

noncomputable section

open Module Matrix

namespace Canon.BasedChainComplex

section Field

variable {F : Type*} [Field F] {C : BasedChainComplex F} {i k : ℕ}

/-- The class of a cycle vanishes exactly when it is a boundary. -/
theorem homologyMk_eq_zero_iff (z : C.cycles i) :
    C.homologyMk i z = 0 ↔ (z : C.Chains i) ∈ C.boundaries i :=
  Submodule.Quotient.mk_eq_zero _

/-- Cycles of which no combination but zero bounds, and of which every cycle is a combination up
to boundaries, give a basis of the homology. -/
theorem exists_basis_of_cycle_family (c : Fin k → C.cycles i)
    (hli : ∀ a : Fin k → F, ∑ j, a j • (c j : C.Chains i) ∈ C.boundaries i → a = 0)
    (hsp : ∀ z ∈ C.cycles i, ∃ a : Fin k → F,
      z - ∑ j, a j • (c j : C.Chains i) ∈ C.boundaries i) :
    ∃ (hk : C.betti i = k) (b : Basis (Fin (C.betti i)) F (C.Homology i)),
      ∀ j, C.homologyMk i (c (j.cast hk)) = b j := by
  have hcoe : ∀ a : Fin k → F, ((∑ j, a j • c j : C.cycles i) : C.Chains i) =
      ∑ j, a j • (c j : C.Chains i) := fun a => by simp
  have h₁ : LinearIndependent F fun j => C.homologyMk i (c j) :=
    Fintype.linearIndependent_iff.2 fun a ha => congrFun (hli a (by
      rw [← hcoe, ← homologyMk_eq_zero_iff]
      simpa using ha))
  have h₂ : ⊤ ≤ Submodule.span F (Set.range fun j => C.homologyMk i (c j)) := by
    rintro y -
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, ha⟩ := hsp z hz
    refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨a, ?_⟩
    have h0 : C.homologyMk i (⟨z, hz⟩ - ∑ j, a j • c j) = 0 := by
      rwa [homologyMk_eq_zero_iff, Submodule.coe_sub, hcoe]
    rw [map_sub, map_sum, sub_eq_zero] at h0
    simp only [map_smul] at h0
    exact h0.symm
  have hk : C.betti i = k := by
    rw [betti, finrank_eq_card_basis (Basis.mk h₁ h₂), Fintype.card_fin]
  exact ⟨hk, (Basis.mk h₁ h₂).reindex (finCongr hk.symm), fun j => by simp⟩

end Field

variable {C A Q : BasedChainComplex ℝ}
  (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
  {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) ℝ}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (Q.differential i))

include hπ in
/-- The cells off the circles have the arcs, the surfaces and the top class as bases of their
homology. -/
theorem exists_restBasis_of_linkingCut (hCL : C.length ≤ 3) (hQL : Q.length ≤ 3)
    (hA₂ : A.rank 2 = 0) {n b : ℕ}
    {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.IsHermitian)
    (x : Fin b → Fin (n + 1) → ℝ)
    (hker : ∀ v, B *ᵥ v = 0 → v ∈ Submodule.span ℝ (Set.range x))
    (hbA : A.HomologyBasis)
    (p : Fin (n + 1) → A.Chains 0) (core : Fin (n + 1) → A.cycles 1)
    (bA₀ : A.betti 0 = n + 1) (bA₁ : A.betti 1 = n + 1)
    (hp : ∀ j, A.homologyMk 0 ⟨p (j.cast bA₀), trivial⟩ = hbA 0 j)
    (hcore : ∀ j, A.homologyMk 1 (core (j.cast bA₁)) = hbA 1 j)
    (bC₀ : C.betti 0 = 1) (bC₁ : C.betti 1 = b) (bC₂ : C.betti 2 = b) (bC₃ : C.betti 3 = 1)
    (hp₀ : subIncl π 0 (p (Fin.last n)) ∉ C.boundaries 0)
    (hp₁ : ∀ a : Fin n, subIncl π 0 (p a.castSucc - p (Fin.last n)) ∈ C.boundaries 0)
    (hgen : ∀ z ∈ C.cycles 1, ∃ a : Fin (n + 1) → ℝ,
      z - subIncl π 1 (∑ c, a c • (core c : A.Chains 1)) ∈ C.boundaries 1)
    (surface : Fin (n + 1) → Q.cycles 2) (μ : Q.cycles 3)
    (dsurface : ∀ a, C.d 1 (joinChain π 2 (0, (surface a : Q.Chains 2))) =
      subIncl π 1 (-∑ c, B a c • (core c : A.Chains 1)))
    (hind : ∀ a : Fin b → ℝ,
      joinChain π 2 (0, ∑ i, a i • ∑ c, x i c • (surface c : Q.Chains 2)) ∈ C.boundaries 2 →
        a = 0)
    (hμ : (μ : Q.Chains 3) ≠ 0) :
    ∃ (bQ₁ : Q.betti 1 = n) (bQ₂ : Q.betti 2 = n + 1) (arc : Fin n → Q.cycles 1)
      (hbQ : Q.HomologyBasis),
      Q.betti 0 = 0 ∧ Q.betti 3 = 1 ∧
      (∀ a, ∃ w, C.d 0 (joinChain π 1 (w, (arc a : Q.Chains 1))) =
        subIncl π 0 (p a.castSucc - p (Fin.last n))) ∧
      (∀ j, Q.homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j) ∧
      (∀ j, Q.homologyMk 2 (surface (j.cast bQ₂)) = hbQ 2 j) ∧
      ∀ j, Q.homologyMk 3 μ = hbQ 3 j := by
  classical
  have hX2 : ∀ y : Q.Chains 3, X 2 *ᵥ y = 0 := fun y => funext fun k => (k.cast hA₂).elim0
  have hd2 : ∀ u : A.Chains 2, u = 0 := fun u => funext fun k => (k.cast hA₂).elim0
  have hC4 : C.boundaries 3 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨v, rfl⟩
    rw [show v = 0 from funext fun k => (k.cast (C.rank_eq_zero 4 (by omega))).elim0, map_zero]
  have hQ4 : Q.boundaries 3 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨v, rfl⟩
    rw [show v = 0 from funext fun k => (k.cast (Q.rank_eq_zero 4 (by omega))).elim0, map_zero]
  have hinl : ∀ i (u : A.Chains i), subIncl π i u = joinChain π i (u, 0) := fun i u => rfl
  -- the points and the circles
  set P : (Fin (n + 1) → ℝ) →ₗ[ℝ] A.Chains 0 := Fintype.linearCombination ℝ p
  set K : (Fin (n + 1) → ℝ) →ₗ[ℝ] A.Chains 1 :=
    Fintype.linearCombination ℝ fun c => (core c : A.Chains 1)
  have hPspan : ∀ u : A.Chains 0, ∃ t, u - P t ∈ A.boundaries 0 := fun u => by
    refine ⟨fun c => (hbA 0).repr (A.homologyMk 0 ⟨u, trivial⟩) (c.cast bA₀.symm), ?_⟩
    have h0 : A.homologyMk 0 (⟨u, trivial⟩ - ∑ j : Fin (A.betti 0),
        (hbA 0).repr (A.homologyMk 0 ⟨u, trivial⟩) j • ⟨p (j.cast bA₀), trivial⟩) = 0 := by
      simp [hp, Basis.sum_repr]
    rw [homologyMk_eq_zero_iff] at h0
    convert h0 using 1
    simp only [P, Fintype.linearCombination_apply, Submodule.coe_sub, Submodule.coe_sum,
      SetLike.val_smul]
    exact congrArg _ (Fintype.sum_equiv (finCongr bA₀.symm) _ _ fun c => by simp)
  have hPinj : ∀ t, P t ∈ A.boundaries 0 → t = 0 := fun t ht => by
    have h0 : A.homologyMk 0 (∑ j : Fin (A.betti 0),
        t (j.cast bA₀) • ⟨p (j.cast bA₀), trivial⟩) = 0 := by
      rw [homologyMk_eq_zero_iff]
      convert ht using 1
      simp only [P, Fintype.linearCombination_apply, Submodule.coe_sum, SetLike.val_smul]
      exact Fintype.sum_equiv (finCongr bA₀) _ _ fun j => by simp
    simp only [map_sum, map_smul, hp] at h0
    funext c
    simpa using Fintype.linearIndependent_iff.1 (hbA 0).linearIndependent _ h0 (c.cast bA₀.symm)
  have hA1 : A.boundaries 1 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨v, rfl⟩
    rw [hd2 v, map_zero]
  have hKspan : ∀ u ∈ A.cycles 1, ∃ t, K t = u := fun u hu => by
    refine ⟨fun c => (hbA 1).repr (A.homologyMk 1 ⟨u, hu⟩) (c.cast bA₁.symm), ?_⟩
    have h0 : A.homologyMk 1 (⟨u, hu⟩ - ∑ j : Fin (A.betti 1),
        (hbA 1).repr (A.homologyMk 1 ⟨u, hu⟩) j • core (j.cast bA₁)) = 0 := by
      simp [hcore, Basis.sum_repr]
    replace h0 := (Submodule.eq_bot_iff _).1 hA1 _ ((homologyMk_eq_zero_iff _).1 h0)
    rw [Submodule.coe_sub, sub_eq_zero] at h0
    simp only [Submodule.coe_sum, SetLike.val_smul] at h0
    refine Eq.trans ?_ h0.symm
    simp only [K, Fintype.linearCombination_apply]
    exact Fintype.sum_equiv (finCongr bA₁.symm) _ _ fun c => by simp
  have hKinj : Function.Injective K := (injective_iff_map_eq_zero K).2 fun t ht => by
    have h0 : A.homologyMk 1 (∑ j : Fin (A.betti 1), t (j.cast bA₁) • core (j.cast bA₁)) = 0 := by
      rw [homologyMk_eq_zero_iff, hA1, Submodule.mem_bot, ← ht]
      simp only [K, Fintype.linearCombination_apply, Submodule.coe_sum, SetLike.val_smul]
      exact Fintype.sum_equiv (finCongr bA₁) _ _ fun j => by simp
    simp only [map_sum, map_smul, hcore] at h0
    funext c
    simpa using Fintype.linearIndependent_iff.1 (hbA 1).linearIndependent _ h0 (c.cast bA₁.symm)
  have hKcyc : ∀ t, C.d 0 (subIncl π 1 (K t)) = 0 := fun t => by
    rw [d_subIncl π hπ, show A.d 0 (K t) = 0 from ?_, map_zero]
    simp only [K, Fintype.linearCombination_apply, map_sum, map_smul]
    exact Finset.sum_eq_zero fun c _ => by rw [show A.d 0 (core c : A.Chains 1) = 0 from (core c).2,
      smul_zero]
  -- degree zero
  have h₀ : Q.boundaries 0 = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one bC₀
      (x := C.homologyMk 0 ⟨subIncl π 0 (p (Fin.last n)), trivial⟩)
      (fun h => hp₀ ((homologyMk_eq_zero_iff _).1 h))
      (C.homologyMk 0 ⟨joinChain π 0 (0, y), trivial⟩)
    rw [← map_smul, ← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff] at hc
    obtain ⟨z, hz⟩ := hc
    obtain ⟨u, v, rfl⟩ := exists_joinChain_eq π 1 z
    rw [d_joinChain π hπ, Submodule.coe_sub, SetLike.val_smul, hinl, ← map_smul, ← map_sub] at hz
    exact ⟨-v, by rw [map_neg, (joinChain_inj π hz).2]; simp⟩
  -- degree one
  have darc' : ∀ a : Fin n, ∃ (w : A.Chains 1) (y : Q.Chains 1),
      C.d 0 (joinChain π 1 (w, y)) = subIncl π 0 (p a.castSucc - p (Fin.last n)) := fun a => by
    obtain ⟨z, hz⟩ := hp₁ a
    obtain ⟨u, v, rfl⟩ := exists_joinChain_eq π 1 z
    exact ⟨u, v, hz⟩
  choose w y hwy using darc'
  have hy : ∀ a, y a ∈ Q.cycles 1 := fun a => by
    have h := hwy a
    rw [d_joinChain π hπ, hinl] at h
    exact (joinChain_inj π h).2
  set D : (Fin n → ℝ) →ₗ[ℝ] A.Chains 0 :=
    Fintype.linearCombination ℝ fun a => p a.castSucc - p (Fin.last n)
  have hD : ∀ a, D a = P (Fin.snoc a (-∑ j, a j)) := fun a => by
    simp only [D, P, Fintype.linearCombination_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
    abel
  have hzy : ∀ a : Fin n → ℝ, C.d 0 (joinChain π 1 (∑ j, a j • w j, ∑ j, a j • y j)) =
      subIncl π 0 (D a) := fun a => by
    have e : joinChain π 1 (∑ j, a j • w j, ∑ j, a j • y j) =
        ∑ j, a j • joinChain π 1 (w j, y j) := by
      simp only [← map_smul, ← map_sum]
      exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
    simp only [e, D, map_sum, map_smul, hwy, Fintype.linearCombination_apply]
  obtain ⟨bQ₁, b₁, hb₁⟩ := exists_basis_of_cycle_family (fun a => (⟨y a, hy a⟩ : Q.cycles 1))
    (fun a ha => by
      obtain ⟨v, hv⟩ := ha
      have h : C.d 0 (subIncl π 1 (∑ j, a j • w j - X 1 *ᵥ v)) = subIncl π 0 (D a) := by
        rw [← hzy a, ← sub_eq_zero, ← map_sub]
        have e : joinChain π 1 (∑ j, a j • w j, ∑ j, a j • y j) =
            subIncl π 1 (∑ j, a j • w j - X 1 *ᵥ v) + C.d 1 (joinChain π 2 (0, v)) := by
          rw [d_joinChain π hπ, map_zero, zero_add, hinl, ← map_add, Prod.mk_add_mk,
            sub_add_cancel, zero_add, hv]
        rw [e, sub_add_cancel_left, map_neg, neg_eq_zero]
        exact (C.boundaries_le_cycles 1) ⟨_, rfl⟩
      rw [d_subIncl π hπ, hinl, hinl] at h
      have h' := hPinj _ ⟨_, (joinChain_inj π h).1.trans (hD a)⟩
      funext j
      simpa using congrFun h' j.castSucc)
    fun z hz => by
      obtain ⟨t, u, ht⟩ := hPspan (X 0 *ᵥ z)
      have hsum : ∑ j, t j = 0 := by
        by_contra hne
        refine hp₀ ?_
        have h1 : subIncl π 0 (P t) ∈ C.boundaries 0 := by
          refine ⟨joinChain π 1 (-u, z), ?_⟩
          rw [d_joinChain π hπ, show Q.d 0 z = 0 from hz, map_neg, ht, hinl]
          simp
        have h2 : subIncl π 0 (P t) - (∑ j, t j) • subIncl π 0 (p (Fin.last n)) =
            ∑ j : Fin n, t j.castSucc • subIncl π 0 (p j.castSucc - p (Fin.last n)) := by
          simp only [P, Fintype.linearCombination_apply, map_sum, map_smul, map_sub, map_add,
            add_smul, Finset.sum_smul, Fin.sum_univ_castSucc, smul_sub, Finset.sum_sub_distrib]
          abel
        have h3 : (∑ j, t j) • subIncl π 0 (p (Fin.last n)) ∈ C.boundaries 0 := by
          rw [← sub_sub_cancel (subIncl π 0 (P t)) ((∑ j, t j) • _)]
          exact sub_mem h1 (h2 ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (hp₁ j))
        exact (Submodule.smul_mem_iff _ hne).1 h3
      set a : Fin n → ℝ := fun j => t j.castSucc
      have hDt : D a = P t := by
        rw [hD]
        refine congrArg P (funext fun j => ?_)
        obtain ⟨j, rfl⟩ | rfl := j.eq_castSucc_or_eq_last
        · simp [a]
        · rw [Fin.sum_univ_castSucc] at hsum
          simp [a]
          linarith
      have hcyc : C.d 0 (joinChain π 1 (-u, z) -
          joinChain π 1 (∑ j, a j • w j, ∑ j, a j • y j)) = 0 := by
        rw [map_sub, hzy, hDt, d_joinChain π hπ, show Q.d 0 z = 0 from hz, map_neg, ht, hinl,
          ← map_sub]
        simp
      obtain ⟨c, hc⟩ := hgen _ hcyc
      obtain ⟨e, he⟩ := hc
      obtain ⟨e₁, e₂, rfl⟩ := exists_joinChain_eq π 2 e
      rw [d_joinChain π hπ, hinl, ← map_sub, ← map_sub] at he
      exact ⟨a, e₂, by simpa using (joinChain_inj π he).2⟩
  -- degree two
  set Y : (Fin (n + 1) → ℝ) →ₗ[ℝ] Q.Chains 2 :=
    Fintype.linearCombination ℝ fun c => (surface c : Q.Chains 2)
  have hY : ∀ a, C.d 1 (joinChain π 2 (0, Y a)) = -subIncl π 1 (K (B *ᵥ a)) := fun a => by
    have e : joinChain π 2 ((0 : A.Chains 2), Y a) =
        ∑ c, a c • joinChain π 2 (0, (surface c : Q.Chains 2)) := by
      simp only [← map_smul, ← map_sum]
      exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Y, Prod.snd_sum,
        Fintype.linearCombination_apply]))
    simp only [e, map_sum, map_smul, dsurface, K, Fintype.linearCombination_apply,
      Matrix.mulVec, dotProduct, Finset.sum_smul, smul_neg, map_neg, Finset.sum_neg_distrib,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_)
    rw [show B d c = B c d by simpa using (congrFun (congrFun hB.eq d) c).symm, mul_comm]
  let G : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := B.mulVecLin
  let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] C.Homology 1 :=
    C.homologyMk 1 ∘ₗ LinearMap.codRestrict (C.cycles 1) (subIncl π 1 ∘ₗ K) hKcyc
  have hφ : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun h => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    obtain ⟨t, ht⟩ := hgen z hz
    refine ⟨t, sub_eq_zero.1 ?_⟩
    show φ t - C.homologyMk 1 ⟨z, hz⟩ = 0
    rw [LinearMap.comp_apply, ← map_sub, homologyMk_eq_zero_iff]
    show subIncl π 1 (K t) - z ∈ C.boundaries 1
    simpa [K, Fintype.linearCombination_apply] using neg_mem ht
  have hGker : finrank ℝ (LinearMap.ker G) ≤ b :=
    (Submodule.finrank_mono fun v hv => hker v hv).trans
      ((finrank_range_le_card x).trans (Fintype.card_fin b).le)
  have hGφ : LinearMap.range G = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
      refine ⟨-joinChain π 2 (0, Y a), ?_⟩
      rw [map_neg, hY, neg_neg]
      rfl
    · have h1 := φ.finrank_range_add_finrank_ker
      have h2 := G.finrank_range_add_finrank_ker
      rw [hφ, finrank_top, show finrank ℝ (C.Homology 1) = b from bC₁] at h1
      omega
  have hGb : finrank ℝ (LinearMap.ker G) = b := by
    have h1 := φ.finrank_range_add_finrank_ker
    have h2 := G.finrank_range_add_finrank_ker
    rw [hφ, finrank_top, show finrank ℝ (C.Homology 1) = b from bC₁] at h1
    rw [hGφ] at h2
    omega
  have hYcyc : ∀ a : LinearMap.ker G, joinChain π 2 (0, Y a) ∈ C.cycles 2 := fun a => by
    show C.d 1 _ = 0
    rw [hY, show B *ᵥ (a : Fin (n + 1) → ℝ) = 0 from a.2, map_zero, map_zero, neg_zero]
  let ψ : LinearMap.ker G →ₗ[ℝ] C.Homology 2 := C.homologyMk 2 ∘ₗ LinearMap.codRestrict
    (C.cycles 2) (joinChain π 2 ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ Y ∘ₗ (LinearMap.ker G).subtype) hYcyc
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a ha => by
    rw [LinearMap.comp_apply, homologyMk_eq_zero_iff] at ha
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hker a a.2)
    have hr0 : r = 0 := hind r (by
      convert ha using 1
      show joinChain π 2 (0, _) = joinChain π 2 (0, Y a)
      rw [← hr]
      simp [Y, Fintype.linearCombination_apply, Finset.smul_sum, smul_smul,
        Finset.sum_comm (γ := Fin b)])
    exact Subtype.ext (by simp [← hr, hr0])
  have hψ' : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hGb.trans bC₂.symm)).1 hψ
  obtain ⟨bQ₂, b₂, hb₂⟩ := exists_basis_of_cycle_family surface
    (fun a ha => by
      obtain ⟨v, hv⟩ := ha
      have e : joinChain π 2 ((0 : A.Chains 2), Y a) = C.d 2 (joinChain π 3 (0, v)) := by
        rw [d_joinChain π hπ, hX2, map_zero, add_zero, hv]
        simp [Y, Fintype.linearCombination_apply]
      have h := hY a
      rw [e, show C.d 1 (C.d 2 _) = 0 from C.boundaries_le_cycles 2 ⟨_, rfl⟩, eq_comm,
        neg_eq_zero, hinl, ← map_zero (joinChain π 1), Prod.zero_eq_mk] at h
      have hBa : G a = 0 := hKinj ((joinChain_inj π h).1.trans (map_zero K).symm)
      have h0 : ψ ⟨a, hBa⟩ = 0 := by
        rw [LinearMap.comp_apply, homologyMk_eq_zero_iff]
        exact ⟨_, e.symm⟩
      exact congrArg Subtype.val (hψ (h0.trans (map_zero ψ).symm)))
    fun z hz => by
      obtain ⟨t, ht⟩ := hKspan (X 1 *ᵥ z) (by
        have := mulVec_offBlock π hπ 0 z
        rw [show Q.d 1 z = 0 from hz, mulVec_zero, add_zero] at this
        exact this)
      have hdz : C.d 1 (joinChain π 2 (0, z)) = subIncl π 1 (K t) := by
        rw [d_joinChain π hπ, show Q.d 1 z = 0 from hz, map_zero, zero_add, hinl, ht]
      obtain ⟨a, ha⟩ : t ∈ LinearMap.range G := by
        rw [hGφ, LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
        exact ⟨_, hdz⟩
      have hcyc : joinChain π 2 ((0 : A.Chains 2), z + Y a) ∈ C.cycles 2 := by
        show C.d 1 _ = 0
        rw [show ((0 : A.Chains 2), z + Y a) = (0, z) + (0, Y a) by simp, map_add, map_add, hdz,
          hY, show B *ᵥ a = t from ha, add_neg_cancel]
      obtain ⟨⟨a', ha'⟩, h'⟩ := hψ' (C.homologyMk 2 ⟨_, hcyc⟩)
      rw [LinearMap.comp_apply, eq_comm, ← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff] at h'
      obtain ⟨v, hv⟩ := h'
      obtain ⟨v₁, v₂, rfl⟩ := exists_joinChain_eq π 3 v
      have hv' : joinChain π 2 (A.d 2 v₁ + X 2 *ᵥ v₂, Q.d 2 v₂) =
          joinChain π 2 ((0 : A.Chains 2) - 0, z + Y a - Y a') := by
        rw [← d_joinChain π hπ, ← Prod.mk_sub_mk, map_sub]
        exact hv
      exact ⟨a' - a, v₂, by
        rw [(joinChain_inj π hv').2]
        simp [Y, Fintype.linearCombination_apply, sub_smul, Finset.sum_sub_distrib]
        abel⟩
  -- degree three
  have hjoin₃ : ∀ z ∈ Q.cycles 3, joinChain π 3 ((0 : A.Chains 3), z) ∈ C.cycles 3 := fun z hz => by
    show C.d 2 _ = 0
    rw [d_joinChain π hπ, hX2, map_zero, add_zero, show Q.d 2 z = 0 from hz]
    exact map_zero _
  obtain ⟨bQ₃, b₃, hb₃⟩ := exists_basis_of_cycle_family (fun _ : Fin 1 => μ)
    (fun a ha => by
      rw [hQ4, Submodule.mem_bot, Fin.sum_univ_one] at ha
      funext j
      rw [Subsingleton.elim j 0]
      exact (smul_eq_zero.1 ha).resolve_right hμ)
    fun z hz => by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one bC₃
        (x := C.homologyMk 3 ⟨_, hjoin₃ _ μ.2⟩) (fun h => hμ (by
          rw [homologyMk_eq_zero_iff, hC4, Submodule.mem_bot, ← map_zero (joinChain π 3),
            Prod.zero_eq_mk] at h
          exact (joinChain_inj π h).2))
        (C.homologyMk 3 ⟨_, hjoin₃ z hz⟩)
      rw [← map_smul, ← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff, hC4, Submodule.mem_bot,
        Submodule.coe_sub, SetLike.val_smul, ← map_smul, sub_eq_zero] at hc
      refine ⟨fun _ => c, ?_⟩
      rw [← (joinChain_inj π hc).2]
      simp
  have bQ₀ : Q.betti 0 = 0 := by
    have := Q.rank_eq 0
    rw [show Q.boundaryRank 0 = Q.rank 0 by rw [boundaryRank, h₀, finrank_top, finrank_fin_fun],
      show Q.prevRank 0 = 0 from rfl] at this
    omega
  let hbQ : Q.HomologyBasis := fun i => match i with
    | 0 => Module.finBasis ℝ _
    | 1 => b₁
    | 2 => b₂
    | 3 => b₃
    | i + 4 => Module.finBasis ℝ _
  refine ⟨bQ₁, bQ₂, fun a => ⟨y a, hy a⟩, hbQ, bQ₀, bQ₃, fun a => ⟨w a, hwy a⟩, hb₁, hb₂, hb₃⟩

end Canon.BasedChainComplex

end
