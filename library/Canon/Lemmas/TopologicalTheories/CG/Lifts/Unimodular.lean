/-
A unimodular family of lifted classes in a space over a finite covering.
-/
import Canon.Lemmas.TopologicalTheories.CG.CapModel.Gram
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.BranchedRank
import Canon.Lemmas.TopologicalTheories.CG.Lifts.Pairs

/-!
# A unimodular family of lifted classes

Let the covering of a solution be finite and lie openly in a space `V`.  The translates of the
lifted Lagrangian and of its duals are cycles of `V`.  The translates of their dual cocycles, pushed
into `V`, vanish away from the covering and take an invertible matrix of values on them.  If `H₂ V`
modulo the prime `p` is no larger than this family allows, the cycles span it modulo torsion.

## Main results

* `FarTopology.CG.exists_unimodular_lifts`: the cycles, the cocycles and the span.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold CassonGordon CyclicCovering
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

/-- **The unimodular family of the lifts.** -/
theorem exists_unimodular_lifts {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    [ConnectedSpace M] [CompactSpace M] {m : ℕ} (hm : 2 ≤ m) {i : C(M, W)} (hi : IsSolution m i)
    {W₁ : Type} [TopologicalSpace W₁] [T2Space W₁] (f : C(↥(manifoldInterior 4 W), W₁))
    (hf : IsOpenEmbedding f) {E : Type} [TopologicalSpace E] {D : Type} [CommGroup D] [Fintype D]
    [MulAction D E] [ContinuousConstSMul D E] {q : C(E, W₁)} (hq : IsQuotientCoveringMap q D)
    {V : Type} [TopologicalSpace V] [T2Space V] (e : C(E, V)) (he : IsOpenEmbedding e)
    {N : Type} [TopologicalSpace N] (j : C(N, V)) (hje : Disjoint (range j) (range e))
    {p : ℕ} [Fact p.Prime]
    [Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of V))]
    (hcard : ∃ s : Finset (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of V)),
      s.card ≤ p ^ (Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) * Fintype.card D) ∧
        ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (z : ι → singularChain V 2)
      (ζ : ι → singularCochain V ℤ 2),
      (∀ a, singularChainBoundary V 2 (z a) = 0) ∧
      (∀ a, singularCoboundary ℤ V ℤ 2 (ζ a) = 0) ∧
      (∀ a, singularCochainMap ℤ ℤ 2 j (ζ a) = 0) ∧
      IsUnit (Matrix.of fun a b => linearCombination ℤ (ζ b) (z a)).det ∧
      ∀ c : singularChain V 2, singularChainBoundary V 2 c = 0 →
        ∃ (n : ℤ) (a : ι → ℤ) (B : singularChain V 3), n ≠ 0 ∧
          singularChainBoundary V 3 B = n • c - ∑ l, a l • z l := by
  classical
  obtain ⟨k, zE, ζE, ⟨b⟩, hzE, hζE, hzero, hunit, -⟩ := exists_lifted_pairs hm hi f hf hq
  let s : D → C(E, E) := fun δ => (Homeomorph.smul δ : E ≃ₜ E)
  -- the translated cocycles pushed into `V`
  have hpush : ∀ a : (Fin k ⊕ Fin k) × D, ∃ φ : singularCochain V ℤ 2,
      singularCoboundary ℤ V ℤ 2 φ = 0 ∧ IsVanishingOn φ (range e)ᶜ ∧
      ∀ c, linearCombination ℤ φ (singularChainPush 2 e c) =
        linearCombination ℤ (ζE (Sum.swap a.1)) (singularChainPush 2 (s a.2⁻¹) c) := fun a => by
    obtain ⟨hζ, K, hK, -, hζK⟩ := hζE (Sum.swap a.1)
    obtain ⟨φ, hφ, hφA, hφv⟩ := exists_pushedCochain he
      ((Homeomorph.smul a.2⁻¹ : E ≃ₜ E).isCompact_preimage.2 hK)
      (τ := singularCochainMap ℤ ℤ 2 (s a.2⁻¹) (ζE (Sum.swap a.1)))
      (by rw [← singularCochainMap_singularCoboundary, hζ, map_zero])
      (IsVanishingOn.singularCochainMap ℤ (s a.2⁻¹) hζK)
    refine ⟨φ, hφ, hφA.mono (compl_subset_compl.2 (image_subset_range _ _)), fun c => ?_⟩
    rw [← linearCombination_singularCochainMap_eq (R := ℤ) 2 e,
      show singularCochainMap ℤ ℤ 2 e φ =
        singularCochainMap ℤ ℤ 2 (s a.2⁻¹) (ζE (Sum.swap a.1)) from funext hφv,
      linearCombination_singularCochainMap_eq]
  choose ζ hζ hζV hζv using hpush
  let z : (Fin k ⊕ Fin k) × D → singularChain V 2 := fun a =>
    singularChainPush 2 e (translate a.2 2 (zE a.1))
  have hz : ∀ a, singularChainBoundary V 2 (z a) = 0 := fun a => by
    rw [singularChainBoundary_singularChainPush, singularChainBoundary_translate a.2 (hzE a.1),
      map_zero]
  have htr : ∀ (δ ε : D) c, singularChainPush 2 (s δ) (translate (Y := E) ε 2 c) =
      translate (δ * ε) 2 c := fun δ ε c => by
    refine (singularChainPush_comp 2 _ _ c).symm.trans (congrArg
      (fun g => singularChainPush 2 g c) (ContinuousMap.ext fun v => ?_))
    exact (mul_smul δ ε v).symm
  set Q : Matrix ((Fin k ⊕ Fin k) × D) ((Fin k ⊕ Fin k) × D) ℤ :=
    Matrix.of fun a b => linearCombination ℤ (ζ b) (z a)
  have hdiag : ∀ (x : Fin k ⊕ Fin k) (δ : D),
      Q (x, δ) (x, δ) = linearCombination ℤ (ζE x.swap) (zE x) := fun x δ => by
    show linearCombination ℤ (ζ (x, δ)) (singularChainPush 2 e _) = _
    rw [hζv, htr, inv_mul_cancel, translate, show ((Homeomorph.smul (1 : D) : E ≃ₜ E) : C(E, E)) =
      ContinuousMap.id E from ContinuousMap.ext fun v => one_smul D v, singularChainPush,
      show singularSimplexMap 2 (ContinuousMap.id E) = id from
        funext fun c => SingularSimplex.ext_toMap fun v => rfl]
    exact congrArg _ Finsupp.mapDomain_id
  have hoff : ∀ (x y : Fin k ⊕ Fin k) (δ ε : D), y.swap.isLeft ∨ x.isLeft → ¬(x = y ∧ δ = ε) →
      Q (x, δ) (y, ε) = 0 := fun x y δ ε h h' => by
    show linearCombination ℤ (ζ (y, ε)) (singularChainPush 2 e _) = _
    rw [hζv, htr]
    exact hzero _ _ _ h fun h'' => h'
      ⟨h''.2.trans (Sum.swap_swap y), (inv_mul_eq_one.1 h''.1).symm⟩
  -- the matrix is triangular in blocks, with diagonal blocks
  have hblock : ∀ s : Fin k → Fin k ⊕ Fin k, Function.Injective s →
      (∀ a b, (s b).swap.isLeft ∨ (s a).isLeft) →
      IsUnit (Matrix.of fun a b : Fin k × D => Q (s a.1, a.2) (s b.1, b.2)).det :=
    fun s hs hl => by
    rw [show (Matrix.of fun a b : Fin k × D => Q (s a.1, a.2) (s b.1, b.2)) =
      Matrix.diagonal fun a => linearCombination ℤ (ζE (s a.1).swap) (zE (s a.1)) from ?_,
      Matrix.det_diagonal]
    · refine IsUnit.prod_iff.2 fun a _ => ?_
      simpa using hunit (s a.1).swap
    · ext a b
      by_cases h : a = b
      · subst h
        rw [Matrix.diagonal_apply_eq]
        exact hdiag _ _
      · rw [Matrix.diagonal_apply_ne _ h]
        exact hoff _ _ _ _ (hl _ _) fun h' => h (Prod.ext (hs h'.1) h'.2)
  have hdet : IsUnit Q.det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.sumProdDistrib (Fin k) (Fin k) D).symm,
      show Q.submatrix (Equiv.sumProdDistrib (Fin k) (Fin k) D).symm
          (Equiv.sumProdDistrib (Fin k) (Fin k) D).symm = Matrix.fromBlocks
        (Matrix.of fun a b => Q (.inl a.1, a.2) (.inl b.1, b.2)) 0
        (Matrix.of fun a b => Q (.inr a.1, a.2) (.inl b.1, b.2))
        (Matrix.of fun a b => Q (.inr a.1, a.2) (.inr b.1, b.2)) from ?_,
      Matrix.det_fromBlocks_zero₁₂]
    · exact (hblock .inl Sum.inl_injective fun _ _ => Or.inr rfl).mul
        (hblock .inr Sum.inr_injective fun _ _ => Or.inl rfl)
    · ext (a | a) (b | b)
      · rfl
      · exact hoff _ _ _ _ (Or.inr rfl) fun h => Sum.inl_ne_inr h.1
      · rfl
      · rfl
  refine ⟨(Fin k ⊕ Fin k) × D, inferInstance, inferInstance, z, ζ, hz, hζ,
    fun a => funext fun σ => hζV a _ fun t ht => ?_, hdet, fun c hc => ?_⟩
  · rw [toMap_singularSimplexMap] at ht
    exact disjoint_left.1 hje (mem_range_self _) ht
  -- the classes span modulo torsion
  choose w hw using fun a => exists_finiteChain_eq_of_cycle (hz a)
  let val : (Fin k ⊕ Fin k) × D → (chainD V 1).ker →+ ℤ := fun a =>
    AddMonoidHom.mk' (fun u => linearCombination ℤ (ζ a) (finiteChain V 2 u.1)) fun u u' => by
      simp
  have hval : ∀ a u, classHom V 1 u = 0 → val a u = 0 := fun a u hu => by
    obtain ⟨B, hB⟩ := exists_chainD_eq_of_classHom_eq_zero hu
    show linearCombination ℤ (ζ a) (finiteChain V 2 u.1) = 0
    rw [← hB, ← singularChainBoundary_finiteChain,
      ← linearCombination_singularCoboundary_eq (R := ℤ), hζ]
    simp
  have : @Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of V)) _ _ (AddCommGroup.toIntModule _) := by
    convert ‹Module.Finite ℤ _› using 1
    exact Subsingleton.elim _ _
  let φ := fun a => (classHom V 1).liftOfSurjective (classHom_surjective 1) ⟨val a, hval a⟩
  have hφ : ∀ a u, φ a (classHom V 1 u) = val a u := fun a u =>
    (classHom V 1).liftOfRightInverse_comp_apply _ _ _ u
  obtain ⟨s', hs', hcov⟩ := hcard
  have hrank := Module.finrank_eq_card_basis b
  obtain ⟨n, hn, hspan⟩ := exists_zsmul_eq_sum_of_not_dvd_det (p := p) s'
    (by
      refine hs'.trans_eq (congrArg (p ^ ·) ?_)
      rw [hrank, Fintype.card_prod]) hcov
    (fun a => classHom V 1 (w a)) φ (by
      rw [show (Matrix.of fun a b => φ b (classHom V 1 (w a))) = Q from
        Matrix.ext fun a b => by
          show φ b (classHom V 1 (w a)) = linearCombination ℤ (ζ b) (z a)
          rw [hφ, ← hw a]
          rfl]
      intro h
      have h1 := Int.natAbs_dvd_natAbs.2 h
      rw [Int.isUnit_iff_natAbs_eq.1 hdet, Int.natAbs_natCast, Nat.dvd_one] at h1
      exact (Fact.out : p.Prime).ne_one h1)
  obtain ⟨u, rfl⟩ := exists_finiteChain_eq_of_cycle hc
  obtain ⟨a, ha⟩ := hspan (classHom V 1 u)
  obtain ⟨B, hB⟩ := exists_chainD_eq_of_classHom_eq_zero (c := n • u - ∑ l, a l • w l) (by
    rw [map_sub, map_zsmul, map_sum, ha, sub_eq_zero]
    exact Finset.sum_congr rfl fun l _ => (map_zsmul _ _ _).symm)
  refine ⟨n, a, finiteChain V 3 B, hn, ?_⟩
  rw [singularChainBoundary_finiteChain, hB]
  simp [map_sum, hw, z]

end FarTopology.CG

end
