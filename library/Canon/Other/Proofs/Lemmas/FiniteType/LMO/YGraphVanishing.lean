import Canon.Other.Proofs.FiniteType.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.BaseChange.Injective
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BraidInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ClosedBraidLinear
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaUnique
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureInsertion

/-!
# The LMO invariant vanishes on many Borromean insertions

The closures of a braid with Borromean braids inserted at `d` of its places have one linking
matrix, so one normalisation of `Ω_n`, and the alternating sum of their values `ι_n` has `d`
brackets. So the part `n` of the LMO invariant kills the alternating sum of their classes once
`2n < d`.

## Main results

* `Canon.mapCoeff_linearCombination_lmo_insertionProduct`: the value of an insertion product.
* `Canon.linearCombination_lmo_classMap_insertionProduct_eq_zero`
-/

noncomputable section

open scoped commutatorElement

namespace Canon

open BraidGroup FiniteType

/-- The product of factors `x - 1` is the alternating sum of the products with some left out. -/
theorem prod_sub_one_eq_sum_sign {A : Type*} [Ring A] : ∀ {d : ℕ} (x : Fin d → A),
    (List.ofFn fun i => x i - 1).prod =
      ∑ s, BracketWord.sign s • (List.ofFn fun i => if s i then 1 else x i).prod
  | 0, x => by simp [BracketWord.sign]
  | d + 1, x => by
    rw [List.ofFn_succ, List.prod_cons, prod_sub_one_eq_sum_sign fun i => x i.succ,
      ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib, sub_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : ∀ b, BracketWord.sign ((Fin.consEquiv fun _ : Fin (d + 1) => Bool) (b, s)) =
        (if b then -1 else 1) * BracketWord.sign s := fun b => by
      simp [BracketWord.sign, Fin.prod_univ_succ, Fin.consEquiv]
    rw [hs, hs]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
      if_true, if_false, Bool.false_eq_true, one_mul, neg_mul, neg_smul, mul_smul_comm]
    abel

/-- The braid of a word followed by some of the insertions. -/
theorem BraidGroup.ofWord_insertWord_nil {n : ℕ} : ∀ {d : ℕ} (u : BraidWord n)
    (w : Fin d → BraidWord n) (s : Fin d → Bool),
    ofWord (CupTree.insertWord (Fin.cons u fun _ => []) w s) =
      ofWord u * (List.ofFn fun i => if s i then 1 else ofWord (w i)).prod
  | 0, u, w, s => by simp [CupTree.insertWord]
  | d + 1, u, w, s => by
    have h := ofWord_insertWord_nil [] (fun i => w i.succ) fun i => s i.succ
    rw [ofWord_nil, one_mul] at h
    simp only [CupTree.insertWord, Fin.cons_zero, Fin.cons_succ, ofWord_append, List.ofFn_succ,
      List.prod_cons]
    rw [show (fun _ : Fin (d + 1) => ([] : BraidWord n)) = Fin.cons [] fun _ => [] from
      funext fun i => by induction i using Fin.cases <;> rfl, h]
    cases s 0 <;> simp

/-- The square of a generator is pure. -/
theorem BraidGroup.natGen_sq_mem_pureBraidGroup (n i : ℕ) :
    natGen n i ^ 2 ∈ pureBraidGroup n := by
  by_cases h : i < n - 1
  · rw [pureBraidGroup, MonoidHom.mem_ker, map_pow, natGen_of_lt h, toPerm_σ, pow_two,
      Equiv.swap_mul_self]
  · simp [natGen, h]

/-- The Borromean braid is a commutator of pure braids, and so are its conjugates. -/
theorem BraidGroup.conj_borromeanBraid_mem {n : ℕ} (g : BraidGroup n) :
    g * borromeanBraid n * g⁻¹ ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := by
  have : (pureBraidGroup n).Normal := MonoidHom.normal_ker _
  exact (Subgroup.commutator_normal _ _).conj_mem _
    (Subgroup.commutator_mem_commutator (natGen_sq_mem_pureBraidGroup n 0)
      (natGen_sq_mem_pureBraidGroup n 1)) g

/-- An insertion product is the alternating sum over the insertions left out. -/
theorem BraidGroup.insertionProduct_eq_sum {n d : ℕ} (β : BraidGroup n)
    (g : Fin d → BraidGroup n) :
    insertionProduct β g = ∑ s, BracketWord.sign s • MonoidAlgebra.of ℚ _
      (β * (List.ofFn fun i => if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod) := by
  rw [insertionProduct, prod_sub_one_eq_sum_sign, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, map_mul, map_list_prod, List.map_ofFn]
  congr 4
  funext i
  simp only [Function.comp_apply]
  split_ifs <;> simp [MonoidAlgebra.one_def]

/-- The part `N` of the LMO invariant of an insertion product is, over `ℂ`, that of one
normalisation times a linear formula for `ι_N` at the alternating sum of the values of the
braids. -/
theorem mapCoeff_linearCombination_lmo_insertionProduct
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', LMO.IsOmega N L x → LMO.IsOmega N L' x' → x = x')
    {Z : HomologySphereClass → ℕ → TrivalentSpace ℚ}
    (hZ : ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M)))
    {N : ℕ} (hN : 0 < N) {n : ℕ} {φ : Fin n → ℤ} {u : BraidWord n} {c : HomologySphereClass}
    (hc : IsClosureClass (ofWord u) φ c)
    {a : Fin u.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ i, IsFraming (u.closedLink.curve i) (a i))
    (hφ : ∀ p, SpatialFramedLink.framingNumber ⟨u.closedLink, a, ha⟩ (u.componentAt p) = φ p)
    {T : ChordSeries ℂ (n + n) →ₗ[ℂ] TruncatedTrivalentAlgebra ℂ N}
    (hT : ∀ (v : BraidWord n) (q : BraidGroup n), q ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ →
      ofWord v = ofWord u * q →
      ∀ (b : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
        (hb : ∀ i, IsFraming (v.closedLink.curve i) (b i)),
        (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, b, hb⟩ (v.componentAt p) = φ p) →
          LMO.IsIotaValue N ⟨v.closedLink, b, hb⟩ (T (CupTree.braidValue kzAssociator v)))
    {A A' : (TruncatedTrivalentAlgebra ℂ N)ˣ} (hA : LMO.IsUnknotValue N 1 A)
    (hA' : LMO.IsUnknotValue N (-1) A') {d : ℕ} (g : Fin d → BraidGroup n)
    (w : Fin d → BraidWord n) (hw : ∀ i, ofWord (w i) = g i * borromeanBraid n * (g i)⁻¹) :
    JacobiModule.mapCoeff (algebraMap ℚ ℂ) (Finsupp.linearCombination ℚ (fun c => Z c N)
        (classMap n φ (insertionProduct (ofWord u) g))) =
      TruncatedTrivalentAlgebra.component ℂ N N
        (((A⁻¹ ^ (SpatialFramedLink.sigmaPos ⟨u.closedLink, a, ha⟩) *
            A'⁻¹ ^ (SpatialFramedLink.sigmaNeg ⟨u.closedLink, a, ha⟩) :
              (TruncatedTrivalentAlgebra ℂ N)ˣ) : TruncatedTrivalentAlgebra ℂ N) *
          T (∑ s, BracketWord.sign s • CupTree.braidValue kzAssociator
            (CupTree.insertWord (Fin.cons u fun _ => []) w s))) := by
  let v := CupTree.insertWord (Fin.cons u fun _ => []) w
  let q : (Fin d → Bool) → BraidGroup n := fun s =>
    (List.ofFn fun i => if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod
  have hq : ∀ s, q s ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := fun s =>
    Subgroup.list_prod_mem _ fun x hx => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      split_ifs
      exacts [Subgroup.one_mem _, conj_borromeanBraid_mem _]
  have hv : ∀ s, ofWord (v s) = ofWord u * q s := fun s => by
    simp only [v, q, ofWord_insertWord_nil, hw]
  simp only [insertionProduct_eq_sum, map_sum, map_zsmul, classMap_of, Finset.mul_sum,
    mul_smul_comm]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  obtain ⟨b, hb, M, hφb, hM, hMc, hσp, hσn⟩ :=
    hc.exists_mul_commutator (hq s) rfl (hv s) ha hφ
  rw [hMc.closureClass_eq, Finsupp.linearCombination_single, one_smul]
  obtain ⟨-, L, hL, h⟩ := hZ M
  obtain ⟨x, hx, e⟩ := h N hN
  rw [show Z M.toClass N = Z (Quot.mk _ M) N from rfl, e]
  refine congrArg _ (hinv N hN L ⟨(v s).closedLink, b, hb⟩ M.toClosedOrientedManifold
    M.toClosedOrientedManifold hL hM (AreOrientedHomeomorphic.refl _) x _ hx ?_)
  exact ⟨A, A', _, hA, hA', hT (v s) (q s) (hq s) (hv s) _ _ hφb, by rw [hσp, hσn]⟩

/-- Granted the invariance of `Ω_n`, the part `N` of the LMO invariant kills the alternating sums
over more than `2N` Borromean insertions. -/
theorem linearCombination_lmo_classMap_insertionProduct_eq_zero
    (hinv : ∀ N, 0 < N → ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
        AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ x x', LMO.IsOmega N L x → LMO.IsOmega N L' x' → x = x')
    {Z : HomologySphereClass → ℕ → TrivalentSpace ℚ}
    (hZ : ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M)))
    {N d : ℕ} (hNd : 2 * N < d) {n : ℕ} (φ : Fin n → ℤ) (β : BraidGroup n)
    (g : Fin d → BraidGroup n) :
    Finsupp.linearCombination ℚ (fun c => Z c N) (classMap n φ (insertionProduct β g)) = 0 := by
  by_cases hc : ∃ c, IsClosureClass β φ c
  swap
  · -- no insertion presents a class unless the braid does
    simp only [insertionProduct_eq_sum, map_sum, map_zsmul, classMap_of]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [closureClass_of_not, map_zero, smul_zero]
    rw [exists_isClosureClass_mul_iff]
    · exact hc
    · exact Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        split_ifs
        exacts [Subgroup.one_mem _, conj_borromeanBraid_mem _]
  obtain ⟨c, hc⟩ := hc
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  obtain ⟨a, ha, M₀, hφ, -, -⟩ := hc.exists_closedLink rfl
  choose w hw using fun i => ofWord_surjective (g i * borromeanBraid n * (g i)⁻¹)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [insertionProduct_eq_sum, map_sum, map_zsmul, classMap_of]
    have h1 : ∀ M : OrientedHomologySphere, Z M.toClass 0 = 1 := fun M => (hZ M).1
    have hterm : ∀ s : Fin d → Bool, Finsupp.linearCombination ℚ (fun c => Z c 0)
        (closureClass (ofWord u * (List.ofFn fun i =>
          if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod) φ) = 1 := fun s => by
      obtain ⟨v, hv⟩ := ofWord_surjective (ofWord u * (List.ofFn fun i =>
          if s i then 1 else g i * borromeanBraid n * (g i)⁻¹).prod)
      obtain ⟨-, -, M, -, -, hMc, -⟩ := hc.exists_mul_commutator
        (Subgroup.list_prod_mem _ fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          split_ifs
          exacts [Subgroup.one_mem _, conj_borromeanBraid_mem _]) rfl hv ha hφ
      rw [hMc.closureClass_eq, Finsupp.linearCombination_single, one_smul, h1]
    simp only [hterm, ← Finset.sum_smul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have h0 : ∑ s : Fin (d + 1) → Bool, BracketWord.sign s = 0 := by
      simp only [BracketWord.sign]
      rw [← Fintype.prod_sum (fun (_ : Fin (d + 1)) (b : Bool) => if b then (-1 : ℤ) else 1)]
      simp
    rw [h0, zero_smul]
  obtain ⟨T, hT, hTv⟩ := LMO.exists_linearMap_isIotaValue N u φ
  obtain ⟨A, hA⟩ := LMO.exists_isUnknotValue_unit N one_ne_zero
  obtain ⟨A', hA'⟩ := LMO.exists_isUnknotValue_unit N (f := -1) (by norm_num)
  have hwK : ∀ i, ofWord (w i) ∈ StrandBlocks.abelianKernel isDrinfeldSeries_kzSeries := fun i => by
    rw [hw]
    exact StrandBlocks.conj_mem_abelianKernel _ _ (StrandBlocks.commutator_mem_abelianKernel _
      (natGen_sq_mem_pureBraidGroup n 0) (natGen_sq_mem_pureBraidGroup n 1))
  refine JacobiModule.mapCoeff_injective (algebraMap ℚ ℂ) ?_
  rw [mapCoeff_linearCombination_lmo_insertionProduct hinv hZ hN hc ha hφ hTv hA hA' g w hw,
    hT d hNd _ (kzAssociator_eq ▸ CupTree.sum_braidValue_insertWord_mem_bracketSeries
      isDrinfeldSeries_kzSeries _ w hwK), mul_zero, map_zero, map_zero]

end Canon
