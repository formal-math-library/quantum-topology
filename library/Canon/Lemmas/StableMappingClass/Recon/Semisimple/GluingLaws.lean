/-
The gluing laws of the actions of the R-matrices.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Laws
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Dilaton
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.EdgeSeries

/-!
# The gluing laws of `R(Tω)`

Pulled back to a node, the sums with `N` edges follow the laws of a node with `η⁻¹` and the edge
series.  Summed over `N` they leave `(R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹` at the node, so the action obeys the
gluing laws.  Without edges the laws are those of the translate.

Route: the shift of the indices by `ψ` and the contraction identity of the edge series.

## Main results

* `StableMappingClass.Recon.isVertexClass_vertexCoeff`,
  `StableMappingClass.Recon.isVertexClass_vertexCoeff_vertexFamily`: the vertices.
* `StableMappingClass.Recon.hasLoopLaw_zero`, `StableMappingClass.Recon.hasPairLaw_zero`: the laws
  without edges.
* `StableMappingClass.Recon.isGluingFamily_actionFamily`: the gluing laws.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- A central element raises its power in a product of powers. -/
theorem mul_prod_ofFn_pow {A : Type*} [Monoid A] : ∀ {m : ℕ} (x : Fin m → A),
    (∀ i y, Commute (x i) y) → ∀ (j : Fin m) (k : Fin m → ℕ),
      x j * (List.ofFn fun a => x a ^ k a).prod =
        (List.ofFn fun a => x a ^ Function.update k j (k j + 1) a).prod
  | 0, _, _, j, _ => j.elim0
  | m + 1, x, hx, j, k => by
    simp only [List.ofFn_succ, List.prod_cons]
    induction j using Fin.cases with
    | zero => simp [pow_succ', mul_assoc, Fin.succ_ne_zero]
    | succ i =>
      rw [← mul_assoc, (hx i.succ _).eq, mul_assoc,
        mul_prod_ofFn_pow (fun a => x a.succ) (fun a => hx a.succ) i fun a => k a.succ]
      simp [Function.update_apply, Fin.succ_inj, (Fin.succ_ne_zero i).symm]

/-- `ψ_j` raises the `j`-th power in a product of powers. -/
theorem psiClass_mul_psiProduct {g m : ℕ} (j : Fin m) (k : Fin m → ℕ) :
    M.psiClass j * psiProduct M (g := g) k =
      psiProduct M (Function.update k j (k j + 1)) :=
  mul_prod_ofFn_pow _ (commute_psiClass M) j k

/-- A product of cotangent classes is even. -/
theorem isEvenClass_psiProduct {g m : ℕ} (k : Fin m → ℕ) :
    IsEvenClass (psiProduct M (g := g) k) :=
  isEvenClass_of_isPureDegree (by rw [← Finset.sum_mul, mul_comm]; exact even_two_mul _)
    (isPureDegree_psiProduct M k)

section Vertex

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

omit [FiniteDimensional ℂ V] in
/-- The vertices of an even, natural family: natural, even, and a `ψ` raises a power. -/
theorem isVertexClass_vertexCoeff (hψ : PsiGluingFacts M)
    (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
    (hWeven : ∀ g m, 2 < 2 * g + m → ∀ v, IsEvenClass (W g m v))
    (hWrel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) v,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W g m v) = W g m (v ∘ σ))
    {r : ℕ} (b : Module.Basis (Fin r) ℂ V) : IsVertexClass (vertexCoeff M W b) where
  toIsColouredFamily := isColouredFamily_vertexCoeff W hψ hWeven hWrel b
  psiClass_mul g n _ j p := by
    rw [vertexCoeff, vertexCoeff, ← mul_assoc, (commute_psiClass M j _).eq, mul_assoc,
      psiClass_mul_psiProduct]
    refine congrArg₂ (· * ·) (congrArg _ (funext fun a => ?_))
      (congrArg _ (funext fun a => ?_))
    all_goals rcases eq_or_ne a j with rfl | ha <;> simp [*]

/-- **The vertices of `R(Tω)`**: natural, even, and a `ψ` raises a power. -/
theorem isVertexClass_vertexCoeff_vertexFamily (f : Frame F) (R : RMatrix F.pairing)
    (H : IntersectionFacts M) (K : KappaFacts M) (hψ : PsiGluingFacts M) :
    IsVertexClass (vertexCoeff M (vertexFamily f R) f.basis) :=
  isVertexClass_vertexCoeff hψ _ (isEvenClass_vertexFamily f R H K)
    (pullback_relabel_vertexFamily f R H K) f.basis

end Vertex

section Contraction

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} (hη : η.Nondegenerate) {r : ℕ} (b : Module.Basis (Fin r) ℂ V)

/-- A contraction with `η⁻¹` sees the powers zero alone. -/
theorem pairSum_pairingMatrix (hsymm : η.IsSymm) {A : Type*} [AddCommGroup A] [Module ℂ A]
    {K : ℕ} (hK : 0 < K) (φ : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K (pairingMatrix hη b) φ =
      ∑ i, ∑ j, b.repr (η.dualBasis hη b i) j • φ (0, i) (0, j) := by
  classical
  have hrepr : ∀ x i, b.repr x i = η x (η.dualBasis hη b i) := fun x i => by
    rw [← LinearMap.BilinForm.dualBasis_repr_apply hη (η.dualBasis hη b),
      LinearMap.BilinForm.dualBasis_dualBasis hη hsymm]
  have hcop : ∀ i j, (b.tensorProduct b).repr (η.copairing hη) (i, j) =
      b.repr (η.dualBasis hη b i) j := fun i j => by
    have h := repr_map_copairing hη b 1 1 i j
    rw [Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply] at h
    rw [h, Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp)]
    simp only [LinearMap.id_apply, b.repr_self, Finsupp.single_eq_same, mul_one]
    rw [hrepr, hrepr, hsymm.eq]
  unfold pairSum
  rw [Finset.sum_product, Finset.sum_eq_single 0 (fun a _ ha => ?_) (by simp [hK.ne'])]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.sum_eq_single 0 (fun a _ ha => ?_) (by simp [hK.ne'])]
    · simp [pairingMatrix, hcop]
    · simp [pairingMatrix, ha]
  · simp [pairingMatrix, ha]

/-- A contraction with `(R⁻¹ ⊗ R⁻¹)η⁻¹`, written in any basis. -/
theorem pairSum_legPairMatrix (R : RMatrix η) (hsymm : η.IsSymm) {r' : ℕ}
    (b' : Module.Basis (Fin r') ℂ V) {A : Type*} [AddCommGroup A] [Module ℂ A] (K : ℕ)
    (φ : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K (legPairMatrix hη R b) φ =
      ∑ i, ∑ x ∈ range K ×ˢ univ, ∑ y ∈ range K ×ˢ univ,
        (b.repr (R.invCoeff x.1 (b' i)) x.2 *
          b.repr (R.invCoeff y.1 (η.dualBasis hη b' i)) y.2) • φ x y := by
  simp only [pairSum, legPairMatrix_eq_sum hη R b b' hsymm, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  exact Finset.sum_comm

omit [FiniteDimensional ℂ V] in
/-- The last vector expanded in a basis. -/
theorem sum_repr_smul_apply_snoc {n : ℕ} {A : Type*} [AddCommGroup A] [Module ℂ A]
    (W : MultilinearMap ℂ (fun _ : Fin (n + 1) => V) A) (v : Fin n → V) (u : V) :
    ∑ j, b.repr u j • W (Fin.snoc v (b j)) = W (Fin.snoc v u) := by
  simp only [← MultilinearMap.curryRight_apply, ← map_smul, ← map_sum, b.sum_repr]

omit [FiniteDimensional ℂ V] in
/-- The number of the legs, one leg more. -/
theorem legCoeff_snoc (R : RMatrix η) {n : ℕ} (v : Fin n → V) (u : V) (p : Fin n → ℕ × Fin r)
    (x : ℕ × Fin r) :
    legCoeff R b (Fin.snoc v u) (Fin.snoc p x) =
      legCoeff R b v p * b.repr (R.invCoeff x.1 u) x.2 := by
  simp [legCoeff, Fin.prod_univ_castSucc]

end Contraction

/-- Sums over functions with one value more. -/
theorem sum_piFinset_snoc {α A : Type*} [AddCommMonoid A] {n : ℕ} (I : Finset α)
    (φ : (Fin (n + 1) → α) → A) :
    ∑ q ∈ Fintype.piFinset (fun _ => I), φ q =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n => I), ∑ x ∈ I, φ (Fin.snoc p x) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun q _ => (Fin.init q, q (Fin.last n)))
    (fun px _ => Fin.snoc px.1 px.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Fintype.mem_piFinset] at hq
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => hq _, hq _⟩
  · intro px hpx
    rw [Finset.mem_product, Fintype.mem_piFinset] at hpx
    refine Fintype.mem_piFinset.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa using hpx.2
    | cast i => simpa using hpx.1 i
  all_goals intros; simp

/-- Sums over functions on two blocks. -/
theorem sum_piFinset_append {α A : Type*} [AddCommMonoid A] {n₁ n₂ : ℕ}
    (I : Finset α) (φ : (Fin (n₁ + n₂) → α) → A) :
    ∑ q ∈ Fintype.piFinset (fun _ => I), φ q =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin n₁ => I),
        ∑ p' ∈ Fintype.piFinset (fun _ : Fin n₂ => I), φ (Fin.append p p') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun q _ => (fun i => q (Fin.castAdd n₂ i), fun i => q (Fin.natAdd n₁ i)))
    (fun px _ => Fin.append px.1 px.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Fintype.mem_piFinset] at hq
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => hq _,
      Fintype.mem_piFinset.2 fun i => hq _⟩
  · intro px hpx
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hpx
    refine Fintype.mem_piFinset.2 fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using hpx.1 i
    | right i => simpa using hpx.2 i
  all_goals intros
  · exact funext fun i => by induction i using Fin.addCases <;> simp
  · simp
  · exact congrArg φ (funext fun i => by induction i using Fin.addCases <;> simp)

/-- **The node laws summed over the numbers of edges.** -/
theorem sum_range_nodeTerm {r : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (K : ℕ)
    (P E : ℕ × Fin r → ℕ × Fin r → ℂ) (Ψ : A) (Φ : ℕ → ℕ × Fin r → ℕ × Fin r → A) {L : ℕ}
    (hlast : ∀ x y, Φ L x y = 0) :
    ∑ N ∈ range (L + 1), nodeTerm K P E Ψ Φ N =
      pairSum K P (fun x y => ∑ N ∈ range (L + 1), Φ N x y) -
        Ψ * pairSum K E (fun x y => ∑ N ∈ range (L + 1), Φ N x y) := by
  simp only [nodeTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, pairSum_sum]
  refine congrArg₂ (· - ·) rfl (congrArg _ ?_)
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun N => pairSum K E (Φ N)) L]
  simp [prevTerm, pairSum, hlast]

section Base

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate} {r : ℕ} (b : Module.Basis (Fin r) ℂ V)
  {W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))}
  (hW : IsGluingFamily η hη W) (hψ : PsiGluingFacts M) (hsymm : η.IsSymm)
  (E : ℕ × Fin r → ℕ × Fin r → ℂ)

include hW hψ hsymm

/-- **The non-separating law without edges.** -/
theorem hasLoopLaw_zero : HasLoopLaw M E (vertexCoeff M W b) (pairingMatrix hη b) 0 := by
  intro g g' n h hn hs K hK p
  rw [nodeTerm, prevTerm_zero, mul_zero, sub_zero, graphCoeff_zero,
    pairSum_pairingMatrix hη b hsymm (by omega), vertexCoeff, map_mul,
    hW.glueNonsep g g' n h hn hs r b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_repr_smul_apply_snoc b _ _ (η.dualBasis hη b i), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc]
  refine congrArg _ ?_
  rw [loopFamily, graphCoeff_zero, vertexCoeff, psiProduct, psiProduct, map_list_prod,
    List.map_ofFn]
  refine congrArg₂ (· * ·) (congrArg _ (funext fun a => ?_)) ?_
  · induction a using Fin.lastCases with
    | last => simp
    | cast a => induction a using Fin.lastCases <;> simp
  · simp only [List.ofFn_succ' (n := n + 1), List.ofFn_succ' (n := n), List.concat_eq_append,
      List.prod_append, List.prod_singleton, Fin.snoc_castSucc, Fin.snoc_last, pow_zero, mul_one,
      Function.comp_def, map_pow, hψ.glueNonsep g g' n h hs]

/-- **The separating law without edges.** -/
theorem hasPairLaw_zero : HasPairLaw M E (vertexCoeff M W b) (pairingMatrix hη b) 0 := by
  intro g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ K hK p
  rw [nodeTerm, prevTerm_zero, mul_zero, sub_zero, graphCoeff_zero,
    pairSum_pairingMatrix hη b hsymm (by omega), vertexCoeff, map_mul,
    hW.glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ r b, Finset.sum_mul]
  subst hg hn
  have hprod : ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
      (rfl : n₁ + n₂ = n₁ + n₂)).hom (psiProduct M fun a => (p a).1) =
      pairClass (psiProduct M (Fin.snoc (fun i => (p (Fin.castAdd n₂ i)).1) 0))
        (psiProduct M (Fin.snoc (fun i => (p (Fin.natAdd n₁ i)).1) 0)) := by
    rw [psiProduct, map_list_prod, List.map_ofFn, List.ofFn_add, List.prod_append, pairClass,
      psiProduct, psiProduct, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
      List.ofFn_succ', List.ofFn_succ']
    have hl := hψ.glueSep_left _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂
    have hr := hψ.glueSep_right _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂
    simp only [Fin.cast_refl, id_eq] at hl hr
    simp only [Function.comp_def, map_pow, hr, List.concat_eq_append, List.prod_append,
      List.prod_singleton, Fin.snoc_castSucc, Fin.snoc_last, pow_zero, map_one, mul_one, ← hl]
    rfl
  rw [hprod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_repr_smul_apply_snoc b _ _ (η.dualBasis hη b i), map_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc]
  refine congrArg _ ?_
  rw [pairFamily, Fin.sum_univ_one, pairClass, pairClass]
  simp only [Fin.val_zero, Nat.sub_zero, graphCoeff_zero, vertexCoeff, map_mul, mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg _ (congrArg _ (funext fun a => ?_))
    induction a using Fin.lastCases <;> simp [blockLabel]
  · rw [← mul_assoc, ← (((isEvenClass_psiProduct _).pullback (ContinuousMap.fst :
      C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))).commute _).eq,
      mul_assoc]
    refine congrArg₂ (· * ·) (congrArg _ (congrArg _ (funext fun a => ?_)))
      (congrArg₂ (· * ·) (congrArg _ (congrArg _ (funext fun a => ?_)))
        (congrArg _ (congrArg _ (funext fun a => ?_))))
    all_goals induction a using Fin.lastCases <;> simp [blockLabel]

end Base

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}
  (f : Frame F) (R : RMatrix F.pairing) (C : GluingCalculus M) (H : IntersectionFacts M)
  (K : KappaFacts M)

include C H K

/-- The action with larger bounds. -/
theorem actionFamily_eq_sum {g n : ℕ} (h : 2 < 2 * g + n) {L : ℕ} (hL : 3 * g + n - 2 ≤ L)
    (v : Fin n → V) :
    actionFamily f R g n v =
      ∑ p ∈ Fintype.piFinset (fun _ => range L ×ˢ univ), legCoeff R f.basis v p •
        ∑ N ∈ range L, graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
          (vertexCoeff M (vertexFamily f R) f.basis) N g n p := by
  classical
  have hc := isVertexClass_vertexCoeff_vertexFamily f R H K C.toPsiGluingFacts
  have hE := edgeMatrix_symm F.pairing_nondegenerate R f.basis F.pairing_isSymm
  rw [actionFamily_apply, actionSum, Finset.sum_comm]
  have hsub : nodeIndex g n f.rank ⊆ range L ×ˢ univ :=
    Finset.product_subset_product_left (Finset.range_subset_range.2 hL)
  refine Eq.trans ?_ (Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ => hsub)
    fun p hp hp' => ?_)
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.smul_sum]
    refine congrArg _ (Finset.sum_subset (Finset.range_subset_range.2 hL) fun N _ hN => ?_)
    exact graphCoeff_eq_zero_of_edges _ _ N g n h (by simpa using hN) p
  · obtain ⟨a, ha⟩ : ∃ a, 3 * g + n - 2 ≤ (p a).1 := by
      simp [nodeIndex] at hp'
      obtain ⟨a, ha⟩ := hp'
      exact ⟨a, by omega⟩
    rw [Finset.sum_eq_zero, smul_zero]
    exact fun N _ => C.graphCoeff_eq_zero_of_le H hc hE N h a p ha

/-- The laws of the sums over graphs of the action. -/
theorem hasLoopLaw_and_hasPairLaw_vertexFamily (N : ℕ) :
    HasLoopLaw M (edgeMatrix F.pairing_nondegenerate R f.basis)
        (vertexCoeff M (vertexFamily f R) f.basis)
        (pairingMatrix F.pairing_nondegenerate f.basis) N ∧
      HasPairLaw M (edgeMatrix F.pairing_nondegenerate R f.basis)
        (vertexCoeff M (vertexFamily f R) f.basis)
        (pairingMatrix F.pairing_nondegenerate f.basis) N :=
  have hW : IsGluingFamily F.pairing F.pairing_nondegenerate (vertexFamily f R) :=
    isGluingFamily_translationFamily f H K rfl (translationCoeff_of_lt_two R F.unit Nat.one_lt_two)
  hasLoopLaw_and_hasPairLaw C H (isVertexClass_vertexCoeff_vertexFamily f R H K C.toPsiGluingFacts)
    (edgeMatrix_symm F.pairing_nondegenerate R f.basis F.pairing_isSymm)
    (hasLoopLaw_zero f.basis hW C.toPsiGluingFacts F.pairing_isSymm _)
    (hasPairLaw_zero f.basis hW C.toPsiGluingFacts F.pairing_isSymm _) N

/-- **The gluing laws of `R(Tω)`.** -/
theorem isGluingFamily_actionFamily :
    IsGluingFamily F.pairing F.pairing_nondegenerate (actionFamily f R) where
  relabel g n h σ v := by
    classical
    have hc := isVertexClass_vertexCoeff_vertexFamily f R H K C.toPsiGluingFacts
    have hE := edgeMatrix_symm F.pairing_nondegenerate R f.basis F.pairing_isSymm
    rw [actionFamily_eq_sum f R C H K h le_rfl, actionFamily_eq_sum f R C H K h le_rfl, map_sum]
    refine Finset.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) (fun p => ?_) fun p _ => ?_
    · simp only [Fintype.mem_piFinset]
      exact (Equiv.forall_congr_right (q := fun i => p i ∈ _) σ).symm
    · rw [map_smul, map_sum]
      refine congrArg₂ (· • ·) ?_ (Finset.sum_congr rfl fun N _ => ?_)
      · exact (Equiv.prod_comp σ fun a => f.basis.repr (R.invCoeff (p a).1 (v a)) (p a).2).symm
      · exact C.pullback_relabel_graphCoeff H hc hE N h σ p
  glueNonsep g g' n hg hn hs r b v := by
    classical
    subst hg
    have hc := isVertexClass_vertexCoeff_vertexFamily f R H K C.toPsiGluingFacts
    have hE := edgeMatrix_symm F.pairing_nondegenerate R f.basis F.pairing_isSymm
    obtain ⟨L, hL⟩ : ∃ L, 3 * (g' + 1) + n - 2 = L + 1 := ⟨3 * (g' + 1) + n - 3, by omega⟩
    rw [actionFamily_eq_sum f R C H K (by omega) hL.le, map_sum]
    simp only [actionFamily_eq_sum f R C H K hs (L := L + 1) (by omega), sum_piFinset_snoc,
      legCoeff_snoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_sum,
      Finset.sum_congr rfl fun N _ =>
        (hasLoopLaw_and_hasPairLaw_vertexFamily f R C H K N).1 (g' + 1) g' n rfl hn hs
          (L + 1) hL.le p,
      sum_range_nodeTerm _ _ _ _ _ fun x y =>
        graphCoeff_eq_zero_of_edges _ _ L g' _ hs (by omega) _,
      pairSum_sub_excess_mul _ R f.basis F.pairing_isSymm _ _ _ ?_ ?_,
      pairSum_legPairMatrix _ f.basis R F.pairing_isSymm b]
    · simp only [Finset.smul_sum, smul_smul, mul_assoc, loopFamily]
    · intro x y hxy
      refine Finset.sum_eq_zero fun N _ => ?_
      rcases hxy with hx | hy
      · exact C.graphCoeff_eq_zero_of_le H hc hE N hs (Fin.last n).castSucc _
          (by simp; omega)
      · exact C.graphCoeff_eq_zero_of_le H hc hE N hs (Fin.last (n + 1)) _ (by simp; omega)
    · intro x y
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [loopFamily, loopExcess, add_mul, C.psiClass_mul_graphCoeff H hc hE N g' _ hs,
        C.psiClass_mul_graphCoeff H hc hE N g' _ hs]
      simp [← Fin.snoc_update, Fin.update_snoc_last, loopFamily]
  glueSep g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ r b v := by
    classical
    subst hg hn
    have hc := isVertexClass_vertexCoeff_vertexFamily f R H K C.toPsiGluingFacts
    have hE := edgeMatrix_symm F.pairing_nondegenerate R f.basis F.pairing_isSymm
    obtain ⟨L, hL⟩ : ∃ L, 3 * (g₁ + g₂) + (n₁ + n₂) - 2 = L + 1 :=
      ⟨3 * (g₁ + g₂) + (n₁ + n₂) - 3, by omega⟩
    rw [actionFamily_eq_sum f R C H K (by omega) hL.le, map_sum, sum_piFinset_append]
    simp only [actionFamily_eq_sum f R C H K h₁ (L := L + 1) (by omega),
      actionFamily_eq_sum f R C H K h₂ (L := L + 1) (by omega), sum_piFinset_snoc, legCoeff_snoc]
    simp only [map_sum (ComplexCohomology.pullback _), map_smul (ComplexCohomology.pullback _),
      Finset.sum_mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm (s := (univ : Finset (Fin r)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (s := (univ : Finset (Fin r)))]
    refine Finset.sum_congr rfl fun p' _ => ?_
    have hzero : ∀ (a b : ℕ) x y, L ≤ a + b → pairClass
        (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
          (vertexCoeff M (vertexFamily f R) f.basis) a g₁ (n₁ + 1) (Fin.snoc p x))
        (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
          (vertexCoeff M (vertexFamily f R) f.basis) b g₂ (n₂ + 1) (Fin.snoc p' y)) = 0 := by
      intro a b x y hab
      by_cases ha : 3 * g₁ + (n₁ + 1) - 2 ≤ a
      · rw [graphCoeff_eq_zero_of_edges _ _ a _ _ h₁ ha, pairClass, map_zero, zero_mul]
      · rw [graphCoeff_eq_zero_of_edges _ _ b _ _ h₂ (by omega), pairClass, map_zero, mul_zero]
    have hfam : ∀ N x y, pairFamily M (edgeMatrix F.pairing_nondegenerate R f.basis)
        (vertexCoeff M (vertexFamily f R) f.basis) (Fin.append p p') g₁ n₁ g₂ n₂
        (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) N x y = ∑ a ∈ range (N + 1), pairClass
          (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
            (vertexCoeff M (vertexFamily f R) f.basis) a g₁ (n₁ + 1) (Fin.snoc p x))
          (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
            (vertexCoeff M (vertexFamily f R) f.basis) (N - a) g₂ (n₂ + 1) (Fin.snoc p' y)) := by
      intro N x y
      rw [pairFamily, ← Fin.sum_univ_eq_sum_range]
      simp [blockLabel]
    rw [Finset.sum_congr rfl fun N _ =>
        (hasLoopLaw_and_hasPairLaw_vertexFamily f R C H K N).2 _ _ g₁ n₁ g₂ n₂ rfl rfl h₁ h₂
          (L + 1) hL.le _,
      sum_range_nodeTerm _ _ _ _ _ fun x y => (hfam L x y).trans <| Finset.sum_eq_zero fun a ha =>
        hzero a (L - a) x y (by have := Finset.mem_range.1 ha; omega),
      pairSum_sub_excess_mul _ R f.basis F.pairing_isSymm _ _ _ ?_ ?_,
      pairSum_legPairMatrix _ f.basis R F.pairing_isSymm b]
    · refine Finset.smul_sum.trans (Finset.sum_congr rfl fun i _ => Finset.smul_sum.trans
        (Finset.sum_congr rfl fun x _ => Finset.smul_sum.trans
          (Finset.sum_congr rfl fun y _ => ?_)))
      rw [smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · simp only [legCoeff, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Fin.cast_refl,
          id_eq]
        ring
      · simp only [hfam]
        rw [sum_range_diag_flip (L + 1) fun a b => pairClass
          (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
            (vertexCoeff M (vertexFamily f R) f.basis) a g₁ (n₁ + 1) (Fin.snoc p x))
          (graphCoeff M (edgeMatrix F.pairing_nondegenerate R f.basis)
            (vertexCoeff M (vertexFamily f R) f.basis) b g₂ (n₂ + 1) (Fin.snoc p' y))]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le _ _)) fun b _ hb => ?_
        exact hzero a b x y (by simp at hb; omega)
    · intro x y hxy
      simp only [hfam]
      refine Finset.sum_eq_zero fun N _ => Finset.sum_eq_zero fun a _ => ?_
      rcases hxy with hx | hy
      · rw [C.graphCoeff_eq_zero_of_le H hc hE a h₁ (Fin.last n₁) _ (by simp; omega), pairClass,
          map_zero, zero_mul]
      · rw [C.graphCoeff_eq_zero_of_le H hc hE (N - a) h₂ (Fin.last n₂) _ (by simp; omega),
          pairClass, map_zero, mul_zero]
    · intro x y
      simp only [hfam, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun a _ => ?_
      rw [sepExcess, add_mul, pullFst_mul_pairClass,
        pullSnd_mul_pairClass (C.isEvenClass_graphCoeff H hc hE a h₁ _),
        C.psiClass_mul_graphCoeff H hc hE a g₁ _ h₁,
        C.psiClass_mul_graphCoeff H hc hE (N - a) g₂ _ h₂]
      simp [Fin.update_snoc_last]

end StableMappingClass.Recon
