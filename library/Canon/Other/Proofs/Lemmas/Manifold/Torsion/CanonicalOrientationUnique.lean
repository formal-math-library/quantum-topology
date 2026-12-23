import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualCycleList
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence

/-!
# The canonical homology orientation does not depend on the choices

Two lists of points in the components, a basis of the first real homology, the dual surfaces and
the parts of a fundamental cycle differ by a block matrix `diag (P, A, F, P)` with `P` a permutation
matrix and `Aᵀ F = 1`, of determinant one, so they give the same orientation.
-/

noncomputable section

open Module
open scoped Manifold ContDiff Matrix

namespace Canon

variable {X : Type} [TopologicalSpace X] {m b : ℕ}

/-- The four blocks of the list of classes. -/
abbrev CycleBlocks (m b : ℕ) : Type := ((Fin m ⊕ Fin b) ⊕ Fin b) ⊕ Fin m

/-- The position of a member of a block in the list of classes. -/
def cycleBlockEquiv (m b : ℕ) : CycleBlocks m b ≃ Fin (m + b + b + m) :=
  ((((finSumFinEquiv).sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv

/-- The entries of the list of cycles by blocks. -/
def blockCycle (p : Fin m → X) (c : singularChains X 3) (h : Fin b → singularChains X 1)
    (f : Fin b → SingularSimplex X 1 → ℤ) : CycleBlocks m b → Σ n, singularChains X n
  | .inl (.inl (.inl k)) => ⟨0, Hurewicz.pointChain (p k)⟩
  | .inl (.inl (.inr i)) => ⟨1, h i⟩
  | .inl (.inr i) => ⟨2, capOne (f i) 2 c⟩
  | .inr k => ⟨3, chainPart (connectedComponent (p k)) 3 c⟩

lemma dualCycleList_cycleBlockEquiv (p : Fin m → X) (c : singularChains X 3)
    (h : Fin b → singularChains X 1)
    (f : Fin b → SingularSimplex X 1 → ℤ) (x : CycleBlocks m b) :
    dualCycleList p c h f (cycleBlockEquiv m b x) = blockCycle p c h f x := by
  rcases x with ((i | i) | i) | i <;>
    simp [dualCycleList, cycleBlockEquiv, blockCycle, Fin.append_left, Fin.append_right]

lemma capOne_sub_sum (g : SingularSimplex X 1 → ℤ) {ι : Type*} [Fintype ι] (m : ι → ℤ)
    (f : ι → SingularSimplex X 1 → ℤ) (n : ℕ) (z : singularChains X (n + 1)) :
    capOne (fun σ => g σ - ∑ l, m l * f l σ) n z =
      capOne g n z - ∑ l, m l • capOne (f l) n z := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := capOne (fun σ => g σ - ∑ l, m l * f l σ) n)
    (g := capOne g n - ∑ l, m l • capOne (f l) n) fun σ => ?_) z |>.trans ?_
  · have key : ∀ {A : Type} [AddCommGroup A] (a : ℤ) (s : ι → ℤ) (x : A),
        (a - ∑ l, s l) • x = a • x - ∑ l, s l • x := fun a s x => by
      rw [sub_smul, Finset.sum_smul]
    simp [capOne_toChain, smul_smul]
    exact key _ _ _
  · simp

lemma evalChain_sub_sum {n : ℕ} (g : SingularSimplex X n → ℤ) {ι : Type*} [Fintype ι]
    (m : ι → ℤ) (f : ι → SingularSimplex X n → ℤ) (z : singularChains X n) :
    evalChain (fun σ => g σ - ∑ l, m l * f l σ) z =
      evalChain g z - ∑ l, m l * evalChain (f l) z := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := evalChain (fun σ => g σ - ∑ l, m l * f l σ))
    (g := evalChain g - ∑ l, m l • evalChain (f l)) fun σ => ?_) z |>.trans ?_
  · simp
  · simp

variable (B : Basis (CycleBlocks m b) ℝ (TotalRealHomology X))

/-- An element of degree one is a combination of the block of degree one. -/
lemma eq_sum_block_one {p : Fin m → X} {c : singularChains X 3} {h : Fin b → singularChains X 1}
    {f : Fin b → SingularSimplex X 1 → ℤ} (hB : ∀ x, IsRealClassOf (blockCycle p c h f x) (B x))
    {z : singularChains X 1} {v : TotalRealHomology X} (hv : IsRealClassOf ⟨1, z⟩ v) :
    v = ∑ l, B.repr v (.inl (.inl (.inr l))) • B (.inl (.inl (.inr l))) := by
  conv_lhs => rw [← hv.realDegreePart_eq, ← B.sum_repr v]
  simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun k => B.repr v (.inl (.inl (.inl k))) •
      realDegreePart 1 (B (.inl (.inl (.inl k))))) fun k _ => by
        rw [(hB _).realDegreePart_ne (show (1 : ℕ) ≠ 0 by omega), smul_zero],
    Finset.sum_eq_zero (s := Finset.univ) (f := fun k => B.repr v (.inr k) •
      realDegreePart 1 (B (.inr k))) fun k _ => by
        rw [(hB _).realDegreePart_ne (show (1 : ℕ) ≠ 3 by omega), smul_zero],
    Finset.sum_eq_zero (s := Finset.univ) (f := fun l => B.repr v (.inl (.inr l)) •
      realDegreePart 1 (B (.inl (.inr l)))) fun l _ => by
        rw [(hB _).realDegreePart_ne (show (1 : ℕ) ≠ 2 by omega), smul_zero]]
  simp only [zero_add, add_zero]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (hB (.inl (.inl (.inr l)))).realDegreePart_eq

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Two lists of classes as in the definition give bases with the same orientation. -/
lemma det_pos_of_blockCycle {o : ManifoldOrientation (𝓡 3) M} {p p' : Fin m → M}
    (hp : Function.Bijective fun k => ConnectedComponents.mk (p k))
    (hp' : Function.Bijective fun k => ConnectedComponents.mk (p' k))
    {c c' : singularChains M 3} (hc : IsFundamentalCycle o c) (hc' : IsFundamentalCycle o c')
    {h h' : Fin b → singularChains M 1} {f f' : Fin b → SingularSimplex M 1 → ℤ}
    (hf : IsDualCocycles h f) (hf' : IsDualCocycles h' f')
    (B B' : Basis (CycleBlocks m b) ℝ (TotalRealHomology M))
    (hB : ∀ x, IsRealClassOf (blockCycle p c h f x) (B x))
    (hB' : ∀ x, IsRealClassOf (blockCycle p' c' h' f' x) (B' x)) : B.det B' = 1 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let π : Fin m ≃ Fin m := (Equiv.ofBijective _ hp').trans (Equiv.ofBijective _ hp).symm
  have hπ : ∀ k, connectedComponent (p (π k)) = connectedComponent (p' k) := fun k =>
    ConnectedComponents.coe_eq_coe.1 ((Equiv.ofBijective _ hp).apply_symm_apply _)
  let P : Matrix (Fin m) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id π
  have hPsum : ∀ (u : Fin m → TotalRealHomology M) k, ∑ l, P l k • u l = u (π k) := fun u k => by
    simp [P, Matrix.one_apply, ite_smul]
  let F : Matrix (Fin b) (Fin b) ℤ := .of fun l j => evalChain (f' j) (h l)
  let A : Matrix (Fin b) (Fin b) ℝ := .of fun l i =>
    B.repr (B' (.inl (.inl (.inr i)))) (.inl (.inl (.inr l)))
  let FR : Matrix (Fin b) (Fin b) ℝ := F.map (Int.castRingHom ℝ)
  have hAF : Aᵀ * FR = 1 := by
    ext i j
    have e := evalChain_eq_of_isRealClassOf (hf'.1 j) (hB' (.inl (.inl (.inr i))))
      (fun l => hB (.inl (.inl (.inr l)))) _ (eq_sum_block_one B hB (hB' (.inl (.inl (.inr i)))))
    rw [hf'.2 i j] at e
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans (e.symm) ?_
    split_ifs <;> simp
  -- the points
  have hP : ∀ k, B' (.inl (.inl (.inl k))) = B (.inl (.inl (.inl (π k)))) := fun k => by
    have hj : Joined (p (π k)) (p' k) := by
      have e : p' k ∈ connectedComponent (p (π k)) := hπ k ▸ mem_connectedComponent
      rwa [← pathComponent_eq_connectedComponent] at e
    refine (hB' (.inl (.inl (.inl k)))).unique ?_
    exact (hB (.inl (.inl (.inl (π k))))).congr_boundary
      (w := Hurewicz.chain (Hurewicz.pathSimplex hj.somePath)) (by
        erw [EulerChain.singularBoundary_pathSimplex]
        abel)
  -- the fundamental cycles
  obtain ⟨a, rfl⟩ := hc.exists_eq_add_boundary (m := 2) hc'
  have hT : ∀ k, B' (.inr k) = B (.inr (π k)) := fun k =>
    (hB' (.inr k)).unique ((hB (.inr (π k))).congr_boundary
      (w := chainPart (connectedComponent (p' k)) 4 a) (by
        rw [map_add, singularBoundary_chainPart isClopen_connectedComponent, hπ k]))
  -- the dual surfaces
  have hD : ∀ j, B' (.inl (.inr j)) = ∑ l, FR l j • B (.inl (.inr l)) := fun j => by
    let g : SingularSimplex M 1 → ℤ := fun σ => f' j σ - ∑ l, F l j * f l σ
    have hg : ∀ w, evalChain g (singularBoundary M 1 w) = 0 := fun w => by
      simp [g, evalChain_sub_sum, hf'.1, hf.1]
    have hgh : ∀ i, evalChain g (h i) = 0 := fun i => by
      simp [g, evalChain_sub_sum, hf.2, F]
    obtain ⟨φ, hφ⟩ := exists_eq_coboundary (g := g) fun z hz => by
      obtain ⟨v, hv⟩ := exists_isRealClassOf (c := z) (isSingularCycle_succ.2 hz)
      have e := evalChain_eq_of_isRealClassOf hg hv (fun l => hB (.inl (.inl (.inr l)))) _
        (eq_sum_block_one B hB hv)
      simpa [hgh] using e
    have hsum : IsRealClassOf ⟨2, ∑ l, F l j • capOne (f l) 2 c⟩
        (∑ l, FR l j • B (.inl (.inr l))) :=
      isRealClassOf_sum Finset.univ (fun l => F l j) fun l _ => hB (.inl (.inr l))
    refine (hB' (.inl (.inr j))).unique (hsum.congr_boundary
      (w := -capZero φ 3 c - capOne (f' j) 3 a) ?_)
    show capOne (f' j) 2 (c + singularBoundary M 3 a) = _
    have e1 := capOne_coboundary φ hφ (n := 2) (z := c)
      (isSingularCycle_succ.1 hc.isSingularCycle)
    rw [capOne_sub_sum, sub_eq_iff_eq_add] at e1
    rw [map_add, e1, map_sub, singularBoundary_capOne (hf'.1 j)]
    abel
  -- the matrix
  let M' : Matrix (CycleBlocks m b) (CycleBlocks m b) ℝ :=
    .fromBlocks (.fromBlocks (.fromBlocks P 0 0 A) 0 0 FR) 0 0 P
  have hM : B.toMatrix B' = M' := by
    ext x y
    rw [Basis.toMatrix_apply]
    have key : B' y = ∑ x, M' x y • B x := by
      rcases y with ((i | i) | i) | i
      · rw [hP i]
        simp [M', Fintype.sum_sum_type, hPsum (fun l => B (.inl (.inl (.inl l)))) i]
      · refine (eq_sum_block_one B hB (hB' (.inl (.inl (.inr i))))).trans ?_
        simp [M', A, Fintype.sum_sum_type]
      · rw [hD i]
        simp [M', Fintype.sum_sum_type]
      · rw [hT i]
        simp [M', Fintype.sum_sum_type, hPsum (fun l => B (.inr l)) i]
    rw [key, Basis.repr_sum_self]
  rw [Basis.det_apply, hM]
  have h1 := congrArg Matrix.det hAF
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have h2 : P.det * P.det = 1 := by
    rw [Matrix.det_permute', Matrix.det_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
  simp only [M', Matrix.det_fromBlocks_zero₂₁]
  linear_combination P.det * P.det * h1 + h2

/-- The canonical homology orientation is unique. -/
theorem IsCanonicalHomologyOrientation.unique {o : ManifoldOrientation (𝓡 3) M}
    {η η' : HomologyOrientation M} (h₁ : IsCanonicalHomologyOrientation o η)
    (h₂ : IsCanonicalHomologyOrientation o η') : η = η' := by
  obtain ⟨m, p, c, b, h, f, hN, B, hp, hc, hf, rfl, hB⟩ := h₁
  obtain ⟨m', p', c', b', h', f', hN', B', hp', hc', hf', rfl, hB'⟩ := h₂
  obtain rfl : m = m' := by
    simpa using Nat.card_congr ((Equiv.ofBijective _ hp).trans (Equiv.ofBijective _ hp').symm)
  obtain rfl : b = b' := by omega
  let e := (cycleBlockEquiv m b).trans (finCongr hN)
  have hd := det_pos_of_blockCycle hp hp' hc hc' hf hf' (B.reindex e.symm) (B'.reindex e.symm)
    (fun x => by
      simpa [e, dualCycleList_cycleBlockEquiv] using hB (cycleBlockEquiv m b x))
    (fun x => by
      simpa [e, dualCycleList_cycleBlockEquiv] using hB' (cycleBlockEquiv m b x))
  rw [Basis.orientation_eq_iff_det_pos]
  rw [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc] at hd
  simp only [Equiv.symm_symm, Equiv.self_comp_symm, Function.comp_id] at hd
  rw [hd]
  exact one_pos

end Canon

end
