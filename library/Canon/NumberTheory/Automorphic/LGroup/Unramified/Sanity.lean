import Canon.NumberTheory.Automorphic.LGroup.Unramified
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2
import Canon.Lemmas.ComplementaryLemmas.RootSubgroup.GeneralLinearTwo
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Action.Monoidal

universe u

noncomputable section

open CategoryTheory HopfAlgebra ReductivePinningSanity.GL2 TensorProduct

namespace LGroupUnramifiedSanity

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- `2ρ = e₁ - e₂` for `GL₂`. -/
lemma twoRho_gl2 : gl2Base.twoRho = αGL := by
  classical
  rw [RootPairing.Base.twoRho, Finset.sum_filter, Fintype.sum_bool]
  simp [gl2Base_isPos_iff, gl2Datum_root]

variable (k : Type) [Field k]

/-- The right translation `(1 ⊗ g) ∘ Δ` of `E[Ǧ]`. -/
abbrev rt {E Hv : Type u} [Field E] [CommRing Hv] [HopfAlgebra E Hv] (g : Points E Hv E) :
    Module.End E Hv :=
  (TensorProduct.rid E Hv).toLinearMap ∘ₗ
    ((g : WithConv (Hv →ₐ[E] E)).ofConv.toLinearMap.lTensor Hv ∘ₗ Coalgebra.comul)

/-- The right translation on `k[GL₂]`, `x_{ij} ↦ Σ_l g_{lj} x_{il}`. -/
lemma rt_x (g : Points k (GL2 k) k) (i j : Fin 2) :
    rt g (x i j) = ∑ l, (g : WithConv (GL2 k →ₐ[k] k)).ofConv (x l j) • x i l := by
  have hc : Coalgebra.comul (R := k) (x i j : GL2 k) = ∑ l, x i l ⊗ₜ x l j := comul_x i j
  simp only [rt, LinearMap.comp_apply, hc, map_sum, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul]

/-- The unipotent `u = [[1, 1], [0, 1]] ∈ GL₂(k)`. -/
def unipotent : Points k (GL2 k) k :=
  Points.ofAlgHom k (GL2 k) (liftGL2 ![![1, 1], ![0, 1]] (by simp [isUnit_iff_ne_zero]))

/-- The reflection `diag(-1, 1) ∈ GL₂(ℚ)` (semisimple, of order two). -/
def reflection : Points ℚ (GL2 ℚ) ℚ :=
  Points.ofAlgHom ℚ (GL2 ℚ) (liftGL2 ![![-1, 0], ![0, 1]] (by simp [isUnit_iff_ne_zero]))

/-- The identity of `Ǧ(E)` is semisimple.
Catalogue: rt-def-langlands-parameter-2. -/
theorem isSemisimple_one {E Hv : Type u} [Field E] [CommRing Hv] [HopfAlgebra E Hv] :
    LanglandsDual.IsSemisimplePoint (1 : Points E Hv E) := by
  have e1 : ((1 : Points E Hv E) : WithConv (Hv →ₐ[E] E)).ofConv.toLinearMap =
      Coalgebra.counit := by
    ext y; rfl
  have e2 : rt (1 : Points E Hv E) = LinearMap.id := LinearMap.ext fun h => by
    simp only [rt, LinearMap.comp_apply, e1, Coalgebra.lTensor_counit_comul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]
  show (rt (1 : Points E Hv E)).IsSemisimple
  rw [e2]
  exact Module.End.isSemisimple_iff.mpr fun p _ => by
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
    exact ⟨q, (fun x hx => hx : q ≤ q.comap LinearMap.id), hq⟩

/-- The unipotent `[[1, 1], [0, 1]] ∈ GL₂(k)` is not semisimple: its right translation acts on
`span(x₀₀, x₀₁)` by a Jordan block.
Catalogue: rt-def-langlands-parameter-2. -/
theorem not_isSemisimple_unipotent : ¬ LanglandsDual.IsSemisimplePoint (unipotent k) := by
  intro h
  have hss : (rt (unipotent k)).IsSemisimple := h
  have h01 : rt (unipotent k) (x 0 1) = x 0 0 + x 0 1 := by
    rw [rt_x]; simp [unipotent, ofAlgHom_val, Fin.sum_univ_two]
  have h00 : rt (unipotent k) (x 0 0) = x 0 0 := by
    rw [rt_x]; simp [unipotent, ofAlgHom_val, Fin.sum_univ_two]
  have hmem : x 0 1 ∈ (rt (unipotent k)).genEigenspace 1 (2 : ℕ) := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_two, Module.End.mul_apply]
    simp [h01, h00]
  rw [hss.isFinitelySemisimple.genEigenspace_eq_eigenspace 1 (k := ((2 : ℕ) : ℕ∞))
      (by norm_num),
    Module.End.mem_eigenspace_iff, h01, one_smul, add_eq_right] at hmem
  have := congrArg (Bialgebra.counitAlgHom k (GL2 k)) hmem
  rw [counit_x, map_zero] at this
  simp at this

/-- The right translation `(1 ⊗ g) ∘ Δ` as an algebra endomorphism of `k[GL₂]`. -/
def rtAlg {k : Type} [Field k] (g : Points k (GL2 k) k) : GL2 k →ₐ[k] GL2 k :=
  (Algebra.TensorProduct.rid k k (GL2 k)).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k (GL2 k)) (g : WithConv (GL2 k →ₐ[k] k)).ofConv).comp
      (Bialgebra.comulAlgHom k (GL2 k)))

/-- `rtAlg g` is the right translation. -/
lemma rtAlg_apply {k : Type} [Field k] (g : Points k (GL2 k) k) (h : GL2 k) :
    rtAlg g h = rt g h := rfl

/-- Right translation by `s = diag(-1, 1)` scales `x_{i0}` by `-1`, fixes `x_{i1}`. -/
lemma rt_reflection_x (i j : Fin 2) :
    rt reflection (x i j) = (if j = 0 then (-1 : ℚ) else 1) • x i j := by
  rw [rt_x]
  fin_cases i <;> fin_cases j <;> simp [reflection, ofAlgHom_val, Fin.sum_univ_two]

/-- Right translation by `s = diag(-1, 1)` is an involution. -/
lemma rt_reflection_sq : rt reflection * rt reflection = 1 := by
  have h : (rtAlg reflection).comp (rtAlg reflection) = AlgHom.id ℚ (GL2 ℚ) := by
    refine algHom_ext fun i j => ?_
    simp only [AlgHom.comp_apply, rtAlg_apply, rt_reflection_x, map_smul, smul_smul,
      AlgHom.id_apply]
    split_ifs <;> norm_num
  exact LinearMap.ext fun f => congrArg (fun φ : GL2 ℚ →ₐ[ℚ] GL2 ℚ => φ f) h

/-- `s = diag(-1, 1)` is semisimple: its right translation satisfies `X² - 1`, squarefree.
Catalogue: rt-def-langlands-parameter-2. -/
theorem isSemisimplePoint_reflection : LanglandsDual.IsSemisimplePoint reflection := by
  show (rt reflection).IsSemisimple
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := Polynomial.X ^ 2 - Polynomial.C 1)
    (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree ?_
  simp [pow_two, rt_reflection_sq]

/-- `s² = 1`. -/
lemma reflection_mul_self : reflection * reflection = 1 := by
  refine point_ext fun i j => ?_
  rw [mul_val]
  fin_cases i <;> fin_cases j <;>
    simp [reflection, ofAlgHom_val, Fin.sum_univ_two] <;>
    exact ((counit_x (k := ℚ) _ _).trans (by simp)).symm

/-- Every power `sⁿ`, `n ∈ ℤ`, of `s = diag(-1, 1)` is semisimple (it is `1` or `s`).
Catalogue: rt-def-langlands-parameter-2, rt-def-unramified-langlands-parameter. -/
theorem isSemisimplePoint_reflection_zpow (n : ℤ) :
    LanglandsDual.IsSemisimplePoint (reflection ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [zpow_mul, zpow_two, reflection_mul_self, one_zpow]; exact isSemisimple_one
  · rw [zpow_add_one, zpow_mul, zpow_two, reflection_mul_self, one_zpow, one_mul]
    exact isSemisimplePoint_reflection

/-- For the topology induced by `f : α → β × γ`, `γ` discrete, every `g ∘ snd ∘ f` is
continuous. -/
lemma continuous_induced_snd {α β γ δ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    [DiscreteTopology γ] [TopologicalSpace δ] (f : α → β × γ) (g : γ → δ) :
    @Continuous α δ (TopologicalSpace.induced f inferInstance) _ (g ∘ Prod.snd ∘ f) :=
  let _ := TopologicalSpace.induced f inferInstance
  continuous_of_discreteTopology.comp (continuous_snd.comp continuous_induced_dom)

section Weil

variable (kq F Fs : Type) [Field kq] [Fintype kq] [Field F] [Field Fs] [Algebra kq F]
  [Algebra F Fs] [Algebra kq Fs] [IsScalarTower kq F Fs] [IsAlgClosed (algebraicClosure kq Fs)]

/-- The trivial morphism `Γ_F → Ǧ(E)` is a Langlands parameter.
Catalogue: rt-def-langlands-parameter-2. -/
theorem nonempty_langlandsParameter_trivial {E Hv : Type u} [Field E] [CommRing Hv]
    [HopfAlgebra E Hv] [TopologicalSpace E] :
    ∃ φ : LanglandsParameter E Hv kq F Fs, φ.toHom = 1 :=
  ⟨⟨1, @continuous_const _ _ (TopologicalSpace.induced _ inferInstance)
    (LanglandsDual.pointsTopology E Hv) _,
    fun _ w _ _ => by rw [MonoidHom.one_apply]; exact isSemisimple_one⟩, rfl⟩

/-- The unramified parameter `Γ_F → ℤ → GL₂(ℚ)`, `w ↦ diag(-1, 1)^{deg w}`: continuous (it
factors through the discrete `ℤ`), and every value is semisimple.
Catalogue: rt-def-langlands-parameter-2. -/
def reflectionDegreeParameter : LanglandsParameter ℚ (GL2 ℚ) kq F Fs where
  toHom := (zpowersHom _ reflection).comp (Field.weilArithDegree kq F Fs)
  continuous := @continuous_induced_snd _ _ _ _ _ _ _ (LanglandsDual.pointsTopology ℚ (GL2 ℚ))
    (fun w : Field.weilGroup kq F Fs => ((w : Fs ≃ₐ[F] Fs), Field.weilArithDegree kq F Fs w))
    (zpowersHom _ reflection)
  isSemisimple_frob _ _ _ _ := isSemisimplePoint_reflection_zpow _

/-- A homomorphism `φ : Γ_F → GL₂(k)` unramified at a place `x` of `Fs` and sending a geometric
Frobenius at `x` to the unipotent `u = [[1, 1], [0, 1]]` is not a Langlands parameter.
Catalogue: rt-def-langlands-parameter-2. -/
theorem not_langlandsParameter_of_frob_unipotent [TopologicalSpace k]
    (φ : Field.weilGroup kq F Fs →* Points k (GL2 k) k) (B : ValuationSubring Fs)
    (w : Field.weilGroup kq F Fs) (hw : B.IsGeomFrobenius (w : Fs ≃ₐ[F] Fs))
    (hunr : ∀ (i : Field.weilGroup kq F Fs) (hi : (i : Fs ≃ₐ[F] Fs) ∈ B.decompositionSubgroup F),
      ⟨_, hi⟩ ∈ B.inertiaSubgroup F → φ i = 1) (hφw : φ w = unipotent k) :
    ¬ ∃ P : LanglandsParameter k (GL2 k) kq F Fs, P.toHom = φ := by
  rintro ⟨P, rfl⟩
  exact not_isSemisimple_unipotent k (hφw ▸ P.isSemisimple_frob B w hw hunr)

end Weil

/-- The unramified admissible parameter `σ : W = ℤ → GL₂(ℚ)`, `Frob ↦ diag(-1, 1)`, of the Weil
group of a finite field (degree the identity); its semisimple class is that of `diag(-1, 1)`.
Catalogue: rt-def-unramified-langlands-parameter. -/
def unramifiedReflection :
    UnramifiedParameter ℚ (GL2 ℚ) (Multiplicative ℤ) (MonoidHom.id _) where
  toHom := zpowersHom _ reflection
  factors := ⟨zpowersHom _ reflection, (MonoidHom.comp_id _).symm⟩
  isSemisimple w := isSemisimplePoint_reflection_zpow w.toAdd

/-- The trivial homomorphism `W'_F → Ǧ(E)` is unramified and admissible.
Catalogue: rt-def-unramified-langlands-parameter. -/
theorem nonempty_unramifiedParameter_trivial {E Hv : Type u} [Field E] [CommRing Hv]
    [HopfAlgebra E Hv] (W : Type*) [Group W] (d : W →* Multiplicative ℤ) :
    ∃ σ : UnramifiedParameter E Hv W d, σ.toHom = 1 :=
  ⟨⟨1, ⟨1, (MonoidHom.one_comp d).symm⟩, fun w => by
    rw [MonoidHom.one_apply]; exact isSemisimple_one⟩, rfl⟩

/-- `n ↦ uⁿ` factors through `ℤ` but is not admissible (`u` is unipotent).
Catalogue: rt-def-unramified-langlands-parameter. -/
theorem not_unramifiedParameter_unipotent :
    ¬ ∃ σ : UnramifiedParameter k (GL2 k) (Multiplicative ℤ) (MonoidHom.id _),
      σ.toHom = zpowersHom _ (unipotent k) := by
  rintro ⟨σ, hσ⟩
  exact not_isSemisimple_unipotent k
    (by simpa [hσ] using σ.isSemisimple (Multiplicative.ofAdd 1))

/-- On `W = ℤ × ℤ` (Frobenius × inertia) with degree the first projection, `(a, b) ↦ sᵇ`,
`s = diag(-1, 1)` semisimple, is nontrivial on inertia: it is not unramified.
Catalogue: rt-def-unramified-langlands-parameter. -/
theorem not_unramifiedParameter_inertia :
    ¬ ∃ σ : UnramifiedParameter ℚ (GL2 ℚ) (Multiplicative ℤ × Multiplicative ℤ)
        (MonoidHom.fst _ _), σ.toHom = (zpowersHom _ reflection).comp (MonoidHom.snd _ _) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ψ, hψ⟩ := σ.factors
  have h := congrArg (fun f : Multiplicative ℤ × Multiplicative ℤ →* Points ℚ (GL2 ℚ) ℚ =>
    f (1, Multiplicative.ofAdd 1)) (hσ.symm.trans hψ)
  simp at h
  have h3 : reflection.val.ofConv (x 0 0) = (1 : Points ℚ (GL2 ℚ) ℚ).val.ofConv (x 0 0) := by
    rw [h]
  have h1 : (1 : Points ℚ (GL2 ℚ) ℚ).val.ofConv (x 0 0) = 1 :=
    (counit_x (k := ℚ) 0 0).trans (if_pos rfl)
  have h2 : reflection.val.ofConv (x 0 0) = -1 := by simp [reflection, ofAlgHom_val]
  rw [h2, h1] at h3
  norm_num at h3

/-- Unfolds membership in `b.dominantWeightMonoid`. -/
lemma mem_dominantWeightMonoid_iff {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) (l : X) :
    l ∈ (b.dominantWeightMonoid : Set X) ↔
      ∀ i ∈ b.support, ∃ n : ℕ, P.toLinearMap l (P.coroot i) = n :=
  Iff.rfl

/-- `e₁ = (1, 0)` is a dominant weight of `GL₂`: `⟨e₁, (1, -1)⟩ = 1 ∈ ℕ`.
Catalogue: rt-not-langlands-dual-group-2. -/
theorem e₁_mem_dominantWeightMonoid : (e₁ : XG) ∈ (gl2Base.dominantWeightMonoid : Set XG) := by
  rw [mem_dominantWeightMonoid_iff]
  intro i hi
  simp only [gl2Base, Finset.mem_singleton] at hi
  subst hi
  exact ⟨1, by simp⟩

/-- `e₂ = (0, 1)` is not dominant: `⟨e₂, (1, -1)⟩ = -1 ∉ ℕ`.
Catalogue: rt-not-langlands-dual-group-2. -/
theorem e₂_not_mem_dominantWeightMonoid :
    (e₂ : XG) ∉ (gl2Base.dominantWeightMonoid : Set XG) := by
  rw [mem_dominantWeightMonoid_iff]
  intro h
  obtain ⟨n, hn⟩ := h true (by simp [gl2Base])
  simp at hn

/-- The zero weight (the trivial representation) is dominant.
Catalogue: rt-not-langlands-dual-group-2. -/
theorem zero_mem_dominantWeightMonoid : (0 : XG) ∈ (gl2Base.dominantWeightMonoid : Set XG) := by
  rw [mem_dominantWeightMonoid_iff]
  intro i _
  exact ⟨0, by simp⟩

/-- For `GL₂`, `e^{2ρ}` is the positive root `e₁ - e₂`: `t ↦ e^{e₁ - e₂}`.
Catalogue: rt-con-sum-positive-roots-character-b. -/
theorem twoRhoCharacter_gl2 (R : Type) [CommRing R] :
    gl2Base.twoRhoCharacter R (AddMonoidAlgebra.single (1 : ℤ) (1 : R)) =
      AddMonoidAlgebra.single αGL 1 := by
  rw [RootPairing.Base.twoRhoCharacter, AddMonoidAlgebra.mapDomainBialgHom_single,
    zmultiplesHom_apply, one_zsmul, twoRho_gl2]

/-- For the torus `𝔾_m` (no roots) `e^{2ρ}` is the trivial character: `tⁿ ↦ 1`.
Catalogue: rt-con-sum-positive-roots-character-b. -/
theorem twoRhoCharacter_torus (R : Type) [CommRing R] (n : ℤ) :
    (emptyBase ℤ).twoRhoCharacter R (AddMonoidAlgebra.single n (1 : R)) =
      AddMonoidAlgebra.single 0 1 := by
  rw [RootPairing.Base.twoRhoCharacter, AddMonoidAlgebra.mapDomainBialgHom_single,
    zmultiplesHom_apply]
  simp [RootPairing.Base.twoRho]

section LowestWeight

open AlgebraicGeometry.AffineGroupScheme ComplementaryLemmas.RootSubgroup

section General

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type u}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  (G : SplitReductiveGroup k H ι X Y) {V : Type u} [AddCommGroup V] [Module k V]
  (b : G.rootDatum.Base) (ρ : Representation (convPointsFunctor k H) V)

/-- A nonzero vector that the group fixes is a lowest weight vector, whatever the other weights of
the representation are.
Catalogue: rt-not-lowest-weight-vector. -/
theorem isLowestWeightVector_of_fixed {v : V} (hv : v ≠ 0)
    (h : ∀ (R : CommAlgCat.{u} k) (g : Points k H R), Units.val (α := Module.End R (R ⊗[k] V))
      ((ρ.app R).hom g) (1 ⊗ₜ v) = 1 ⊗ₜ v) : G.IsLowestWeightVector b ρ v :=
  ⟨hv, ⟨0, (mem_weightSpace_iff ρ G).mpr (h _ _)⟩, fun _ _ _ _ R _ => h R _⟩

/-- A nonzero vector of weight `ν` is a lowest weight vector if no `ν - nα` with `α` a positive root
and `n > 0` is a weight.
Catalogue: rt-not-lowest-weight-vector. -/
theorem isLowestWeightVector_of_weightSpace_eq_bot {ν : X} {v : V} (hv : v ≠ 0)
    (hν : v ∈ G.weightSpace ρ ν) (h : ∀ i, b.IsPos i → ∀ n : ℕ, 0 < n →
      G.weightSpace ρ (ν + n • -G.rootDatum.root i) = ⊥) : G.IsLowestWeightVector b ρ v :=
  ⟨hv, ⟨ν, hν⟩, fun i hi _ hu R x => rootPoint_fixes_of_weightSpace_eq_bot ρ G hu hν (h i hi) R x⟩

/-- In characteristic zero a nonzero weight vector is a lowest weight vector exactly if the points
`u(ε)` over the dual numbers fix it, for all root homomorphisms `u` of negative roots, that is, if
the root vectors of the negative roots in the Lie algebra send it to zero.
Catalogue: rt-not-lowest-weight-vector. -/
theorem isLowestWeightVector_iff_dualNumber [CharZero k] {v : V} :
    G.IsLowestWeightVector b ρ v ↔ v ≠ 0 ∧ (∃ ν, v ∈ G.weightSpace ρ ν) ∧
      ∀ i, b.IsPos i → ∀ u : H →ₐ[k] Polynomial k,
        IsRootHom (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (-G.rootDatum.root i) u →
          Units.val (α := Module.End (DualNumber k) (DualNumber k ⊗[k] V))
            ((ρ.app (CommAlgCat.of k (DualNumber k))).hom (rootPoint u DualNumber.eps)) (1 ⊗ₜ v) =
              1 ⊗ₜ v :=
  ⟨fun h => ⟨h.1, h.2.1, fun i hi u hu => h.2.2 i hi u hu _ _⟩, fun h => ⟨h.1, h.2.1,
    fun i hi u hu R x => rootPoint_fixes_of_dualNumber ρ hu (h.2.2 i hi u hu) R x⟩⟩

end General

variable (k : Type) [Field k]

/-- In the standard representation of `GL₂` on `k²` (weights `e₁`, `e₂`), `(0, 1)` is a lowest
weight vector.
Catalogue: rt-not-lowest-weight-vector. -/
theorem isLowestWeightVector_snd :
    (gl2Split (k := k)).IsLowestWeightVector gl2Base (planeRep k) (Pi.single 1 1) := by
  refine isLowestWeightVector_of_weightSpace_eq_bot _ _ _ (by simp) (ν := e₂)
    (mem_weightSpace_planeRep_iff.mpr fun i hi => ?_) fun i hi n hn => ?_
  · fin_cases i
    · simp at hi
    · rfl
  · obtain rfl : i = true := (gl2Base_isPos_iff i).mp hi
    refine eq_bot_iff.mpr fun w hw => (Submodule.mem_bot k).mpr (funext fun j => ?_)
    by_contra hj
    have h := LinearMap.congr_fun (mem_weightSpace_planeRep_iff.mp hw j hj) ((1 : ℤ), (0 : ℤ))
    fin_cases j <;> simp [gl2Split, gl2Datum_root] at h <;> omega

/-- `(1, 0)`, the highest weight vector, is not a lowest weight vector: the lower unipotent matrices
move it.
Catalogue: rt-not-lowest-weight-vector. -/
theorem not_isLowestWeightVector_fst :
    ¬ (gl2Split (k := k)).IsLowestWeightVector gl2Base (planeRep k) (Pi.single 0 1) := by
  intro h
  have h1 := h.2.2 true ((gl2Base_isPos_iff true).mpr rfl) (rootHomGL2 k false)
    (isRootHom_gl2 false) (CommAlgCat.of k k) 1
  have h2 := congrArg (fun y => coords k (Fin 2) k y 1) h1
  have h3 := congrFun (coords_act_matrixRep (fun R _ _ => pointMatrix k R) (fun _ _ => rfl) k
    (rootPoint (rootHomGL2 k false) (1 : k)) (Pi.single 0 1)) 1
  rw [pointMatrix_rootPoint_false] at h3
  have h4 := h3.symm.trans h2
  simp [Matrix.mulVec, dotProduct, piScalarRightHom_tmul] at h4

/-- The zero vector is not a lowest weight vector.
Catalogue: rt-not-lowest-weight-vector. -/
theorem not_isLowestWeightVector_zero :
    ¬ (gl2Split (k := k)).IsLowestWeightVector gl2Base (planeRep k) 0 :=
  fun h => h.1 rfl

/-- In the reducible representation of `GL₂` on matrices by conjugation the unit matrix is a lowest
weight vector of weight `0`, although the lower weight `e₂ - e₁` occurs too.
Catalogue: rt-not-lowest-weight-vector. -/
theorem isLowestWeightVector_unitMatrix :
    (gl2Split (k := k)).IsLowestWeightVector gl2Base (matrixConjRep k)
      (fun i => if i.1 = i.2 then 1 else 0) ∧
    (gl2Split (k := k)).weightSpace (matrixConjRep k) (e₂ - e₁) ≠ ⊥ := by
  refine ⟨isLowestWeightVector_of_fixed _ _ _ (fun h => ?_) fun R g => act_matrixConjRep_one R g,
    weightSpace_matrixConjRep_ne_bot⟩
  simpa using congrFun h (0, 0)

end LowestWeight

/-- The identity functors of `ModuleCat E` are Satake functors: the degenerate inhabitant
(`Ǧ = 1`, `Gr = pt`).
Catalogue: rt-con-satake-functors-s-s. -/
theorem nonempty_satakeFunctors_id (E : Type) [Field E] :
    Nonempty (SatakeFunctors E (ModuleCat.{0} E) (𝟭 _) (ModuleCat.{0} E) (𝟭 _) (ModuleCat.{0} E)
      (𝟭 _)) :=
  ⟨{ satakeTilde := 𝟭 _
     cohomologyIso := Functor.leftUnitor _
     satake := 𝟭 _
     forgetIso := Functor.leftUnitor _ }⟩

/-- The degenerate inhabitant at `E = ℚ`, all parameters fixed: the identity functors of
`ModuleCat ℚ` (`Ǧ = 1`, `Gr = pt`). -/
def satakeFunctorsIdRat :
    SatakeFunctors ℚ (ModuleCat.{0} ℚ) (𝟭 _) (ModuleCat.{0} ℚ) (𝟭 _) (ModuleCat.{0} ℚ) (𝟭 _) :=
  { satakeTilde := 𝟭 _
    cohomologyIso := Functor.leftUnitor _
    satake := 𝟭 _
    forgetIso := Functor.leftUnitor _ }

section Model

variable (E : Type) [Field E] (G : Type) [Group G]

/-- The monoidal equivalence `Rep(G) = Action (ModuleCat E) G ≃ (SingleObj G ⥤ ModuleCat E)`
(Mathlib's `Action.functorCategoryEquivalence`, monoidal for the pointwise tensor product). -/
abbrev repEquiv : Action (ModuleCat.{0} E) G ≌ (SingleObj G ⥤ ModuleCat.{0} E) :=
  Action.functorCategoryEquivalence (ModuleCat.{0} E) G

/-- The monoidal fibre functor of `SingleObj G ⥤ ModuleCat E`, evaluation at the point. -/
abbrev pointFibre : (SingleObj G ⥤ ModuleCat.{0} E) ⥤ ModuleCat.{0} E :=
  (repEquiv E G).inverse ⋙ Action.forget _ _

/-- The fibre functor of `SingleObj G ⥤ ModuleCat E` after `Rep(G) ≃ SingleObj G ⥤
ModuleCat E` is the forgetful functor of `Rep(G)`. -/
def pointFibreIso : (repEquiv E G).functor ⋙ pointFibre E G ≅ Action.forget (ModuleCat.{0} E) G :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- `pointFibreIso` is an isomorphism of tensor functors. -/
instance : NatTrans.IsMonoidal (pointFibreIso E G).hom where
  unit := by ext; rfl
  tensor _ _ := by ext; rfl

/-- Satake functors for a group `Ǧ = G`: `S̃` is the monoidal equivalence `Rep(G) ≃ (SingleObj G ⥤
ModuleCat E)` between distinct categories, `H` the monoidal evaluation at the point, `ω` the
monoidal forgetful functor; `forget = S̃` (full, faithful, monoidal) and `S = 𝟭`.
Catalogue: rt-con-satake-functors-s-s. -/
def satakeAction :
    SatakeFunctors E (Action (ModuleCat.{0} E) G) (Action.forget _ _)
      (SingleObj G ⥤ ModuleCat.{0} E) (pointFibre E G) (Action (ModuleCat.{0} E) G)
      (repEquiv E G).functor where
  satakeTilde := (repEquiv E G).functor
  cohomologyIso := pointFibreIso E G
  satake := 𝟭 _
  forgetIso := Functor.leftUnitor _

/-- The instance at `Ǧ = μ₂ = ℤ/2`: `Rep(μ₂) ≃ (SingleObj μ₂ ⥤ ModuleCat E)`. Hypothesis-form, not
a model of the source's functors: `P` is `Rep(μ₂)` re-encoded (no affine Grassmannian), `P' = RepG`
and `S = 𝟭`.
Catalogue: rt-con-satake-functors-s-s. -/
def satakeMuTwo :
    SatakeFunctors E (Action (ModuleCat.{0} E) (Multiplicative (ZMod 2))) (Action.forget _ _)
      (SingleObj (Multiplicative (ZMod 2)) ⥤ ModuleCat.{0} E)
      (pointFibre E (Multiplicative (ZMod 2))) (Action (ModuleCat.{0} E) (Multiplicative (ZMod 2)))
      (repEquiv E (Multiplicative (ZMod 2))).functor :=
  satakeAction E _

end Model

section General

variable {E : Type} [Field E] {RepG P P' : Type*} [Category RepG] [MonoidalCategory RepG]
  [Category P] [MonoidalCategory P] [Category P'] [MonoidalCategory P']
  {ω : RepG ⥤ ModuleCat.{0} E} [ω.Monoidal] {H : P ⥤ ModuleCat.{0} E} [H.Monoidal]
  {forget : P' ⥤ P} [forget.Monoidal] [forget.Full] [forget.Faithful]

/-- There are no Satake functors when `RepG` has two non-isomorphic objects and all objects of
`P` are isomorphic (e.g. `P` has one object): `S̃` cannot be an equivalence.
Catalogue: rt-con-satake-functors-s-s. -/
theorem isEmpty_satakeFunctors_of_iso (hP : ∀ X Y : P, Nonempty (X ≅ Y)) {V V' : RepG}
    (hV : IsEmpty (V ≅ V')) : IsEmpty (SatakeFunctors E RepG ω P H P' forget) :=
  ⟨fun S => hV.false (S.satakeTilde.preimageIso (hP _ _).some)⟩

/-- `S` is the canonical extension of `S̃`: two Satake functors with isomorphic `S̃` have
isomorphic `S` (`forget` is full and faithful).
Catalogue: rt-con-satake-functors-s-s. -/
theorem nonempty_satake_iso (S₁ S₂ : SatakeFunctors E RepG ω P H P' forget)
    (e : S₁.satakeTilde ≅ S₂.satakeTilde) : Nonempty (S₁.satake ≅ S₂.satake) :=
  ⟨((Functor.FullyFaithful.ofFullyFaithful forget).whiskeringRight RepG).preimageIso
    (S₁.forgetIso ≪≫ e ≪≫ S₂.forgetIso.symm)⟩

/-- The cohomology of `S(V)` (forgetting loop rotation) is the underlying space of `V`.
Catalogue: rt-con-satake-functors-s-s. -/
theorem cohomology_satake (S : SatakeFunctors E RepG ω P H P' forget) :
    Nonempty (S.satake ⋙ forget ⋙ H ≅ ω) :=
  ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight S.forgetIso H ≪≫ S.cohomologyIso⟩

/-- Every object of `Perv_{G_O}(Gr)` is `S̃(V)` for some representation `V`.
Catalogue: rt-con-satake-functors-s-s. -/
theorem exists_satakeTilde_iso (S : SatakeFunctors E RepG ω P H P' forget) (X : P) :
    ∃ V, Nonempty (S.satakeTilde.obj V ≅ X) :=
  ⟨S.satakeTilde.objPreimage X, ⟨S.satakeTilde.objObjPreimageIso X⟩⟩

end General

/-- In `ModuleCat E`, the zero space and the line `E` are not isomorphic. -/
lemma isEmpty_iso_punit_self (E : Type) [Field E] :
    IsEmpty (ModuleCat.of E PUnit ≅ ModuleCat.of E E) :=
  ⟨fun i => one_ne_zero (i.toLinearEquiv.symm.injective
    (Subsingleton.elim (α := PUnit) (i.toLinearEquiv.symm (1 : E)) (i.toLinearEquiv.symm 0)))⟩

/-- For `Rep(Ǧ) = ModuleCat E` (`Ǧ = 1`), there are no Satake functors into a category `P` all of
whose objects are isomorphic: `0 ≇ E`.
Catalogue: rt-con-satake-functors-s-s. -/
theorem isEmpty_satakeFunctors_moduleCat (E : Type) [Field E] {P P' : Type*} [Category P]
    [MonoidalCategory P] [Category P'] [MonoidalCategory P'] (H : P ⥤ ModuleCat.{0} E)
    [H.Monoidal] (forget : P' ⥤ P) [forget.Monoidal] [forget.Full] [forget.Faithful]
    (hP : ∀ X Y : P, Nonempty (X ≅ Y)) :
    IsEmpty (SatakeFunctors E (ModuleCat.{0} E) (𝟭 _) P H P' forget) :=
  isEmpty_satakeFunctors_of_iso hP (isEmpty_iso_punit_self E)

/-- With `S = 𝟭` and `H_t = ω`, `W_•` is the given filtration.
Catalogue: rt-con-w-filtration-rep-induced-canonical-filtration-specialized-eq. -/
theorem wFiltration_id {E : Type} [Field E] {RepG : Type*} [Category RepG]
    (ω : RepG ⥤ ModuleCat.{0} E) (F : ∀ X : RepG, ℤ → Submodule E (ω.obj X)) (V : RepG) (i : ℤ) :
    wFiltration (S := 𝟭 RepG) (Functor.leftUnitor ω) F V i = F V i := by
  simp [wFiltration]

/-- `W_•` is functorial in `V`: if each `H_t(S f)` maps `F_i(S V)` into `F_i(S V')`, then `ω(f)`
maps `W_i(V)` into `W_i(V')` (naturality of `η`).
Catalogue: rt-con-w-filtration-rep-induced-canonical-filtration-specialized-eq. -/
theorem wFiltration_le_comap {E : Type} [Field E] {RepG P : Type*} [Category RepG] [Category P]
    {ω : RepG ⥤ ModuleCat.{0} E} {S : RepG ⥤ P} {Ht : P ⥤ ModuleCat.{0} E} (η : S ⋙ Ht ≅ ω)
    (F : ∀ X : P, ℤ → Submodule E (Ht.obj X))
    (hF : ∀ {V V' : RepG} (f : V ⟶ V') (i : ℤ),
      F (S.obj V) i ≤ (F (S.obj V') i).comap (Ht.map (S.map f)).hom)
    {V V' : RepG} (f : V ⟶ V') (i : ℤ) :
    wFiltration η F V i ≤ (wFiltration η F V' i).comap (ω.map f).hom := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(Ht.map (S.map f)).hom y, hF f i hy, ?_⟩
  simpa using congrArg (fun g => g.hom y) (η.hom.naturality f)

/-- `η_V` is an isomorphism, so `W_i(V)` is everything exactly when `F_i(S V)` is.
Catalogue: rt-con-w-filtration-rep-induced-canonical-filtration-specialized-eq. -/
theorem wFiltration_eq_top_iff {E : Type} [Field E] {RepG P : Type*} [Category RepG]
    [Category P] {ω : RepG ⥤ ModuleCat.{0} E} {S : RepG ⥤ P} {Ht : P ⥤ ModuleCat.{0} E}
    (η : S ⋙ Ht ≅ ω) (F : ∀ X : P, ℤ → Submodule E (Ht.obj X)) (V : RepG) (i : ℤ) :
    wFiltration η F V i = ⊤ ↔ F (S.obj V) i = ⊤ := by
  have hinj : Function.Injective (η.hom.app V).hom := (η.app V).toLinearEquiv.injective
  have hsurj : Function.Surjective (η.hom.app V).hom := (η.app V).toLinearEquiv.surjective
  unfold wFiltration
  constructor
  · intro h
    rw [← Submodule.comap_map_eq_of_injective hinj (F (S.obj V) i), h, Submodule.comap_top]
  · intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top]
    exact hsurj

/-- `W_•` is increasing when the filtration of `H_t` is.
Catalogue: rt-con-w-filtration-rep-induced-canonical-filtration-specialized-eq. -/
theorem monotone_wFiltration {E : Type} [Field E] {RepG P : Type*} [Category RepG] [Category P]
    {ω : RepG ⥤ ModuleCat.{0} E} {S : RepG ⥤ P} {Ht : P ⥤ ModuleCat.{0} E} (η : S ⋙ Ht ≅ ω)
    (F : ∀ X : P, ℤ → Submodule E (Ht.obj X)) (hF : ∀ X, Monotone (F X)) (V : RepG) :
    Monotone (wFiltration η F V) :=
  fun _ _ hij => Submodule.map_mono (hF _ hij)

end LGroupUnramifiedSanity
