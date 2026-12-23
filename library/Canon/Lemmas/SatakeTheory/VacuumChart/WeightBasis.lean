import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightFunctions

/-!
# Bases of weights of the first cohomology
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra
  (AffineTorsor PointDerivation adjointCoact adjointComodule antipode IsReductive BorelTorus)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

/-- Representatives of a basis of a quotient in each of finitely many subspaces. -/
theorem exists_basis_of_subspaces {k M Λ : Type*} [Field k] [AddCommGroup M] [Module k M]
    (N : Submodule k M) [Module.Finite k (M ⧸ N)] (W : Λ → Submodule k M) {s : Finset Λ}
    (hs : ∀ χ ∉ s, W χ = ⊥) (p : Λ → Prop) :
    ∃ (m : ℕ) (χ : Fin m → Λ) (v : Fin m → M), (∀ i, p (χ i)) ∧ (∀ i, v i ∈ W (χ i)) ∧
      ∀ ψ, p ψ → ∀ w ∈ W ψ, ∃! a : Fin m → k, (∀ i, χ i ≠ ψ → a i = 0) ∧
        w - ∑ i, a i • v i ∈ N := by
  classical
  let J := {χ : Λ // χ ∈ s ∧ p χ}
  have : Finite J := (s.finite_toSet.subset fun χ (h : χ ∈ s ∧ p χ) ↦ h.1).to_subtype
  have := Fintype.ofFinite J
  let b (χ : J) := Module.finBasis k ((W χ).map N.mkQ)
  let I := Σ χ : J, Fin (Module.finrank k ((W χ).map N.mkQ))
  choose v hv hvb using fun i : I ↦ (b i.1 i.2).2
  let ε := (Fintype.equivFin I).symm
  refine ⟨_, fun l ↦ (ε l).1.1, fun l ↦ v (ε l), fun l ↦ (ε l).1.2.2, fun l ↦ hv _,
    fun ψ hψ w hw ↦ ?_⟩
  by_cases hψs : ψ ∈ s
  · let χ : J := ⟨ψ, hψs, hψ⟩
    have hwχ : N.mkQ w ∈ (W χ).map N.mkQ := ⟨w, hw, rfl⟩
    have key (a : I → k) (ha : ∀ i, i.1 ≠ χ → a i = 0) : w - ∑ l, a (ε l) • v (ε l) ∈ N ↔
        ∀ j, a ⟨χ, j⟩ = (b χ).repr ⟨N.mkQ w, hwχ⟩ j := by
      rw [ε.sum_comp fun i ↦ a i • v i, Fintype.sum_sigma,
        Finset.sum_eq_single_of_mem χ (Finset.mem_univ χ) fun χ' _ h ↦
          Finset.sum_eq_zero fun j _ ↦ by rw [ha _ h, zero_smul]]
      refine (Submodule.Quotient.mk_eq_zero N).symm.trans ?_
      rw [← N.mkQ_apply, map_sub, sub_eq_zero, map_sum]
      simp only [map_smul, hvb]
      have h := (b χ).equivFun.symm_apply_eq (x := fun j ↦ a ⟨χ, j⟩) (y := ⟨N.mkQ w, hwχ⟩)
      rw [(b χ).equivFun_symm_apply, Subtype.ext_iff] at h
      refine Iff.trans ?_ (h.trans funext_iff)
      rw [eq_comm, AddSubmonoidClass.coe_finsetSum]
      rfl
    let x (χ' : J) : (W χ').map N.mkQ :=
      if h : N.mkQ w ∈ (W χ').map N.mkQ ∧ χ' = χ then ⟨N.mkQ w, h.1⟩ else 0
    let a (i : I) : k := (b i.1).repr (x i.1) i.2
    have ha (i : I) (h : i.1 ≠ χ) : a i = 0 := by
      simp [a, x, h]
    have haj (j) : a ⟨χ, j⟩ = (b χ).repr ⟨N.mkQ w, hwχ⟩ j := by
      simp only [a, x]
      rw [dif_pos ⟨hwχ, trivial⟩]
    refine ⟨fun l ↦ a (ε l), ⟨fun l h ↦ ha _ fun h' ↦ h (congrArg Subtype.val h'),
      (key a ha).2 haj⟩, fun a' ha' ↦ funext fun l ↦ ?_⟩
    have h := (key (a' ∘ ε.symm) fun i h ↦ ha'.1 _ fun h' ↦ h (Subtype.ext (by simpa using h'))).1
      (by simpa using ha'.2)
    obtain ⟨⟨χ', j⟩, rfl⟩ := ε.symm.surjective l
    rw [ε.apply_symm_apply]
    by_cases hχ : χ' = χ
    · subst hχ
      exact (h j).trans (haj j).symm
    · exact (ha'.1 _ fun h' ↦ hχ (Subtype.ext (by simpa using h'))).trans (ha _ hχ).symm
  · rw [hs ψ hψs, Submodule.mem_bot] at hw
    exact ⟨0, by simp [hw], fun a ha ↦ funext fun l ↦ ha.1 l fun h ↦ hψs (h ▸ (ε l).1.2.1)⟩

section Basis

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T₀ : TwoChartTorsor H C k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₀ : FamilyAlong π T₀ U₀) {n : ℕ}
  {c : Fin n → Fin n → H}

/-- **The first cohomology has a basis of rows of weights.** -/
theorem exists_weightBasis (hc : FDComod.IsComatrix (k := k) c) (p : Λ → Prop) :
    ∃ (m : ℕ) (χ : Fin m → Λ) (v : Fin m → T₀.P.rows c), (∀ i, p (χ i)) ∧
      (∀ i, v i ∈ weightRows r₀.hom c (χ i)) ∧
        ∀ ψ, p ψ → ∀ w ∈ weightRows r₀.hom c ψ, ∃! a : Fin m → k, (∀ i, χ i ≠ ψ → a i = 0) ∧
          w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech c 0) := by
  have := T₀.finite_quotient_cech hc 0
  obtain ⟨s, hs⟩ := exists_weightRows_eq_bot r₀.hom hc
  exact exists_basis_of_subspaces _ (fun χ ↦ (weightRows r₀.hom c χ).restrictScalars k)
    (fun χ hχ ↦ by rw [hs χ hχ, Submodule.restrictScalars_bot]) p

/-- The part of a weight of a Čech difference is a Čech difference. -/
theorem sum_filter_mem_range_cech [DecidableEq Λ] (hc : FDComod.IsComatrix (k := k) c) {J : Type*}
    [Fintype J] {χ : J → Λ} {v : J → T₀.P.rows c} (hv : ∀ i, v i ∈ weightRows r₀.hom c (χ i))
    {a : J → k} (h : ∑ i, a i • v i ∈ LinearMap.range (T₀.cech c 0)) (ψ : Λ) :
    ∑ i with χ i = ψ, a i • v i ∈ LinearMap.range (T₀.cech c 0) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := h
  obtain ⟨x', -, hx⟩ := exists_weightRows_part r₀.hom₀ hc x ψ
  obtain ⟨y', -, hy⟩ := exists_weightRows_part r₀.hom₁ hc y ψ
  have key (x y) (j) : r₀.hom.toAlgHom ((T₀.cech c 0 (x, y) : Fin n → T₀.P) j) =
      U₀.ι₀.toAlgHom (r₀.hom₀.toAlgHom ((x : Fin n → T₀.P₀) j)) -
        U₀.ι₁.toAlgHom (r₀.hom₁.toAlgHom ((y : Fin n → T₀.P₁) j)) := by
    rw [show T₀.cech c 0 (x, y) = T₀.ι₀.mapRows x - T₀.ι₁.mapRows y by
      simp [TwoChartTorsor.cech]]
    exact (map_sub r₀.hom.toAlgHom _ _).trans (congrArg₂ _ (DFunLike.congr_fun r₀.comm₀ _)
      (DFunLike.congr_fun r₀.comm₁ _))
  refine ⟨(x', y'), (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ ?_))⟩
  have hsum (s : Finset J) : r₀.hom.toAlgHom (((∑ i ∈ s, a i • v i : T₀.P.rows c) :
      Fin n → T₀.P) j) = ∑ i ∈ s, a i • r₀.hom.toAlgHom ((v i : Fin n → T₀.P) j) := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul r₀.hom.toAlgHom _ _
  have h₁ := congrArg (weightPart U₀.P.coaction ψ) ((key x y j).symm.trans
    ((congrArg (fun z : T₀.P.rows c ↦ r₀.hom.toAlgHom ((z : Fin n → T₀.P) j)) hxy).trans (hsum _)))
  refine (key x' y' j).trans (Eq.trans ?_ (hsum _).symm)
  rw [hx, hy]
  refine (congrArg₂ _ (U₀.ι₀.isEquivariant.reynolds_apply _ _)
    (U₀.ι₁.isEquivariant.reynolds_apply _ _)).trans ((map_sub _ _ _).symm.trans (h₁.trans ?_))
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  split_ifs with hi
  · rw [weightPart_eq_self (hi ▸ hv i j)]
  · rw [weightPart_eq_zero hi (hv i j), smul_zero]

/-- Rows whose classes are a basis in every weight have independent classes. -/
theorem eq_zero_of_sum_mem_range_cech (hc : FDComod.IsComatrix (k := k) c) {p : Λ → Prop} {m : ℕ}
    {χ : Fin m → Λ} (hχ : ∀ i, p (χ i)) {v : Fin m → T₀.P.rows c}
    (hv : ∀ i, v i ∈ weightRows r₀.hom c (χ i))
    (hbasis : ∀ ψ, p ψ → ∀ w ∈ weightRows r₀.hom c ψ, ∃! a : Fin m → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech c 0))
    {a : Fin m → k} (h : ∑ i, a i • v i ∈ LinearMap.range (T₀.cech c 0)) : a = 0 := by
  classical
  refine funext fun i ↦ ?_
  have h₁ := (hbasis (χ i) (hχ i) 0 (zero_mem _)).unique
    (y₁ := fun j ↦ if χ j = χ i then a j else 0) (y₂ := 0) ⟨fun j hj ↦ if_neg hj, by
      simpa [ite_smul, ← Finset.sum_filter] using sum_filter_mem_range_cech r₀ hc hv h (χ i)⟩
    ⟨fun _ _ ↦ rfl, by simp⟩
  simpa using congrFun h₁ i

/-- Rows whose classes are a basis in every weight have classes that are not zero. -/
theorem notMem_range_cech (hc : FDComod.IsComatrix (k := k) c) {p : Λ → Prop} {m : ℕ}
    {χ : Fin m → Λ} (hχ : ∀ i, p (χ i)) {v : Fin m → T₀.P.rows c}
    (hv : ∀ i, v i ∈ weightRows r₀.hom c (χ i))
    (hbasis : ∀ ψ, p ψ → ∀ w ∈ weightRows r₀.hom c ψ, ∃! a : Fin m → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech c 0)) (i : Fin m) :
    v i ∉ LinearMap.range (T₀.cech c 0) := fun h ↦ by
  have h₁ := eq_zero_of_sum_mem_range_cech r₀ hc hχ hv hbasis (a := Pi.single i 1)
    (by simpa [Pi.single_apply, ite_smul] using h)
  simpa using congrFun h₁ i

end Basis

section Roots

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {Q : AffineTorsor k H B} {V : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  (r : HomAlong P.torus (AlgHom.id k B) Q V) {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hd in
/-- **The weights of adjoint rows are roots or zero.** -/
theorem mem_positiveRoots_of_weightRows_ne_bot {ψ : Λ}
    (hψ : weightRows r (fun i j ↦ antipode k (d j i)) ψ ≠ ⊥) :
    ψ = 0 ∨ ψ ∈ P.positiveRoots ∨ -ψ ∈ P.positiveRoots := by
  have hc := FDComod.isComatrix_of_coact (M := adjointComodule k H) hd
  obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).1 hψ
  obtain ⟨i₀, hi₀⟩ : ∃ i, r.toAlgHom ((w : Fin n → Q) i) ≠ 0 := by
    by_contra! h
    exact hw₀ ((r.bijective_mapRows hc.transpose_antipode).1 (Subtype.ext (funext fun i ↦ by
      simpa using h i)))
  obtain ⟨y, hy⟩ : ∃ y : Module.Dual k V, y (r.toAlgHom ((w : Fin n → Q) i₀)) ≠ 0 := by
    by_contra! h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
  let ξ : PointDerivation k H := ∑ j, y (r.toAlgHom ((w : Fin n → Q) j)) • b j
  have hξ₀ : ξ ≠ 0 := fun h ↦ hy (Fintype.linearIndependent_iff.1 b.linearIndependent _ h i₀)
  have hrow (j) : ∑ i, y (r.toAlgHom ((w : Fin n → Q) i)) • P.torus (antipode k (d j i)) =
      y (r.toAlgHom ((w : Fin n → Q) j)) • AddMonoidAlgebra.single ψ 1 := by
    have h := (IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.mapRows w).2 j
    have h := congrArg (TensorProduct.lid k _ ∘ y.rTensor (AddMonoidAlgebra k Λ))
      (h.symm.trans (hw j))
    simpa using h
  have hξ : ξ ∈ FDComod.weightSpace P.torus (adjointComodule k H) (-ψ) := by
    have h (l) : ∑ j, y (r.toAlgHom ((w : Fin n → Q) j)) • P.torus (d l j) =
        y (r.toAlgHom ((w : Fin n → Q) l)) • AddMonoidAlgebra.single (-ψ) 1 := by
      have h₁ : ∑ j, P.torus (d l j) * (y (r.toAlgHom ((w : Fin n → Q) j)) •
          AddMonoidAlgebra.single ψ 1) = algebraMap k _ (y (r.toAlgHom ((w : Fin n → Q) l))) := by
        simp only [← hrow, Finset.mul_sum, mul_smul_comm, ← map_mul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, ← map_sum, hc.sum_mul_antipode]
        simp [Algebra.smul_def]
      have h₂ : (AddMonoidAlgebra.single ψ 1 : AddMonoidAlgebra k Λ) *
          AddMonoidAlgebra.single (-ψ) 1 = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
        rfl
      have h₃ := congrArg (· * AddMonoidAlgebra.single (-ψ) 1) h₁
      simp only [Finset.sum_mul, mul_assoc, smul_mul_assoc, h₂, mul_smul_comm, mul_one,
        ← Algebra.smul_def] at h₃
      exact h₃
    have h' : (P.torus : H →ₗ[k] AddMonoidAlgebra k Λ).lTensor (PointDerivation k H)
        (adjointCoact k H ξ) = ξ ⊗ₜ AddMonoidAlgebra.single (-ψ) 1 := by
      simp only [ξ, map_sum, map_smul, hd, Finset.smul_sum, LinearMap.lTensor_tmul, sum_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_tmul, ← h, tmul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (tmul_smul _ _ _).symm
    exact FDComod.mem_weightSpace.2 h'
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  obtain ⟨β, hβ⟩ := F.exists_base_borel_eq
  rcases F.eigen_cases hξ₀ (HopfAlgebra.mem_weightSpace_adjointComodule_iff.1 hξ) with
    ⟨h, -⟩ | ⟨i, hi, -⟩
  · exact .inl (neg_eq_zero.1 h)
  rw [F.positiveRoots_eq hβ]
  let := R.indexNeg
  rcases RootPairing.Base.IsPos.or_neg β i with h | h
  · exact .inr (.inr ⟨i, h, hi⟩)
  · exact .inr (.inl ⟨-i, h, (R.root_reflectionPerm i i).trans
      (by rw [R.reflection_apply_self, hi, neg_neg])⟩)

end Roots

end SatakeTheory.CoarseFunctor
