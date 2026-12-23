import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection

/-!
# Connections on a family as solutions of linear equations

Let a finite free module complete the scaled Čech map of the adjoint bundle of a family of torsors
on a two-chart curve to a surjection whose kernel is free. For adjusted connections on the family
the connections on the members, over all algebras over the parameters, are the solutions of linear
equations whose coefficients are the entries of a basis of the kernel.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_isCombination`: a solution
  gives a connection.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.exists_solution`: every connection
  comes from a solution.
* `ClassicalLanglands.BunG.TwoChartTorsor.AdjustedConnections.IsCombination.isHorizontal`: maps of
  the parameters carry the connections of solutions to each other.
-/

noncomputable section

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- A combination of solutions is a solution. -/
theorem LinearMap.map_sum_smul_add_eq_zero {R M N F ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup F] [Module R F] [Fintype ι]
    (S : M →ₗ[R] N) (ψ : F →ₗ[R] N) {u : ι → M} {t : ι → F} (hu : ∀ j, S (u j) + ψ (t j) = 0)
    (x : ι → R) : S (∑ j, x j • u j) + ψ (∑ j, x j • t j) = 0 := by
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, map_smul, ← smul_add, hu, smul_zero]

/-- The elements of an extension of scalars are the combinations of a basis. -/
theorem Module.Basis.exists_eq_sum_tmul {R S M N ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N] [Fintype ι] (w : Basis ι R M)
    (e : S ⊗[R] M ≃ₗ[S] N) (z : N) : ∃ x : ι → S, z = ∑ j, e (x j ⊗ₜ w j) := by
  refine ⟨(w.baseChange S).repr (e.symm z), ?_⟩
  rw [← map_sum, ← e.symm_apply_eq]
  refine ((w.baseChange S).sum_repr (e.symm z)).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]

/-- A map of algebras on a combination. -/
theorem AlgHom.map_add_sum_mul {k S S' ι : Type*} [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] [Fintype ι] (μ : S →ₐ[k] S') (u : S) {a : ι → S} (b : ι → S)
    {a' : ι → S'} (h : ∀ j, μ (a j) = a' j) :
    μ (u + ∑ j, a j * b j) = μ u + ∑ j, a' j * μ (b j) := by
  simp [h]

/-- A restricted derivation, changed by a combination of rows from the source of a map of
torsors. -/
theorem HopfAlgebra.AffineTorsor.Hom.IsRestriction.add_row_apply {k H B B' : Type u} {ι : Type*}
    [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {f : Hom ψ P P'}
    {δ : Derivation k P.A P.A} {δ' : Derivation k P'.A P'.A} (hf : f.IsRestriction 1 δ δ') {n : ℕ}
    {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) [Fintype ι] (β : ι → B')
    (u : ι → P.rows fun i l ↦ antipode k (d l i)) {v : P'.rows fun i l ↦ antipode k (d l i)}
    (hv : v = ∑ j, β j • f.mapRows (u j)) (a : P.A) :
    (δ' + P'.rowDerivation hb v) (f.toAlgHom a) = f.toAlgHom (δ a) +
      ∑ j, algebraMap B' P'.A (β j) * f.toAlgHom (P.rowDerivation hb (u j) a) := by
  rw [Derivation.add_apply, hf a, map_one, one_mul, hv, map_sum]
  refine congrArg (f.toAlgHom (δ a) + ·) ?_
  let F : Derivation k P'.A P'.A →+ P'.A → P'.A := Derivation.coeFnAddMonoidHom
  refine ((congrFun (map_sum F _ _) _).trans (Finset.sum_apply _ _ _)).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Derivation.coeFnAddMonoidHom_apply, rowDerivation_smul, f.apply_rowDerivation]

/-- Connections are compatible with a map of torsors if they are so on the image of another one. -/
theorem HopfAlgebra.AffineTorsor.Hom.isRestriction_of_comp {k H B B' B'' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [CommRing B''] [Algebra k B''] {ψ : B →ₐ[k] B'} {χ : B' →ₐ[k] B''} {P : AffineTorsor k H B}
    {P' : AffineTorsor k H B'} {P'' : AffineTorsor k H B''} (f : Hom ψ P P') (g : Hom χ P' P'')
    {D : Derivation k B' B'} {D' : Derivation k B'' B''} {δ : Derivation k P'.A P'.A}
    {δ' : Derivation k P''.A P''.A} (h : P'.IsConnectionOver D δ) (h' : P''.IsConnectionOver D' δ')
    (hD : ∀ y, D' (χ y) = 1 * χ (D y))
    (hf : ∀ a, δ' (g.toAlgHom (f.toAlgHom a)) = g.toAlgHom (δ (f.toAlgHom a))) :
    g.IsRestriction 1 δ δ' := fun z ↦ by
  rw [map_one, one_mul]
  induction z using f.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul y a =>
    rw [map_mul, g.map_algebraMap, δ'.leibniz, δ.leibniz, hf, h'.apply_algebraMap, hD, one_mul,
      h.apply_algebraMap, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, g.map_algebraMap, g.map_algebraMap]

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' R'' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R'']
  {E : C.CoordinateFields} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''} {f : R →ₐ[k] R'}
  [Algebra.FiniteType k H] {d : ℕ} {e : Basis (Fin d) k (adjointComodule k H)} {a p : ℕ}
  {φ : (Fin a → R) →ₗ[R] T.P.rows (adjointCoeff e)}
  {A : AdjustedConnections E T (FDComod.coact_basis (adjointComodule k H) e) φ}
  {w : Basis (Fin p) R (LinearMap.ker ((T.scaledCech (adjointCoeff e) E.g).coprod φ))}

/-- **Solutions of the linear equations give connections.** -/
theorem AdjustedConnections.exists_isCombination (h : Hom f T T') {x : Fin p → R'}
    (hx : ∀ i, ∑ j, f ((w j).1.2 i) * x j = f (A.shift i)) :
    ∃ c : FamilyConnection E T', A.IsCombination w h x c := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let h' : Hom (IsScalarTower.toAlgHom k R R') T T' := h
  obtain ⟨A', hs, r₀, r₁, -, -⟩ := A.exists_baseChange h'
  let v := ∑ j, x j • h'.mapPair (w j).1.1
  have hv : T'.scaledCech (adjointCoeff e) E.g v + h'.mapFree φ A'.shift = 0 := by
    have key : A'.shift = ∑ j, x j • fun i ↦ algebraMap R R' ((w j).1.2 i) := by
      rw [hs]
      refine funext fun i ↦ (hx i).symm.trans ?_
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [key]
    refine LinearMap.map_sum_smul_add_eq_zero (T'.scaledCech (adjointCoeff e) E.g) (h'.mapFree φ)
      (fun j ↦ ?_) x
    have hw : T.scaledCech (adjointCoeff e) E.g (w j).1.1 + φ (w j).1.2 = 0 := (w j).2
    rw [Hom.mapFree_comp, Hom.scaledCech_mapPair, ← map_add, hw, map_zero]
  obtain ⟨δ, hδ, s₀, s₁⟩ := A'.exists_isRestriction (v₀ := v.1) (v₁ := v.2) hv
  refine ⟨⟨_, _, δ, A'.isConnection₀.add_row _ v.1, A'.isConnection₁.add_row _ v.2, hδ, s₀, s₁⟩,
    ⟨fun b ↦ ?_, fun b ↦ ?_⟩⟩
  · exact r₀.add_row_apply _ (fun j ↦ x j ⊗ₜ 1) (fun j ↦ (w j).1.1.1) Prod.fst_sum b
  · exact r₁.add_row_apply _ (fun j ↦ x j ⊗ₜ 1) (fun j ↦ (w j).1.1.2) Prod.snd_sum b

/-- **Every connection comes from a solution.** -/
theorem AdjustedConnections.exists_solution
    (hφ : Function.Surjective ((T.scaledCech (adjointCoeff e) E.g).coprod φ)) (h : Hom f T T')
    (c : FamilyConnection E T') :
    ∃ x, (∀ i, ∑ j, f ((w j).1.2 i) * x j = f (A.shift i)) ∧ A.IsCombination w h x c := by
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let h' : Hom (IsScalarTower.toAlgHom k R R') T T' := h
  obtain ⟨A', hs, r₀, r₁, -, -⟩ := A.exists_baseChange h'
  obtain ⟨v, ⟨⟨hv₀, hv₁⟩, hv⟩, -⟩ := A'.existsUnique_eq_add c.isConnection₀ c.isConnection₁
    c.isConnection c.isRestriction₀ c.isRestriction₁
  obtain ⟨eK, heK⟩ := h'.exists_scaledKerEquiv
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode hφ
  obtain ⟨x, hx⟩ := w.exists_eq_sum_tmul eK ⟨(v, A'.shift), hv⟩
  have hx' : (v, A'.shift) = ∑ j, (T'.baseSMul (adjointCoeff e) (x j) (h'.mapPair (w j).1.1),
      fun i ↦ x j * algebraMap R R' ((w j).1.2 i)) :=
    (congrArg Subtype.val hx).trans ((AddSubmonoidClass.coe_finsetSum _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ heK (x j) (w j)))
  have h₁ : v = ∑ j, T'.baseSMul (adjointCoeff e) (x j) (h'.mapPair (w j).1.1) :=
    (congrArg Prod.fst hx').trans Prod.fst_sum
  have h₂ : v.1 = ∑ j, (x j ⊗ₜ[k] (1 : C.A₀)) • h'.hom₀.mapRows (w j).1.1.1 :=
    (congrArg Prod.fst h₁).trans Prod.fst_sum
  have h₃ : v.2 = ∑ j, (x j ⊗ₜ[k] (1 : C.A₁)) • h'.hom₁.mapRows (w j).1.1.2 :=
    (congrArg Prod.snd h₁).trans Prod.snd_sum
  refine ⟨x, fun i ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · refine Eq.trans ?_ ((congrFun ((congrArg Prod.snd hx').trans Prod.snd_sum) i).symm.trans
      (congrFun hs i))
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact (DFunLike.congr_fun hv₀ _).trans
      (r₀.add_row_apply _ (fun j ↦ x j ⊗ₜ 1) (fun j ↦ (w j).1.1.1) h₂ b)
  · exact (DFunLike.congr_fun hv₁ _).trans
      (r₁.add_row_apply _ (fun j ↦ x j ⊗ₜ 1) (fun j ↦ (w j).1.1.2) h₃ b)

/-- **Maps of the parameters carry the connections of solutions to each other.** -/
theorem AdjustedConnections.IsCombination.isHorizontal {h : Hom f T T'} {x : Fin p → R'}
    {c : FamilyConnection E T'} (hx : A.IsCombination w h x c) {g : R' →ₐ[k] R''} (m : Hom g T' T'')
    {c' : FamilyConnection E T''} (hx' : A.IsCombination w (m.comp h) (g ∘ x) c') :
    m.IsHorizontal c c' where
  isRestriction₀ := h.hom₀.isRestriction_of_comp m.hom₀ c.isConnection₀ c'.isConnection₀
    (baseDerivation_map E.D₀ g) fun b ↦ by
      refine (hx'.apply₀ b).trans (Eq.trans ?_ (congrArg m.map₀ (hx.apply₀ b)).symm)
      exact (m.map₀.map_add_sum_mul _ _ fun j ↦ (m.map_algebraMap₀ _).trans
        (by rw [Algebra.TensorProduct.map_tmul, map_one]; rfl)).symm
  isRestriction₁ := h.hom₁.isRestriction_of_comp m.hom₁ c.isConnection₁ c'.isConnection₁
    (baseDerivation_map E.D₁ g) fun b ↦ by
      refine (hx'.apply₁ b).trans (Eq.trans ?_ (congrArg m.map₁ (hx.apply₁ b)).symm)
      exact (m.map₁.map_add_sum_mul _ _ fun j ↦ (m.map_algebraMap₁ _).trans
        (by rw [Algebra.TensorProduct.map_tmul, map_one]; rfl)).symm

end ClassicalLanglands.BunG.TwoChartTorsor
