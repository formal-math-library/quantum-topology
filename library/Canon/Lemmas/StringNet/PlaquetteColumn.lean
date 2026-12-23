import Canon.Lemmas.CombinatorialMap.DualPeriod
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.PlaquetteAlgebra
import Canon.Lemmas.StringNet.SphereFinrank
import Canon.Lemmas.StringNet.SplitEdge
import Canon.Lemmas.StringNet.UnitaryDimension
import Canon.StringNet.Plaquette

/-!
# The matrix of a plaquette operator in the basis of nets

The string nets of the configurations without defects are a basis of the string-net space of the
surface without the centres of the plaquettes. In this basis the plaquette operator of string nets
has a matrix, which is extended by zero to all configurations on the halves of the links and the
vertices.

## Main definitions

* `StringNet.plaquetteColumn`: the columns of the matrix.

## Main results

* `StringNet.sum_plaquetteColumn_smul_netState`: the string net of a column is the image of the
  string net of the configuration.
* `StringNet.isIdempotentElem_plaquetteMatrix`, `StringNet.commute_plaquetteMatrix`: the matrices
  are idempotent and commute.
* `StringNet.exists_smul_eq_of_fixed`: on the sphere the vectors that all of them fix are a line.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open scoped ComplexConjugate

section Column

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  (Γ : CombinatorialMapB D V E F) (o : Orientation Γ.dual)
  (first : {a : V → D // ∀ v, Γ.vert (a v) = v})
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
  (hB : ∀ W, LinearIndependent ℂ (B W))

open Classical in
/-- The coefficients of the plaquette operator of the face `p` on the configuration `c`: the
combination of configurations without defects, of which there is exactly one, with the string
net that results when the operator of string nets acts on the net of `c`. -/
noncomputable def plaquetteColumn (p : F)
    (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ :=
  Classical.choose (show ∃! g : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ,
      (∀ c', ¬ IsNet c' → g c' = 0) ∧
        ∑ c', g c' • netState Γ o first B c' =
          plaquette ℂ Γ.dual o _ p (netState Γ o first B c) from
    existsUnique_netState B hd hB _)

variable {Γ o first}

open Classical in
omit [Fintype F] in
/-- The plaquette column of a configuration is the combination of configurations without defects
whose net is the plaquette operator of string nets applied to its net. -/
theorem sum_plaquetteColumn_smul_netState (p : F) (c : ∀ s : D ⊕ V,
    SplitEdgeSite C Γ o first true s) :
    (∀ c', ¬ IsNet c' → plaquetteColumn Γ o first B hd hB p c c' = 0) ∧
      ∑ c', plaquetteColumn Γ o first B hd hB p c c' • netState Γ o first B c' =
        plaquette ℂ Γ.dual o _ p (netState Γ o first B c) :=
  (existsUnique_netState B hd hB
    (plaquette ℂ Γ.dual o _ p (netState Γ o first B c))).choose_spec.1

end Column

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion ℂ C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hd : ∀ i : SimpleClass C, 0 < (PivotalCategoryB.scalarDim ℂ i.out).re)
  (hB : ∀ W, LinearIndependent ℂ (B W))

omit [Fintype V] [Fintype E] [Fintype F] in
/-- A linear map on string nets that removes a loop around a plaquette at the price of the
dimension of its colour takes the same value on a string net and on its image under the
plaquette operator. -/
theorem apply_plaquette_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {M : CombinatorialMapB D V E F} {ω : Orientation M} {base : F → D}
    (φ : space ℂ C M ω base →ₗ[ℂ] W) (p : V)
    (h : ∀ X : C, φ ∘ₗ loops ℂ M ω base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
    (x : space ℂ C M ω base) : φ (plaquette ℂ M ω base p x) = φ x := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD := PivotalCategoryB.categoryDim_out_ne_zero ℂ (C := C)
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
  have hx : ∀ X : C, φ (loops ℂ M ω base (loopAt p X) x) =
      PivotalCategoryB.scalarDim ℂ X • φ x := fun X => LinearMap.congr_fun (h X) x
  unfold plaquette
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, hx, smul_smul, ← Finset.sum_smul, ← sq]
  rw [inv_mul_cancel₀ hD, one_smul]

section Terms

open scoped Classical Matrix

include hd hB in
omit [IsSpherical C] [Fintype F] in
/-- Combinations of configurations without defects that have the same string net are equal. -/
theorem eq_of_sum_smul_netState_eq {a a' : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ}
    (ha : ∀ c, ¬ IsNet c → a c = 0) (ha' : ∀ c, ¬ IsNet c → a' c = 0)
    (h : ∑ c, a c • netState Γ o first B c = ∑ c, a' c • netState Γ o first B c) : a = a' :=
  (existsUnique_netState B hd hB _).unique ⟨ha, rfl⟩ ⟨ha', h.symm⟩

include hd hB in
omit [IsSpherical C] [Fintype F] in
/-- The plaquette term takes values in the combinations of configurations without defects, and
its string net is the plaquette operator of string nets at that of the argument. -/
theorem plaquetteMatrix_mulVec_spec (p : F) (a : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) →
    ℂ) :
    (∀ c', ¬ IsNet c' →
      ((Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') *ᵥ a) c' = 0) ∧
    ∑ c', ((Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') *ᵥ a) c' •
        netState Γ o first B c' =
      plaquette ℂ Γ.dual o _ p (∑ c, a c • netState Γ o first B c) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine ⟨fun c' hc' => Finset.sum_eq_zero fun c _ => ?_, ?_⟩
  · rw [(sum_plaquetteColumn_smul_netState B hd hB p c).1 c' hc', zero_mul]
  · simp only [map_sum, map_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← (sum_plaquetteColumn_smul_netState B hd hB p c).2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c' _ => by rw [smul_smul, mul_comm]

include hd hB in
omit [Fintype F] in
/-- The matrix of a plaquette term is idempotent. -/
theorem isIdempotentElem_plaquetteMatrix (p : F) :
    IsIdempotentElem (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') := by
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  refine Matrix.mulVec_injective (funext fun a => ?_)
  rw [← Matrix.mulVec_mulVec]
  refine eq_of_sum_smul_netState_eq B hd hB (plaquetteMatrix_mulVec_spec B hd hB p _).1
    (plaquetteMatrix_mulVec_spec B hd hB p _).1 ?_
  rw [(plaquetteMatrix_mulVec_spec B hd hB p _).2, (plaquetteMatrix_mulVec_spec B hd hB p _).2]
  exact LinearMap.congr_fun (isIdempotentElem_plaquette ℂ Γ.dual o _ hbase p).eq _

include hd hB in
omit [IsSpherical C] [Fintype F] in
/-- The matrices of the plaquette operators of string nets commute. -/
theorem commute_plaquetteMatrix (p q : F) :
    Commute (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c')
      (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB q c c') := by
  rcases eq_or_ne p q with rfl | hpq
  · exact Commute.refl _
  have hcomm : Commute (plaquette ℂ (C := C) Γ.dual o (fun v => Γ.flip (first.1 v)) p)
      (plaquette ℂ Γ.dual o _ q) := by
    have := SimpleClass.finite_of_isFiniteAbelian ℂ C
    let _ := Fintype.ofFinite (SimpleClass C)
    unfold plaquette
    simp only [finsum_eq_sum_of_fintype]
    exact ((Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((commute_loops_loopAt ℂ Γ.dual o _ hpq i.out j.out).smul_left _).smul_right
        _).smul_left _).smul_right _
  refine Matrix.mulVec_injective (funext fun a => ?_)
  simp only [← Matrix.mulVec_mulVec]
  refine eq_of_sum_smul_netState_eq B hd hB (plaquetteMatrix_mulVec_spec B hd hB p _).1
    (plaquetteMatrix_mulVec_spec B hd hB q _).1 ?_
  simp only [(plaquetteMatrix_mulVec_spec B hd hB _ _).2]
  exact LinearMap.congr_fun hcomm.eq _

include hd hB in
omit [Fintype F] in
/-- When the plaquette matrices are Hermitian they fix the conjugate amplitudes of a functional
that removes loops around the plaquettes. -/
theorem plaquetteMatrix_mulVec_conj
    (hSA : ∀ p c c', plaquetteColumn Γ o first B hd hB p c c' =
      conj (plaquetteColumn Γ o first B hd hB p c' c))
    (φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ) (p : F)
    (hφ : ∀ X : C, φ ∘ₗ loops ℂ Γ.dual o _ (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ) :
    (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') *ᵥ
      (fun c => conj (φ (netState Γ o first B c))) =
        fun c => conj (φ (netState Γ o first B c)) := by
  funext c'
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← apply_plaquette_eq φ p hφ (netState Γ o first B c'),
    ← (sum_plaquetteColumn_smul_netState B hd hB p c').2]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul, ← hSA]

include hd hB in
omit [Fintype F] in
/-- A vector of the sphere fixed by all link, vertex and plaquette terms is a multiple of any
non-zero one. -/
theorem exists_smul_eq_of_fixed (hΓ : Γ.HasGenus 0)
    {a a₀ : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ}
    (ha : ∀ c, ¬ IsNet c → a c = 0)
    (hMa : ∀ p, (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') *ᵥ a = a)
    (ha₀ : ∀ c, ¬ IsNet c → a₀ c = 0)
    (hMa₀ : ∀ p, (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') *ᵥ a₀ = a₀)
    (h0 : a₀ ≠ 0) : ∃ t : ℂ, t • a₀ = a := by
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  have hK : Module.finrank ℂ ↥(⨅ p, LinearMap.ker
      (plaquette ℂ (C := C) Γ.dual o (fun v => Γ.flip (first.1 v)) p - 1)) = 1 :=
    (LinearEquiv.ofBijective _
      (bijective_toClosed_comp_subtype_plaquette ℂ (C := C) Γ.dual o _ hbase)).finrank_eq.trans
      (finrank_closedSpace_of_hasGenus_zero ℂ (base := ⟨_, hbase⟩) hΓ.dual)
  have hmem : ∀ b : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ,
      (∀ p, (Matrix.of fun c' c => plaquetteColumn Γ o first B hd hB p c c') *ᵥ b = b) →
        ∑ c, b c • netState Γ o first B c ∈ ⨅ p, LinearMap.ker
          (plaquette ℂ (C := C) Γ.dual o (fun v => Γ.flip (first.1 v)) p - 1) := by
    intro b hb
    refine (Submodule.mem_iInf _).2 fun p => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      ← (plaquetteMatrix_mulVec_spec B hd hB p b).2, hb p, sub_self]
  have hne : (⟨_, hmem a₀ hMa₀⟩ : ↥(⨅ p, LinearMap.ker
      (plaquette ℂ (C := C) Γ.dual o (fun v => Γ.flip (first.1 v)) p - 1))) ≠ 0 := fun h =>
    h0 (eq_of_sum_smul_netState_eq B hd hB ha₀ (fun _ _ => rfl)
      ((congrArg Subtype.val h).trans (by simp)))
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hK ⟨_, hmem a hMa⟩
  refine ⟨t, eq_of_sum_smul_netState_eq B hd hB (fun c hc => by simp [ha₀ c hc]) ha ?_⟩
  simpa [Finset.smul_sum, smul_smul] using congrArg Subtype.val ht

include hd hB in
omit [IsSpherical C] [Fintype F] in
/-- The conjugate amplitudes of a non-zero functional are not all zero. -/
theorem conj_apply_netState_ne_zero
    {φ : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ} (hφ : φ ≠ 0) :
    (fun c => conj (φ (netState Γ o first B c))) ≠ 0 := fun h => hφ <|
  (netBasis (Γ := Γ) (o := o) (first := first) B hd hB).ext fun c => by
    rw [netBasis_apply, LinearMap.zero_apply]
    simpa using congrFun h c.1

end Terms

end StringNet
