import Canon.Bridge.Proofs.Export.FiniteType.BraidingUnique
import Canon.Bridge.Proofs.QuantumGroup.ComplexDeformation.UqModule
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence

/-!
# The braiding of weight representations by the universal R-matrix

A weight representation of the weight lattice of a Cartan datum `C` is a module of the quantum group
of the root lattice with the same operators `E i` and `F i`, on which the torus acts by the weights.
`Canon.WeightRepresentation.IsRMatrixBraiding` describes the braiding of two of them by the series
of the universal R-matrix, `QuantumGroup.IsRMatrixBraiding` by the values that determine it. In
finite type they are the same.

## Main definitions and results

* `Published3.Links.RMatrixBraiding.action`: the action of the quantum group.
* `Published3.Links.RMatrixBraiding.isRMatrixBraiding_iff`: the two braidings agree.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace Published3.Links.RMatrixBraiding

open QuantumGroup

variable {ι : Type*} {C : CartanDatum ι} {k : Type u} [Field k] {q : kˣ}

/-- The simple roots in the coordinates of the weight lattice. -/
theorem weight_weightLattice_root (i : ι) :
    C.weight (C.toOther.weightLattice.root i) = (RootDatum.rootLattice C).pairing i :=
  (LatticeDatum.rootLattice_pairing C i).symm

/-- The two quantum Serre elements agree. -/
theorem quantumSerre_eq {A : Type*} [Ring A] [Algebra k A] (x : ι → A) (i j : ι) :
    C.toOther.quantumSerre q x i j = qSerre k (q ^ C.d i) (C.serreExp i j) (x i) (x j) := by
  simp [Canon.CartanDatum.quantumSerre, qSerre, CartanDatum.serreExp, otherQBinom_eq]

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
  (V W : Canon.WeightRepresentation C.toOther.weightLattice q)

/-- The quantum group acts on a weight representation, its torus by the weights. -/
def action : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V.space :=
  Uq.lift V.E V.F (fun γ => V.weightScalar fun μ => ((q ^ C.weight μ γ : kˣ) : k))
    (V.ext_weight fun μ v hv => by simp [V.weightScalar_apply _ hv])
    (fun γ δ => V.ext_weight fun μ v hv => by
      simp [V.weightScalar_apply _ hv, smul_smul, zpow_add₀, mul_comm])
    (fun γ i => V.ext_weight fun μ v hv => by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, V.weightScalar_apply _ hv,
        V.weightScalar_apply _ (V.E_mem i μ v hv), map_smul, smul_smul, ← Units.val_mul,
        ← zpow_add, CartanDatum.weight_add, weight_weightLattice_root, AddMonoidHom.add_apply,
        add_comm])
    (fun γ i => V.ext_weight fun μ v hv => by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, V.weightScalar_apply _ hv,
        V.weightScalar_apply _ (V.F_mem i μ v hv), map_smul, smul_smul, ← Units.val_mul,
        ← zpow_add, CartanDatum.weight_sub, weight_weightLattice_root, AddMonoidHom.sub_apply,
        neg_add_eq_sub])
    (fun i => V.ext_weight fun μ v hv => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, V.E_F_self i μ v hv,
        LinearMap.smul_apply, V.weightScalar_apply _ hv, ← sub_smul, smul_smul]
      congr 1
      rw [map_neg, LatticeDatum.weight_rootLattice_root, otherQInt_eq, eq_comm,
        inv_mul_eq_iff_eq_mul₀ (Bridge.ComplexDeformation.pow_d_sub_inv_ne_zero hq i)]
      erw [sub_inv_mul_qInt]
      simp [Canon.CartanDatum.weightLattice, zpow_mul])
    V.E_F_ne (fun i j hij => (quantumSerre_eq V.E i j).symm.trans (V.serre_E i j hij))
    (fun i j hij => (quantumSerre_eq V.F i j).symm.trans (V.serre_F i j hij))

/-- The raising operators. -/
@[simp]
theorem action_E (i : ι) : action hq V (Uq.E k q (RootDatum.rootLattice C) i) = V.E i :=
  Uq.lift_E ..

/-- The lowering operators. -/
@[simp]
theorem action_F (i : ι) : action hq V (Uq.F k q (RootDatum.rootLattice C) i) = V.F i :=
  Uq.lift_F ..

/-- The torus. -/
theorem action_K (γ : ι →₀ ℤ) {μ : ι → ℤ} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    action hq V (Uq.K k q (RootDatum.rootLattice C) γ) v = ((q ^ C.weight μ γ : kˣ) : k) • v := by
  rw [action, Uq.lift_K, V.weightScalar_apply _ hv]

/-- The operators `K i`. -/
@[simp]
theorem action_K_single (i : ι) :
    action hq V (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) = V.K i :=
  V.ext_weight fun μ v hv => by
    rw [action_K hq V _ hv, V.K_apply i hv, CartanDatum.weight_single, one_mul, zpow_mul,
      zpow_natCast]
    rfl

/-- The operators `K i⁻¹`. -/
@[simp]
theorem action_K_neg_single (i : ι) :
    action hq V (Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1)) = V.Kinv i :=
  V.ext_weight fun μ v hv => by
    rw [action_K hq V _ hv, V.Kinv_apply i hv, map_neg, CartanDatum.weight_single, one_mul,
      zpow_neg, zpow_mul, zpow_natCast]
    rfl

/-- The quantum group acts on a tensor product through its coproduct. -/
theorem action_tensor :
    action hq (V.tensor W) = Hopf.tensorRep (action hq V) (action hq W) := by
  refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_
  · rw [action_E]
    refine TensorProduct.ext' fun v w => ?_
    simp [Hopf.tensorRep, Uq.comul_apply, Uq.comul_E, Module.endTensorEndAlgHom_apply]
    rfl
  · rw [action_F]
    refine TensorProduct.ext' fun v w => ?_
    simp [Hopf.tensorRep, Uq.comul_apply, Uq.comul_F, Module.endTensorEndAlgHom_apply]
    rfl
  · refine V.ext_tensor W fun μ ν v hv w hw => ?_
    refine (action_K hq (V.tensor W) γ (V.tmul_mem_tensorWeightSpace W hv hw)).trans ?_
    simp only [Hopf.tensorRep, AlgHom.comp_apply, Uq.comul_apply, Bialgebra.comulAlgHom_apply,
      Uq.comul_K, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, action_K hq V γ hv, action_K hq W γ hw,
      CartanDatum.weight_add, AddMonoidHom.add_apply, zpow_add, Units.val_mul]
    exact (TensorProduct.smul_tmul_smul _ _ v w).symm

variable {V W} in
/-- Morphisms of weight representations commute with the quantum group. -/
theorem comp_action (f : V ⟶ W) (a : Uq k q (RootDatum.rootLattice C)) :
    f.toLinearMap ∘ₗ action hq V a = action hq W a ∘ₗ f.toLinearMap := by
  induction a using Uq.induction_on with
  | algebraMap r => ext; simp [Algebra.algebraMap_eq_smul_one]
  | E i => exact LinearMap.ext fun v => by simpa using f.comm_E i v
  | F i => exact LinearMap.ext fun v => by simpa using f.comm_F i v
  | K γ =>
    exact V.ext_weight fun μ v hv => by
      simp [action_K hq V γ hv, action_K hq W γ (f.map_mem μ v hv)]
  | add a b ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]

variable {V W} in
include hq in
/-- On a vector on which only the powers of one `E i` act, a series map is the sum over them of
the quantum exponential. -/
theorem apply_tmul_pow {κ : (ι → ℤ) → (ι → ℤ) → kˣ} {θ : List ι → List ι →₀ k}
    (hθ : Canon.WeightRepresentation.IsStandardSeries C.toOther.weightLattice q κ θ)
    {f : V.tensor W ⟶ W.tensor V} (hf : Canon.WeightRepresentation.IsSeriesMap κ θ f) {i : ι}
    {x y : ι → ℤ} {v : V.space} {w : W.space} {N : ℕ} (hv : v ∈ V.weightSpace x)
    (hEj : ∀ j, j ≠ i → ∀ n : ℕ, V.E j ((V.E i ^ n) v) = 0) (hN : (V.E i ^ N) v = 0)
    (hw : w ∈ W.weightSpace y) :
    f.toLinearMap (v ⊗ₜ[k] w) = TensorProduct.comm k V.space W.space (∑ n ∈ Finset.range N,
      (((q ^ C.d i : kˣ) : k) ^ (n * (n - 1) / 2) *
          (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ)) ^ n / qFactorial (q ^ C.d i) n *
        (κ (x + (n : ℤ) • fun j => C.cartan j i) (y - (n : ℤ) • fun j => C.cartan j i) : k)) •
        (V.E i ^ n) v ⊗ₜ[k] (W.F i ^ n) w) := by
  classical
  have hrepl : ∀ (U : Canon.WeightRepresentation C.toOther.weightLattice q) (n : ℕ),
      U.monomialE (List.replicate n i) = U.E i ^ n ∧
      U.monomialF (List.replicate n i) = U.F i ^ n := fun U n => by
    simp [Canon.WeightRepresentation.monomialE, Canon.WeightRepresentation.monomialF]
  -- only the powers of `E i` survive on `v`
  have honly : ∀ a : List ι, V.monomialE a v ≠ 0 → ∃ n, n < N ∧ a = List.replicate n i := by
    intro a
    induction a with
    | nil =>
      intro h0
      refine ⟨0, Nat.pos_of_ne_zero fun hN0 => h0 ?_, rfl⟩
      subst hN0
      simpa [Canon.WeightRepresentation.monomialE] using hN
    | cons j a ih =>
      intro h0
      have hcons : V.monomialE (j :: a) v = V.E j (V.monomialE a v) := by
        simp [Canon.WeightRepresentation.monomialE]
      rw [hcons] at h0
      obtain ⟨n, hn, rfl⟩ := ih fun h1 => h0 (by rw [h1, map_zero])
      rw [(hrepl V n).1] at h0
      obtain rfl : j = i := by_contra fun hj => h0 (hEj j hj n)
      refine ⟨n + 1, ?_, rfl⟩
      by_contra hlt
      obtain rfl : N = n + 1 := by omega
      rw [← Module.End.mul_apply, ← pow_succ', hN] at h0
      exact h0 rfl
  rw [hf.apply_eq hv hw (t := (Finset.range N).image fun n => List.replicate n i)
      fun a ha => by_contra fun h0 => by
        obtain ⟨n, hn, rfl⟩ := honly a h0
        exact ha (Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)),
    Finset.sum_image fun a _ d _ hr => by simpa using congrArg List.length hr, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(hrepl V n).1]
  by_cases h0 : (V.E i ^ n) v = 0
  · simp [h0]
  have hθn := hθ.2.2.2 i n ⟨V, fun hz => h0 (by rw [hz, LinearMap.zero_apply])⟩
  rw [otherQFactorial_eq] at hθn
  have hne : qFactorial (q ^ C.d i) n ≠ 0 := fun hz => by
    rw [CartanDatum.toOther_d, hz, zero_mul] at hθn
    exact mul_ne_zero (Units.ne_zero _)
      (pow_ne_zero n (Bridge.ComplexDeformation.pow_d_sub_inv_ne_zero hq i)) hθn.symm
  rw [Finsupp.sum, Finset.sum_subset (s₂ := {List.replicate n i}) (fun b hb => by
    rw [Finset.mem_singleton]
    exact List.perm_replicate.1 (hθ.2.1 _ b hb).symm) (fun b _ hb => by
      simp [Finsupp.notMem_support_iff.1 hb]), Finset.sum_singleton, (hrepl W n).2,
    List.map_replicate, List.sum_replicate, LinearEquiv.map_smul, TensorProduct.comm_tmul,
    ← natCast_zsmul, ← Units.val_pow_eq_pow_val]
  rw [CartanDatum.toOther_d] at hθn
  rw [← hθn, mul_div_cancel_left₀ _ hne]
  rfl

section Module

variable {V W}
variable [Module (Uq k q (RootDatum.rootLattice C)) V.space]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V.space]
  [Module (Uq k q (RootDatum.rootLattice C)) W.space]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W.space]
  (hV : IsRMatrixBraiding.action k q (RootDatum.rootLattice C) V.space = action hq V)
  (hW : IsRMatrixBraiding.action k q (RootDatum.rootLattice C) W.space = action hq W)

include hV

omit [Module (Uq k q (RootDatum.rootLattice C)) W.space]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) W.space] in
/-- The quantum group acts by the operators of the weight representation. -/
theorem smul_eq (a : Uq k q (RootDatum.rootLattice C)) (v : V.space) :
    a • v = action hq V a v := by
  rw [← hV]
  rfl

/-- The weight spaces of the module are those of the weight representation. -/
theorem mem_weightSpace {μ : ι → ℤ} {v : V.space} :
    v ∈ weightSpace q (RootDatum.rootLattice C) V.space (C.weight μ) ↔ v ∈ V.weightSpace μ := by
  have h : ∀ ν, V.weightSpace ν ≤
      weightSpace q (RootDatum.rootLattice C) V.space (C.weight ν) := fun ν x hx γ => by
    rw [smul_eq hq hV, action_K hq V γ hx]
  refine ⟨fun hv => ?_, fun hv => h μ hv⟩
  have hi := (iSupIndep_weightSpace (R := RootDatum.rootLattice C) (V := V.space) hq).comp
    (f := fun μ : ι → ℤ => C.weight μ) C.weight_injective
  have hv' : v ∈ V.weightSpace μ ⊔ ⨆ (ν) (_ : ν ≠ μ), V.weightSpace ν := by
    rw [← iSup_split_single, V.iSup_weightSpace]
    trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv'
  have hy' : y ∈ weightSpace q (RootDatum.rootLattice C) V.space (C.weight μ) := by
    simpa using Submodule.sub_mem _ hv (h μ hx)
  have : y = 0 := Submodule.disjoint_def.1 (hi μ) y hy'
    (iSup₂_mono (fun ν _ => h ν) hy)
  rwa [this, add_zero]

/-- In finite type the module is generated by the weight vectors that every `E i` kills. -/
theorem span_singular_eq_top [Finite ι] (hC : C.toOther.IsFiniteType) :
    Submodule.span (Uq k q (RootDatum.rootLattice C))
      {v : V.space | (∃ x : ι → ℤ, v ∈ weightSpace q (RootDatum.rootLattice C) V.space
        (C.weight x)) ∧ ∀ i, Uq.E k q (RootDatum.rootLattice C) i • v = 0} = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  refine Canon.lowerSpan_le (U := (Submodule.span (Uq k q (RootDatum.rootLattice C))
      {v : V.space | (∃ x : ι → ℤ, v ∈ weightSpace q (RootDatum.rootLattice C) V.space
        (C.weight x)) ∧ ∀ i, Uq.E k q (RootDatum.rootLattice C) i • v = 0}).restrictScalars k)
      (fun w hw => ?_) (fun i w hw => ?_)
    ((V.isSingularlyGenerated_of_generic hC fun n hn => hq n hn.ne').eq_top.ge
      (Submodule.mem_top (x := v)))
  · obtain ⟨μ, -, hw⟩ := hw
    obtain ⟨hw, hE⟩ := Canon.WeightRepresentation.mem_singular.1 hw
    exact Submodule.subset_span ⟨⟨μ, (mem_weightSpace hq hV).2 hw⟩, fun i => by
      rw [smul_eq hq hV, action_E, hE]⟩
  · have := Submodule.smul_mem _ (Uq.F k q (RootDatum.rootLattice C) i)
      ((Submodule.restrictScalars_mem k _ _).1 hw)
    rwa [smul_eq hq hV, action_F] at this

end Module

section Braiding

variable [Fintype ι] [DecidableEq ι] {s : kˣ}
  {V W : Canon.WeightRepresentation C.toOther.weightLattice (s ^ C.index)}
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V.space]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V.space]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W.space]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W.space]

/-- If `s` is no root of unity, neither is `s ^ D`. -/
theorem zpow_index_pow_ne_one (hC : C.IsFiniteType) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (n : ℕ)
    (hn : n ≠ 0) : (s ^ C.index) ^ n ≠ 1 := fun h => by
  refine hs (C.index.natAbs * n) (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (C.index_ne_zero hC)) hn) ?_
  rw [← zpow_natCast, Nat.cast_mul, Int.natAbs_of_nonneg (C.index_pos hC).le, zpow_mul,
    zpow_natCast]
  exact h

/-- A braiding of weight representations by the R-matrix is one of the modules. -/
theorem isRMatrixBraiding_toLinearMap (hC : C.IsFiniteType) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hV : IsRMatrixBraiding.action k _ (RootDatum.rootLattice C) V.space = action hq V)
    (hW : IsRMatrixBraiding.action k _ (RootDatum.rootLattice C) W.space = action hq W)
    {f : V.tensor W ⟶ W.tensor V} (hf : Canon.WeightRepresentation.IsRMatrixBraiding
      (fun μ ν => s ^ C.scaledWeightForm μ ν) f) :
    QuantumGroup.IsRMatrixBraiding C s f.toLinearMap := by
  obtain ⟨θ, hθ, hser⟩ := hf.exists_series
  have hpow : ∀ (i : ι) (n : ℕ) (v : V.space),
      Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v = (V.E i ^ n) v := fun i n v => by
    rw [smul_eq hq hV, map_pow, action_E]
  have hpowF : ∀ (i : ι) (n : ℕ) (w : W.space),
      Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • w = (W.F i ^ n) w := fun i n w => by
    rw [smul_eq hq hW, map_pow, action_F]
  refine ⟨C.index_ne_zero hC, hs, span_singular_eq_top hq hV (C.isFiniteType_toOther hC), ?_,
    fun a => ?_, fun x y v w hv hE hw => ?_, fun i x y v w N hv hE hN hw => ?_⟩
  · exact eq_top_iff.2 (W.iSup_weightSpace.ge.trans
      (iSup_mono fun μ w hw => (mem_weightSpace hq hW).2 hw))
  · rw [hV, hW, ← action_tensor, ← action_tensor]
    exact comp_action hq f a
  · exact hser.apply_singular hθ.1 ((mem_weightSpace hq hV).1 hv)
      (fun i => by rw [← action_E hq, ← smul_eq hq hV, hE]) ((mem_weightSpace hq hW).1 hw)
  · simp only [hpow, hpowF] at hE hN ⊢
    exact apply_tmul_pow hq hθ hser ((mem_weightSpace hq hV).1 hv)
      (fun j hj n => by rw [← action_E hq, ← smul_eq hq hV, hE j hj n]) hN
      ((mem_weightSpace hq hW).1 hw)

omit [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V.space]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V.space]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W.space]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W.space] in
/-- In characteristic zero two weight representations have a braiding of the R-matrix. -/
theorem exists_isRMatrixBraiding [CharZero k] (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    ∃ f : V.tensor W ⟶ W.tensor V, Canon.WeightRepresentation.IsRMatrixBraiding
      (fun μ ν => s ^ C.scaledWeightForm μ ν) f := by
  have hq := zpow_index_pow_ne_one hC hs
  have hgeom : ∀ n : ℕ, IsUnit (∑ j ∈ Finset.range (n + 1), ((s ^ C.index : kˣ) : k) ^ j) := by
    refine fun n => isUnit_iff_ne_zero.2 fun h => hq (n + 1) n.succ_ne_zero (Units.ext ?_)
    have := geom_sum_mul (((s ^ C.index : kˣ) : k)) (n + 1)
    rw [h, zero_mul, eq_comm, sub_eq_zero] at this
    simpa using this
  obtain ⟨b, hb⟩ := Canon.WeightRepresentation.exists_braidedCategory_of_isUnit_geom
    (R := C.toOther.weightLattice) (κ := fun μ ν => s ^ C.scaledWeightForm μ ν)
    (fun μ μ' ν => by rw [C.scaledWeightForm_add_left, zpow_add])
    (fun μ ν => by rw [C.scaledWeightForm_comm])
    (fun i μ => by
      rw [show C.toOther.weightLattice.root i = C.simpleRoot i from rfl,
        C.scaledWeightForm_simpleRoot_left, zpow_mul, zpow_mul, zpow_natCast]
      rfl)
    (C.isFiniteType_toOther hC) (fun n hn => hq n hn.ne') hgeom
  exact ⟨_, hb V W⟩

end Braiding

/-- The space of a weight representation is a module of the quantum group. -/
@[instance_reducible]
def module : Module (Uq k q (RootDatum.rootLattice C)) V.space :=
  Module.compHom V.space (action hq V).toRingHom

/-- The scalars act through the quantum group. -/
theorem isScalarTower :
    letI := module hq V
    IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V.space :=
  letI := module hq V
  ⟨fun r a v => LinearMap.congr_fun (map_smul (action hq V) r a) v⟩

/-- **Braidings of the universal R-matrix.** Let `C` be of finite type and `s` no root of unity of
a field of characteristic zero. The braiding of two weight representations of the weight lattice
of `C` at `q = s ^ D`, with the Cartan part `q ^ (μ, ν) = s ^ (D (μ, ν))`, is that of the modules
of the quantum group on their spaces. -/
theorem isRMatrixBraiding_iff [Fintype ι] [DecidableEq ι] [CharZero k] {s : kˣ}
    (hC : C.IsFiniteType) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (V W : Canon.WeightRepresentation C.toOther.weightLattice (s ^ C.index))
    (c : V.space ⊗[k] W.space →ₗ[k] W.space ⊗[k] V.space) :
    letI := module (zpow_index_pow_ne_one hC hs) V
    letI := module (zpow_index_pow_ne_one hC hs) W
    haveI := isScalarTower (zpow_index_pow_ne_one hC hs) V
    haveI := isScalarTower (zpow_index_pow_ne_one hC hs) W
    QuantumGroup.IsRMatrixBraiding C s c ↔
      ∃ f : V.tensor W ⟶ W.tensor V, f.toLinearMap = c ∧
        Canon.WeightRepresentation.IsRMatrixBraiding (fun μ ν => s ^ C.scaledWeightForm μ ν) f := by
  have hq := zpow_index_pow_ne_one hC hs
  let := module hq V
  let := module hq W
  have := isScalarTower hq V
  have := isScalarTower hq W
  constructor
  · intro hc
    obtain ⟨f, hf⟩ := exists_isRMatrixBraiding (V := V) (W := W) hC hs
    exact ⟨f, Export.RMatrixUnique.eq_of_isRMatrixBraiding
      (isRMatrixBraiding_toLinearMap hC hs hq rfl rfl hf) hc, hf⟩
  · rintro ⟨f, rfl, hf⟩
    exact isRMatrixBraiding_toLinearMap hC hs hq rfl rfl hf

end Published3.Links.RMatrixBraiding
