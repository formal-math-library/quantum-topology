/-
The coproduct of a universal K-matrix.
-/
import Canon.QuantumGroup.UniversalKMatrix
import Canon.Lemmas.QuantumGroup.KMatrix.Braid
import Canon.Lemmas.QuantumGroup.KMatrix.CoidealSpan
import Canon.Lemmas.QuantumGroup.KMatrix.DiagramBraid
import Canon.Lemmas.QuantumGroup.KMatrix.Reflection
import Canon.Lemmas.QuantumGroup.KMatrix.Sl2Coproduct
import Canon.Lemmas.QuantumGroup.KMatrix.Xi
import Canon.Lemmas.RootSystem.Relabel
import Canon.Lemmas.RootSystem.WeylCharacterValue

/-!
# `Δ K = (K ⊗ 1) R^φ₂₁ (1 ⊗ K) R`

Both `Δ K R⁻¹` and `(K ⊗ 1) R^φ₂₁ (1 ⊗ K)` turn `Δh(b)` into `(φ ⊗ φ) Δ(b)` for `b` in
`B_{c,s}`, so the vectors `n` with equal values on every `m ⊗ n` are stable under `B_{c,s}`.
They contain `T₀ T v` for every highest weight vector `v`, and `K` carries them to a subspace
stable under `φ(B_{c,s})` that contains these `v`, hence to everything.

## Main results

* `QuantumGroup.OIntRep.kMatrix_comul_eq`: the coproduct formula.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]

namespace CartanDatum

omit [DecidableEq I] in
/-- `w_X` commutes with `τ` on the weights. -/
theorem IsFormAdmissiblePair.weightWord_comp {X : Set I} {τ : Equiv.Perm I} {w : List I}
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) (x : I → ℤ) :
    C.weightWord w (x ∘ τ) = C.weightWord w x ∘ τ := by
  refine C.weight_injective (AddMonoidHom.ext fun μ => ?_)
  rw [hadm.isFormAutomorphism.weight_comp, weightWord, weightWord,
    weight_foldr_simpleReflection, weight_foldr_simpleReflection,
    hadm.isFormAutomorphism.weight_comp, ← hw.wordProd_eq hw.reverse,
    hadm.wordProd_mapDomain hw]

/-- A diagram automorphism preserves the invariant form. -/
theorem IsFormAutomorphism.scaledWeightForm_comp_comp {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) (x y : I → ℤ) :
    C.scaledWeightForm (x ∘ σ) (y ∘ σ) = C.scaledWeightForm x y :=
  (⟨fun a b => (hσ.cartan_apply a b).symm, fun a => (hσ.d_apply a).symm⟩ :
    IsRelabelled C C σ).scaledWeightForm_comp x y

/-- The exponents on the two sides of the coproduct formula. -/
theorem scaledWeightForm_comp_weightWord {X : Set I} {τ τ₀ : Equiv.Perm I} {w : List I}
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (hτ₀ : C.IsFormAutomorphism τ₀) (x y : I → ℤ) :
    C.scaledWeightForm (y ∘ τ₀.trans τ) (C.weightWord w x ∘ τ₀) =
      -C.scaledWeightForm (C.satakeThetaWeight τ w x) y := by
  have hττ : τ.symm = τ := Equiv.ext fun i => (Equiv.symm_apply_eq τ).2 (hadm.involutive i).symm
  rw [Equiv.coe_trans, ← Function.comp_assoc, hτ₀.scaledWeightForm_comp_comp,
    satakeThetaWeight, hττ, hadm.weightWord_comp hw, scaledWeightForm_neg_left, neg_neg,
    scaledWeightForm_comm, ← hadm.isFormAutomorphism.scaledWeightForm_comp_comp
      (C.weightWord w x ∘ τ), Function.comp_assoc, hadm.involutive.comp_self, Function.comp_id]

end CartanDatum

omit [Fintype I] [DecidableEq I] in
/-- A diagram automorphism commutes with the comultiplication. -/
theorem Uq.comulOp_diagramHom_apply {q : kˣ} {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) (u : Uq k q (RootDatum.rootLattice C)) :
    comulOp k q (RootDatum.rootLattice C) (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply u)
        =
      Algebra.TensorProduct.map (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply) (diagramHom
          k q σ hσ.toIsDiagramAutomorphism hσ.d_apply)
        (comulOp k q (RootDatum.rootLattice C) u) := by
  refine DFunLike.congr_fun (hom_ext (f := (comulOp k q _).comp (diagramHom k q σ
      hσ.toIsDiagramAutomorphism hσ.d_apply))
    (g := (Algebra.TensorProduct.map (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply)
        (diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply)).comp
      (comulOp k q _)) (fun i => ?_) (fun i => ?_) fun μ => ?_) u <;>
    simp [diagramHom, ← Finsupp.single_neg]

namespace OIntRep

variable {q : kˣ} [CharZero k] [Fact C.IsFiniteType]

omit [DecidableEq I] [CharZero k] in
/-- `φ u` on a tensor product is `u` on the tensor product of the twists. -/
theorem tensorRho_twist [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (M N : OIntRep C q) {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) (u : Uq k q (RootDatum.rootLattice C)) :
    tensorRho (M.twist (hσ.equiv k _)).ρ (N.twist (hσ.equiv k _)).ρ u =
      tensorRho M.ρ N.ρ (Uq.diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply u) := by
  classical
  rw [tensorRho_apply, tensorRho_apply, Uq.comulOp_diagramHom_apply hσ]
  induction Uq.comulOp k q (RootDatum.rootLattice C) u using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]; rfl
  | tmul a b => rfl

omit [DecidableEq I] [CharZero k] in
/-- An operator with `K b = φ(b) K` on a right coideal subalgebra, on the first factor of a
tensor product. -/
theorem rTensor_tensorRho [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (M N : OIntRep C q) {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) {B : Subalgebra k (Uq k q (RootDatum.rootLattice C))}
    (hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k q (RootDatum.rootLattice C)) B)
    {f : Module.End k M.V} (hf : ∀ b ∈ B, f * M.ρ b =
        M.ρ (Uq.diagramHom k q σ hσ.toIsDiagramAutomorphism hσ.d_apply b) * f)
    {b : Uq k q (RootDatum.rootLattice C)} (hb : b ∈ B) (t : M.V ⊗[k] N.V) :
    f.rTensor N.V (tensorRho M.ρ N.ρ b t) =
      tensorRho (M.twist (hσ.equiv k _)).ρ N.ρ b (f.rTensor N.V t) := by
  have h : Uq.comulOp k q (RootDatum.rootLattice C) b ∈
      (Algebra.TensorProduct.map B.val
        (AlgHom.id k (Uq k q (RootDatum.rootLattice C)))).range := hB b hb
  obtain ⟨z, hz⟩ := h
  rw [tensorRho_apply, tensorRho_apply, ← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]; rfl
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']; rfl
  | tmul x y =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact (map_zero _).symm
    | add t t' ht ht' => simp only [map_add, ht, ht']; exact (map_add _ _ _).symm
    | tmul m n => exact congrArg (· ⊗ₜ[k] N.ρ y n) (LinearMap.congr_fun (hf x.1 x.2) m)

variable {s : kˣ} [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {R : completionTwo C (s ^ C.index)} {X : Set I} {τ τ₀ : Equiv.Perm I} {w w₀ : List I}
  {σ' : RatFunc ℚ →+* k}

omit [CharZero k] in
/-- A highest weight vector of the twist is one of the module. -/
theorem highest_of_twist (N : OIntRep C (s ^ C.index)) {σ : Equiv.Perm I}
    (hσ : C.IsFormAutomorphism σ) {x : I → ℤ} {v : N.V}
    (hv : v ∈ (N.twist (hσ.equiv k _)).weightPiece x)
    (hE : ∀ i, (N.twist (hσ.equiv k _)).ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0) :
    v ∈ N.weightPiece (x ∘ σ.symm) ∧ ∀ i, N.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0 := by
  refine ⟨mem_weightPiece.2 fun μ => ?_, fun i => ?_⟩
  · have h := mem_weightPiece.1 hv (μ.mapDomain σ.symm)
    change N.ρ (Uq.diagramHom k _ σ hσ.toIsDiagramAutomorphism hσ.d_apply _) v = _ at h
    have hx : (x ∘ σ.symm) ∘ σ = x := by
      rw [Function.comp_assoc, σ.symm_comp_self, Function.comp_id]
    rw [Uq.diagramHom_K, ← mapDomain_comp, σ.self_comp_symm, mapDomain_id,
      ← hx, hσ.weight_comp, ← mapDomain_comp, σ.self_comp_symm, mapDomain_id] at h
    exact h
  · have h := hE (σ.symm i)
    change N.ρ (Uq.diagramHom k _ σ hσ.toIsDiagramAutomorphism hσ.d_apply _) v = 0 at h
    rwa [Uq.diagramHom_E, Equiv.apply_symm_apply] at h

/-- `(K ⊗ 1) R^φ₂₁ (1 ⊗ K)` turns `Δh b` into `(φ ⊗ φ) Δ b` on a right coideal subalgebra. -/
theorem rTensor_flipTwo_lTensor_tensorRep (hR : IsBasicRMatrix R) {φ : Equiv.Perm I}
    (hφ : C.IsFormAutomorphism φ)
    {B : Subalgebra k (Uq k (s ^ C.index) (RootDatum.rootLattice C))}
    (hB : @Bialgebra.IsRightCoideal k _ _ _
      (Uq.bialgebraCop k (s ^ C.index) (RootDatum.rootLattice C)) B)
    {K : completion C (s ^ C.index)}
    (hf : ∀ (P : OIntRep C (s ^ C.index)), ∀ b ∈ B,
      K.1 P * P.ρ b = P.ρ (Uq.diagramHom k (s ^ C.index) φ hφ.toIsDiagramAutomorphism hφ.d_apply b)
          * K.1 P)
    (M N : OIntRep C (s ^ C.index)) {b : Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (hb : b ∈ B) (z : M.V ⊗[k] N.V) :
    ((K.1 M).rTensor N.V * flipTwo (twistTwo (hφ.equiv k _) R.1) M N * (K.1 N).lTensor M.V)
        (Hopf.tensorRep M.ρ N.ρ b z) =
      tensorRho M.ρ N.ρ (Uq.diagramHom k (s ^ C.index) φ hφ.toIsDiagramAutomorphism hφ.d_apply b)
        (((K.1 M).rTensor N.V * flipTwo (twistTwo (hφ.equiv k _) R.1) M N *
            (K.1 N).lTensor M.V) z) := by
  obtain ⟨-, hRΔ⟩ := hR
  have hQz : ∀ z, ((K.1 M).rTensor N.V * flipTwo (twistTwo (hφ.equiv k _) R.1) M N *
      (K.1 N).lTensor M.V) z = (K.1 M).rTensor N.V (TensorProduct.comm k N.V M.V
        (R.1 (N.twist (hφ.equiv k _)) M (TensorProduct.comm k M.V N.V ((K.1 N).lTensor M.V z)))) :=
    fun z => rfl
  rw [← tensorRho_twist M N hφ b, hQz, hQz, ← comm_comp_rTensor, ← comm_comp_rTensor,
    TensorProduct.comm_comm, TensorProduct.comm_comm]
  have h1 : TensorProduct.comm k M.V N.V (Hopf.tensorRep M.ρ N.ρ b z) =
      tensorRho N.ρ M.ρ b (TensorProduct.comm k M.V N.V z) :=
    LinearMap.congr_fun (comm_comp_tensorRep M N b) z
  rw [h1, rTensor_tensorRho N M hφ hB (hf N) hb]
  have h2 : ∀ z, TensorProduct.comm k N.V M.V (Hopf.tensorRep (N.twist (hφ.equiv k _)).ρ M.ρ b z) =
      tensorRho M.ρ (N.twist (hφ.equiv k _)).ρ b (TensorProduct.comm k N.V M.V z) := fun z =>
    LinearMap.congr_fun (comm_comp_tensorRep (N.twist (hφ.equiv k _)) M b) z
  exact (congrArg _ ((congrArg _ (LinearMap.congr_fun (hRΔ (N.twist (hφ.equiv k _)) M b) _)).trans
    (h2 _))).trans (rTensor_tensorRho M (N.twist (hφ.equiv k _)) hφ hB (hf M) hb _)

omit [CharZero k] in
/-- A subspace stable under `B_{c,s}` whose image under an injective operator `K` with
`K b = φ(b) K` contains the highest weight vectors is the whole space. -/
theorem eq_top_of_map_highest_mem (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hσ' : σ' RatFunc.X = ((s ^ C.index : kˣ) : k)) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) {c t : {i // i ∉ X} → k} {φ : Equiv.Perm I}
    (hφ : C.IsFormAutomorphism φ) (N : OIntRep C (s ^ C.index))
    {f : Module.End k N.V} (hinj : Function.Injective f)
    (hf : ∀ b ∈ Uq.wordSubalgebra k (s ^ C.index) C X τ w c t,
      f * N.ρ b = N.ρ (Uq.diagramHom k (s ^ C.index) φ hφ.toIsDiagramAutomorphism hφ.d_apply b) * f)
    {S : Submodule k N.V}
    (hS : ∀ b ∈ Uq.wordSubalgebra k (s ^ C.index) C X τ w c t, ∀ n ∈ S, N.ρ b n ∈ S)
    (hh : ∀ x, ∀ v ∈ (N.twist (hφ.equiv k _)).weightPiece x,
      (∀ i, (N.twist (hφ.equiv k _)).ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0) →
          v ∈ S.map f) :
    S = ⊤ := by
  suffices htop : S.map f = ⊤ from eq_top_iff.2 fun n _ => by
    obtain ⟨n', hn', he⟩ : f n ∈ S.map f := htop ▸ Submodule.mem_top
    exact hinj he ▸ hn'
  refine eq_top_of_highest_mem_of_stable h2 hC (N.twist (hφ.equiv k _)) hh
    (G := Uq.coidealGen k (s ^ C.index) C X τ w c t) (fun i => ?_) fun i v hv => ?_
  · by_cases hi : i ∈ X
    · rw [Uq.coidealGen_of_mem hi, sub_self]
      exact zero_mem _
    · rw [Uq.coidealGen_of_notMem hi, add_assoc, add_sub_cancel_left]
      have hKm : Uq.K k (s ^ C.index) (RootDatum.rootLattice C) (single i (-1)) ∈
          Uq.borelPart k (s ^ C.index) C := Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)
      exact add_mem (Subalgebra.smul_mem _ (mul_mem
          (Uq.braidImageE_mem_borelPart hσ' hC hw fun h => hi ((hadm.apply_mem_iff i).1 h))
          hKm) _) (Subalgebra.smul_mem _ hKm _)
  · obtain ⟨n, hn, rfl⟩ := hv
    have hb : Uq.coidealGen k (s ^ C.index) C X τ w c t i ∈
        Uq.wordSubalgebra k (s ^ C.index) C X τ w c t := by
      by_cases hi : i ∈ X
      · rw [Uq.coidealGen_of_mem hi]
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, hi, Or.inr (Or.inl rfl)⟩))
      · rw [Uq.coidealGen_of_notMem hi]
        exact Algebra.subset_adjoin (Or.inr ⟨⟨i, hi⟩, rfl⟩)
    exact ⟨_, hS _ hb n hn, LinearMap.congr_fun (hf _ hb) n⟩

omit [CharZero k] in
/-- The diagonal element `Υ ξ T⁻¹ T₀⁻¹` on the image of a weight vector under `T₀ T`. -/
theorem kMatrix_apply_wordOp {Υ K : completion C (s ^ C.index)} {ξ : (I → ℤ) → kˣ}
    (hK : ∀ M, K.1 M = Υ.1 M * diag M (fun x => (ξ x : k)) * Ring.inverse (wordOp M w) *
      Ring.inverse (wordOp M w₀))
    (A : OIntRep C (s ^ C.index)) [FiniteDimensional k A.V] {x : I → ℤ} {a : A.V}
    (ha : a ∈ A.weightPiece x) :
    K.1 A (wordOp A w₀ (wordOp A w a)) = (ξ x : k) • Υ.1 A a := by
  rw [hK]
  simp only [Module.End.mul_apply]
  rw [← Module.End.mul_apply (f := Ring.inverse (wordOp A w₀)),
    Ring.inverse_mul_cancel _ (isUnit_wordOp A w₀), Module.End.one_apply,
    ← Module.End.mul_apply (f := Ring.inverse (wordOp A w)),
    Ring.inverse_mul_cancel _ (isUnit_wordOp A w), Module.End.one_apply, diag_apply _ ha,
    map_smul]

/-- `Δ K R⁻¹` on the image of `m ⊗ v`, `v` a highest weight vector. -/
theorem comul_apply_highest (hC : C.IsFiniteType) (hw : C.IsLongestWordIn X w)
    (hRT₀ : ∀ (M N : OIntRep C (s ^ C.index)) (a : M.V) (b : N.V),
      R.1 M N (wordOp (M.tensor N) w₀ (a ⊗ₜ[k] b)) =
        diagTwo M N (fun x y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k))
          (wordOp M w₀ a ⊗ₜ[k] wordOp N w₀ b))
    {Υ K : completion C (s ^ C.index)} {ξ : (I → ℤ) → kˣ}
    (hΥt : ∀ (M N : OIntRep C (s ^ C.index)) (m : M.V) (v : N.V),
      (∀ i, N.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0) →
        Υ.1 (M.tensor N) (m ⊗ₜ[k] v) = Υ.1 M m ⊗ₜ[k] v)
    (hK : ∀ M, K.1 M = Υ.1 M * diag M (fun x => (ξ x : k)) * Ring.inverse (wordOp M w) *
      Ring.inverse (wordOp M w₀))
    {M N : OIntRep C (s ^ C.index)} [FiniteDimensional k M.V] [FiniteDimensional k N.V]
    {x y : I → ℤ} {m : M.V} {v : N.V} (hm : m ∈ M.weightPiece x) (hv : v ∈ N.weightPiece y)
    (hE : ∀ i, N.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0)
    (he : Function.Bijective (R.1 M N)) :
    ((comul C (s ^ C.index) K).1 M N *
        (LinearEquiv.ofBijective (R.1 M N) he).symm.toLinearMap)
        (wordOp M w₀ (wordOp M w m) ⊗ₜ[k] wordOp N w₀ (wordOp N w v)) =
      (((s ^ C.scaledWeightForm x y * ξ (x + y) : kˣ)) : k) • (Υ.1 M m ⊗ₜ[k] v) := by
  have : FiniteDimensional k (M.tensor N).V :=
    inferInstanceAs (FiniteDimensional k (M.V ⊗[k] N.V))
  have hT : wordOp (M.tensor N) w (m ⊗ₜ[k] v) = wordOp M w m ⊗ₜ[k] wordOp N w v :=
    wordOp_tensor_tmul hC M N hv hw.2.1 (fun j _ => hE j) m
  have h1 : R.1 M N (wordOp (M.tensor N) w₀ (wordOp (M.tensor N) w (m ⊗ₜ[k] v))) =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
        (wordOp M w₀ (wordOp M w m) ⊗ₜ[k] wordOp N w₀ (wordOp N w v)) := by
    rw [hT, hRT₀, diagTwo_apply _ (wordOp_mem_weightPiece hC w₀ (wordOp_mem_weightPiece hC w hm))
        (wordOp_mem_weightPiece hC w₀ (wordOp_mem_weightPiece hC w hv)),
      C.scaledWeightForm_weightWord, C.scaledWeightForm_weightWord]
  have h2 : (LinearEquiv.ofBijective (R.1 M N) he).symm
        (wordOp M w₀ (wordOp M w m) ⊗ₜ[k] wordOp N w₀ (wordOp N w v)) =
      ((s ^ C.scaledWeightForm x y : kˣ) : k) •
        wordOp (M.tensor N) w₀ (wordOp (M.tensor N) w (m ⊗ₜ[k] v)) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (map_smul (R.1 M N) _ _).symm
    rw [h1, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]
  rw [Module.End.mul_apply, LinearEquiv.coe_coe, h2]
  refine (map_smul (K.1 (M.tensor N)) _ _).trans ?_
  refine (congrArg (((s ^ C.scaledWeightForm x y : kˣ) : k) • ·)
    ((kMatrix_apply_wordOp hK (M.tensor N) (tmul_mem_weightSpace hm hv)).trans
      (congrArg ((ξ (x + y) : k) • ·) (hΥt M N m v hE)))).trans ?_
  rw [Units.val_mul, ← smul_smul]
  rfl

/-- `(K ⊗ 1) R^φ₂₁ (1 ⊗ K)` on the same tensor. -/
theorem rTensor_flipTwo_lTensor_apply_highest (hC : C.IsFiniteType) (hR : IsBasicRMatrix R)
    {φ : Equiv.Perm I} (hφ : C.IsFormAutomorphism φ)
    {Υ K : completion C (s ^ C.index)} {ξ : (I → ℤ) → kˣ}
    (hK : ∀ M, K.1 M = Υ.1 M * diag M (fun x => (ξ x : k)) * Ring.inverse (wordOp M w) *
      Ring.inverse (wordOp M w₀))
    {M N : OIntRep C (s ^ C.index)} [FiniteDimensional k M.V]
    {x x' : I → ℤ} {m : M.V} {v n₀ : N.V} {r : kˣ}
    (hv : v ∈ (N.twist (hφ.equiv k _)).weightPiece x')
    (hE : ∀ i, (N.twist (hφ.equiv k _)).ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0)
    (hm : m ∈ M.weightPiece x) (hn₀ : K.1 N n₀ = (r : k) • v) :
    ((K.1 M).rTensor N.V * flipTwo (twistTwo (hφ.equiv k _) R.1) M N * (K.1 N).lTensor M.V)
        (wordOp M w₀ (wordOp M w m) ⊗ₜ[k] n₀) =
      ((r * s ^ (-C.scaledWeightForm x' (C.weightWord w₀ (C.weightWord w x))) * ξ x : kˣ) : k) •
        (Υ.1 M m ⊗ₜ[k] v) := by
  have h := hR.apply_tmul_of_highest hv hE
    (wordOp_mem_weightPiece hC w₀ (wordOp_mem_weightPiece hC w hm))
  change (K.1 M).rTensor N.V (TensorProduct.comm k N.V M.V (R.1 (N.twist (hφ.equiv k _)) M
    (TensorProduct.comm k M.V N.V ((K.1 N).lTensor M.V _)))) = _
  rw [LinearMap.lTensor_tmul, hn₀, TensorProduct.tmul_smul, map_smul, TensorProduct.comm_tmul]
  refine (congrArg (fun z => (K.1 M).rTensor N.V (TensorProduct.comm k N.V M.V z))
    ((map_smul (R.1 (N.twist (hφ.equiv k _)) M) _ _).trans (congrArg ((r : k) • ·) h))).trans ?_
  refine Eq.trans (b := (r : k) • ((s ^ (-C.scaledWeightForm x' (C.weightWord w₀
    (C.weightWord w x))) : kˣ) : k) • (K.1 M).rTensor N.V
      (wordOp M w₀ (wordOp M w m) ⊗ₜ[k] v)) ?_ ?_
  · exact ((congrArg _ (map_smul (TensorProduct.comm k N.V M.V) _ _)).trans
      (map_smul ((K.1 M).rTensor N.V) _ _)).trans (congrArg ((r : k) • ·)
        ((congrArg _ (map_smul (TensorProduct.comm k N.V M.V) _ _)).trans
          (map_smul ((K.1 M).rTensor N.V) _ _)))
  rw [LinearMap.rTensor_tmul, kMatrix_apply_wordOp hK M hm, ← TensorProduct.smul_tmul',
    smul_smul, smul_smul, Units.val_mul, Units.val_mul]

/-- **The coproduct formula.**  Let `R` be the universal R-matrix, let `T`, `T₀` be the
operators of `w_X`, `w₀`, `ξ` a function on the weights as in `exists_kMatrixScalar` and `Υ` an
element of `𝒰` that acts on a tensor with a highest weight vector through the first factor.  If
`K = Υ ξ T⁻¹ T₀⁻¹` satisfies `K b = φ(b) K` on `B_{c,s}`, `φ = τ₀ τ`, then
`Δ K = (K ⊗ 1) R^φ₂₁ (1 ⊗ K) R`. -/
theorem kMatrix_comul_eq (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hσ' : σ' RatFunc.X = ((s ^ C.index : kˣ) : k)) (hR : IsBasicRMatrix R)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) {c t : {i // i ∉ X} → k}
    (hτ₀ : C.IsFormAutomorphism τ₀) (hφ : C.IsFormAutomorphism (τ₀.trans τ))
    (hw₀ : ∀ x, C.weightWord w₀ x = -(x ∘ τ₀))
    (hRT₀ : ∀ (M N : OIntRep C (s ^ C.index)) (a : M.V) (b : N.V),
      R.1 M N (wordOp (M.tensor N) w₀ (a ⊗ₜ[k] b)) =
        diagTwo M N (fun x y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k))
          (wordOp M w₀ a ⊗ₜ[k] wordOp N w₀ b))
    {ξ : (I → ℤ) → kˣ}
    (hξ : ∀ x y, ξ (x + y) = ξ x * ξ y *
      s ^ (-C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y))
    {Υ K : completion C (s ^ C.index)}
    (hΥv : ∀ (N : OIntRep C (s ^ C.index)) (v : N.V),
      (∀ i, N.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0) → Υ.1 N v = v)
    (hΥt : ∀ (M N : OIntRep C (s ^ C.index)) (m : M.V) (v : N.V),
      (∀ i, N.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v = 0) →
        Υ.1 (M.tensor N) (m ⊗ₜ[k] v) = Υ.1 M m ⊗ₜ[k] v)
    (hK : ∀ M, K.1 M = Υ.1 M * diag M (fun x => (ξ x : k)) * Ring.inverse (wordOp M w) *
      Ring.inverse (wordOp M w₀))
    (hKu : IsUnit K)
    (hKB : ∀ b ∈ Uq.wordSubalgebra k (s ^ C.index) C X τ w c t,
      K * ofUq C (s ^ C.index) b =
        ofUq C (s ^ C.index) (Uq.diagramHom k (s ^ C.index) (τ₀.trans τ) hφ.toIsDiagramAutomorphism
            hφ.d_apply b) * K)
    (M N : OIntRep C (s ^ C.index)) :
    (comul C (s ^ C.index) K).1 M N =
      (K.1 M).rTensor N.V * flipTwo (twistTwo (hφ.equiv k _) R.1) M N *
        (K.1 N).lTensor M.V * R.1 M N := by
  have hB := Uq.isRightCoideal_of_isAdmissiblePair (c := c) (s := t) hσ' hC hadm.toIsAdmissiblePair hw
  have hf : ∀ (P : OIntRep C (s ^ C.index)),
      ∀ b ∈ Uq.wordSubalgebra k (s ^ C.index) C X τ w c t,
      K.1 P * P.ρ b =
        P.ρ (Uq.diagramHom k (s ^ C.index) (τ₀.trans τ) hφ.toIsDiagramAutomorphism hφ.d_apply b) *
            K.1 P := fun P b hb =>
    congrArg (fun Z : completion C (s ^ C.index) => Z.1 P) (hKB b hb)
  set e := LinearEquiv.ofBijective (R.1 M N) (hR.bijective M N)
  set Q : Module.End k (M.V ⊗[k] N.V) := (K.1 M).rTensor N.V *
    flipTwo (twistTwo (hφ.equiv k _) R.1) M N * (K.1 N).lTensor M.V with hQ
  set D : Module.End k (M.V ⊗[k] N.V) :=
    (comul C (s ^ C.index) K).1 M N * e.symm.toLinearMap - Q with hD
  suffices hD0 : D = 0 by
    refine LinearMap.ext fun z => ?_
    have h := LinearMap.congr_fun (sub_eq_zero.1 hD0) (R.1 M N z)
    rw [Module.End.mul_apply, LinearEquiv.coe_coe, show e.symm (R.1 M N z) = z from
      e.symm_apply_apply z] at h
    exact h
  have hDb : ∀ b ∈ Uq.wordSubalgebra k (s ^ C.index) C X τ w c t, ∀ z, D z = 0 →
      D (Hopf.tensorRep M.ρ N.ρ b z) = 0 := fun b hb z hz => by
    obtain ⟨-, hRΔ⟩ := id hR
    obtain ⟨z, rfl⟩ := e.surjective z
    have h : e.symm (Hopf.tensorRep M.ρ N.ρ b (e z)) = tensorRho M.ρ N.ρ b z :=
      e.symm_apply_eq.2 (LinearMap.congr_fun (hRΔ M N b) z).symm
    simp only [hD, LinearMap.sub_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply, sub_eq_zero, h] at hz ⊢
    rw [hQ, rTensor_flipTwo_lTensor_tensorRep hR hφ hB hf M N hb, ← hQ, ← hz]
    exact LinearMap.congr_fun (hf (M.tensor N) b hb) z
  have hKbij : ∀ A, Function.Bijective (K.1 A) := fun A =>
    (Module.End.isUnit_iff _).1 (hKu.map ((Pi.evalAlgHom k
      (fun A : OIntRep C (s ^ C.index) => Module.End k A.V) A).comp
        (completion C (s ^ C.index)).val))
  let S : Submodule k N.V :=
    { carrier := {n | ∀ m, D (m ⊗ₜ[k] n) = 0}
      zero_mem' := fun m => by rw [TensorProduct.tmul_zero, map_zero]
      add_mem' := fun ha hb m => by rw [TensorProduct.tmul_add, map_add, ha, hb, add_zero]
      smul_mem' := fun r n hn m => by rw [TensorProduct.tmul_smul, map_smul, hn, smul_zero] }
  suffices htop : S = ⊤ by
    refine TensorProduct.ext' fun m n => ?_
    have hn : n ∈ S := htop ▸ Submodule.mem_top
    exact hn m
  refine eq_top_of_map_highest_mem h2 hC hσ' hadm hw hφ N (hKbij N).1 (hf N)
    (fun b hb n hn => forall_apply_tmul_eq_zero M N hB hDb hn hb) fun x' v hv hE => ?_
  -- the highest weight vectors
  have : FiniteDimensional k M.V := M.finiteDimensional
  have : FiniteDimensional k N.V := N.finiteDimensional
  obtain ⟨hvN, hEN⟩ := highest_of_twist N hφ hv hE
  set y := x' ∘ (τ₀.trans τ).symm with hy
  set n₀ := wordOp N w₀ (wordOp N w v) with hn₀
  have hKn₀ : K.1 N n₀ = (ξ y : k) • (v : N.V) := by
    rw [hn₀, kMatrix_apply_wordOp hK N hvN, hΥv N v hEN]
    rfl
  suffices hS : ∀ m, D (m ⊗ₜ[k] n₀) = 0 by
    refine ⟨(ξ y : k)⁻¹ • n₀, S.smul_mem _ hS, ?_⟩
    rw [map_smul, hKn₀]
    exact inv_smul_smul₀ (Units.ne_zero _) _
  intro m
  obtain ⟨m, rfl⟩ := (((Module.End.isUnit_iff _).1 (isUnit_wordOp M w₀)).2.comp
      ((Module.End.isUnit_iff _).1 (isUnit_wordOp M w)).2) m
  suffices hlin : D ∘ₗ ((TensorProduct.mk k M.V N.V).flip n₀) ∘ₗ
      (wordOp M w₀ * wordOp M w) = 0 from LinearMap.congr_fun hlin m
  refine ext_weightPiece fun x m hm => ?_
  change ((comul C (s ^ C.index) K).1 M N * e.symm.toLinearMap) _ - Q _ = 0
  rw [sub_eq_zero]
  refine (comul_apply_highest hC hw hRT₀ hΥt hK hm hvN hEN _).trans
    (Eq.trans ?_ (rTensor_flipTwo_lTensor_apply_highest hC hR hφ hK hv hE hm hKn₀).symm)
  congr 1
  rw [hw₀, hξ, C.scaledWeightForm_neg_right,
    show x' = y ∘ τ₀.trans τ by
      rw [hy, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id],
    C.scaledWeightForm_comp_weightWord hadm hw hτ₀, neg_neg, C.scaledWeightForm_add_left]
  norm_cast
  rw [show ∀ a b x y : kˣ, a * (x * y * b) = y * (a * b) * x from fun a b x y => by ac_rfl,
    ← zpow_add]
  congr 3
  ring

end OIntRep

end QuantumGroup
