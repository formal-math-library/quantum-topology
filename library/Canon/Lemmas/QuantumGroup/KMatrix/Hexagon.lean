/-
Uniqueness and hexagons of the universal R-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrixExists
import Canon.Lemmas.QuantumGroup.KMatrix.Finite
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# Uniqueness and hexagons of the universal R-matrix

A map on a tensor product that intertwines every `Δ F_i` with a given operator is determined by
its values on the tensors whose first factor is killed by all `E_i`, since such vectors generate
every object of `O_int` under the `F_i`.  On these tensors the universal R-matrix is a scalar.

* `QuantumGroup.OIntRep.ext_highest_left`, `ext_highest_right`: the two comparisons.
* `QuantumGroup.OIntRep.IsBasicRMatrix.eq`: uniqueness.
* `QuantumGroup.OIntRep.IsBasicRMatrix.hexagonIdentities`: the hexagon identities.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q s : kˣ} [Fact C.IsFiniteType]

section Generators

variable [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- The action of `K_μ` on a tensor product. -/
theorem tensorRho_K_tmul (M N : OIntRep C q) (μ : I →₀ ℤ) (v : M.V) (w : N.V) :
    tensorRho M.ρ N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) (v ⊗ₜ[k] w) =
      M.ρ (Uq.K k q (RootDatum.rootLattice C) μ) v ⊗ₜ[k]
        N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) w := by
  simp [tensorRho_apply, Module.endTensorEndAlgHom_apply]

omit [DecidableEq I] in
/-- The action of `E_i` on a tensor product. -/
theorem tensorRho_E_tmul (M N : OIntRep C q) (i : I) (v : M.V) (w : N.V) :
    tensorRho M.ρ N.ρ (Uq.E k q (RootDatum.rootLattice C) i) (v ⊗ₜ[k] w) =
      M.ρ (Uq.E k q (RootDatum.rootLattice C) i) v ⊗ₜ[k] w +
        M.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) v ⊗ₜ[k]
          N.ρ (Uq.E k q (RootDatum.rootLattice C) i) w := by
  simp [tensorRho_apply, Module.endTensorEndAlgHom_apply, map_add,
    LatticeDatum.rootLattice_root]

omit [DecidableEq I] in
/-- The action of `F_i` on a tensor product. -/
theorem tensorRho_F_tmul (M N : OIntRep C q) (i : I) (v : M.V) (w : N.V) :
    tensorRho M.ρ N.ρ (Uq.F k q (RootDatum.rootLattice C) i) (v ⊗ₜ[k] w) =
      M.ρ (Uq.F k q (RootDatum.rootLattice C) i) v ⊗ₜ[k]
          N.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w +
        v ⊗ₜ[k] N.ρ (Uq.F k q (RootDatum.rootLattice C) i) w := by
  simp [tensorRho_apply, Module.endTensorEndAlgHom_apply, map_add,
    LatticeDatum.rootLattice_root]

omit [DecidableEq I] in
/-- The inverse of the action of `K_μ` is that of `K_(-μ)`. -/
theorem rho_K_rho_K_neg (M : OIntRep C q) (μ : I →₀ ℤ) (v : M.V) :
    M.ρ (Uq.K k q (RootDatum.rootLattice C) μ)
      (M.ρ (Uq.K k q (RootDatum.rootLattice C) (-μ)) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K_neg, map_one, Module.End.one_apply]

section Ext

variable [CharZero k]

omit [DecidableEq I] in
/-- Two maps on `M ⊗ N` that intertwine every `Δ F_i` with the same operator are equal when they
agree on the tensors whose first factor is a highest weight vector. -/
theorem ext_highest_left (hC : C.IsFiniteType) {M N : OIntRep C q} {L : Type*}
    [AddCommGroup L] [Module k L] {f g : M.V ⊗[k] N.V →ₗ[k] L} (G : I → Module.End k L)
    (hf : ∀ i, f ∘ₗ tensorRho M.ρ N.ρ (Uq.F k q (RootDatum.rootLattice C) i) = G i ∘ₗ f)
    (hg : ∀ i, g ∘ₗ tensorRho M.ρ N.ρ (Uq.F k q (RootDatum.rootLattice C) i) = G i ∘ₗ g)
    (h : ∀ x, ∀ v ∈ M.weightPiece x, (∀ i, M.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) →
      ∀ w, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w)) : f = g := by
  have hS := eq_top_of_highest_mem two_ne_zero hC M
    (S := LinearMap.ker ((TensorProduct.mk k M.V N.V).compr₂ (f - g)))
    (fun x v hv hE => LinearMap.mem_ker.2 (LinearMap.ext fun w => sub_eq_zero.2 (h x v hv hE w)))
    fun i v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      refine LinearMap.ext fun w => ?_
      have hv' : ∀ w, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w) := fun w =>
        sub_eq_zero.1 (LinearMap.congr_fun hv w)
      obtain ⟨w, rfl⟩ : ∃ w', N.ρ (Uq.K k q _ (Finsupp.single i (-1))) w' = w := by
        rw [Finsupp.single_neg]
        exact ⟨N.ρ (Uq.K k q _ (- -Finsupp.single i 1)) w, rho_K_rho_K_neg N _ w⟩
      have e1 := LinearMap.congr_fun (hf i) (v ⊗ₜ[k] w)
      have e2 := LinearMap.congr_fun (hg i) (v ⊗ₜ[k] w)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRho_F_tmul, map_add, hv'] at e1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRho_F_tmul, map_add] at e2
      refine sub_eq_zero.2 ?_
      rw [hv'] at e1
      exact add_right_cancel (e1.trans e2.symm)
  refine TensorProduct.ext' fun v w => sub_eq_zero.1 (LinearMap.congr_fun (?_ :
    (TensorProduct.mk k M.V N.V).compr₂ (f - g) v = 0) w)
  exact LinearMap.mem_ker.1 (hS ▸ Submodule.mem_top)

omit [DecidableEq I] in
/-- Two maps on `M ⊗ N` that intertwine every `Δ F_i` and every `Δ K_μ` with the same operators
are equal when they agree on the tensors whose second factor is a highest weight vector. -/
theorem ext_highest_right (hC : C.IsFiniteType) {M N : OIntRep C q} {L : Type*}
    [AddCommGroup L] [Module k L] {f g : M.V ⊗[k] N.V →ₗ[k] L} (G : I → Module.End k L)
    (G' : (I →₀ ℤ) → Module.End k L)
    (hf : ∀ i, f ∘ₗ tensorRho M.ρ N.ρ (Uq.F k q (RootDatum.rootLattice C) i) = G i ∘ₗ f)
    (hg : ∀ i, g ∘ₗ tensorRho M.ρ N.ρ (Uq.F k q (RootDatum.rootLattice C) i) = G i ∘ₗ g)
    (hf' : ∀ μ, f ∘ₗ tensorRho M.ρ N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) = G' μ ∘ₗ f)
    (hg' : ∀ μ, g ∘ₗ tensorRho M.ρ N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) = G' μ ∘ₗ g)
    (h : ∀ y, ∀ w ∈ N.weightPiece y, (∀ i, N.ρ (Uq.E k q (RootDatum.rootLattice C) i) w = 0) →
      ∀ v, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w)) : f = g := by
  have hS := eq_top_of_highest_mem two_ne_zero hC N
    (S := LinearMap.ker ((TensorProduct.mk k M.V N.V).compr₂ (f - g)).flip)
    (fun x w hw hE => LinearMap.mem_ker.2 (LinearMap.ext fun v => sub_eq_zero.2 (h x w hw hE v)))
    fun i w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      refine LinearMap.ext fun v => ?_
      have hw' : ∀ v, f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w) := fun v =>
        sub_eq_zero.1 (LinearMap.congr_fun hw v)
      have hK : ∀ μ v, f (v ⊗ₜ[k] N.ρ (Uq.K k q _ μ) w) = g (v ⊗ₜ[k] N.ρ (Uq.K k q _ μ) w) := by
        intro μ v
        have e1 := LinearMap.congr_fun (hf' μ) (M.ρ (Uq.K k q _ (-μ)) v ⊗ₜ[k] w)
        have e2 := LinearMap.congr_fun (hg' μ) (M.ρ (Uq.K k q _ (-μ)) v ⊗ₜ[k] w)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRho_K_tmul,
          rho_K_rho_K_neg] at e1 e2
        rw [e1, e2, hw']
      have e1 := LinearMap.congr_fun (hf i) (v ⊗ₜ[k] w)
      have e2 := LinearMap.congr_fun (hg i) (v ⊗ₜ[k] w)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRho_F_tmul, map_add, hw', hK] at e1
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRho_F_tmul, map_add] at e2
      exact sub_eq_zero.2 (add_left_cancel (e1.trans e2.symm))
  refine TensorProduct.ext' fun v w => sub_eq_zero.1 (LinearMap.congr_fun (?_ :
    ((TensorProduct.mk k M.V N.V).compr₂ (f - g)).flip w = 0) v)
  exact LinearMap.mem_ker.1 (hS ▸ Submodule.mem_top)

omit [DecidableEq I] [CharZero k] in
/-- The associativity isomorphism of the tensor products of `O_int` is a homomorphism of
representations. -/
theorem isRepHom_tensorAssoc (M N P : OIntRep C q) :
    Hopf.IsRepHom ((M.tensor N).tensor P).ρ (M.tensor (N.tensor P)).ρ
      (TensorProduct.assoc k M.V N.V P.V).toLinearMap :=
  @Hopf.isRepHom_assoc k (Uq k q (RootDatum.rootLattice C)) M.V N.V P.V _ _
    (Uq.bialgebraCop k q (RootDatum.rootLattice C)) _ _ _ _ _ _ M.ρ N.ρ P.ρ

end Ext

end Generators

section Braiding

variable [CharZero k] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {R : completionTwo C (s ^ C.index)}

omit [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)] in
/-- The diagonal factor at `x` and a simple root. -/
theorem scaledWeightForm_toWeight_single (x : I → ℤ) (i : I) :
    C.scaledWeightForm x (C.toWeight ⇑(Finsupp.single i 1 : I →₀ ℤ)) =
      C.index * C.weight x (Finsupp.single i 1) := by
  rw [C.scaledWeightForm_comm, C.scaledWeightForm_toWeight_left]
  simp [CartanDatum.form, CartanDatum.weight, Finsupp.single_apply, mul_comm]

omit [CharZero k] in
/-- The universal R-matrix on a tensor with first factor a highest weight vector. -/
theorem IsBasicRMatrix.apply_tmul_highest (hR : IsBasicRMatrix R)
    {M N : OIntRep C (s ^ C.index)} {x : I → ℤ} {v : M.V} (hv : v ∈ M.weightPiece x)
    (hE : ∀ i, M.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) v = 0) (w : N.V) :
    R.1 M N (v ⊗ₜ[k] w) = v ⊗ₜ[k]
      diag N (fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) w := by
  refine LinearMap.congr_fun (f := R.1 M N ∘ₗ TensorProduct.mk k M.V N.V v)
    (g := TensorProduct.mk k M.V N.V v ∘ₗ diag N _) (ext_weightPiece fun y w hw => ?_) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.mk_apply,
    hR.apply_tmul_of_highest hv hE hw, diag_apply _ hw, TensorProduct.tmul_smul]

/-- **Uniqueness** of the universal R-matrix. -/
theorem IsBasicRMatrix.eq (hC : C.IsFiniteType) {R' : completionTwo C (s ^ C.index)}
    (hR : IsBasicRMatrix R) (hR' : IsBasicRMatrix R') : R = R' := by
  refine Subtype.ext (funext fun M => funext fun N => ?_)
  refine ext_highest_left hC
    (fun i => Hopf.tensorRep M.ρ N.ρ (Uq.F k _ (RootDatum.rootLattice C) i))
    (fun i => hR.2 M N _) (fun i => hR'.2 M N _) fun x v hv hE w => ?_
  rw [hR.apply_tmul_highest hv hE, hR'.apply_tmul_highest hv hE]

omit [CharZero k] in
/-- An element of `U⁺` acts on a tensor with first factor a highest weight vector `m` through the
second factor, conjugated by the diagonal factor at the weight of `m`. -/
theorem tensorRho_tmul_of_mem_posPart {M N : OIntRep C (s ^ C.index)} {x : I → ℤ} {m : M.V}
    (hm : m ∈ M.weightPiece x)
    (hE : ∀ i, M.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) m = 0)
    {a : Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (ha : a ∈ Uq.posPart k (s ^ C.index) (RootDatum.rootLattice C)) (n : N.V) :
    tensorRho M.ρ N.ρ a
        (m ⊗ₜ[k] diag N (fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) n) =
      m ⊗ₜ[k] diag N (fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) (N.ρ a n) := by
  unfold Uq.posPart at ha
  induction ha using Algebra.adjoin_induction generalizing n with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    refine LinearMap.congr_fun (f := tensorRho M.ρ N.ρ _ ∘ₗ TensorProduct.mk k M.V N.V m ∘ₗ
      diag N _) (g := TensorProduct.mk k M.V N.V m ∘ₗ diag N _ ∘ₗ N.ρ _)
      (ext_weightPiece fun y n hn => ?_) n
    have hEn : N.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) n ∈
        N.weightPiece (y + C.toWeight ⇑(Finsupp.single i 1 : I →₀ ℤ)) :=
      rho_mem_weightPiece N
        (Uq.E_mem_gradedPart k (s ^ C.index) (RootDatum.rootLattice C) i) hn
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
    rw [diag_apply _ hn, diag_apply _ hEn, TensorProduct.tmul_smul, map_smul, tensorRho_E_tmul,
      hE, TensorProduct.zero_tmul, zero_add, mem_weightPiece.1 hm, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_smul, smul_smul, C.scaledWeightForm_add_right,
      scaledWeightForm_toWeight_single, zpow_add, zpow_mul, Units.val_mul]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
  | add a b _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, TensorProduct.tmul_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, Module.End.mul_apply, hb, ha, map_mul, Module.End.mul_apply]

omit [CharZero k] in
/-- A tensor of weight `x + y` with the diagonal factor at a weight moved from one factor to the
other. -/
theorem map_diag_left_eq_of_mem_weightPiece (N P : OIntRep C (s ^ C.index)) (x z : I → ℤ)
    {t : N.V ⊗[k] P.V} (ht : t ∈ (N.tensor P).weightPiece z) :
    ((s ^ (-C.scaledWeightForm x z) : kˣ) : k) •
        TensorProduct.map (diag N fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k))
          LinearMap.id t =
      TensorProduct.map LinearMap.id
        (diag P fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) t := by
  have hle : ((N.tensor P).weightPiece z : Submodule k (N.V ⊗[k] P.V)) ≤
      LinearMap.eqLocus (((s ^ (-C.scaledWeightForm x z) : kˣ) : k) •
        TensorProduct.map (diag N fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k))
          (LinearMap.id : P.V →ₗ[k] P.V))
      (TensorProduct.map (LinearMap.id : N.V →ₗ[k] N.V)
        (diag P fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k))) := by
    refine (weightSpace_tensor_le N P z).trans (iSup₂_le fun p hp => ?_)
    refine Submodule.map₂_le.2 fun v hv w hw => ?_
    change ((s ^ (-C.scaledWeightForm x z) : kˣ) : k) • TensorProduct.map
        (diag N fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) LinearMap.id (v ⊗ₜ[k] w) =
      TensorProduct.map LinearMap.id
        (diag P fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) (v ⊗ₜ[k] w)
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, diag_apply _ hv, diag_apply _ hw,
      LinearMap.id_apply, LinearMap.id_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      smul_smul, ← Units.val_mul, ← zpow_add, ← hp, C.scaledWeightForm_add_right,
      TensorProduct.smul_tmul']
    congr 4
    ring
  exact hle ht

omit [CharZero k] in
/-- The R-matrix of a tensor product `M ⊗ N` and `P` on the tensors with first factor a highest
weight vector of `M`. -/
theorem IsBasicRMatrix.apply_tensor_tmul_highest (hR : IsBasicRMatrix R)
    {M N P : OIntRep C (s ^ C.index)} {x y z : I → ℤ} {m : M.V} {n : N.V} {p : P.V}
    (hm : m ∈ M.weightPiece x)
    (hE : ∀ i, M.ρ (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) m = 0)
    (hn : n ∈ N.weightPiece y) (hp : p ∈ P.weightPiece z) :
    (R.1 (M.tensor N) P ((m ⊗ₜ[k] n) ⊗ₜ[k] p) : (M.V ⊗[k] N.V) ⊗[k] P.V) =
      TensorProduct.map (TensorProduct.mk k M.V N.V m)
        (diag P fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) (R.1 N P (n ⊗ₜ[k] p)) := by
  have hRw : R.1 N P (n ⊗ₜ[k] p) ∈ (N.tensor P).weightPiece (y + z) :=
    hR.apply_mem_weightPiece N P (tmul_mem_weightSpace hn hp)
  obtain ⟨⟨θ, -, hθ, hval⟩, -⟩ := hR
  obtain ⟨-, h1⟩ := hval (M.tensor N) P (x + y) z (m ⊗ₜ[k] n) (tmul_mem_weightSpace hm hn) p hp
  obtain ⟨hfin, h2⟩ := hval N P y z n hn p hp
  set Φ : ((N.V ⊗[k] P.V) →ₗ[k] (M.V ⊗[k] N.V) ⊗[k] P.V) :=
    TensorProduct.map (TensorProduct.mk k M.V N.V m ∘ₗ
      diag N fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) LinearMap.id with hΦ
  have hterm : ∀ ν, (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (M.tensor N).ρ P.ρ (θ ν)) ((m ⊗ₜ[k] n) ⊗ₜ[k] p) :
        (M.V ⊗[k] N.V) ⊗[k] P.V) =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • Φ (Module.endTensorEndAlgHom (R := k)
        (S := k) (A := k) (Algebra.TensorProduct.map N.ρ P.ρ (θ ν)) (n ⊗ₜ[k] p)) := by
    intro ν
    have ha := hθ ν
    generalize θ ν = t at ha ⊢
    refine (Submodule.map₂_le.2 fun a ha b hb => ?_ : Submodule.map₂ _ _ _ ≤ LinearMap.eqLocus
      (LinearMap.applyₗ (((m ⊗ₜ[k] n) ⊗ₜ[k] p) : (M.V ⊗[k] N.V) ⊗[k] P.V) ∘ₗ
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map (tensorRho M.ρ N.ρ) P.ρ).toLinearMap)
      (((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • Φ ∘ₗ LinearMap.applyₗ (n ⊗ₜ[k] p) ∘ₗ
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map N.ρ P.ρ).toLinearMap)) ha
    have key := tensorRho_tmul_of_mem_posPart (N := N) hm hE ha.1 n
    rw [diag_apply _ hn, TensorProduct.tmul_smul, map_smul] at key
    have key' : tensorRho M.ρ N.ρ a (m ⊗ₜ[k] n) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
        (m ⊗ₜ[k] diag N (fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) (N.ρ a n)) := by
      rw [← key, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    change tensorRho M.ρ N.ρ a (m ⊗ₜ[k] n) ⊗ₜ[k] P.ρ b p =
      ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • Φ (N.ρ a n ⊗ₜ[k] P.ρ b p)
    rw [key', hΦ, TensorProduct.map_tmul, TensorProduct.smul_tmul']
    rfl
  have h1' : (R.1 (M.tensor N) P ((m ⊗ₜ[k] n) ⊗ₜ[k] p) : (M.V ⊗[k] N.V) ⊗[k] P.V) =
      ((s ^ (-C.scaledWeightForm (x + y) z) : kˣ) : k) • ∑ᶠ ν,
        ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • Φ (Module.endTensorEndAlgHom (R := k)
          (S := k) (A := k) (Algebra.TensorProduct.map N.ρ P.ρ (θ ν)) (n ⊗ₜ[k] p)) :=
    h1.trans (congrArg _ (finsum_congr hterm))
  refine h1'.trans ((congrArg (((s ^ (-C.scaledWeightForm (x + y) z) : kˣ) : k) • ·)
    (map_finsum (((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • Φ) hfin).symm).trans ?_)
  suffices hfinal : ((s ^ (-C.scaledWeightForm (x + y) z) : kˣ) : k) •
      (((s ^ (-C.scaledWeightForm x y) : kˣ) : k) •
        Φ (((s ^ C.scaledWeightForm y z : kˣ) : k) • R.1 N P (n ⊗ₜ[k] p))) =
      TensorProduct.map (TensorProduct.mk k M.V N.V m)
        (diag P fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) (R.1 N P (n ⊗ₜ[k] p)) by
    have hsum : ∑ᶠ ν, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map N.ρ P.ρ (θ ν)) (n ⊗ₜ[k] p) =
        ((s ^ C.scaledWeightForm y z : kˣ) : k) • R.1 N P (n ⊗ₜ[k] p) := by
      rw [h2, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul]
    rw [hsum]
    exact hfinal
  rw [map_smul Φ, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    show Φ = TensorProduct.map (TensorProduct.mk k M.V N.V m) LinearMap.id ∘ₗ
      TensorProduct.map (diag N fun y => ((s ^ C.scaledWeightForm x y : kˣ) : k)) LinearMap.id by
        rw [hΦ, ← TensorProduct.map_comp, LinearMap.comp_id],
    LinearMap.comp_apply, ← map_smul,
    show -C.scaledWeightForm (x + y) z + -C.scaledWeightForm x y + C.scaledWeightForm y z =
      -C.scaledWeightForm x (y + z) by
        rw [C.scaledWeightForm_add_left, C.scaledWeightForm_add_right]; ring,
    map_diag_left_eq_of_mem_weightPiece N P x (y + z) hRw, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- The second hexagon identity. -/
theorem IsBasicRMatrix.braiding_tensor_right (hC : C.IsFiniteType) (hR : IsBasicRMatrix R)
    (M N P : OIntRep C (s ^ C.index)) :
    exchange R M (N.tensor P) =
      (TensorProduct.assoc k N.V P.V M.V).symm.toLinearMap ∘ₗ (exchange R M P).lTensor N.V ∘ₗ
        (TensorProduct.assoc k N.V M.V P.V).toLinearMap ∘ₗ (exchange R M N).rTensor P.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap := by
  have hf := hR.isRepHom_braiding M (N.tensor P)
  have hg : Hopf.IsRepHom (M.tensor (N.tensor P)).ρ ((N.tensor P).tensor M).ρ
      ((TensorProduct.assoc k N.V P.V M.V).symm.toLinearMap ∘ₗ (exchange R M P).lTensor N.V ∘ₗ
        (TensorProduct.assoc k N.V M.V P.V).toLinearMap ∘ₗ (exchange R M N).rTensor P.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap) :=
    ((isRepHom_tensorAssoc N P M).symm.comp
      ((isRepHom_map C _ (Hopf.IsRepHom.id N.ρ) (hR.isRepHom_braiding M P)).comp
        ((isRepHom_tensorAssoc N M P).comp
          ((isRepHom_map C _ (hR.isRepHom_braiding M N) (Hopf.IsRepHom.id P.ρ)).comp
            (isRepHom_tensorAssoc M N P).symm))))
  refine ext_highest_left hC
    (fun i => ((N.tensor P).tensor M).ρ (Uq.F k _ (RootDatum.rootLattice C) i))
    (fun i => hf _) (fun i => hg _) fun x m hm hE t => ?_
  suffices h : exchange R M (N.tensor P) ∘ₗ TensorProduct.mk k M.V (N.V ⊗[k] P.V) m =
      ((TensorProduct.assoc k N.V P.V M.V).symm.toLinearMap ∘ₗ (exchange R M P).lTensor N.V ∘ₗ
        (TensorProduct.assoc k N.V M.V P.V).toLinearMap ∘ₗ (exchange R M N).rTensor P.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap) ∘ₗ
            TensorProduct.mk k M.V (N.V ⊗[k] P.V) m from LinearMap.congr_fun h t
  refine ext_tmul fun y z n hn p hp => ?_
  have hnp : (n ⊗ₜ[k] p : N.V ⊗[k] P.V) ∈ (N.tensor P).weightPiece (y + z) :=
    tmul_mem_weightSpace hn hp
  change TensorProduct.comm k M.V (N.V ⊗[k] P.V) (R.1 M (N.tensor P) (m ⊗ₜ[k] (n ⊗ₜ[k] p))) =
    (TensorProduct.assoc k N.V P.V M.V).symm ((exchange R M P).lTensor N.V
      (TensorProduct.assoc k N.V M.V P.V
        (TensorProduct.comm k M.V N.V (R.1 M N (m ⊗ₜ[k] n)) ⊗ₜ[k] p)))
  refine (congrArg _ (hR.apply_tmul_of_highest hm hE hnp)).trans ?_
  rw [hR.apply_tmul_of_highest hm hE hn, map_smul, TensorProduct.comm_tmul,
    ← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul, map_smul,
    LinearMap.lTensor_tmul, exchange, LinearMap.comp_apply,
    hR.apply_tmul_of_highest hm hE hp]
  change TensorProduct.comm k M.V (N.V ⊗[k] P.V)
    (((s ^ (-C.scaledWeightForm x (y + z)) : kˣ) : k) • (m ⊗ₜ[k] (n ⊗ₜ[k] p))) = _
  simp only [map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.tmul_smul,
    TensorProduct.assoc_symm_tmul, smul_smul, C.scaledWeightForm_add_right, neg_add, zpow_add,
    Units.val_mul]

/-- The first hexagon identity. -/
theorem IsBasicRMatrix.braiding_tensor_left (hC : C.IsFiniteType) (hR : IsBasicRMatrix R)
    (M N P : OIntRep C (s ^ C.index)) :
    exchange R (M.tensor N) P =
      (TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ (exchange R M P).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ (exchange R N P).lTensor M.V ∘ₗ
          (TensorProduct.assoc k M.V N.V P.V).toLinearMap := by
  have hf := hR.isRepHom_braiding (M.tensor N) P
  have hg : Hopf.IsRepHom (M.tensor (N.tensor P)).ρ (P.tensor (M.tensor N)).ρ
      ((TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ (exchange R M P).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ (exchange R N P).lTensor M.V) :=
    ((isRepHom_tensorAssoc P M N).comp
      ((isRepHom_map C _ (hR.isRepHom_braiding M P) (Hopf.IsRepHom.id N.ρ)).comp
        ((isRepHom_tensorAssoc M P N).symm.comp
          (isRepHom_map C _ (Hopf.IsRepHom.id M.ρ) (hR.isRepHom_braiding N P)))))
  have key : exchange R (M.tensor N) P ∘ₗ (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap =
      (TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ (exchange R M P).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ (exchange R N P).lTensor M.V := by
    refine ext_highest_left hC
      (fun i => (P.tensor (M.tensor N)).ρ (Uq.F k _ (RootDatum.rootLattice C) i))
      (fun i => (hf.comp (isRepHom_tensorAssoc M N P).symm) _) (fun i => hg _)
      fun x m hm hE t => ?_
    suffices h : (exchange R (M.tensor N) P ∘ₗ
        (TensorProduct.assoc k M.V N.V P.V).symm.toLinearMap) ∘ₗ
          TensorProduct.mk k M.V (N.V ⊗[k] P.V) m =
      ((TensorProduct.assoc k P.V M.V N.V).toLinearMap ∘ₗ (exchange R M P).rTensor N.V ∘ₗ
        (TensorProduct.assoc k M.V P.V N.V).symm.toLinearMap ∘ₗ (exchange R N P).lTensor M.V) ∘ₗ
            TensorProduct.mk k M.V (N.V ⊗[k] P.V) m from LinearMap.congr_fun h t
    refine ext_tmul fun y z n hn p hp => ?_
    change TensorProduct.comm k (M.V ⊗[k] N.V) P.V
        (R.1 (M.tensor N) P ((m ⊗ₜ[k] n) ⊗ₜ[k] p)) =
      TensorProduct.assoc k P.V M.V N.V ((exchange R M P).rTensor N.V
        ((TensorProduct.assoc k M.V P.V N.V).symm
          (m ⊗ₜ[k] TensorProduct.comm k N.V P.V (R.1 N P (n ⊗ₜ[k] p)))))
    refine (congrArg _ (hR.apply_tensor_tmul_highest hm hE hn hp)).trans ?_
    generalize R.1 N P (n ⊗ₜ[k] p) = u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul n' p' =>
      simp [exchange, hR.apply_tmul_highest hm hE]
  refine LinearMap.ext fun t => ?_
  refine Eq.trans ?_ (LinearMap.congr_fun key (TensorProduct.assoc k M.V N.V P.V t))
  exact congrArg (exchange R (M.tensor N) P)
    ((TensorProduct.assoc k M.V N.V P.V).symm_apply_apply t).symm

/-- The universal R-matrix satisfies the hexagon identities. -/
theorem IsBasicRMatrix.hexagonIdentities (hC : C.IsFiniteType) (hR : IsBasicRMatrix R) :
    HexagonIdentities R :=
  ⟨hR.braiding_tensor_left hC, hR.braiding_tensor_right hC⟩

/-- An element of the standard form that intertwines `Δ` and `Δᵒᵖ` is a universal R-matrix. -/
theorem IsBasicRMatrix.isKasselRMatrix (hR : IsBasicRMatrix R) : IsKasselRMatrix R :=
  ⟨hR.isUnit, hR.2, hR.hexagonIdentities Fact.out, hR.1⟩

/-- A universal R-matrix is determined by its standard form and the intertwining: invertibility
and the hexagon identities follow. -/
theorem isKasselRMatrix_iff : IsKasselRMatrix R ↔ IsBasicRMatrix R :=
  ⟨IsKasselRMatrix.isBasicRMatrix, IsBasicRMatrix.isKasselRMatrix⟩

/-- Two universal R-matrices are equal. -/
theorem IsKasselRMatrix.eq {R' : completionTwo C (s ^ C.index)} (hR : IsKasselRMatrix R)
    (hR' : IsKasselRMatrix R') : R = R' :=
  hR.isBasicRMatrix.eq Fact.out hR'.isBasicRMatrix

end Braiding

end QuantumGroup.OIntRep
