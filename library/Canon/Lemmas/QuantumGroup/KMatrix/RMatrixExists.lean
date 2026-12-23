/-
Existence of the universal R-matrix in the completion over `O_int`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.Lemmas.QuantumGroup.KMatrix.RMatrix
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.PBW.DividedBasis
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# Existence of the universal R-matrix

Let `Θ` be the quasi-R-matrix of `U`, in `U⁻ ⊗ U⁺`.  Its flip lies in `U⁺ ⊗ U⁻`, and on a tensor
product of objects of `O_int` only finitely many of its components act on a given vector, as the
weights of the first factor are bounded above.  The sum of the components, composed with the
operator `q ^ (-(x, y))` on the tensors of vectors of weights `x` and `y`, is a universal
R-matrix.

## Main results

* `QuantumGroup.OIntRep.exists_isBasicRMatrix_quasiFamily`: it is the quasi-R-matrix, with the
  factors exchanged, after `q ^ (-(x, y))`.
* `QuantumGroup.OIntRep.exists_isBasicRMatrix`: an element of the standard form that intertwines
  `Δ` and `Δᵒᵖ` exists.
* `QuantumGroup.OIntRep.IsBasicRMatrix.apply_tmul_of_highest`,
  `QuantumGroup.OIntRep.IsBasicRMatrix.apply_tmul_of_lowest`: it multiplies `v ⊗ w` by
  `q ^ (-(x, y))` if `v` is killed by all `E_i` or `w` by all `F_i`.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

section SumEnd

variable {ι k A W : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup W] [Module k W]
  (Ψ : A →ₐ[k] Module.End k W) (θ : ι → A)
  (h : ∀ t, (Function.support fun i => Ψ (θ i) t).Finite)

/-- The sum of a family of operators of which finitely many are nonzero on each vector. -/
def sumEnd : Module.End k W where
  toFun t := ∑ᶠ i, Ψ (θ i) t
  map_add' a b := by
    simp only [map_add]
    exact finsum_add_distrib (h a) (h b)
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' c (h a)).symm

/-- A relation between a family and its translate gives one for the sum. -/
theorem mul_sumEnd [AddGroup ι] (α : ι) {a b c d : A}
    (hrel : ∀ i, a * θ i + b * θ (i - α) = θ i * c + θ (i - α) * d) :
    Ψ (a + b) * sumEnd Ψ θ h = sumEnd Ψ θ h * Ψ (c + d) := by
  refine LinearMap.ext fun t => ?_
  have hs : ∀ t, (Function.support fun i => Ψ (θ (i - α)) t).Finite := fun t =>
    ((h t).preimage (Equiv.subRight α).injective.injOn).subset fun i hi => hi
  have hl : ∀ (x : A) (f : ι → W), (Function.support f).Finite →
      (Function.support fun i => Ψ x (f i)).Finite := fun x f hf =>
    hf.subset (Function.support_comp_subset (map_zero _) f)
  have e : ∀ s, sumEnd Ψ θ h s = ∑ᶠ i, Ψ (θ (i - α)) s := fun s =>
    (finsum_comp_equiv (Equiv.subRight α) (f := fun i => Ψ (θ i) s)).symm
  rw [map_add, map_add, Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.add_apply, map_add (sumEnd Ψ θ h)]
  conv_lhs => arg 2; rw [e]
  conv_rhs => arg 2; rw [e]
  rw [show sumEnd Ψ θ h t = ∑ᶠ i, Ψ (θ i) t from rfl,
    show sumEnd Ψ θ h (Ψ c t) = ∑ᶠ i, Ψ (θ i) (Ψ c t) from rfl,
    map_finsum (Ψ a) (h t), map_finsum (Ψ b) (hs t),
    ← finsum_add_distrib (hl a _ (h t)) (hl b _ (hs t)),
    ← finsum_add_distrib (h _) (hs _)]
  refine finsum_congr fun i => ?_
  have := LinearMap.congr_fun (congrArg Ψ (hrel i)) t
  simpa only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply] using this

end SumEnd

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The action of `U ⊗ U` on the tensor product of two objects of `O_int`. -/
def tensorAct (M N : OIntRep C q) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k]
      Module.End k (M.V ⊗[k] N.V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map M.ρ N.ρ)

omit [DecidableEq I] in
/-- The action of a tensor of elements on a tensor of vectors. -/
theorem tensorAct_tmul (M N : OIntRep C q) (a b : Uq k q (RootDatum.rootLattice C))
    (v : M.V) (w : N.V) : tensorAct M N (a ⊗ₜ[k] b) (v ⊗ₜ[k] w) = M.ρ a v ⊗ₜ[k] N.ρ b w :=
  rfl

omit [DecidableEq I] in
/-- The action is natural in both objects. -/
theorem map_tensorAct {M N M' N' : OIntRep C q} {f : M.V →ₗ[k] M'.V} {g : N.V →ₗ[k] N'.V}
    (hf : Hopf.IsRepHom M.ρ M'.ρ f) (hg : Hopf.IsRepHom N.ρ N'.ρ g)
    (a : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
    (t : M.V ⊗[k] N.V) :
    TensorProduct.map f g (tensorAct M N a t) = tensorAct M' N' a (TensorProduct.map f g t) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v w =>
      exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (hf a) v) (LinearMap.congr_fun (hg b) w)

omit [Fintype I] [DecidableEq I] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] in
/-- The pieces of `U⁺` are homogeneous. -/
theorem monomialSpan_E_le (ν : I →₀ ℤ) :
    Uq.monomialSpan k q C (Uq.E k q (RootDatum.rootLattice C)) ν ≤
      (Uq.posPart k q (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k q (RootDatum.rootLattice C) ν := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨(list_prod_mem fun y hy => ?_ : _ ∈ Uq.posPart k q (RootDatum.rootLattice C)),
    hl ▸ Uq.prod_E_mem_gradedPart q (RootDatum.rootLattice C) l⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact Algebra.subset_adjoin ⟨j, rfl⟩

omit [Fintype I] [DecidableEq I] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] in
/-- The pieces of `U⁻` are homogeneous. -/
theorem monomialSpan_F_le (ν : I →₀ ℤ) :
    Uq.monomialSpan k q C (Uq.F k q (RootDatum.rootLattice C)) ν ≤
      (Uq.negPart k q (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k q (RootDatum.rootLattice C) (-ν) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨(list_prod_mem fun y hy => ?_ : _ ∈ Uq.negPart k q (RootDatum.rootLattice C)),
    hl ▸ Uq.prod_F_mem_gradedPart l⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact Algebra.subset_adjoin ⟨j, rfl⟩

omit [DecidableEq I] [Fact C.IsFiniteType] in
/-- The weight of a simple root. -/
theorem toWeight_root [DecidableEq I] (i : I) :
    C.toWeight ⇑((RootDatum.rootLattice C).root i) = C.simpleRoot i := by
  rw [LatticeDatum.rootLattice_root, Finsupp.single_eq_pi_single, CartanDatum.toWeight_single]

omit [Fintype I] [DecidableEq I] in
/-- The value of a weight on a simple root. -/
theorem weight_root (x : I → ℤ) (i : I) :
    C.weight x ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * x i := by
  classical
  simp [CartanDatum.weight]

section RMatrix

variable [hq : Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]

omit [Fact C.IsFiniteType] hq in
/-- A change of exponent of `s` by a multiple of `D` is one of `q`. -/
theorem val_zpow_index_mul (a n : ℤ) :
    ((s ^ (a + C.index * n) : kˣ) : k) =
      ((s ^ a : kˣ) : k) * (((s ^ C.index) ^ n : kˣ) : k) := by
  rw [← zpow_mul, ← Units.val_mul, ← zpow_add]

/-- An element of the standard form that intertwines `Δ` and `Δᵒᵖ` exists, and its components
are those of the quasi-R-matrix, with the two factors exchanged. -/
theorem exists_isBasicRMatrix_quasiFamily :
    ∃ R : completionTwo C (s ^ C.index), IsBasicRMatrix R ∧
      (∀ (M N : OIntRep C (s ^ C.index)) (t : M.V ⊗[k] N.V),
        {ν : I →₀ ℤ | tensorAct M N
          (Algebra.TensorProduct.comm k _ _ (Uq.quasiFamily (s ^ C.index) C ν)) t ≠ 0}.Finite) ∧
      ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
        ∀ w ∈ N.weightPiece y, R.1 M N (v ⊗ₜ[k] w) =
          ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • ∑ᶠ ν : I →₀ ℤ, tensorAct M N
            (Algebra.TensorProduct.comm k _ _ (Uq.quasiFamily (s ^ C.index) C ν))
            (v ⊗ₜ[k] w) := by
  classical
  have hC : C.IsFiniteType := Fact.out
  have hΘ := Uq.isQuasiRMatrix_quasiFamily (k := k) (q := s ^ C.index) hC hq.out
  set θ : (I →₀ ℤ) → Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C) := fun ν =>
    Algebra.TensorProduct.comm k _ _ (Uq.quasiFamily (s ^ C.index) C ν) with hθdef
  have hθmem : ∀ ν, θ ν ∈ Submodule.map₂ (TensorProduct.mk k _ _)
      ((Uq.posPart k (s ^ C.index) (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C) ν)
      ((Uq.negPart k (s ^ C.index) (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C) (-ν)) := fun ν => by
    have h := hΘ.mem_span ν
    simp only [hθdef]
    generalize Uq.quasiFamily (s ^ C.index) C ν = u at h ⊢
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      rw [Algebra.TensorProduct.comm_tmul]
      exact Submodule.apply_mem_map₂ _ (monomialSpan_E_le ν hb) (monomialSpan_F_le ν ha)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  set c : (I →₀ ℕ) → (I →₀ ℤ) := fun ν => ν.mapRange Nat.cast Nat.cast_zero
  have hcinj : Function.Injective c := fun a b h => Finsupp.ext fun i =>
    Int.natCast_inj.1 (DFunLike.congr_fun h i)
  have hcrange : ∀ ν, θ ν ≠ 0 → ν ∈ Set.range c := fun ν hν => by
    have h0 : 0 ≤ ν := by_contra fun h => hν (by simp only [hθdef, hΘ.eq_zero h, map_zero])
    exact ⟨ν.mapRange Int.toNat rfl, Finsupp.ext fun i => Int.toNat_of_nonneg (h0 i)⟩
  -- a component acts by zero unless the weight of the first factor can be raised by it
  have hvanish : ∀ (M N : OIntRep C (s ^ C.index)) (x : I → ℤ) (v : M.V) (w : N.V)
      (ν : I →₀ ℤ), v ∈ M.weightPiece x → M.weightPiece (x + C.toWeight ⇑ν) = ⊥ →
      tensorAct M N (θ ν) (v ⊗ₜ[k] w) = 0 := fun M N x v w ν hv hbot =>
    (Submodule.map₂_le.2 fun a ha b _ => show tensorAct M N (a ⊗ₜ[k] b) (v ⊗ₜ[k] w) = 0 by
      have h1 : M.ρ a v ∈ M.weightPiece (x + C.toWeight ⇑ν) := rho_mem_weightPiece M ha.2 hv
      rw [hbot, Submodule.mem_bot] at h1
      rw [tensorAct_tmul, h1, TensorProduct.zero_tmul] :
      Submodule.map₂ (TensorProduct.mk k _ _) _ _ ≤
        LinearMap.ker ((LinearMap.applyₗ (v ⊗ₜ[k] w)) ∘ₗ (tensorAct M N).toLinearMap)) (hθmem ν)
  have hfinA : ∀ (M N : OIntRep C (s ^ C.index)) (t : M.V ⊗[k] N.V),
      (Function.support fun ν => tensorAct M N (θ ν) t).Finite := by
    intro M N
    let S : Submodule k (M.V ⊗[k] N.V) :=
      { carrier := {t | (Function.support fun ν => tensorAct M N (θ ν) t).Finite}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          refine (ha.union hb).subset fun ν hν => ?_
          by_contra hc'
          simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc'
          exact hν (by simp only [map_add, hc'.1, hc'.2, add_zero])
        smul_mem' := fun r a ha => ha.subset fun ν hν h0 => hν (by
          simp only [map_smul, h0, smul_zero]) }
    have hw : ∀ x, ∀ v ∈ M.weightPiece x, ∀ w, v ⊗ₜ[k] w ∈ S := fun x v hv w => by
      refine (((finite_weights_above M x).insert 0).image c).subset fun ν hν => ?_
      obtain ⟨β, rfl⟩ := hcrange ν fun h0 => hν (by simp only [h0, map_zero, LinearMap.zero_apply])
      refine ⟨β, (em (β = 0)).elim Or.inl fun hβ => Or.inr ⟨hβ, fun hbot => hν ?_⟩, rfl⟩
      exact hvanish M N x v w _ hv hbot
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | add a b ha hb => exact S.add_mem ha hb
    | tmul v w =>
      have hv : v ∈ ⨆ x, M.weightPiece x := by
        rw [show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]; exact Submodule.mem_top
      exact Submodule.iSup_induction (motive := fun v => v ⊗ₜ[k] w ∈ S) _ hv
        (fun x v hv => hw x v hv w) (by rw [TensorProduct.zero_tmul]; exact S.zero_mem)
        fun a b ha hb => by rw [TensorProduct.add_tmul]; exact S.add_mem ha hb
  set T := fun M N => sumEnd (tensorAct M N) θ (hfinA M N) with hT
  set g : (I → ℤ) → (I → ℤ) → k := fun x y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) with hg
  let R : completionTwo C (s ^ C.index) := ⟨fun M N => T M N * diagTwo M N g,
    fun M N M' N' φ ψ hφ hψ => by
      have h1 : TensorProduct.map φ ψ ∘ₗ T M N = T M' N' ∘ₗ TensorProduct.map φ ψ :=
        LinearMap.ext fun t => (map_finsum _ (hfinA M N t)).trans
          (finsum_congr fun ν => map_tensorAct hφ hψ _ t)
      change TensorProduct.map φ ψ ∘ₗ (T M N ∘ₗ diagTwo M N g) =
        (T M' N' ∘ₗ diagTwo M' N' g) ∘ₗ TensorProduct.map φ ψ
      have h2 : TensorProduct.map φ ψ ∘ₗ diagTwo M N g = diagTwo M' N' g ∘ₗ TensorProduct.map φ ψ :=
        (diagonalTwo C (s ^ C.index) g).2 M N M' N' φ ψ hφ hψ
      rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, h2, LinearMap.comp_assoc]⟩
  have hval : ∀ (M N : OIntRep C (s ^ C.index)) (x y : I → ℤ), ∀ v ∈ M.weightPiece x,
      ∀ w ∈ N.weightPiece y, R.1 M N (v ⊗ₜ[k] w) =
        g x y • ∑ᶠ ν, tensorAct M N (θ ν) (v ⊗ₜ[k] w) := fun M N x y v hv w hw => by
    change T M N (diagTwo M N g (v ⊗ₜ[k] w)) = _
    rw [diagTwo_apply g hv hw, map_smul]
    rfl
  refine ⟨R, ⟨⟨fun ν => θ (c ν), ?_, fun ν => hθmem (c ν), fun M N x y v hv w hw => ⟨?_, ?_⟩⟩, ?_⟩,
    hfinA, hval⟩
  · simp only [hθdef, c, Finsupp.mapRange_zero, hΘ.zero, map_one]
  · exact (hfinA M N _).preimage hcinj.injOn
  · rw [hval M N x y v hv w hw]
    refine congrArg _ ?_
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ _ (Set.range c) ?_,
      finsum_mem_range hcinj]
    · rfl
    · ext ν
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Function.mem_support]
      exact ⟨fun h => ⟨hcrange ν fun h0 => h (by rw [h0, map_zero, LinearMap.zero_apply]), h⟩,
        fun h => h.2⟩
  intro M N
  set Ψ := tensorAct M N
  set A : Subalgebra k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) :=
    { carrier := {u | T M N * diagTwo M N g * tensorRho M.ρ N.ρ u =
        Hopf.tensorRep M.ρ N.ρ u * (T M N * diagTwo M N g)}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, mul_add, add_mul, ha, hb]
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes]
        exact (Algebra.commutes r _).symm }
  suffices hA : A = ⊤ from fun u =>
    (show u ∈ A from hA ▸ Algebra.mem_top : u ∈ A)
  refine eq_top_iff.2 (Uq.adjoin_generators.symm.trans_le (Algebra.adjoin_le ?_))
  have hrho : ∀ u, tensorRho M.ρ N.ρ u = Ψ (Uq.comulOp k _ _ u) := fun u => rfl
  have hHopf : ∀ u, Hopf.tensorRep M.ρ N.ρ u = Ψ (Uq.comul k _ _ u) := fun u => rfl
  have hcomul : ∀ (a b : Uq k (s ^ C.index) (RootDatum.rootLattice C)) (v : M.V) (w : N.V),
      Ψ (a ⊗ₜ[k] b) (v ⊗ₜ[k] w) = M.ρ a v ⊗ₜ[k] N.ρ b w := tensorAct_tmul M N
  rintro u ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;> change _ * _ = _ * _ <;> rw [hrho, hHopf]
  · have hD : diagTwo M N g * Ψ (Uq.comulOp k _ _ (Uq.E k _ _ i)) =
        Ψ (1 ⊗ₜ[k] Uq.E k _ _ i + Uq.E k _ _ i ⊗ₜ[k]
          Uq.K k _ _ (-(RootDatum.rootLattice C).root i)) * diagTwo M N g := by
      refine ext_tmul fun x y v hv w hw => ?_
      have hEv := rho_mem_weightPiece M (Uq.E_mem_gradedPart _ _ _ i) hv
      have hEw := rho_mem_weightPiece N (Uq.E_mem_gradedPart _ _ _ i) hw
      rw [toWeight_root] at hEv hEw
      simp only [Module.End.mul_apply, Uq.comulOp_E, map_add, LinearMap.add_apply, hcomul,
        map_one, Module.End.one_apply, mem_weightPiece.1 hv, diagTwo_apply g hv hw, map_smul,
        diagTwo_apply g hEv hw, ← TensorProduct.smul_tmul', diagTwo_apply g hv hEw,
        mem_weightPiece.1 hw, TensorProduct.tmul_smul, smul_smul]
      rw [smul_add, smul_smul, add_comm (g x y • _)]
      congr 2
      · rw [map_neg, weight_root, hg]
        simp only
        rw [CartanDatum.scaledWeightForm_add_left, CartanDatum.scaledWeightForm_simpleRoot_left,
          neg_add, ← mul_neg, val_zpow_index_mul]
      · rw [weight_root, hg]
        simp only
        rw [CartanDatum.scaledWeightForm_add_right, CartanDatum.scaledWeightForm_simpleRoot_right,
          neg_add, ← mul_neg, val_zpow_index_mul, mul_left_comm, ← Units.val_mul, ← zpow_add,
          add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    rw [mul_assoc, hD, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * diagTwo M N g) ?_
    rw [Uq.comul_E, add_comm (Uq.E k _ _ i ⊗ₜ[k] _)]
    exact (mul_sumEnd Ψ θ (hfinA M N) ((RootDatum.rootLattice C).root i) fun ν => by
      have := congrArg (Algebra.TensorProduct.comm k _ _) (hΘ.comul_E_mul ν i)
      simpa only [map_add, map_mul, Algebra.TensorProduct.comm_tmul] using this).symm
  · have hD : diagTwo M N g * Ψ (Uq.comulOp k _ _ (Uq.F k _ _ i)) =
        Ψ (Uq.F k _ _ i ⊗ₜ[k] 1 + Uq.K k _ _ ((RootDatum.rootLattice C).root i) ⊗ₜ[k]
          Uq.F k _ _ i) * diagTwo M N g := by
      refine ext_tmul fun x y v hv w hw => ?_
      have hFv := rho_mem_weightPiece M (Uq.F_mem_gradedPart _ _ _ i) hv
      have hFw := rho_mem_weightPiece N (Uq.F_mem_gradedPart _ _ _ i) hw
      rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, toWeight_root] at hFv hFw
      simp only [Module.End.mul_apply, Uq.comulOp_F, map_add, LinearMap.add_apply, hcomul,
        map_one, Module.End.one_apply, mem_weightPiece.1 hw, diagTwo_apply g hv hw, map_smul,
        diagTwo_apply g hFv hw, TensorProduct.tmul_smul, diagTwo_apply g hv hFw,
        mem_weightPiece.1 hv, ← TensorProduct.smul_tmul', smul_smul]
      rw [smul_add, smul_smul]
      congr 2
      · rw [map_neg, weight_root, hg]
        simp only
        rw [CartanDatum.scaledWeightForm_add_left, CartanDatum.scaledWeightForm_neg_left,
          CartanDatum.scaledWeightForm_simpleRoot_left, neg_add, neg_neg, val_zpow_index_mul,
          mul_left_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          mul_one]
      · rw [weight_root, hg]
        simp only
        rw [CartanDatum.scaledWeightForm_add_right, CartanDatum.scaledWeightForm_neg_right,
          CartanDatum.scaledWeightForm_simpleRoot_right, neg_add, neg_neg, val_zpow_index_mul]
    rw [mul_assoc, hD, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * diagTwo M N g) ?_
    rw [Uq.comul_F]
    exact (mul_sumEnd Ψ θ (hfinA M N) ((RootDatum.rootLattice C).root i) fun ν => by
      have := congrArg (Algebra.TensorProduct.comm k _ _) (hΘ.comul_F_mul ν i)
      simpa only [map_add, map_mul, Algebra.TensorProduct.comm_tmul] using this).symm
  · rw [Uq.comulOp_K, Uq.comul_K]
    have hD : diagTwo M N g * Ψ (Uq.K k _ _ μ ⊗ₜ[k] Uq.K k _ _ μ) =
        Ψ (Uq.K k _ _ μ ⊗ₜ[k] Uq.K k _ _ μ) * diagTwo M N g := ext_tmul fun x y v hv w hw => by
      simp only [Module.End.mul_apply, hcomul, mem_weightPiece.1 hv, mem_weightPiece.1 hw,
        TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, diagTwo_apply g hv hw,
        smul_smul]
      congr 1
      ring
    rw [mul_assoc, hD, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * diagTwo M N g) ?_
    have h0 := mul_sumEnd Ψ θ (hfinA M N) 0 (a := Uq.K k _ _ μ ⊗ₜ[k] Uq.K k _ _ μ) (b := 0)
      (c := Uq.K k _ _ μ ⊗ₜ[k] Uq.K k _ _ μ) (d := 0) fun ν => by
      have := congrArg (Algebra.TensorProduct.comm k _ _) (hΘ.K_tmul_K_mul μ ν)
      simp only [map_mul, Algebra.TensorProduct.comm_tmul] at this
      rw [zero_mul, mul_zero, add_zero, add_zero]
      exact this
    rw [add_zero] at h0
    exact h0.symm

/-- **An element of the standard form that intertwines `Δ` and `Δᵒᵖ` exists.** -/
theorem exists_isBasicRMatrix :
    ∃ R : completionTwo C (s ^ C.index), IsBasicRMatrix R :=
  (exists_isBasicRMatrix_quasiFamily (C := C) (s := s)).imp fun _ h => h.1

omit [DecidableEq I] hq in
/-- An element of the subalgebra generated by elements that kill `v` multiplies `v` by a
scalar. -/
theorem rho_mem_span_of_mem_adjoin {M : OIntRep C q} {G : I → Uq k q (RootDatum.rootLattice C)}
    {v : M.V} (hG : ∀ i, M.ρ (G i) v = 0) {a : Uq k q (RootDatum.rootLattice C)}
    (ha : a ∈ Algebra.adjoin k (Set.range G)) : M.ρ a v ∈ k ∙ v := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rw [hG]
    exact zero_mem _
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v)
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
    rw [map_mul, Module.End.mul_apply, ← hc, map_smul]
    exact Submodule.smul_mem _ c ha

/-- A multiple of a vector in two weight spaces is zero. -/
theorem eq_zero_of_mem_span {M : OIntRep C (s ^ C.index)} {x y : I → ℤ} (hxy : x ≠ y)
    {v u : M.V} (hv : v ∈ M.weightPiece x) (hu : u ∈ M.weightPiece y) (h : u ∈ k ∙ v) : u = 0 :=
  Submodule.disjoint_def.1 ((iSupIndep_weightPiece M).pairwiseDisjoint hxy) u
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 hv) h) hu

variable {R : completionTwo C (s ^ C.index)} {M N : OIntRep C (s ^ C.index)} {x y : I → ℤ}
  {v : M.V} {w : N.V}

/-- `R` multiplies `v ⊗ w` by `q ^ (-(x, y))` if only the first component of `Θ` acts. -/
theorem IsBasicRMatrix.apply_tmul_of_vanish (hR : IsBasicRMatrix R)
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (h : ∀ ν : I →₀ ℕ, ν ≠ 0 →
      (∀ a ∈ (Uq.posPart k (s ^ C.index) (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C)
          (ν.mapRange Nat.cast Nat.cast_zero), M.ρ a v = 0) ∨
      ∀ b ∈ (Uq.negPart k (s ^ C.index) (RootDatum.rootLattice C)).toSubmodule ⊓
        Uq.gradedPart k (s ^ C.index) (RootDatum.rootLattice C)
          (-ν.mapRange Nat.cast Nat.cast_zero), N.ρ b w = 0) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) := by
  obtain ⟨⟨θ, h0, hθ, hval⟩, -⟩ := hR
  rw [(hval M N x y v hv w hw).2, finsum_eq_single _ 0 fun ν hν => ?_, h0, map_one, map_one,
    Module.End.one_apply]
  refine (Submodule.map₂_le.2 fun a ha b hb => show tensorAct M N (a ⊗ₜ[k] b) (v ⊗ₜ[k] w) = 0 by
      rcases h ν hν with h | h
      · rw [tensorAct_tmul, h a ha, TensorProduct.zero_tmul]
      · rw [tensorAct_tmul, h b hb, TensorProduct.tmul_zero] :
      Submodule.map₂ (TensorProduct.mk k _ _) _ _ ≤
        LinearMap.ker ((LinearMap.applyₗ (v ⊗ₜ[k] w)) ∘ₗ (tensorAct M N).toLinearMap)) (hθ ν)

omit [DecidableEq I] in
/-- A nonzero degree changes a weight. -/
theorem self_ne_add_toWeight {ν : I →₀ ℕ} (hν : ν ≠ 0) (x : I → ℤ) (ε : ℤ) (hε : ε ≠ 0) :
    x ≠ x + C.toWeight (fun i => ε * (ν i : ℤ)) := by
  intro h
  refine hν (Finsupp.ext fun i => ?_)
  have h0 : C.toWeight (fun i => ε * (ν i : ℤ)) = C.toWeight 0 :=
    (left_eq_add.1 h).trans C.toWeight_zero.symm
  have := congrFun (CartanDatum.IsFiniteType.toWeight_injective Fact.out h0) i
  simpa [hε] using this

/-- **`R` on a highest vector in the first factor.** -/
theorem IsBasicRMatrix.apply_tmul_of_highest (hR : IsBasicRMatrix R)
    (hv : v ∈ M.weightPiece x) (hE : ∀ i, M.ρ (Uq.E k _ _ i) v = 0)
    (hw : w ∈ N.weightPiece y) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) :=
  hR.apply_tmul_of_vanish hv hw fun ν hν => Or.inl fun a ha =>
    eq_zero_of_mem_span (self_ne_add_toWeight hν x 1 one_ne_zero) hv
      (by
        have := rho_mem_weightPiece M ha.2 hv
        rwa [show ⇑(ν.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) = fun i => 1 * (ν i : ℤ) from
          funext fun i => (one_mul _).symm] at this)
      (rho_mem_span_of_mem_adjoin hE ha.1)

/-- **`R` on a lowest vector in the second factor.** -/
theorem IsBasicRMatrix.apply_tmul_of_lowest (hR : IsBasicRMatrix R)
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y)
    (hF : ∀ i, N.ρ (Uq.F k _ _ i) w = 0) :
    R.1 M N (v ⊗ₜ[k] w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w) :=
  hR.apply_tmul_of_vanish hv hw fun ν hν => Or.inr fun b hb =>
    eq_zero_of_mem_span (self_ne_add_toWeight hν y (-1) (neg_ne_zero.2 one_ne_zero)) hw
      (by
        have := rho_mem_weightPiece N hb.2 hw
        rwa [show ⇑(-ν.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) = fun i => -1 * (ν i : ℤ) from
          funext fun i => by simp] at this)
      (rho_mem_span_of_mem_adjoin hF hb.1)

end RMatrix

end QuantumGroup.OIntRep

end
