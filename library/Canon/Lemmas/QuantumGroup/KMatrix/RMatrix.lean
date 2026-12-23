/-
The universal R-matrix of a quantum group in the completion over `O_int` is invertible.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.KasselForm
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.KMatrix.Integrable

/-!
# Consequences of the definition of the universal R-matrix

* `QuantumGroup.OIntRep.IsBasicRMatrix.isUnit`: `R` is invertible in `𝒰⁽²⁾`.
* `QuantumGroup.OIntRep.IsBasicRMatrix.isRepHom_braiding`: the braiding `flip ∘ R` is a
  homomorphism of representations `M ⊗ N → N ⊗ M`.

For the first, `R (v ⊗ w)` is a nonzero multiple of `v ⊗ w` plus tensors in which the weight of
the first factor is higher, and there are finitely many such weights.  So `R` is surjective, hence
bijective as the space is finite-dimensional.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- A homogeneous element of degree `μ` maps the vectors of weight `x` of an object of `O_int` to
those of weight `x + μ`. -/
theorem rho_mem_weightPiece (M : OIntRep C q) {a : Uq k q (RootDatum.rootLattice C)}
    {μ : I →₀ ℤ} (ha : a ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ) {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) : M.ρ a v ∈ M.weightPiece (x + C.toWeight ⇑μ) :=
  Uq.smul_mem_weightSpace_of_mem_gradedPart (V := RepModule M.ρ) ha hv

omit [DecidableEq I] in
/-- The exchange of the factors carries the tensor product through the comultiplication of the
Hopf algebra to the tensor product of `O_int`. -/
theorem comm_comp_tensorRep (M N : OIntRep C q) (u : Uq k q (RootDatum.rootLattice C)) :
    (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ Hopf.tensorRep M.ρ N.ρ u =
      tensorRho N.ρ M.ρ u ∘ₗ (TensorProduct.comm k M.V N.V).toLinearMap := by
  rw [tensorRho_apply, Uq.comulOp_eq, AlgHom.comp_apply]
  change _ ∘ₗ Module.endTensorEndAlgHom (Algebra.TensorProduct.map M.ρ N.ρ
    (Uq.comul k q (RootDatum.rootLattice C) u)) = _
  induction Uq.comul k q (RootDatum.rootLattice C) u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | tmul a b => exact TensorProduct.ext' fun v w => rfl

omit [DecidableEq I] in
/-- A torus element acts on a tensor product in the same way through both comultiplications. -/
theorem tensorRep_K_eq_tensorRho (M N : OIntRep C q) (μ : I →₀ ℤ) :
    Hopf.tensorRep M.ρ N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) =
      tensorRho M.ρ N.ρ (Uq.K k q (RootDatum.rootLattice C) μ) := by
  rw [tensorRho_apply, Uq.comulOp_K]
  change Module.endTensorEndAlgHom (Algebra.TensorProduct.map M.ρ N.ρ
    (Uq.comul k q (RootDatum.rootLattice C) _)) = _
  rw [Uq.comul_K]

section Braiding

variable [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {R : completionTwo C (s ^ C.index)}

/-- The properties of `R` that determine the universal R-matrix: the standard form and the
intertwining of the two comultiplications. -/
def IsBasicRMatrix (R : completionTwo C (s ^ C.index)) : Prop :=
  HasFlippedForm R ∧ IntertwinesOp R

/-- A universal R-matrix has the standard form and intertwines. -/
theorem IsKasselRMatrix.isBasicRMatrix (hR : IsKasselRMatrix R) : IsBasicRMatrix R :=
  ⟨hR.2.2.2, hR.2.1⟩

/-- The braiding of the universal R-matrix is a homomorphism of representations. -/
theorem IsBasicRMatrix.isRepHom_braiding (hR : IsBasicRMatrix R)
    (M N : OIntRep C (s ^ C.index)) :
    Hopf.IsRepHom (M.tensor N).ρ (N.tensor M).ρ (exchange R M N) := by
  obtain ⟨-, h⟩ := hR
  intro u
  change exchange R M N ∘ₗ tensorRho M.ρ N.ρ u = tensorRho N.ρ M.ρ u ∘ₗ exchange R M N
  rw [exchange, LinearMap.comp_assoc, ← Module.End.mul_eq_comp, h M N u, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc, comm_comp_tensorRep, LinearMap.comp_assoc]

/-- The universal R-matrix preserves the weight spaces of a tensor product. -/
theorem IsBasicRMatrix.apply_mem_weightPiece (hR : IsBasicRMatrix R)
    (M N : OIntRep C (s ^ C.index)) {z : I → ℤ} {t : (M.tensor N).V}
    (ht : t ∈ (M.tensor N).weightPiece z) : R.1 M N t ∈ (M.tensor N).weightPiece z := by
  obtain ⟨-, h⟩ := hR
  refine mem_weightPiece.2 fun μ => ?_
  change tensorRho M.ρ N.ρ (Uq.K k _ _ μ) (R.1 M N t) = _
  rw [← tensorRep_K_eq_tensorRho]
  calc Hopf.tensorRep M.ρ N.ρ (Uq.K k _ _ μ) (R.1 M N t)
      = R.1 M N (tensorRho M.ρ N.ρ (Uq.K k _ _ μ) t) := (LinearMap.congr_fun (h M N _) t).symm
    _ = R.1 M N ((((s ^ C.index) ^ C.weight z μ : kˣ) : k) • t) :=
        congrArg _ (mem_weightPiece.1 ht μ)
    _ = _ := map_smul _ _ _

/-- The weights of an object of `O_int` that lie strictly above a given one are finitely many. -/
theorem finite_weights_above (M : OIntRep C (s ^ C.index)) (x : I → ℤ) :
    {β : I →₀ ℕ | β ≠ 0 ∧
      M.weightPiece (x + C.toWeight fun i => (β i : ℤ)) ≠ ⊥}.Finite :=
  ((finite_setOf_weightPiece_ne_bot M).preimage fun _ _ _ _ h => Finsupp.ext fun i =>
    Int.ofNat.inj (congrFun
      (CartanDatum.IsFiniteType.toWeight_injective Fact.out (add_left_cancel h)) i)).subset
    fun _ h => h.2

/-- A tensor of weight vectors is the image of a vector of the same weight. -/
theorem IsBasicRMatrix.tmul_mem_map (hR : IsBasicRMatrix R)
    (M N : OIntRep C (s ^ C.index)) {x y : I → ℤ} {v : M.V} {w : N.V}
    (hv : v ∈ M.weightPiece x) (hw : w ∈ N.weightPiece y) :
    v ⊗ₜ[k] w ∈ ((M.tensor N).weightPiece (x + y)).map (R.1 M N) := by
  classical
  obtain ⟨⟨θ, hθ0, hθ, hval⟩, -⟩ := hR
  set S := fun x : I → ℤ => {β : I →₀ ℕ | β ≠ 0 ∧
    M.weightPiece (x + C.toWeight fun i => (β i : ℤ)) ≠ ⊥}
  induction hn : (S x).ncard using Nat.strong_induction_on generalizing x y v w with
  | _ n ih =>
  obtain ⟨hfin, hRvw⟩ := hval M N x y v hv w hw
  set T := fun ν : I →₀ ℕ => Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map M.ρ N.ρ (θ ν)) (v ⊗ₜ[k] w)
  have hT0 : T 0 = v ⊗ₜ[k] w := by
    simp only [T, hθ0, map_one, Module.End.one_apply]
  set F := insert 0 hfin.toFinset
  have hsum : ∑ᶠ ν, T ν = T 0 + ∑ ν ∈ F.erase 0, T ν := by
    rw [finsum_eq_sum_of_support_subset T (s := F) fun ν hν =>
        Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hν),
      Finset.add_sum_erase F T (Finset.mem_insert_self 0 _)]
  set U' := ((M.tensor N).weightPiece (x + y)).map (R.1 M N)
  have hstep : ∀ ν : I →₀ ℕ, ν ≠ 0 → T ν ∈ U' := fun ν hν => by
    set d := C.toWeight fun i => (ν i : ℤ)
    have hd : C.toWeight ⇑(ν.mapRange Nat.cast Nat.cast_zero : I →₀ ℤ) = d := rfl
    suffices hp : ∀ v' ∈ M.weightPiece (x + d), ∀ w' ∈ N.weightPiece (y - d),
        v' ⊗ₜ[k] w' ∈ U' by
      refine (Submodule.map₂_le.2 fun a ha b hb => ?_ :
        Submodule.map₂ (TensorProduct.mk k _ _) _ _ ≤ U'.comap
          ((LinearMap.applyₗ (v ⊗ₜ[k] w)) ∘ₗ (Module.endTensorEndAlgHom (R := k) (S := k)
            (A := k)).toLinearMap ∘ₗ (Algebra.TensorProduct.map M.ρ N.ρ).toLinearMap)) (hθ ν)
      refine hp (M.ρ a v) ?_ (N.ρ b w) ?_
      · exact hd ▸ rho_mem_weightPiece M ha.2 hv
      · have := rho_mem_weightPiece N hb.2 hw
        rwa [Finsupp.coe_neg, CartanDatum.toWeight_neg, hd, ← sub_eq_add_neg] at this
    intro v' hv' w' hw'
    by_cases hv0 : M.weightPiece (x + d) = ⊥
    · rw [hv0, Submodule.mem_bot] at hv'
      rw [hv', TensorProduct.zero_tmul]
      exact zero_mem _
    have hadd : ∀ β : I →₀ ℕ, C.toWeight (fun i => ((ν + β) i : ℤ)) =
        d + C.toWeight fun i => (β i : ℤ) := fun β => by
      rw [← CartanDatum.toWeight_add]
      exact congrArg C.toWeight (funext fun i => by simp)
    have hlt : (S (x + d)).ncard < n := by
      rw [← hn, ← Set.ncard_image_of_injective (S (x + d)) (add_right_injective ν)]
      refine Set.ncard_lt_ncard (Set.ssubset_iff_of_subset ?_ |>.2 ⟨ν, ⟨hν, hv0⟩, ?_⟩)
        (finite_weights_above M x)
      · rintro _ ⟨β, ⟨-, hβ⟩, rfl⟩
        refine ⟨fun h => hν (add_eq_zero.1 h).1, ?_⟩
        rwa [hadd, ← add_assoc]
      · rintro ⟨β, ⟨hβ, -⟩, h⟩
        exact hβ (add_left_cancel (h.trans (add_zero ν).symm))
    have := ih _ hlt hv' hw' rfl
    rwa [add_add_sub_cancel] at this
  set c : k := ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)
  have hc : c ≠ 0 := Units.ne_zero _
  have h1 : R.1 M N (v ⊗ₜ[k] w) ∈ U' := ⟨_, tmul_mem_weightSpace hv hw, rfl⟩
  rw [hRvw, Submodule.smul_mem_iff _ hc, hsum, hT0] at h1
  exact (Submodule.add_mem_iff_left _
    (sum_mem fun ν hν => hstep ν (Finset.mem_erase.1 hν).1)).1 h1

/-- The universal R-matrix is bijective on every tensor product. -/
theorem IsBasicRMatrix.bijective (hR : IsBasicRMatrix R)
    (M N : OIntRep C (s ^ C.index)) : Function.Bijective (R.1 M N) := by
  have hsurj : Function.Surjective (R.1 M N) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)
    rw [← TensorProduct.map₂_mk_top_top_eq_top,
      ← show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace,
      ← show ⨆ y, N.weightPiece y = ⊤ from N.iSup_weightSpace, Submodule.map₂_iSup_left]
    refine iSup_le fun x => ?_
    rw [Submodule.map₂_iSup_right]
    exact iSup_le fun y => Submodule.map₂_le.2 fun v hv w hw =>
      LinearMap.map_le_range (hR.tmul_mem_map M N hv hw)
  exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩

/-- The universal R-matrix is invertible in `𝒰⁽²⁾`. -/
theorem IsBasicRMatrix.isUnit (hR : IsBasicRMatrix R) : IsUnit R := by
  set e := fun M N : OIntRep C (s ^ C.index) =>
    LinearEquiv.ofBijective (R.1 M N) (hR.bijective M N)
  set R' : completionTwo C (s ^ C.index) := ⟨fun M N => (e M N).symm.toLinearMap,
    fun M N M' N' f g hf hg => by
      refine LinearMap.ext fun t => (hR.bijective M' N').1 ?_
      have h := LinearMap.congr_fun (R.2 M N M' N' f g hf hg) ((e M N).symm t)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
      rw [← h]
      exact (congrArg _ ((e M N).apply_symm_apply t)).trans
        ((e M' N').apply_symm_apply _).symm⟩
  refine ⟨⟨R, R', ?_, ?_⟩, rfl⟩
  · refine Subtype.ext (funext fun M => funext fun N => LinearMap.ext fun t => ?_)
    exact (e M N).apply_symm_apply t
  · refine Subtype.ext (funext fun M => funext fun N => LinearMap.ext fun t => ?_)
    exact (e M N).symm_apply_apply t

end Braiding

end QuantumGroup.OIntRep
