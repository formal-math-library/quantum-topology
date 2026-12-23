import Canon.Lemmas.SharedLemmasB.KZAssociators
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weights of chord diagrams for symmetric invariant tensors

The weights of chord diagrams on strands are defined for invariant families of elements of a Lie
algebra. Over an algebraically closed field of characteristic zero every symmetric invariant tensor
is the sum of the squares of such a family, so every such tensor of a complex Lie algebra takes the
Knizhnik–Zamolodchikov associator of chord diagrams to that of the Lie algebra.

* `SharedLemmasB.exists_isInvariantFamily`
* `SharedLemmasB.exists_algHom_kzAssociator`
-/

open scoped TensorProduct

namespace SharedLemmasB

attribute [local instance 100] LieRing.ofAssociativeRing

section Tensors

variable {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [AddCommGroup V] [Module K V]

/-- A symmetric tensor is a sum of squares of vectors with dual functionals; some of the vectors may
be zero. -/
theorem exists_eq_sum_tmul_self {t : V ⊗[K] V} (ht : TensorProduct.comm K V V t = t) :
    ∃ (n : ℕ) (b : Fin n → V) (β : Fin n → Module.Dual K V),
      (∀ a c, β a (b c) • b c = if a = c then b a else 0) ∧ t = ∑ a, b a ⊗ₜ[K] b a := by
  classical
  obtain ⟨M, N, hM, hN, h⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {t} (Set.finite_singleton t)
  have := hM
  have := hN
  obtain ⟨s, rfl⟩ : ∃ s, TensorProduct.mapIncl (M ⊔ N) (M ⊔ N) s = t :=
    TensorProduct.range_mapIncl_mono le_sup_left le_sup_right (h (Set.mem_singleton t))
  have hinj : Function.Injective (TensorProduct.mapIncl (M ⊔ N) (M ⊔ N)) :=
    Module.Flat.tensorProduct_mapIncl_injective_of_right _ _
  have hs : TensorProduct.comm K _ _ s = s := hinj (by
    rw [TensorProduct.mapIncl, TensorProduct.map_comm]
    exact ht)
  let B : LinearMap.BilinForm K (Module.Dual K ↥(M ⊔ N)) :=
    (TensorProduct.mk K _ _).compr₂ ((TensorProduct.dualDistrib K _ _).flip s)
  have hB : LinearMap.IsSymm B := ⟨fun f g => by
    change TensorProduct.dualDistrib K _ _ (f ⊗ₜ g) s = TensorProduct.dualDistrib K _ _ (g ⊗ₜ f) s
    conv_lhs => rw [← hs, TensorProduct.dualDistrib_apply_comm, TensorProduct.comm_tmul]⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let e := v.dualBasis.map (Module.evalEquiv K ↥(M ⊔ N)).symm
  have he : ∀ i j, v i (e j) = if i = j then 1 else 0 := fun i j => by
    rw [Module.Basis.map_apply, Module.apply_evalEquiv_symm_apply,
      Module.Basis.dualBasis_apply_self]
  have hc : ∀ i j, (e.tensorProduct e).coord (i, j) =
      TensorProduct.dualDistrib K _ _ (v i ⊗ₜ v j) := fun i j =>
    (e.tensorProduct e).ext fun p => by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Module.Basis.tensorProduct_apply,
        TensorProduct.dualDistrib_apply, he, he, Finsupp.single_apply, ite_zero_mul_ite_zero,
        one_mul]
      exact if_congr (by rw [Prod.ext_iff, eq_comm, eq_comm (a := p.2)]) rfl rfl
  have hsum : s = ∑ i, B (v i) (v i) • e i ⊗ₜ[K] e i := by
    conv_lhs => rw [← (e.tensorProduct e).sum_repr s, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, Module.Basis.tensorProduct_apply, ← Module.Basis.coord_apply, hc]
    · rfl
    · intro j _ hj
      rw [← Module.Basis.coord_apply, hc]
      exact (congrArg (· • _) (hv hj.symm)).trans (zero_smul _ _)
    · exact fun h => absurd (Finset.mem_univ i) h
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (B (v i) (v i)) two_pos
  choose β hβ using fun i => LinearMap.exists_extend ((r i)⁻¹ • v i)
  refine ⟨_, fun i => r i • (e i : V), β, fun a c => ?_, ?_⟩
  · have h1 : β a (e c) = (r a)⁻¹ * if a = c then 1 else 0 := by
      rw [← he]
      exact LinearMap.congr_fun (hβ a) (e c)
    rw [map_smul, h1]
    split_ifs with h
    · subst h
      rw [smul_smul, smul_eq_mul, mul_one, mul_comm (r a), inv_mul_mul_self]
    · simp
  · conv_lhs => rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, TensorProduct.smul_tmul_smul, ← sq, hr]
    rfl

end Tensors

section Lie

variable {K g : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing g] [LieAlgebra K g]

/-- Over an algebraically closed field of characteristic zero a symmetric invariant tensor is a sum
of squares of an invariant family. -/
theorem exists_isInvariantFamily {t : g ⊗[K] g} (ht : LieAlgebra.IsSymmInvariantTensor K t) :
    ∃ (n : ℕ) (b : Fin n → g), StrandChord.Raw.IsInvariantFamily K
      (fun a => UniversalEnvelopingAlgebra.ι K (b a)) ∧ t = ∑ a, b a ⊗ₜ[K] b a := by
  obtain ⟨n, b, β, hb, rfl⟩ := exists_eq_sum_tmul_self ht.1
  have h : ∀ (z : g) (a : Fin n), ⁅z, b a⁆ = -∑ c, β a ⁅z, b c⁆ • b c := fun z a => by
    have h1 := congrArg (fun x => TensorProduct.lid K g (LinearMap.rTensor g (β a) x)) (ht.2 z)
    have h2 : ∀ c, β a (b c) • ⁅z, b c⁆ = if a = c then ⁅z, b a⁆ else 0 := fun c => by
      rw [← lie_smul, hb, apply_ite (Bracket.bracket z), lie_zero]
    simp only [lie_sum, TensorProduct.LieModule.lie_tmul_right, map_sum, map_add, map_zero,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Finset.sum_add_distrib, h2,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact eq_neg_of_add_eq_zero_right h1
  refine ⟨n, b, ⟨fun a b' c => -β b' ⁅b a, b c⁆, fun a b' c => ?_, fun a b' => ?_⟩, rfl⟩
  · change -β b' ⁅b c, b a⁆ = -(-β b' ⁅b a, b c⁆)
    rw [← lie_skew, map_neg]
  · rw [← Ring.lie_def, ← LieHom.map_lie, h, map_neg, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, neg_smul]

end Lie

section Associator

open StrandChord StrandChord.CompletedChordAlgebra UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The weight of the chord of two strands is the tensor at these strands. -/
theorem lieWeight_chord_eq_legPair {n : ℕ} {b : Fin n → g}
    (hx : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a)) {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) :
    ChordAlgebra.lieWeight ℂ hx (ChordAlgebra.of ℂ (Fin m) (Diagram.chord i j)) =
      legPair ℂ g m i j (∑ a, b a ⊗ₜ[ℂ] b a) := by
  rw [ChordAlgebra.lieWeight_chord hx hij, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [legPair_tmul, ← legAt_fin, ← legAt_fin, legAt_apply, legAt_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
  refine congrArg _ (funext fun s => ?_)
  simp only [Function.update_apply, Pi.mul_apply, Pi.mulSingle_apply]
  split_ifs with h1 h2 <;> simp_all

/-- For a symmetric invariant tensor `t` there is an algebra map from the formal sums of chord
diagrams on three strands that takes the chord of the strands `i` and `j` to `ħ t_ij` and the
Knizhnik–Zamolodchikov associator of chord diagrams to that of the Lie algebra. -/
theorem exists_algHom_kzAssociator {t : g ⊗[ℂ] g} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ W : CompletedChordAlgebra ℂ (Fin 3) →ₐ[ℂ]
        PowerSeries (⨂[ℂ] _ : Fin 3, UniversalEnvelopingAlgebra ℂ g),
      (∀ i j, i ≠ j → W (ofDiagram ℂ (Diagram.chord i j)) =
        PowerSeries.C (legPair ℂ g 3 i j t) * PowerSeries.X) ∧
      W StrandChord.kzAssociator = LieAlgebra.kzAssociator g t := by
  obtain ⟨n, b, hx, rfl⟩ := exists_isInvariantFamily ht
  refine ⟨lieWeightSeries ℂ hx, fun i j hij => ?_, lieWeightSeries_kzAssociator hx⟩
  ext d
  rw [coeff_lieWeightSeries, ofDiagram, GradedCompletion.component_ofHomogeneous,
    apply_ite (ChordAlgebra.lieWeight ℂ hx), map_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    mul_ite, mul_one, mul_zero]
  exact if_congr (by rw [Diagram.degree_chord]) (lieWeight_chord_eq_legPair hx hij) rfl

end Associator

end SharedLemmasB
