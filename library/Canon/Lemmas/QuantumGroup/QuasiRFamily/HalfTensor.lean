/-
The quasi-R-matrix with one leg on a tensor product and one in the De Concini–Kac form.
-/
import Canon.ChainFactorization.MatrixGenerators
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfComul

/-!
# The quasi-R-matrix on a tensor product, with one leg in the De Concini–Kac form

* `Uq.IsLowerHalf.tensor`, `Uq.IsUpperHalf.tensor`: the coproduct of the leg in Lusztig's form, on
  representations.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.Uq

open Algebra.TensorProduct Hopf
open Subring (mk_add_mem mk_mul_mem sum_mk_mem tensorRel tensorRel_mono tmul_mem_tensorRel
  mapSnd mk_mem_mapSnd IsStable scale_induction isStable_scale)

variable {I Λ : Type} [Fintype I] [AddCommGroup Λ] {k : Type*} [Field k]
  [CharZero k] {C : CartanDatum I} {ζ : kˣ} {R : LatticeDatum C Λ} (hC : C.IsFiniteType)
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W)

/-- The coproduct of an element of Lusztig's form specialises to the tensor product of
representations. -/
theorem comul_tensorRep_ofLusztigForm_mem (x : lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    (Uq.comul _ _ _ x.1, RestrictedUq.tensorRep hC ρ σ (RestrictedUq.ofLusztigForm _ k ζ x)) ∈
      (tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (lusztigRel C ζ)).mapSnd
        (extTensorRep ρ σ) := by
  obtain ⟨y, hy⟩ := comul_mem_range_tensorVal _ x
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset y
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have hy' : (lusztigForm ℤ ℚ (RootDatum.rootLattice C)).tensorVal (K := RatFunc ℚ)
    (∑ i ∈ S, i.1 ⊗ₜ i.2) = Uq.comul _ _ _ x.1 := hy
  rw [map_sum] at hy'
  have h : Uq.comul _ _ _ x.1 = ∑ i ∈ S, (i.1 : RootLatticeUq C) ⊗ₜ[RatFunc ℚ] i.2.1 := hy'.symm
  rw [h, RestrictedUq.tensorRep_ofLusztigForm hC ρ σ S _ _ x h]
  exact sum_mk_mem fun i _ => mk_mem_mapSnd _ (tmul_mem_tensorRel (mk_mem_lusztigRel i.1)
    (mk_mem_lusztigRel i.2))

/-- The coproduct of Lusztig's form specialises to the tensor product of representations. -/
theorem comul_tensorRep_mem {a} (ha : a ∈ lusztigRel C ζ) :
    (Uq.comul _ _ _ a.1, RestrictedUq.tensorRep hC ρ σ a.2) ∈
      (tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (lusztigRel C ζ)).mapSnd
        (extTensorRep ρ σ) := by
  have hs : IsStable (scalarRel k ζ) ((tensorRel (RatFunc ℚ) k (lusztigRel C ζ)
      (lusztigRel C ζ)).mapSnd (extTensorRep ρ σ)) :=
    isStable_scale.tensorRel.mapSnd (extTensorRep ρ σ)
  refine scale_induction (P := fun a => (Uq.comul _ _ _ a.1, RestrictedUq.tensorRep hC ρ σ a.2) ∈
    (tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (lusztigRel C ζ)).mapSnd
      (extTensorRep ρ σ)) ?_ ?_ ?_ ha
  · simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
    exact zero_mem _
  · rintro c hc _ ⟨x, rfl⟩
    simp only [map_smul]
    exact hs c hc _ (comul_tensorRep_ofLusztigForm_mem hC ρ σ x)
  · intro x y hx hy
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact mk_add_mem hx hy

variable (R) in
/-- The action of the first two legs on `V ⊗ W`. -/
def tripleAct : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    (RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ) →ₐ[k]
      Module.End k (V ⊗[k] W) ⊗[k] latticeSpecialization k R ζ :=
  (map (extTensorRep ρ σ) (AlgHom.id k _)).comp
    (Algebra.TensorProduct.assoc k k k _ _ _).symm.toAlgHom

variable (R) in
/-- The relation between the triple tensor products and the matrices on `V ⊗ W`. -/
abbrev actRel :=
  mapSnd (U'' := Module.End k (V ⊗[k] W) ⊗[k] latticeSpecialization k R ζ)
    (tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (tensorRel (RatFunc ℚ) k (lusztigRel C ζ)
      (latticeRel ζ R))) (tripleAct R ρ σ)

/-- The coproduct of the first leg is the action on the tensor product. -/
theorem assoc_map_comul_mem {t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C}
    {u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ}
    (h : (t, u) ∈ legRel ζ R) :
    (Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) _ _ _
      (map (Uq.comul _ _ _) (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) t),
        map (RestrictedUq.tensorRep hC ρ σ) (AlgHom.id k _) u) ∈ actRel R ρ σ := by
  refine Subring.map_mem_of_mem_tensorRel
    (X' := Module.End k (V ⊗[k] W) ⊗[k] latticeSpecialization k R ζ)
    ((Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) _ _ _).toAlgHom.comp
      (map (Uq.comul _ _ _) (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))))
    (map (RestrictedUq.tensorRep hC ρ σ) (AlgHom.id k (latticeSpecialization k R ζ)))
    (fun a ha b hb => ?_) h
  obtain ⟨t, ht, hEq⟩ := comul_tensorRep_mem hC ρ σ ha
  have h1 : t.1 = Uq.comul _ _ _ a.1 := congrArg Prod.fst hEq
  have h2 : extTensorRep ρ σ t.2 = RestrictedUq.tensorRep hC ρ σ a.2 := congrArg Prod.snd hEq
  have h := mk_mem_mapSnd (U'' := Module.End k (V ⊗[k] W) ⊗[k] latticeSpecialization k R ζ)
    (tripleAct R ρ σ) (Subring.assoc_mem_tensorRel ht hb)
  have h3 : tripleAct R ρ σ (Algebra.TensorProduct.assoc k k k _ _ _ (t.2 ⊗ₜ b.2)) =
      extTensorRep ρ σ t.2 ⊗ₜ b.2 := by simp [tripleAct]
  rw [h1, h3, h2] at h
  exact h

omit [Fintype I] [CharZero k] in
/-- The action of the first and the third leg. -/
theorem tripleAct_map_id_includeRight (u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    latticeSpecialization k R ζ) : tripleAct R ρ σ (map (AlgHom.id k _) includeRight u) =
      ChainFactorization.leftFactor W (map ρ (AlgHom.id k _) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change TensorProduct.map (ρ x) (σ 1) ⊗ₜ[k] y = _
    rw [map_one]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype I] [CharZero k] in
/-- The action of the last two legs. -/
theorem tripleAct_one_tmul (u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    latticeSpecialization k R ζ) : tripleAct R ρ σ (1 ⊗ₜ u) =
      ChainFactorization.rightFactor V (map σ (AlgHom.id k _) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change TensorProduct.map (ρ 1) (σ x) ⊗ₜ[k] y = _
    rw [map_one]
    rfl
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

omit [Fintype I] in
/-- The first and the third leg. -/
theorem map_id_includeRight_mem_actRel {t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C}
    {u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ}
    (h : (t, u) ∈ legRel ζ R) :
    (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight t,
      ChainFactorization.leftFactor W (map ρ (AlgHom.id k _) u)) ∈ actRel R ρ σ := by
  have h' := mk_mem_mapSnd (U'' := Module.End k (V ⊗[k] W) ⊗[k] latticeSpecialization k R ζ)
    (tripleAct R ρ σ) (Subring.map_id_mem_tensorRel (includeRight : RootLatticeUq C →ₐ[RatFunc ℚ]
        RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C)
      (includeRight : latticeSpecialization k R ζ →ₐ[k]
        RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ)
      (fun b hb => tmul_mem_tensorRel (a := 1) (b := b) (one_mem (lusztigRel C ζ)) hb) h)
  rwa [tripleAct_map_id_includeRight] at h'

omit [Fintype I] in
/-- The last two legs. -/
theorem one_tmul_mem_actRel {t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C}
    {u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ}
    (h : (t, u) ∈ legRel ζ R) :
    ((1 : RootLatticeUq C) ⊗ₜ[RatFunc ℚ] t,
      ChainFactorization.rightFactor V (map σ (AlgHom.id k _) u)) ∈ actRel R ρ σ := by
  have h' := mk_mem_mapSnd (U'' := Module.End k (V ⊗[k] W) ⊗[k] latticeSpecialization k R ζ)
    (tripleAct R ρ σ) (tmul_mem_tensorRel (K := RatFunc ℚ) (k := k) (a := 1)
      (one_mem (lusztigRel C ζ)) h)
  rw [← tripleAct_one_tmul ρ σ]
  exact h'

variable [DecidableEq I] (hζ : IsGoodValue C ζ)

include hC hζ in
/-- The relation is single-valued. -/
theorem isSingleValued_actRel : (actRel R ρ σ).IsSingleValued :=
  ((isLattice_lusztigRel hC).isSingleValued_tensorRel isStable_latticeRel.tensorRel
    (isSingleValued_legRel hC hζ)).mapSnd _

variable {p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
  latticeSpecialization k R ζ}
include hζ

/-- **`(Δ ⊗ 1) Θ`** on a tensor product. -/
theorem IsLowerHalf.tensor (hp : IsLowerHalf p) (m : ℕ) :
    map (RestrictedUq.tensorRep hC ρ σ) (AlgHom.id k _) (∑ s ∈ Words.level I m, p s) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I a.1, ChainFactorization.leftFactor W (map ρ (AlgHom.id k _) (p s))) *
        ∑ s ∈ Words.level I a.2, ChainFactorization.leftFactor W
            (ρ (RestrictedUq.K _ k ζ (-multisetRoot C s)) ⊗ₜ 1) *
          ChainFactorization.rightFactor V (map σ (AlgHom.id k _) (p s)) := by
  have hK (s : Multiset I) : (K _ _ _ (-multisetRoot C s) ⊗ₜ[RatFunc ℚ] 1,
      ChainFactorization.leftFactor W (ρ (RestrictedUq.K _ k ζ (-multisetRoot C s)) ⊗ₜ 1)) ∈
        actRel R ρ σ := by
    have h := map_id_includeRight_mem_actRel ρ σ (tmul_mem_legRel
      (K_mem_lusztigRel (ζ := ζ) (-multisetRoot C s)) (one_mem (latticeRel ζ R)))
    exact h
  exact (isSingleValued_actRel hC ρ σ hζ).congr
    (assoc_map_comul_mem hC ρ σ (hp.sum_mem m))
    (sum_mk_mem fun a _ => mk_mul_mem
      (sum_mk_mem fun s _ => map_id_includeRight_mem_actRel ρ σ (hp.mem s))
      (sum_mk_mem fun s _ => mk_mul_mem (hK s) (one_tmul_mem_actRel ρ σ (hp.mem s))))
    (sum_assoc_map_comul hC m)

/-- **`(1 ⊗ Δ) Θ`** on a tensor product. -/
theorem IsUpperHalf.tensor (hp : IsUpperHalf p) (m : ℕ) :
    map (RestrictedUq.tensorRep hC ρ σ) (AlgHom.id k _) (∑ s ∈ Words.level I m, p s) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I a.1, ChainFactorization.rightFactor V (map σ (AlgHom.id k _) (p s))) *
        ∑ s ∈ Words.level I a.2, ChainFactorization.rightFactor V
            (σ (RestrictedUq.K _ k ζ (multisetRoot C s)) ⊗ₜ 1) *
          ChainFactorization.leftFactor W (map ρ (AlgHom.id k _) (p s)) := by
  have hK (s : Multiset I) : (1 ⊗ₜ[RatFunc ℚ] (K _ _ _ (multisetRoot C s) ⊗ₜ[RatFunc ℚ] 1),
      ChainFactorization.rightFactor V (σ (RestrictedUq.K _ k ζ (multisetRoot C s)) ⊗ₜ 1)) ∈
        actRel R ρ σ := by
    have h := one_tmul_mem_actRel ρ σ (tmul_mem_legRel
      (K_mem_lusztigRel (ζ := ζ) (multisetRoot C s)) (one_mem (latticeRel ζ R)))
    exact h
  exact (isSingleValued_actRel hC ρ σ hζ).congr
    (assoc_map_comul_mem hC ρ σ (hp.sum_mem m))
    (sum_mk_mem fun a _ => mk_mul_mem
      (sum_mk_mem fun s _ => one_tmul_mem_actRel ρ σ (hp.mem s))
      (sum_mk_mem fun s _ => mk_mul_mem (hK s) (map_id_includeRight_mem_actRel ρ σ (hp.mem s))))
    (sum_assoc_map_comul_comm hC m)

end QuantumGroup.Uq

end
