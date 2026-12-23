/-
The boundary matrices of the moduli algebra are exchanged with all elements.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.FibreMap
import Canon.Lemmas.StatementNotions.AzumayaFibre.MomentMap
import Canon.Lemmas.StatementNotions.AzumayaFibre.Translation
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctionalMap
import Canon.Lemmas.StatementNotions.Thickening.LinearLift

/-!
# The exchange of the boundary matrices with all elements

The small quantum group acts on the moduli algebra. A boundary matrix passes an element `a` when
the R-matrix acts on `a` and on the matrix from both sides. For the entries of the loops this is
the commutation of the loop matrices with the boundary matrices, and both laws of the R-matrix
give it for their products.

## Main results

* `StatementNotions.Thickening.mul_eq_sum_of_commute`: what commutes with a matrix between two
  R-matrices is exchanged with the matrix.
* `StatementNotions.Thickening.momentMatrix_mul_one_tmul`: the exchange of the boundary matrices.
-/

open Coalgebra HopfAlgebra Set TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.Thickening

section Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}
  {ι : Type*} {s : Finset ι} {x y : ι → H} {T : Type*} [Semiring T] [Algebra k T]

/-- The exchange of two pairs of sums. -/
private theorem sum_comm₄ {B : Type*} [AddCommMonoid B] (f : ι → ι → ι → ι → B) :
    ∑ m ∈ s, ∑ n ∈ s, ∑ i ∈ s, ∑ j ∈ s, f m n i j =
      ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s, f m n i j :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
      Finset.sum_comm))

/-- What commutes with a matrix between two R-matrices is exchanged with the matrix itself. -/
theorem mul_eq_sum_of_commute (hR : Hopf.IsUniversalRMatrix k R) (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R)
    {ρ σ : H →ₐ[k] T} (hρσ : ∀ a b, Commute (σ a) (ρ b)) {M X : T} (hM : ∀ h, Commute (σ h) M)
    (hX : ∀ h, Commute (ρ h) X) (hMX : Commute X ((∑ i ∈ s, σ (x i) * ρ (y i)) * M *
      ∑ i ∈ s, ρ (x i) * σ (y i))) {C : H → T} (hC : ∀ h, C h = ∑ p ∈ (ℛ k h).index,
      σ (antipode k ((ℛ k h).left p)) * X * σ ((ℛ k h).right p)) :
    M * X = ∑ i ∈ s, ∑ j ∈ s, ρ (y i) * C (x i * y j) * M * ρ (x j) := by
  let B : H ⊗[k] H →ₗ[k] T := TensorProduct.lift (LinearMap.mk₂ k
    (fun a b => σ (antipode k a) * X * σ b) (fun a a' b => by simp [add_mul])
    (fun c a b => by simp) (fun a b b' => by simp [mul_add]) (fun c a b => by simp))
  have hB (a b : H) : B (a ⊗ₜ b) = σ (antipode k a) * X * σ b := rfl
  have hCB (h : H) : C h = B (comul h) := by
    rw [hC h]
    conv_rhs => rw [← (ℛ k h).eq]
    simp only [map_sum, hB]
  have hBρ (w : H ⊗[k] H) (h : H) : Commute (ρ h) (B w) := by
    induction w with
    | zero => simp
    | add u v hu hv =>
      rw [map_add]
      exact hu.add_right hv
    | tmul a b => exact ((hρσ _ _).symm.mul_right (hX h)).mul_right (hρσ _ _).symm
  have h1 := congrArg (TensorProduct.lift (LinearMap.mul k T ∘ₗ B)) (sum_comul_tmul hR hxy ρ M)
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply',
    ← hCB, hB] at h1
  have c1 (a b : H) : σ a * ρ b = ρ b * σ a := hρσ a b
  have c1' (a b : H) (t : T) : σ a * (ρ b * t) = ρ b * (σ a * t) := by
    rw [← mul_assoc, c1, mul_assoc]
  have c2' (a : H) (t : T) : σ a * (M * t) = M * (σ a * t) := by
    rw [← mul_assoc, (hM a).eq, mul_assoc]
  have c3 (a : H) : X * ρ a = ρ a * X := (hX a).eq.symm
  have c3' (a : H) (t : T) : X * (ρ a * t) = ρ a * (X * t) := by
    rw [← mul_assoc, c3, mul_assoc]
  have h3 (i j : ι) : ∑ m ∈ s, ∑ n ∈ s, σ (antipode k (x i * y j)) * X * σ (x m * y n) *
      (ρ (y i) * (ρ (y m) * M * ρ (x n)) * ρ (x j)) = σ (antipode k (y j)) * (σ (antipode k (x i)) *
        ρ (y i)) * (X * ((∑ i ∈ s, σ (x i) * ρ (y i)) * M * ∑ i ∈ s, ρ (x i) * σ (y i))) *
          ρ (x j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [antipode_mul_antidistrib, map_mul, mul_assoc, c1, c1', c2', c3']
  have h4 : (∑ i ∈ s, σ (antipode k (x i)) * ρ (y i)) * ∑ i ∈ s, σ (x i) * ρ (y i) = 1 := by
    have h5 := congrArg (Algebra.TensorProduct.lift σ ρ hρσ) hR.antipode_rTensor_mul
    rw [← hxy] at h5
    simpa using h5
  have h5 : ∑ j ∈ s, σ (antipode k (y j)) * (M * ∑ i ∈ s, ρ (x i) * σ (y i)) * ρ (x j) = M := by
    have h6 := congrArg (Algebra.TensorProduct.lift ρ σ fun a b => (hρσ b a).symm)
      hR.antipodeMulSnd_leg13_mul_leg12
    rw [← hxy] at h6
    simp only [map_sum, Hopf.leg13_tmul, Hopf.leg12_tmul, Finset.sum_mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, Hopf.antipodeMulSnd_tmul, mul_one, one_mul,
      Algebra.TensorProduct.lift_tmul, map_mul, map_one] at h6
    refine Eq.trans ?_ (congrArg (M * ·) h6 |>.trans (mul_one M))
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_assoc, c1, c1', c2']
  have h6 : ∑ i ∈ s, ∑ j ∈ s, ρ (y i) * C (x i * y j) * M * ρ (x j) =
      ∑ i ∈ s, ∑ j ∈ s, C (x i * y j) * (ρ (y i) * M * ρ (x j)) := by
    simp only [hCB, (hBρ _ _).eq, mul_assoc]
  rw [h6, h1, sum_comm₄]
  simp only [h3, hMX.eq]
  have h7 (j : ι) : ∑ i ∈ s, σ (antipode k (y j)) * (σ (antipode k (x i)) * ρ (y i)) *
      ((∑ i ∈ s, σ (x i) * ρ (y i)) * M * (∑ i ∈ s, ρ (x i) * σ (y i)) * X) * ρ (x j) =
        σ (antipode k (y j)) * (M * ∑ i ∈ s, ρ (x i) * σ (y i)) * ρ (x j) * X := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [mul_assoc, c3]
    rw [← mul_assoc (∑ i ∈ s, σ (antipode k (x i)) * ρ (y i)), h4, one_mul]
  rw [Finset.sum_comm]
  simp only [h7, ← Finset.sum_mul, h5]

variable {V W A : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Ring A]
  [Algebra k A]

/-- The exchange of a matrix with the entries of another one. -/
theorem mul_one_tmul_entriesOf [Module.Finite k V] [Module.Finite k W]
    (hR : Hopf.IsUniversalRMatrix k R) (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R)
    {ρ : H →ₐ[k] Module.End k V} {σ : H →ₐ[k] Module.End k W} {α : H →ₐ[k] Module.End k A}
    {M : Module.End k V ⊗[k] A} {X : Module.End k W ⊗[k] A}
    (hX : ∀ h, (α h).lTensor _ X = (conjMap σ h).rTensor A X)
    (hMX : Commute (rightFactor V X) (SmallHopf.pairRep ρ σ (TensorProduct.comm k H H R) ⊗ₜ 1 *
      leftFactor W M * SmallHopf.pairRep ρ σ R ⊗ₜ 1)) (ξ : Module.Dual k (Module.End k W)) :
    M * 1 ⊗ₜ entriesOf X ξ = ∑ i ∈ s, ∑ j ∈ s,
      ρ (y i) ⊗ₜ α (x i * y j) (entriesOf X ξ) * M * ρ (x j) ⊗ₜ 1 := by
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : H →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] A, ∀ h,
      ρ' h = leftFactor W (ρ h ⊗ₜ 1) :=
    ⟨(leftFactor W).comp (Algebra.TensorProduct.includeLeft.comp ρ), fun h => rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ' : H →ₐ[k] Module.End k (V ⊗[k] W) ⊗[k] A, ∀ h,
      σ' h = rightFactor V (σ h ⊗ₜ 1) :=
    ⟨(rightFactor V).comp (Algebra.TensorProduct.includeLeft.comp σ), fun h => rfl⟩
  have h1 : ∑ i ∈ s, σ' (x i) * ρ' (y i) =
      SmallHopf.pairRep ρ σ (TensorProduct.comm k H H R) ⊗ₜ 1 := by
    simp only [← hxy, map_sum, TensorProduct.comm_tmul, TensorProduct.sum_tmul,
      AzumayaFibre.pairRep_tmul, hρ', hσ']
  have hρ (h : H) (Y) : Commute (ρ' h) (rightFactor V Y) :=
    hρ' h ▸ AzumayaFibre.commute_leftFactor_const (ρ h) Y
  have hσ (h : H) (Y) : Commute (σ' h) (leftFactor W Y) :=
    hσ' h ▸ SmallHopf.commute_const_leftFactor (σ h) Y
  have h2 : ∑ i ∈ s, ρ' (x i) * σ' (y i) = SmallHopf.pairRep ρ σ R ⊗ₜ 1 := by
    simp only [← hxy, map_sum, TensorProduct.sum_tmul, AzumayaFibre.pairRep_tmul, hσ', (hρ _ _).eq]
    simp only [hρ']
  have h5 (h : H) (Y : Module.End k W ⊗[k] A) : (conjMap σ h).rTensor A Y =
      ∑ p ∈ (ℛ k h).index, σ (antipode k ((ℛ k h).left p)) ⊗ₜ 1 * Y *
        σ ((ℛ k h).right p) ⊗ₜ 1 := by
    induction Y with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hu, hv]
    | tmul w a => simp [conjMap_apply σ _ _ _ (ℛ k h).eq, TensorProduct.sum_tmul]
  have hρσ (a b : H) : Commute (σ' a) (ρ' b) := by
    rw [hρ']
    exact hσ a _
  have hC (h : H) : rightFactor V ((α h).lTensor _ X) = ∑ p ∈ (ℛ k h).index,
      σ' (antipode k ((ℛ k h).left p)) * rightFactor V X * σ' ((ℛ k h).right p) := by
    simp only [hX, h5, map_sum, map_mul, hσ']
  rw [← h1, ← h2] at hMX
  have h3 := mul_eq_sum_of_commute hR hxy hρσ (fun h => hσ h M) (fun h => hρ h X) hMX hC
  obtain ⟨c, hc1, hc2, hc3⟩ := AzumayaFibre.exists_partialEntry (V := V) (C := A) ξ
  have h4 := congrArg c h3
  rw [hc1, hc3] at h4
  rw [h4]
  simp only [map_sum, hρ', hc2, mul_assoc _ (rightFactor V _) (leftFactor W M)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hc2, hc1, hc3, SmallHopf.entriesOf_lTensor_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The exchange of a matrix with a constant. -/
theorem mul_one_tmul_algebraMap (hR : Hopf.IsUniversalRMatrix k R)
    (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R) {ρ : H →ₐ[k] Module.End k V}
    (α : Bialgebra.ModuleAlgebra k H A) {M : Module.End k V ⊗[k] A} (c : k) :
    M * 1 ⊗ₜ algebraMap k A c =
      ∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ α.act (x i * y j) (algebraMap k A c) * M * ρ (x j) ⊗ₜ 1 := by
  have h1 : ∑ i ∈ s, counit (R := k) (x i) • ρ (y i) = 1 := by
    rw [← map_one ρ, ← hR.counitLeft_eq_one, ← hxy]
    simp
  have h2 : ∑ i ∈ s, counit (R := k) (y i) • ρ (x i) = 1 := by
    rw [← map_one ρ, ← hR.counitRight_eq_one, ← hxy]
    simp
  have h3 : M * 1 ⊗ₜ algebraMap k A c = c • ((∑ i ∈ s, counit (R := k) (x i) • ρ (y i)) ⊗ₜ 1 * M *
      (∑ i ∈ s, counit (R := k) (y i) • ρ (x i)) ⊗ₜ 1) := by
    rw [h1, h2, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, mul_smul_comm,
      ← Algebra.TensorProduct.one_def, one_mul]
  rw [h3]
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, α.act_one, Bialgebra.counit_mul,
    TensorProduct.sum_tmul, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (counit (R := k) (y j))]

/-- The exchange of a matrix with a product. -/
theorem mul_one_tmul_mul (hR : Hopf.IsUniversalRMatrix k R) (hxy : ∑ i ∈ s, x i ⊗ₜ[k] y i = R)
    {ρ : H →ₐ[k] Module.End k V} (α : Bialgebra.ModuleAlgebra k H A) {M : Module.End k V ⊗[k] A}
    {a b : A} (ha : M * 1 ⊗ₜ a =
      ∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ α.act (x i * y j) a * M * ρ (x j) ⊗ₜ 1)
    (hb : M * 1 ⊗ₜ b =
      ∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ α.act (x i * y j) b * M * ρ (x j) ⊗ₜ 1) :
    M * 1 ⊗ₜ (a * b) =
      ∑ i ∈ s, ∑ j ∈ s, ρ (y i) ⊗ₜ α.act (x i * y j) (a * b) * M * ρ (x j) ⊗ₜ 1 := by
  let Ψ : H ⊗[k] H →ₗ[k] A := TensorProduct.lift (LinearMap.mk₂ k
    (fun u v => α.act u a * α.act v b) (fun u u' v => by simp [add_mul])
    (fun c u v => by simp) (fun u v v' => by simp [mul_add]) (fun c u v => by simp))
  have hΨ (u v : H) : Ψ (u ⊗ₜ v) = α.act u a * α.act v b := rfl
  have hΨ' (h : H) : α.act h (a * b) = Ψ (comul h) := by
    rw [α.act_mul, ← (ℛ k h).eq]
    simp [hΨ, TensorProduct.sum_tmul]
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : H →ₐ[k] Module.End k V ⊗[k] A, ∀ h, ρ' h = ρ h ⊗ₜ 1 :=
    ⟨Algebra.TensorProduct.includeLeft.comp ρ, fun h => rfl⟩
  have h1 := congrArg (TensorProduct.lift (LinearMap.mul k (Module.End k V ⊗[k] A) ∘ₗ
    TensorProduct.mk k _ A 1 ∘ₗ Ψ)) (sum_comul_tmul hR hxy ρ' M)
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.mul_apply',
    ← hΨ', hΨ, TensorProduct.mk_apply] at h1
  have h2 (h : H) (c : A) : ρ h ⊗ₜ[k] c = 1 ⊗ₜ c * ρ' h := by
    rw [hρ', Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h3 (h : H) (c : A) : ρ' h * 1 ⊗ₜ c = 1 ⊗ₜ c * ρ' h := by
    rw [← h2, hρ', Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simp only [h2, ← Algebra.TensorProduct.one_def, one_mul] at ha hb ⊢
  have h4 (i j : ι) : 1 ⊗ₜ α.act (x i * y j) a * ρ' (y i) * M * ρ' (x j) * 1 ⊗ₜ b =
      ∑ m ∈ s, ∑ n ∈ s, 1 ⊗ₜ[k] (α.act (x i * y j) a * α.act (x m * y n) b) *
        (ρ' (y i) * (ρ' (y m) * M * ρ' (x n)) * ρ' (x j)) := by
    rw [mul_assoc, h3, ← mul_assoc, mul_assoc _ M, hb]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← one_mul (1 : Module.End k V), ← Algebra.TensorProduct.tmul_mul_tmul]
    simp only [one_mul, mul_assoc]
    rw [← mul_assoc (ρ' (y i)) (1 ⊗ₜ _), h3, mul_assoc]
  have h5 : M * 1 ⊗ₜ (a * b) = M * 1 ⊗ₜ a * 1 ⊗ₜ b := by
    rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [h5, ha]
  simp only [Finset.sum_mul, h4]
  refine ((sum_comm₄ _).symm.trans h1.symm).trans ?_
  simp only [mul_assoc]

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ}

open SmallHopf AzumayaFibre

/-- **The exchange of the boundary matrices** with all elements. -/
theorem momentMatrix_mul_one_tmul {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    {ι : Type*} {s : Finset ι} {x y : ι → SmallHopf G q} (hxy : ∑ i ∈ s, x i ⊗ₜ[ℂ] y i = R)
    (V : FreeLusztigRep G ℂ q) (a : moduliAlgebra D g) :
    momentMatrix D g V * 1 ⊗ₜ a = ∑ i ∈ s, ∑ j ∈ s,
      rep V (y i) ⊗ₜ (smallAction D g).act (x i * y j) a * momentMatrix D g V *
        rep V (x j) ⊗ₜ 1 := by
  have hR' := isUniversalRMatrix hR
  let S : Subalgebra ℂ (moduliAlgebra D g) :=
    { carrier := {a | momentMatrix D g V * 1 ⊗ₜ a = ∑ i ∈ s, ∑ j ∈ s,
        rep V (y i) ⊗ₜ (smallAction D g).act (x i * y j) a * momentMatrix D g V *
          rep V (x j) ⊗ₜ 1}
      mul_mem' := fun ha hb => mul_one_tmul_mul hR' hxy (smallAction D g) ha hb
      add_mem' := fun {a b} ha hb => by
        rw [mem_ofPred_eq] at ha hb ⊢
        simp only [map_add, TensorProduct.tmul_add, mul_add, add_mul, Finset.sum_add_distrib, ha,
          hb]
      algebraMap_mem' := mul_one_tmul_algebraMap hR' hxy (smallAction D g) }
  have hS : S = ⊤ := FurtherNotions.ModuliAlgebra.eq_top_of_entriesOf_mem fun l W ξ => by
    refine mul_one_tmul_entriesOf hR' hxy (σ := rep W) (fun h => ?_) ?_ ξ
    · obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective h
      rw [← conjMap_coe]
      exact isInvariantMatrix_loopMatrix l W h
    · have h1 := commute_rightFactor_loopMatrix (AlgHom.id ℂ (moduliAlgebra D g)) V W l
      simp only [Algebra.TensorProduct.map_id, AlgHom.id_apply] at h1
      rwa [TwistedTrace.pairRep_comm_eq_rMatrixOp (hR W V), show pairRep _ _ R = _ from hR V W]
  exact (hS ▸ trivial : a ∈ S)

end StatementNotions.Thickening
