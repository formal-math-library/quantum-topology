/-
The half R-matrices of an object satisfy the laws of an R-matrix.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LoopEntries
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixDouble
import Canon.Lemmas.StatementNotions.GenusOne.TorusMatrixLaws
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The laws of the half R-matrices of an object

The matrices of `R` and of `R₂₁` on an object of `Rep_q(G)` are those of an R-matrix whose first leg
acts on the object.

## Main results

* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.comul_lowerMatrix`, `comul_upperMatrix`: the
  coproducts in the quantum group.
* `StatementNotions.GenusOne.HalfRMatrix.IsQuasi.isRMatrixOn`: all laws.
-/

open TensorProduct QuantumGroup ChainFactorization Finset HopfAlgebra
open Algebra.TensorProduct (includeLeft includeRight)
open Uq (latticeSpecialization)

noncomputable section

namespace StatementNotions.GenusOne

section Units

variable {k E H : Type*} [CommRing k] [Ring E] [Algebra k E] [Ring H] [HopfAlgebra k H]

variable (k H) in
/-- The map `u ↦ ε(u) 1`. -/
abbrev counitOne : H →ₐ[k] H := (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)

variable (k H) in
/-- The map `u ⊗ v ↦ S(u) v`. -/
def antipodeMul : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ (antipode k).rTensor H

/-- The product with the antipode on the first leg undoes the coproduct. -/
theorem lTensor_antipodeMul (X : E ⊗[k] H) :
    (antipodeMul k H).lTensor E (secondLeg E (Bialgebra.comulAlgHom k H) X) =
      secondLeg E (counitOne k H) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul x u => simp [antipodeMul, Algebra.ofId_apply]

variable {X : E ⊗[k] H}

/-- An element with the coproduct `X₁₂ X₁₃` and the counit `1` is a unit. -/
theorem isUnit_of_comul_eq (h : secondLeg E (Bialgebra.comulAlgHom k H) X =
      secondLeg E includeLeft X * secondLeg E includeRight X)
    (he : secondLeg E (counitOne k H) X = 1) : IsUnit X := by
  have h1 (Y Z : E ⊗[k] H) : (antipodeMul k H).lTensor E
      (secondLeg E includeLeft Y * secondLeg E includeRight Z) = (antipode k).lTensor E Y * Z := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, map_add, map_add, ha, hb, add_mul]
    | tmul x u =>
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, mul_add]
      | tmul y v => simp [antipodeMul]
  exact ⟨⟨X, (antipode k).lTensor E X,
    by rw [← lTensor_mulAntipode_upper, ← h, lTensor_mulAntipode, he],
    by rw [← h1, ← h, lTensor_antipodeMul, he]⟩, rfl⟩

/-- An element with the coproduct `X₁₃ X₁₂` and the counit `1` is a unit if the antipode is
bijective. -/
theorem isUnit_of_comul_eq_op (hS : Function.Bijective (antipode k (A := H)))
    (h : secondLeg E (Bialgebra.comulAlgHom k H) X =
      secondLeg E includeRight X * secondLeg E includeLeft X)
    (he : secondLeg E (counitOne k H) X = 1) : IsUnit X := by
  let S : H ≃ₗ[k] H := LinearEquiv.ofBijective (antipode k) hS
  have hT (u : H) : antipode k (S.symm u) = u := S.apply_symm_apply u
  have h1 (Y Z : E ⊗[k] H) : S.lTensor E (Y * S.symm.lTensor E Z) = (mulAntipode k H).lTensor E
      (secondLeg E includeRight Y * secondLeg E includeLeft Z) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, add_mul, map_add, map_add, ha, hb]
    | tmul x u =>
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, mul_add, mul_add, map_add, map_add, ha, hb]
      | tmul y v => simp [mulAntipode, S, antipode_mul_antidistrib, hT]
  have h2 (Y Z : E ⊗[k] H) : S.lTensor E (S.symm.lTensor E Y * Z) = (antipodeMul k H).lTensor E
      (secondLeg E includeRight Y * secondLeg E includeLeft Z) := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, add_mul, add_mul, map_add, map_add, ha, hb]
    | tmul x u =>
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, mul_add, mul_add, map_add, map_add, ha, hb]
      | tmul y v => simp [antipodeMul, S, antipode_mul_antidistrib, hT]
  have h3 : S.lTensor E (1 : E ⊗[k] H) = 1 := by
    simp [S, Algebra.TensorProduct.one_def]
  exact ⟨⟨X, S.symm.lTensor E X, (S.lTensor E).injective
      (by rw [h1, ← h, lTensor_mulAntipode, he, h3]),
    (S.lTensor E).injective (by rw [h2, ← h, lTensor_antipodeMul, he, h3])⟩, rfl⟩

end Units

/-- The coproduct of a product of a sum over the heights and a grouplike factor. -/
theorem comul_of_split {A T : Type*} [Ring A] [Algebra ℂ A] [Ring T] [Algebra ℂ T]
    {Δ i j : A →ₐ[ℂ] T} {κ L : A} {a : ℕ → A} {b : ℕ → T} {N : ℕ} (ha : ∀ n, N ≤ n → a n = 0)
    (hb : ∀ n, N ≤ n → b n = 0) (hL : ∀ n, N ≤ n → L = (∑ m ∈ range n, a m) * κ)
    (h1 : ∀ m, Δ (a m) = ∑ p ∈ antidiagonal m, i (a p.1) * b p.2)
    (h2 : ∀ n, i κ * j (a n) = b n * i κ) (h3 : Δ κ = i κ * j κ) : Δ L = i L * j L := by
  have h4 : Δ L = (∑ n ∈ range N, i (a n)) * (∑ n ∈ range N, b n) * (i κ * j κ) := by
    rw [hL (2 * N) (by omega), map_mul, map_sum, sum_congr rfl fun m _ => h1 m,
      sum_antidiagonal_mul (fun n => i (a n)) b N (fun n hn => by rw [ha n hn, map_zero]) hb, h3]
  have h5 : i κ * ∑ n ∈ range N, j (a n) = (∑ n ∈ range N, b n) * i κ := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun n _ => h2 n
  rw [h4, hL N le_rfl, map_mul, map_mul, map_sum, map_sum, mul_assoc, mul_assoc,
    ← mul_assoc (i κ) (∑ n ∈ range N, j (a n)), h5, mul_assoc]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- An element that intertwines two homomorphisms at the generators intertwines them. -/
theorem mul_eq_of_generators {B : Type*} [Ring B] [Algebra ℂ B]
    {φ ψ : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B} {X : B}
    (hE : ∀ i, X * φ (latticeSpecialization.E ℂ _ q i) = ψ (latticeSpecialization.E ℂ _ q i) * X)
    (hF : ∀ i, X * φ (latticeSpecialization.F ℂ _ q i) = ψ (latticeSpecialization.F ℂ _ q i) * X)
    (hK : ∀ x, X * φ (latticeSpecialization.K ℂ _ q x) = ψ (latticeSpecialization.K ℂ _ q x) * X)
    (u : latticeSpecialization ℂ G.weightDatum q) : X * φ u = ψ u * X := by
  have hu : u ∈ (⊤ : Subalgebra ℂ (latticeSpecialization ℂ G.weightDatum q)) := trivial
  rw [← latticeSpecialization.adjoin_eq_top] at hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩ := hu
    exacts [hE i, hF i, hK x]
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | add u v _ _ hu hv => rw [map_add, map_add, mul_add, add_mul, hu, hv]
  | mul u v _ _ hu hv => rw [map_mul, map_mul, ← mul_assoc, hu, mul_assoc, hv, mul_assoc]

section TorusMatrix

variable {V : FreeLusztigRep G ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {f g δ : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B}

variable (f) in
/-- The torus part on a weight space, with a map on its second leg. -/
theorem secondLeg_torusMatrix_mul_proj (x : Λ) :
    secondLeg _ f (torusMatrix V) * (V.obj.proj x ⊗ₜ 1) =
      V.obj.proj x ⊗ₜ f (latticeSpecialization.K ℂ _ q (-x)) := by
  simpa using congr(secondLeg _ f $(torusMatrix_mul_proj V x))

/-- The torus part is grouplike. -/
theorem secondLeg_torusMatrix (h : ∀ x, δ (latticeSpecialization.K ℂ _ q x) =
      f (latticeSpecialization.K ℂ _ q x) * g (latticeSpecialization.K ℂ _ q x)) :
    secondLeg _ δ (torusMatrix V) = secondLeg _ f (torusMatrix V) * secondLeg _ g (torusMatrix V) :=
  ext_mul_proj fun x => by
    have h1 (b : B) : V.obj.proj x ⊗ₜ[ℂ] b = V.obj.proj x ⊗ₜ 1 * (1 ⊗ₜ b) := by simp
    rw [mul_assoc, secondLeg_torusMatrix_mul_proj, secondLeg_torusMatrix_mul_proj, h, h1 (g _),
      ← mul_assoc, secondLeg_torusMatrix_mul_proj, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The torus part past a tensor whose first leg moves the weights. -/
theorem secondLeg_torusMatrix_mul (hfg : ∀ x u, Commute (f (latticeSpecialization.K ℂ _ q x)) (g u))
    {a : Module.End ℂ V.obj.V} {s : Λ} (ha : ∀ x, ∀ v ∈ V.obj.weight x, a v ∈ V.obj.weight (x - s))
    (u : latticeSpecialization ℂ G.weightDatum q) :
    secondLeg _ f (torusMatrix V) * (a ⊗ₜ g u) =
      (1 ⊗ₜ f (latticeSpecialization.K ℂ _ q s)) * (a ⊗ₜ g u) * secondLeg _ f (torusMatrix V) :=
  ext_mul_proj fun x => by
    have h : a * V.obj.proj x = V.obj.proj (x - s) * (a * V.obj.proj x) :=
      LinearMap.ext fun v => (V.obj.proj_of_mem (ha x _ (V.obj.proj_mem x v))).symm
    have h1 : (a ⊗ₜ[ℂ] g u) * (V.obj.proj x ⊗ₜ 1) =
        (V.obj.proj (x - s) ⊗ₜ 1) * ((a * V.obj.proj x) ⊗ₜ g u) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, ← h]
    rw [mul_assoc, h1, ← mul_assoc, secondLeg_torusMatrix_mul_proj, mul_assoc,
      secondLeg_torusMatrix_mul_proj]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [← h, mul_assoc, ← (hfg _ u).eq, ← mul_assoc, ← map_mul, latticeSpecialization.K_mul_K,
      neg_sub, sub_eq_add_neg]

/-- The torus part past a sum of tensors whose first legs move the weights. -/
theorem secondLeg_torusMatrix_mul_finsum {ι : Type*}
    (hfg : ∀ x u, Commute (f (latticeSpecialization.K ℂ _ q x)) (g u))
    {w : ι → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q}
    {c : ι → latticeSpecialization ℂ G.weightDatum q} {s : Λ}
    (hw : ∀ n x, ∀ v ∈ V.obj.weight x, rootRep V.obj (w n) v ∈ V.obj.weight (x - s)) :
    secondLeg _ f (torusMatrix V) * secondLeg _ g
        (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (∑ᶠ n, w n ⊗ₜ c n)) =
      1 ⊗ₜ f (latticeSpecialization.K ℂ _ q s) * secondLeg _ g
        (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (∑ᶠ n, w n ⊗ₜ c n)) *
          secondLeg _ f (torusMatrix V) := by
  refine finsum_induction (fun y => secondLeg _ f (torusMatrix V) *
      secondLeg _ g (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) y) =
    1 ⊗ₜ f (latticeSpecialization.K ℂ _ q s) *
      secondLeg _ g (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) y) *
        secondLeg _ f (torusMatrix V)) (by simp)
    (fun y z hy hz => by simp only [map_add, mul_add, add_mul, hy, hz]) fun n => ?_
  exact secondLeg_torusMatrix_mul hfg (hw n) (c n)

end TorusMatrix

variable {V : FreeLusztigRep G ℂ q}

/-- The coproduct of a component with its first leg on an object. -/
theorem map_rootRep_secondLeg {B : Type*} [Ring B] [Algebra ℂ B]
    (f : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B)
    (x : RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
      latticeSpecialization ℂ G.weightDatum q) :
    Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ B)
        (Algebra.TensorProduct.map (AlgHom.id ℂ _) f x) =
      secondLeg _ f (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

/-- **The coproduct of a matrix of `R`** from that of the quasi-R-matrix. -/
theorem secondLeg_mul_of_split {B : Type*} [Ring B] [Algebra ℂ B]
    {X : Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q}
    {t : Multiset I → RestrictedUq (RootDatum.rootLattice G.cartan) ℂ q ⊗[ℂ]
      latticeSpecialization ℂ G.weightDatum q}
    (hX : ∃ N, (∀ s, N ≤ s.card →
        Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (t s) = 0) ∧
      ∀ n, N ≤ n → X = (∑ m ∈ range n, ∑ s ∈ Words.level I m,
        Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (t s)) * torusMatrix V)
    {δ f g : latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B} {σ : Multiset I → Λ}
    (hδ : ∀ x, δ (latticeSpecialization.K ℂ _ q x) =
      f (latticeSpecialization.K ℂ _ q x) * g (latticeSpecialization.K ℂ _ q x))
    (ht : ∀ s, secondLeg _ f (torusMatrix V) *
        secondLeg _ g (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (t s)) =
      1 ⊗ₜ f (latticeSpecialization.K ℂ _ q (σ s)) *
        secondLeg _ g (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (t s)) *
          secondLeg _ f (torusMatrix V))
    (h : ∀ m, Algebra.TensorProduct.map (AlgHom.id ℂ _) δ (∑ s ∈ Words.level I m, t s) =
      ∑ p ∈ antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id ℂ _) f (t s)) *
          ∑ s ∈ Words.level I p.2, (1 ⊗ₜ f (latticeSpecialization.K ℂ _ q (σ s))) *
            Algebra.TensorProduct.map (AlgHom.id ℂ _) g (t s)) :
    secondLeg _ δ X = secondLeg _ f X * secondLeg _ g X := by
  obtain ⟨N, h0, hX⟩ := hX
  set τ := fun s => Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _) (t s)
  have h0' (n) (hn : N ≤ n) (s) (hs : s ∈ Words.level I n) : τ s = 0 :=
    h0 s (hn.trans_eq (Words.mem_level.1 hs).symm)
  refine comul_of_split (κ := torusMatrix V) (a := fun m => ∑ s ∈ Words.level I m, τ s)
    (b := fun m => ∑ s ∈ Words.level I m,
      1 ⊗ₜ f (latticeSpecialization.K ℂ _ q (σ s)) * secondLeg _ g (τ s)) (N := N)
    (fun n hn => sum_eq_zero fun s hs => h0' n hn s hs)
    (fun n hn => sum_eq_zero fun s hs => by rw [h0' n hn s hs, map_zero, mul_zero]) hX
    (fun m => ?_) (fun n => ?_) (secondLeg_torusMatrix hδ)
  · have h1 := congrArg (Algebra.TensorProduct.map (rootRep V.obj) (AlgHom.id ℂ _)) (h m)
    simp only [map_sum, map_mul, map_rootRep_secondLeg, Algebra.TensorProduct.map_tmul, map_one,
      AlgHom.id_apply] at h1
    simpa only [map_sum] using h1
  · rw [map_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun s _ => ht s

/-- The degree of a sum of simple roots. -/
theorem sum_map_toMultiset (ν : I →₀ ℕ) :
    (ν.toMultiset.map G.root).sum = Finsupp.linearCombination ℕ G.root ν := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Multiset.map_add, Multiset.sum_add, ha, hb, map_add]
  | single i n => simp [Multiset.map_nsmul, Multiset.sum_nsmul]

section Hopf

variable [Fact (G.IsFrobeniusOrder q)]

/-- The coproduct at the generators. -/
theorem isComul_comulAlgHom :
    IsComul (Bialgebra.comulAlgHom ℂ (latticeSpecialization ℂ G.weightDatum q)) := by
  classical
  exact ⟨latticeSpecialization.comul_E (injective_rootSum_weightDatum G) G.isFiniteType
    SmallHopf.isGoodValue, latticeSpecialization.comul_F (injective_rootSum_weightDatum G)
    G.isFiniteType SmallHopf.isGoodValue⟩

/-- The coproduct of `K_x`. -/
theorem comulAlgHom_K (x : Λ) :
    Bialgebra.comulAlgHom ℂ _ (latticeSpecialization.K ℂ G.weightDatum q x) =
      latticeSpecialization.K ℂ _ q x ⊗ₜ latticeSpecialization.K ℂ _ q x := by
  classical
  exact latticeSpecialization.comul_K (injective_rootSum_weightDatum G) G.isFiniteType
    SmallHopf.isGoodValue x

namespace HalfRMatrix

variable {P : HalfRMatrix G q}

/-- **The coproduct of the matrix of `R`.** -/
theorem IsQuasi.comul_lowerMatrix (hP : P.IsQuasi) :
    secondLeg _ (Bialgebra.comulAlgHom ℂ _) (P.lowerMatrix V) =
      secondLeg _ includeRight (P.lowerMatrix V) * secondLeg _ includeLeft (P.lowerMatrix V) := by
  refine secondLeg_mul_of_split (P.exists_lowerMatrix_eq V) (σ := fun s => (s.map G.root).sum)
    (fun x => ?_) (fun s => ?_) (hP.lower_comul isComul_comulAlgHom)
  · rw [comulAlgHom_K]
    simp
  · exact secondLeg_torusMatrix_mul_finsum (fun x u => by simp [Commute, SemiconjBy])
      fun ⟨n, hn⟩ x v hv => by
        subst hn
        rw [sum_map_toMultiset]
        exact P.lower_mem_weight V n hv

/-- **The coproduct of the matrix of `R₂₁`.** -/
theorem IsQuasi.comul_upperMatrix (hP : P.IsQuasi) :
    secondLeg _ (Bialgebra.comulAlgHom ℂ _) (P.upperMatrix V) =
      secondLeg _ includeLeft (P.upperMatrix V) * secondLeg _ includeRight (P.upperMatrix V) := by
  refine secondLeg_mul_of_split (P.exists_upperMatrix_eq V) (σ := fun s => -(s.map G.root).sum)
    (fun x => ?_) (fun s => ?_) (hP.upper_comul isComul_comulAlgHom)
  · rw [comulAlgHom_K]
    simp
  · exact secondLeg_torusMatrix_mul_finsum (fun x u => by simp [Commute, SemiconjBy])
      fun ⟨n, hn⟩ x v hv => by
        subst hn
        rw [sum_map_toMultiset, sub_neg_eq_add]
        exact P.raise_mem_weight V n hv

/-- The counit is zero in the degrees of the simple roots and their sums. -/
theorem counit_eq_zero {ι : Type*} {deg : ι → I →₀ ℕ}
    {b : ι → latticeSpecialization ℂ G.weightDatum q}
    {Y : I → latticeSpecialization ℂ G.weightDatum q}
    (hY : ∀ i, Coalgebra.counit (R := ℂ) (Y i) = 0)
    (hb : ∀ ν, Submodule.span ℂ (b '' {n | deg n = ν}) = Submodule.span ℂ
      {u | ∃ w : List I, (w.map fun i => Finsupp.single i 1).sum = ν ∧ (w.map Y).prod = u})
    (n : ι) (hn : deg n ≠ 0) : Coalgebra.counit (R := ℂ) (b n) = 0 := by
  have h : b n ∈ Submodule.span ℂ (b '' {m | deg m = deg n}) := Submodule.subset_span ⟨n, rfl, rfl⟩
  rw [hb] at h
  refine (Submodule.span_le (p := LinearMap.ker (Coalgebra.counit (R := ℂ)))).2 ?_ h
  rintro _ ⟨w, hw, rfl⟩
  rcases w with _ | ⟨i, w⟩
  · exact absurd hw.symm hn
  · simp [hY]

/-- The counit at the generators. -/
theorem counit_generators :
    (∀ i, Coalgebra.counit (R := ℂ) (latticeSpecialization.E ℂ G.weightDatum q i) = 0) ∧
    (∀ i, Coalgebra.counit (R := ℂ) (latticeSpecialization.F ℂ G.weightDatum q i) = 0) ∧
    ∀ x, Coalgebra.counit (R := ℂ) (latticeSpecialization.K ℂ G.weightDatum q x) = 1 :=
  (latticeSpecialization.exists_counit q (injective_rootSum_weightDatum G)).choose_spec

/-- The counit of a matrix of `R` from that of the quasi-R-matrix. -/
theorem counit_eq_one {X : Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q}
    {τ : Multiset I → Module.End ℂ V.obj.V ⊗[ℂ] latticeSpecialization ℂ G.weightDatum q} {N : ℕ}
    (hX : ∀ n, N ≤ n → X = (∑ m ∈ range n, ∑ s ∈ Words.level I m, τ s) * torusMatrix V)
    (h0 : τ 0 = 1) (h : ∀ s, s ≠ 0 →
      secondLeg _ (counitOne ℂ (latticeSpecialization ℂ G.weightDatum q)) (τ s) = 0) :
    secondLeg _ (counitOne ℂ (latticeSpecialization ℂ G.weightDatum q)) X = 1 := by
  have h1 : secondLeg _ (counitOne ℂ (latticeSpecialization ℂ G.weightDatum q))
      (torusMatrix V) = 1 := ext_mul_proj fun x => by
    rw [secondLeg_torusMatrix_mul_proj, one_mul]
    exact congrArg (_ ⊗ₜ ·) ((congrArg (algebraMap ℂ _) (counit_generators.2.2 _)).trans
      (map_one _))
  rw [hX (N + 1) N.le_succ, map_mul, h1, mul_one, map_sum, sum_eq_single 0 (fun m _ hm => ?_)
    (by simp), Words.level_zero, sum_singleton, h0, map_one]
  rw [map_sum]
  exact sum_eq_zero fun s hs => h s fun h0 => hm (by
    rw [← Words.mem_level.1 hs, h0, Multiset.card_zero])

variable (P) in
/-- The counit of a component. -/
theorem secondLeg_counit_lowerOn (s : Multiset I) (hs : s ≠ 0) :
    secondLeg _ (counitOne ℂ _) (P.lowerOn V s) = 0 := by
  rw [lowerOn_eq]
  refine finsum_induction (secondLeg _ _ · = 0) (map_zero _)
    (fun y z hy hz => by rw [map_add, hy, hz, add_zero]) fun n => ?_
  have h := counit_eq_zero counit_generators.1 P.span_e n fun h0 => hs (by rw [← n.2, h0, map_zero])
  simp [h]

variable (P) in
/-- The counit of a component of the flip. -/
theorem secondLeg_counit_upperOn (s : Multiset I) (hs : s ≠ 0) :
    secondLeg _ (counitOne ℂ _) (P.upperOn V s) = 0 := by
  rw [upperOn_eq]
  refine finsum_induction (secondLeg _ _ · = 0) (map_zero _)
    (fun y z hy hz => by rw [map_add, hy, hz, add_zero]) fun n => ?_
  have h := counit_eq_zero counit_generators.2.1 P.span_f n fun h0 => hs (by
    rw [← n.2, h0, map_zero])
  simp [h]

/-- The matrix of `R` is invertible. -/
theorem IsQuasi.isUnit_lowerMatrix (hP : P.IsQuasi) : IsUnit (P.lowerMatrix V) := by
  obtain ⟨N, -, hN⟩ := P.exists_lowerMatrix_eq V
  refine isUnit_of_comul_eq_op (bijective_antipode G) hP.comul_lowerMatrix
    (counit_eq_one hN ?_ (P.secondLeg_counit_lowerOn))
  rw [lowerOn, hP.lower_zero, map_one]

/-- The matrix of `R₂₁` is invertible. -/
theorem IsQuasi.isUnit_upperMatrix (hP : P.IsQuasi) : IsUnit (P.upperMatrix V) := by
  obtain ⟨N, -, hN⟩ := P.exists_upperMatrix_eq V
  refine isUnit_of_comul_eq hP.comul_upperMatrix
    (counit_eq_one hN ?_ (P.secondLeg_counit_upperOn))
  rw [upperOn, hP.upper_zero, map_one]

end HalfRMatrix

section Torus

variable (D : RibbonDatum G ℂ q)

omit [Fact (G.IsFrobeniusOrder q)] in
/-- The pairing of a weight with a sum of simple roots. -/
theorem bicharacter_add_linearCombination (x y : Λ) (d : I →₀ ℕ) :
    D.bicharacter x (y + Finsupp.linearCombination ℕ G.root d) =
      q ^ (d.sum fun i n => n • G.weightDatum.pairing i x) * D.bicharacter x y := by
  induction d using Finsupp.induction_linear generalizing y with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, ← add_assoc, hb, ha, ← mul_assoc, ← zpow_add,
      Finsupp.sum_add_index' (by simp) (by simp [add_mul]), add_comm (b.sum _)]
  | single i n =>
    rw [Finsupp.linearCombination_single, Finsupp.sum_single_index (by simp), ← natCast_zsmul,
      RibbonDatum.bicharacter, map_add, map_zsmul, D.form_root, smul_eq_mul, mul_left_comm,
      zpow_add, zpow_mul, D.qRoot_zpow, mul_comm, RibbonDatum.bicharacter, nsmul_eq_mul]
    rfl

variable (V)

omit [Fact (G.IsFrobeniusOrder q)] in
/-- A term of a matrix of `R` commutes with the torus. -/
theorem commute_term {x y z : Λ} {a : Module.End ℂ V.obj.V} {r : ℂ}
    {u : latticeSpecialization ℂ G.weightDatum q}
    (ha : ∀ v ∈ V.obj.weight y, a v ∈ V.obj.weight z)
    (hu : latticeSpecialization.K ℂ _ q x * u = r • (u * latticeSpecialization.K ℂ _ q x))
    (hr : r * D.bicharacter x z = D.bicharacter x y) (w : Λ) :
    Commute ((a * V.obj.proj y) ⊗ₜ[ℂ] (u * latticeSpecialization.K ℂ _ q w))
      (weightAction D V.obj (latticeSpecialization.K ℂ _ q x) ⊗ₜ
        latticeSpecialization.K ℂ _ q x) := by
  have h1 : a * V.obj.proj y * weightAction D V.obj (latticeSpecialization.K ℂ _ q x) =
      (D.bicharacter x y : ℂ) • (a * V.obj.proj y) := V.obj.linearMap_ext fun t v hv => by
    rw [weightAction_K, Module.End.mul_apply, V.obj.scale_apply_of_mem _ hv, map_smul,
      LinearMap.smul_apply]
    by_cases h : t = y
    · rw [h]
    · rw [Module.End.mul_apply, V.obj.proj_of_mem_of_ne hv h, map_zero, smul_zero, smul_zero]
  have h2 : weightAction D V.obj (latticeSpecialization.K ℂ _ q x) * (a * V.obj.proj y) =
      (D.bicharacter x z : ℂ) • (a * V.obj.proj y) := LinearMap.ext fun v => by
    rw [weightAction_K]
    exact V.obj.scale_apply_of_mem _ (ha _ (V.obj.proj_mem y v))
  have h3 : latticeSpecialization.K ℂ _ q x * (u * latticeSpecialization.K ℂ _ q w) =
      r • (u * latticeSpecialization.K ℂ _ q w * latticeSpecialization.K ℂ _ q x) := by
    rw [← mul_assoc, hu, smul_mul_assoc, mul_assoc, mul_assoc, latticeSpecialization.K_mul_K,
      latticeSpecialization.K_mul_K, add_comm]
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    h1, h2, h3, tmul_smul, smul_tmul', smul_smul, hr]

end Torus

end Hopf

/-- The coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (G.root i) +
      1 ⊗ₜ Uq.latticeSpecialization.E ℂ _ q i)
    fun i => V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ 1 +
      V.obj.ρ (RestrictedUq.K _ ℂ q (-G.latticeDatum.root i)) ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i

/-- The opposite coproducts of `E_i` and of `F_i` with the first leg on `V`. -/
private def comulOpMatrix (V : FreeLusztigRep G ℂ q) : I ⊕ I →
    Module.End ℂ V.obj.V ⊗[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q :=
  Sum.elim
    (fun i => V.obj.ρ (RestrictedUq.K _ ℂ q (G.latticeDatum.root i)) ⊗ₜ
      Uq.latticeSpecialization.E ℂ _ q i + V.obj.ρ (RestrictedUq.E _ ℂ q i 1) ⊗ₜ 1)
    fun i => 1 ⊗ₜ Uq.latticeSpecialization.F ℂ _ q i +
      V.obj.ρ (RestrictedUq.F _ ℂ q i 1) ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (-G.root i)

section Final

variable (D : RibbonDatum G ℂ q) (V : FreeLusztigRep G ℂ q)

/-- The matrix of `R` commutes with the torus. -/
theorem HalfRMatrix.commute_lowerMatrix (P : HalfRMatrix G q) (x : Λ) : Commute (P.lowerMatrix V)
    (weightAction D V.obj (latticeSpecialization.K ℂ _ q x) ⊗ₜ
      latticeSpecialization.K ℂ _ q x) := by
  refine finsum_induction (Commute · _) (Commute.zero_left _) (fun _ _ => Commute.add_left)
    fun p => ?_
  refine commute_term V D (fun v hv => P.lower_mem_weight V p.1 hv)
    (latticeSpecialization.K_mul_of_mem_span_E x (ν := P.deg p.1)
      (P.span_e _ ▸ Submodule.subset_span ⟨p.1, rfl, rfl⟩)) ?_ _
  rw [← Units.val_mul, ← bicharacter_add_linearCombination, sub_add_cancel]

/-- The matrix of `R₂₁` commutes with the torus. -/
theorem HalfRMatrix.commute_upperMatrix (P : HalfRMatrix G q) (x : Λ) : Commute (P.upperMatrix V)
    (weightAction D V.obj (latticeSpecialization.K ℂ _ q x) ⊗ₜ
      latticeSpecialization.K ℂ _ q x) := by
  refine finsum_induction (Commute · _) (Commute.zero_left _) (fun _ _ => Commute.add_left)
    fun p => ?_
  refine commute_term V D (fun v hv => P.raise_mem_weight V p.1 hv)
    (latticeSpecialization.K_mul_of_mem_span_F x (ν := P.deg p.1)
      (P.span_f _ ▸ Submodule.subset_span ⟨p.1, rfl, rfl⟩)) ?_ _
  rw [← Units.val_mul, bicharacter_add_linearCombination, ← mul_assoc, ← zpow_add, neg_add_cancel,
    zpow_zero, one_mul]

variable [Fact (G.IsFrobeniusOrder q)]

/-- The coproducts of `E_i` and `F_i` with the first leg on an object. -/
theorem firstLeg_weightAction :
    (∀ i, firstLeg (weightAction D V.obj) (latticeSpecialization.E ℂ _ q i) =
      comulMatrix V (Sum.inl i)) ∧
    (∀ i, firstLeg (weightAction D V.obj) (latticeSpecialization.F ℂ _ q i) =
      comulMatrix V (Sum.inr i)) ∧
    (∀ i, firstLegOp (weightAction D V.obj) (latticeSpecialization.E ℂ _ q i) =
      comulOpMatrix V (Sum.inl i)) ∧
    ∀ i, firstLegOp (weightAction D V.obj) (latticeSpecialization.F ℂ _ q i) =
      comulOpMatrix V (Sum.inr i) := by
  have hK (ν : I →₀ ℤ) : weightAction D V.obj (latticeSpecialization.K ℂ _ q
      (Finsupp.linearCombination ℤ G.root ν)) = V.obj.ρ (RestrictedUq.K _ ℂ q
        (Uq.rootSum G.latticeDatum ν)) := V.obj.linearMap_ext fun y v hv => by
    simp [weightAction_K, V.obj.scale_apply_of_mem _ hv, V.obj.K_apply _ _ _ hv,
      bicharacter_linearCombination]
  have h1 (i) := hK (Finsupp.single i 1)
  have h2 (i) := hK (-Finsupp.single i 1)
  simp only [map_neg, Finsupp.linearCombination_single, one_smul] at h1 h2
  have h3 (i) : Uq.rootSum G.latticeDatum (Finsupp.single i 1) = G.latticeDatum.root i :=
    Uq.rootSum_root _ i
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [firstLeg, AlgHom.comp_apply, isComul_comulAlgHom.map_E]
    simp [comulMatrix, weightAction_E]
  · rw [firstLeg, AlgHom.comp_apply, isComul_comulAlgHom.map_F]
    simp [comulMatrix, weightAction_F, h2, h3]
  · rw [firstLegOp, AlgHom.comp_apply, AlgHom.comp_apply, isComul_comulAlgHom.map_E]
    simp [comulOpMatrix, weightAction_E, h1, h3]
  · rw [firstLegOp, AlgHom.comp_apply, AlgHom.comp_apply, isComul_comulAlgHom.map_F]
    simp [comulOpMatrix, weightAction_F]

variable {P : HalfRMatrix G q}

/-- **The half R-matrices of an object** satisfy the laws of an R-matrix. -/
theorem HalfRMatrix.IsQuasi.isRMatrixOn (hP : P.IsQuasi) (D : RibbonDatum G ℂ q)
    (V : FreeLusztigRep G ℂ q) :
    IsRMatrixOn (weightAction D V.obj) (P.lowerMatrix V) (P.upperMatrix V) := by
  obtain ⟨h1, h2, h3, h4⟩ := firstLeg_weightAction D V
  have hK (x) : firstLeg (weightAction D V.obj) (latticeSpecialization.K ℂ _ q x) =
        weightAction D V.obj (latticeSpecialization.K ℂ _ q x) ⊗ₜ latticeSpecialization.K ℂ _ q x ∧
      firstLegOp (weightAction D V.obj) (latticeSpecialization.K ℂ _ q x) =
        weightAction D V.obj (latticeSpecialization.K ℂ _ q x) ⊗ₜ
          latticeSpecialization.K ℂ _ q x := by
    constructor
    · rw [firstLeg, AlgHom.comp_apply, comulAlgHom_K]
      simp
    · rw [firstLegOp, AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_K]
      simp
  refine ⟨hP.isUnit_lowerMatrix, hP.isUnit_upperMatrix,
    mul_eq_of_generators (fun i => ?_) (fun i => ?_) fun x => ?_,
    mul_eq_of_generators (fun i => ?_) (fun i => ?_) fun x => ?_, hP.comul_lowerMatrix,
    hP.comul_upperMatrix⟩
  · rw [h1, h3]
    exact hP.lowerMatrix_mul_comulMatrix ..
  · rw [h2, h4]
    exact hP.lowerMatrix_mul_comulMatrix ..
  · rw [(hK x).1, (hK x).2, (P.commute_lowerMatrix D V x).eq]
  · rw [h1, h3]
    exact hP.upperMatrix_mul_comulOpMatrix ..
  · rw [h2, h4]
    exact hP.upperMatrix_mul_comulOpMatrix ..
  · rw [(hK x).1, (hK x).2, (P.commute_upperMatrix D V x).eq]

end Final

end StatementNotions.GenusOne

end
