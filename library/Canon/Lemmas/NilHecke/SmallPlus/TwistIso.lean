import Canon.Algebra.PDG.Restrict
import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.NilHecke.DotSquare
import Canon.Lemmas.NilHecke.SmallPlus.BalancedCount
import Canon.Lemmas.NilHecke.SmallPlus.Data

/-!
# The twisted restriction of the balanced polynomials to two blocks

The polynomials in `n + m` variables are the products of polynomials in two blocks of `n` and `m`
of them.  Twisting the differential of the balanced module by a multiple of the variables of
either block turns this into an isomorphism of p-DG modules over `NH_n ⊗ NH_m`, up to the shift
`n * m` of the grading.

## Main statements

* `NilHecke.nonempty_twistedRestrict_iso_box`: the isomorphism for two disjoint blocks.
* `NilHecke.nonempty_twistedRestrict_iso_box_left`: the first block on the first strands.
* `NilHecke.nonempty_twistedRestrict_iso_box_right`: the first block on the last strands.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

/-- A linear bijection of degree zero between internally graded modules has an inverse of degree
zero. -/
theorem LinearEquiv.symm_mem_of_isInternal {R ι M N : Type*} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : ι → Submodule R M}
    {Q : ι → Submodule R N} (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q)
    (f : M ≃ₗ[R] N) (hf : ∀ i, ∀ x ∈ P i, f x ∈ Q i) {i : ι} {y : N} (hy : y ∈ Q i) :
    f.symm y ∈ P i := by
  classical
  obtain ⟨z, hz⟩ := hP.2 (f.symm y)
  let F : DirectSum ι (fun j => P j) →+ DirectSum ι (fun j => Q j) :=
    DirectSum.map fun j => (LinearMap.restrict f.toLinearMap (hf j)).toAddMonoidHom
  have hF : ∀ w, DirectSum.coeAddMonoidHom Q (F w) = f (DirectSum.coeAddMonoidHom P w) := by
    intro w
    induction w using DirectSum.induction_on with
    | zero => simp
    | of j x => simp [F, LinearMap.restrict_apply]
    | add u v hu hv => simp only [map_add, hu, hv]
  have he : F z = DirectSum.of (fun j => Q j) i ⟨y, hy⟩ := by
    refine hQ.1 ?_
    rw [hF, hz, LinearEquiv.apply_symm_apply]
    simp
  rw [← hz, ← DirectSum.sum_support_of z, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [DirectSum.coeAddMonoidHom_of]
  by_cases h : j = i
  · subst h; exact (z j).2
  · have h0 : f (z j) = 0 := by
      have := congrArg (fun w : DirectSum ι (fun j => Q j) => ((w j : Q j) : N)) he
      simpa [F, DirectSum.of_eq_of_ne _ _ _ h] using this
    rw [show (z j : M) = 0 from f.injective (by rw [h0, map_zero])]
    exact zero_mem _

open MvPolynomial

/-- Renaming variables keeps weighted homogeneity for constant weights. -/
theorem MvPolynomial.IsWeightedHomogeneous.rename_const {R σ τ M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : M} {d : M} {P : MvPolynomial σ R}
    (hP : IsWeightedHomogeneous (fun _ => w) P d) (f : σ → τ) :
    IsWeightedHomogeneous (fun _ => w) (rename f P) d := by
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f P b hb
  rw [← hP hu, Finsupp.weight_apply, Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_nsmul w) fun _ x y => add_nsmul w x y

namespace NilHecke

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {n m : ℕ}

/-- For blocks of `n` and `m` strands starting at `o₁` and `o₂`, twisting the balanced
polynomials in `n + m` variables by `a` times the variables of the first block and `b` times
those of the second gives the external product of the balanced polynomials, shifted by `n * m`,
when `o₁ + a = m` and `o₂ + b = n`. -/
theorem nonempty_twistedRestrict_iso_box {o₁ o₂ : ℕ} (h₁ : o₁ + n ≤ n + m) (h₂ : o₂ + m ≤ n + m)
    (hdisj : o₁ + n ≤ o₂ ∨ o₂ + m ≤ o₁) {a b : ℕ} (ha : o₁ + a = m) (hb : o₂ + b = n)
    (ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
      (dotSquareAlg k p (n + m)))
    (hι : ∀ (x : StrandAlgebra k n) (y : StrandAlgebra k m), ι.toNonUnitalAlgHom (x ⊗ₜ[k] y) =
      strandShift k n (n + m) o₁ h₁ x * strandShift k m (n + m) o₂ h₂ y)
    {c : StrandAlgebra k (n + m)}
    (hcv : c = a • ∑ i : Fin n, dot k (blockStrand n (n + m) o₁ h₁ i) +
      b • ∑ j : Fin m, dot k (blockStrand m (n + m) o₂ h₂ j))
    (hc : PDG.IsTwist ι c) :
    Nonempty ((balancedPoly k p (n + m)).twistedRestrict ι c hc ≅
      ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ))) := by
  let σ := blockStrand n (n + m) o₁ h₁
  let τ := blockStrand m (n + m) o₂ h₂
  have hσ : ∀ i, (σ i : ℕ) = o₁ + i := fun i => rfl
  have hτ : ∀ j, (τ j : ℕ) = o₂ + j := fun j => rfl
  have hστ : ∀ i j, σ i ≠ τ j := fun i j hij => by
    have := congrArg Fin.val hij
    have := hσ i
    have := hτ j
    omega
  have hbij : Function.Bijective (Sum.elim σ τ) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
    exact (blockStrand_injective n (n + m) o₁ h₁).sumElim (blockStrand_injective m (n + m) o₂ h₂)
      hστ
  let e := Equiv.ofBijective _ hbij
  obtain ⟨θ, hθ⟩ : ∃ θ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin m) k ≃ₐ[k]
      MvPolynomial (Fin (n + m)) k, ∀ P Q, θ (P ⊗ₜ Q) = rename σ P * rename τ Q := by
    let θ : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin m) k ≃ₐ[k]
        MvPolynomial (Fin (n + m)) k :=
      (tensorEquivSum k (Fin n) (Fin m) k).trans (renameEquiv k e)
    refine ⟨θ, fun P Q => ?_⟩
    have hl : θ.toAlgHom.comp Algebra.TensorProduct.includeLeft = rename σ :=
      algHom_ext fun i => by simp [θ, e]
    have hr : θ.toAlgHom.comp Algebra.TensorProduct.includeRight = rename τ :=
      algHom_ext fun i => by simp [θ, e]
    rw [show P ⊗ₜ[k] Q = (P ⊗ₜ[k] 1) * (1 ⊗ₜ[k] Q) by simp, map_mul, ← hl, ← hr]
    rfl
  have hfixσ : ∀ (P : MvPolynomial (Fin n) k) (j : Fin (m - 1)),
      rename (Equiv.swap (leftStrand (blockCrossing m (n + m) o₂ h₂ j))
        (rightStrand (blockCrossing m (n + m) o₂ h₂ j))) (rename σ P) = rename σ P := by
    intro P j
    rw [leftStrand_blockCrossing, rightStrand_blockCrossing, rename_rename]
    exact congrArg (fun f => rename f P)
      (funext fun i => Equiv.swap_apply_of_ne_of_ne (hστ i _) (hστ i _))
  have hfixτ : ∀ (Q : MvPolynomial (Fin m) k) (j : Fin (n - 1)),
      rename (Equiv.swap (leftStrand (blockCrossing n (n + m) o₁ h₁ j))
        (rightStrand (blockCrossing n (n + m) o₁ h₁ j))) (rename τ Q) = rename τ Q := by
    intro Q j
    rw [leftStrand_blockCrossing, rightStrand_blockCrossing, rename_rename]
    exact congrArg (fun f => rename f Q)
      (funext fun i => Equiv.swap_apply_of_ne_of_ne (hστ _ i).symm (hστ _ i).symm)
  have hact : ∀ (x : StrandAlgebra k n) (y : StrandAlgebra k m) (P : MvPolynomial (Fin n) k)
      (Q : MvPolynomial (Fin m) k),
      θ (strandRepHom k n x P ⊗ₜ[k] strandRepHom k m y Q) =
        strandRepHom k (n + m) (ι.toNonUnitalAlgHom (x ⊗ₜ[k] y)) (θ (P ⊗ₜ[k] Q)) := by
    intro x y P Q
    rw [hι, map_mul (strandRepHom k (n + m)), Module.End.mul_apply, hθ, hθ,
      mul_comm (rename σ P), strandRep_strandShift h₂ strandRepHom_dot strandRepHom_crossing
        strandRepHom_dot strandRepHom_crossing y (hfixσ P) Q, mul_comm _ (rename σ P),
      strandRep_strandShift h₁ strandRepHom_dot strandRepHom_crossing
        strandRepHom_dot strandRepHom_crossing x (hfixτ _) P]
  let gσ : MvPolynomial (Fin (n + m)) k := ∑ i : Fin n, X (σ i)
  let gτ : MvPolynomial (Fin (n + m)) k := ∑ j : Fin m, X (τ j)
  have hcrep : ∀ F, strandRepHom k (n + m) c F = (a • gσ + b • gτ) * F := by
    intro F
    simp [hcv, strandRepHom_dot, gσ, gτ, σ, τ, Finset.mul_sum, Finset.sum_mul, add_mul, mul_assoc]
  have hwt : (∑ l : Fin (n + m), C (((l : ℕ) : k) + 1 - ((n + m : ℕ) : k)) * X l) +
      (a • gσ + b • gτ) =
      rename σ (∑ i : Fin n, C (((i : ℕ) : k) + 1 - (n : k)) * X i) +
        rename τ (∑ j : Fin m, C (((j : ℕ) : k) + 1 - (m : k)) * X j) := by
    rw [← e.sum_comp, Fintype.sum_sum_type, map_sum, map_sum, add_add_add_comm]
    simp only [gσ, gτ, Finset.smul_sum, ← Finset.sum_add_distrib, map_mul, rename_C, rename_X, e,
      Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, hσ, hτ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · have hm : (m : k) = (o₁ : k) + a := by rw [← Nat.cast_add, ha]
      rw [nsmul_eq_mul, ← map_natCast (C (R := k) (σ := Fin (n + m))), ← add_mul, ← map_add]
      congr 2
      push_cast
      rw [hm]
      ring
    · have hn : (n : k) = (o₂ : k) + b := by rw [← Nat.cast_add, hb]
      rw [nsmul_eq_mul, ← map_natCast (C (R := k) (σ := Fin (n + m))), ← add_mul, ← map_add]
      congr 2
      push_cast
      rw [hn]
      ring
  let D : ∀ l : ℕ, Derivation k (MvPolynomial (Fin l) k) (MvPolynomial (Fin l) k) :=
    fun l => mkDerivation k fun i : Fin l => (X i ^ 2 : MvPolynomial (Fin l) k)
  have hD : ∀ l i, D l (X i) = X i ^ 2 := fun l i => mkDerivation_X k _ i
  have hbal : ∀ l F, balancedD k l F =
      D l F + (∑ i : Fin l, C (((i : ℕ) : k) + 1 - (l : k)) * X i) * F := fun l F => rfl
  have hd : ∀ P Q, θ (balancedD k n P ⊗ₜ[k] Q + P ⊗ₜ[k] balancedD k m Q) =
      balancedD k (n + m) (θ (P ⊗ₜ[k] Q)) + strandRepHom k (n + m) c (θ (P ⊗ₜ[k] Q)) := by
    intro P Q
    rw [map_add, hθ, hθ, hθ, hcrep, hbal, hbal, hbal, Derivation.leibniz,
      derivation_rename_of_sq (hD n) (hD (n + m)), derivation_rename_of_sq (hD m) (hD (n + m)),
      smul_eq_mul, smul_eq_mul, add_assoc, ← add_mul, hwt]
    simp only [map_add, map_mul]
    ring
  let M := ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ))
  let N := (balancedPoly k p (n + m)).twistedRestrict ι c hc
  let f : M.carrier ≃ₗ[k] N.carrier := θ.toLinearEquiv
  have hch : ((n + m).choose 2 : ℤ) = n.choose 2 + m.choose 2 + (n * m : ℕ) := by
    exact_mod_cast SmallPlus.choose_two_add n m
  have hmem : ∀ i, ∀ t ∈ M.grading i, f t ∈ N.grading i := by
    intro i (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin m) k)
      (ht : t ∈ Submodule.tensorGrading (balancedGrading k n) (balancedGrading k m)
        (i - -((n * m : ℕ) : ℤ)))
    refine Submodule.tensorGrading_induction
      (p := fun t => θ t ∈ balancedGrading k (n + m) i) (by simp)
      (fun u v huv P hP Q hQ => ?_) (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
      (fun r t ht => by rw [map_smul]; exact Submodule.smul_mem _ r ht) ht
    rw [hθ]
    have h := (IsWeightedHomogeneous.rename_const hP σ).mul
      (IsWeightedHomogeneous.rename_const hQ τ)
    change IsWeightedHomogeneous _ _ _
    rwa [show i + ((n + m).choose 2 : ℤ) = u + n.choose 2 + (v + m.choose 2) by omega]
  have hadd : ∀ x y : StrandAlgebra k n ⊗[k] StrandAlgebra k m,
      ι.toNonUnitalAlgHom (x + y) = ι.toNonUnitalAlgHom x + ι.toNonUnitalAlgHom y := map_add ι.toNonUnitalAlgHom
  have hzero : ι.toNonUnitalAlgHom (0 : StrandAlgebra k n ⊗[k] StrandAlgebra k m) = 0 := map_zero ι.toNonUnitalAlgHom
  let g : M.carrier →ₗ[(PDG.Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)).carrier]
      N.carrier :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun (x : StrandAlgebra k n ⊗[k] StrandAlgebra k m)
          (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin m) k) => by
        show θ ((PDG.Mod.boxAction (balancedPoly k p n) (balancedPoly k p m)) x t) =
          strandRepHom k (n + m) (ι.toNonUnitalAlgHom x) (θ t)
        induction x using TensorProduct.induction_on with
        | zero => simp [hzero]
        | add x y hx hy => simp only [hadd, map_add, LinearMap.add_apply, hx, hy]
        | tmul x y =>
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add s t hs ht => simp only [map_add, hs, ht]
          | tmul P Q => exact hact x y P Q }
  have hgd : ∀ t, g (M.d t) = N.d (g t) := by
    intro (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin m) k)
    show θ (TensorProduct.map (balancedD k n) LinearMap.id t +
        TensorProduct.map LinearMap.id (balancedD k m) t) =
      balancedD k (n + m) (θ t) + strandRepHom k (n + m) c (θ t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add] at hs ht ⊢
      rw [add_add_add_comm, hs, ht, add_add_add_comm]
    | tmul P Q => exact hd P Q
  let G := LinearEquiv.ofBijective g f.bijective
  refine ⟨(⟨⟨g, hmem, hgd⟩,
    ⟨G.symm.toLinearMap, fun i y hy => ?_, fun y => ?_⟩, ?_, ?_⟩ : M ≅ N).symm⟩
  · have : G.symm y = f.symm y := f.injective (by
      rw [f.apply_symm_apply]; exact G.apply_symm_apply y)
    show G.symm y ∈ M.grading i
    rw [this]
    exact f.symm_mem_of_isInternal M.isInternal N.isInternal hmem hy
  · refine G.injective ?_
    show g (G.symm (N.d y)) = g (M.d (G.symm y))
    rw [hgd]
    exact (G.apply_symm_apply _).trans (congrArg N.d (G.apply_symm_apply y).symm)
  · exact PDG.Mod.Hom.ext (LinearMap.ext G.symm_apply_apply)
  · exact PDG.Mod.Hom.ext (LinearMap.ext G.apply_symm_apply)

/-- The first block on the first strands, with the twist `m` times its dots. -/
theorem nonempty_twistedRestrict_iso_box_left
    (ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
      (dotSquareAlg k p (n + m)))
    (hι : ∀ (x : StrandAlgebra k n) (y : StrandAlgebra k m), ι.toNonUnitalAlgHom (x ⊗ₜ[k] y) =
      strandShift k n (n + m) 0 (by omega) x * strandShift k m (n + m) n le_rfl y)
    {c : StrandAlgebra k (n + m)}
    (hcv : c = m • ∑ i : Fin n, dot k (blockStrand n (n + m) 0 (by omega) i))
    (hc : PDG.IsTwist ι c) :
    Nonempty ((balancedPoly k p (n + m)).twistedRestrict ι c hc ≅
      ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ))) :=
  nonempty_twistedRestrict_iso_box (by omega) le_rfl (.inl (by omega)) (a := m) (b := 0)
    (zero_add m) (add_zero n) ι hι (by subst hcv; simp) hc

/-- The first block on the last strands, with the twist `n` times the dots of the second. -/
theorem nonempty_twistedRestrict_iso_box_right
    (ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
      (dotSquareAlg k p (n + m)))
    (hι : ∀ (x : StrandAlgebra k n) (y : StrandAlgebra k m), ι.toNonUnitalAlgHom (x ⊗ₜ[k] y) =
      strandShift k n (n + m) m (by omega) x * strandShift k m (n + m) 0 (by omega) y)
    {c : StrandAlgebra k (n + m)}
    (hcv : c = n • ∑ j : Fin m, dot k (blockStrand m (n + m) 0 (by omega) j))
    (hc : PDG.IsTwist ι c) :
    Nonempty ((balancedPoly k p (n + m)).twistedRestrict ι c hc ≅
      ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ))) :=
  nonempty_twistedRestrict_iso_box (by omega) (by omega) (.inr (by omega)) (a := 0) (b := n)
    (add_zero m) (zero_add n) ι hι (by subst hcv; simp) hc

omit [Fact p.Prime] [CharP k p] in
/-- `e` times the dots below the place `l`, written as a sum over all strands. -/
theorem sum_ite_smul_dot {N l : ℕ} (h : 0 + l ≤ N) (e : ℕ) :
    ∑ i : Fin N, (if (i : ℕ) < l then (e : k) else 0) • dot k i =
      e • ∑ j : Fin l, dot k (blockStrand l N 0 h j) := by
  rw [Finset.smul_sum]
  simp only [ite_smul, zero_smul, Nat.cast_smul_eq_nsmul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => blockStrand l N 0 h j) (fun j _ => ?_)
    (fun a _ b _ hab => blockStrand_injective l N 0 h hab) (fun i hi => ?_) fun j _ => rfl
  · simp [blockStrand]
  · exact ⟨⟨i, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, Fin.ext (by simp [blockStrand])⟩

end NilHecke
