import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients
import Canon.Lemmas.MainEquivalence.Centre.FlagEndomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Coordinates of the endomorphisms of a bundle with a flag of lines

The endomorphisms of a bundle glued by a matrix over a two-chart curve form a finite-dimensional
space, and over a ring of parameters they are its tensor product with the ring. If the bundle has a
flag of lines that does not split, they are the constants and strictly upper triangular ones.

## Main results

* `MainEquivalence.finite_ker_gluingDifference`: finite dimension
* `MainEquivalence.existsUnique_sum_tmul`: kernels of linear maps over a ring of parameters
* `MainEquivalence.exists_basis_of_flag`: the coordinates
-/

noncomputable section

universe u

open Matrix TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace MainEquivalence

section Pairs


variable {k : Type u} [Field k] {C : TwoChartCurve k} {I : Type*} [Fintype I] [DecidableEq I]

/-- Finitely many functions on the overlap have bounded poles on the second chart. -/
private theorem exists_forall_pow_mul_mem {J : Type*} [Finite J] (f : J → C.A) :
    ∃ N : ℕ, ∀ j, C.i₁ C.s ^ N * f j ∈ C.i₁.range := by
  cases nonempty_fintype J
  choose n hn using fun j => C.exists_pow₁ (f j)
  refine ⟨Finset.univ.sup n, fun j => ?_⟩
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ j)), pow_add, mul_assoc]
  exact mul_mem (pow_mem (AlgHom.mem_range_self C.i₁ C.s) _) (hn j)

variable (g : Matrix I I C.A)

/-- The pairs of matrices on the charts in the kernel are the endomorphisms of the bundle glued by a
matrix `g`. -/
def gluingDifference : Matrix I I C.A₀ × Matrix I I C.A₁ →ₗ[k] Matrix I I C.A :=
  (LinearMap.mulRight k g ∘ₗ C.i₀.toLinearMap.mapMatrix).coprod
    (-(LinearMap.mulLeft k g ∘ₗ C.i₁.toLinearMap.mapMatrix))

variable {g}

theorem mem_ker_gluingDifference {p : Matrix I I C.A₀ × Matrix I I C.A₁} :
    p ∈ LinearMap.ker (gluingDifference g) ↔ p.1.map C.i₀ * g = g * p.2.map C.i₁ := by
  rw [LinearMap.mem_ker, gluingDifference, LinearMap.coprod_apply, LinearMap.neg_apply,
    ← sub_eq_add_neg, sub_eq_zero]
  rfl

/-- The endomorphisms of a bundle form a finite-dimensional space. -/
theorem finite_ker_gluingDifference (hg : IsUnit g.det) :
    Module.Finite k (LinearMap.ker (gluingDifference g)) := by
  obtain ⟨N, hN⟩ := exists_forall_pow_mul_mem fun p : I × I => g p.1 p.2
  obtain ⟨N', hN'⟩ := exists_forall_pow_mul_mem fun p : I × I => g⁻¹ p.1 p.2
  have := C.finite_twistedPairs (N + N' : ℕ)
  let W := (LinearMap.ker (C.twistedDifference (N + N' : ℕ))).map (LinearMap.fst k C.A₀ C.A₁)
  have : Module.Finite k W := inferInstance
  have hW (p : LinearMap.ker (gluingDifference g)) (i j : I) : p.1.1 i j ∈ W := by
    have hp : p.1.1.map C.i₀ = g * p.1.2.map C.i₁ * g⁻¹ := by
      rw [← mem_ker_gluingDifference.1 p.2, Matrix.mul_assoc, mul_nonsing_inv g hg, Matrix.mul_one]
    have h : C.i₁ C.s ^ (N + N') * C.i₀ (p.1.1 i j) ∈ C.i₁.range := by
      have := congr_fun₂ hp i j
      rw [map_apply, mul_apply] at this
      rw [this, Finset.mul_sum]
      refine sum_mem fun b _ => ?_
      rw [mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine sum_mem fun a _ => ?_
      convert mul_mem (mul_mem (hN (i, a)) (AlgHom.mem_range_self C.i₁ (p.1.2 a b))) (hN' (b, j))
        using 1
      rw [map_apply]
      ring
    obtain ⟨q, hq⟩ := h
    replace hq : C.i₁ q = C.i₁ C.s ^ (N + N') * C.i₀ (p.1.1 i j) := hq
    have hu : (↑(C.overlapUnit ^ ((N + N' : ℕ) : ℤ)) : C.A) * C.i₁ C.s ^ (N + N') = 1 := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, ← mul_pow]
      exact (congrArg (· ^ _) C.mul_eq_one).trans (one_pow _)
    refine ⟨(p.1.1 i j, q), ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, C.twistedDifference_apply, hq, ← mul_assoc, hu, one_mul,
      sub_self]
  let e : LinearMap.ker (gluingDifference g) →ₗ[k] I → I → W :=
    { toFun := fun p i j => ⟨p.1.1 i j, hW p i j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective e fun p p' h => ?_
  have h₁ : p.1.1 = p'.1.1 := Matrix.ext fun i j => congrArg Subtype.val (congr_fun₂ h i j)
  have h₂ : g * p.1.2.map C.i₁ = g * p'.1.2.map C.i₁ := by
    rw [← mem_ker_gluingDifference.1 p.2, ← mem_ker_gluingDifference.1 p'.2, h₁]
  have h₃ := congrArg (g⁻¹ * ·) h₂
  simp only [← Matrix.mul_assoc, nonsing_inv_mul g hg, Matrix.one_mul] at h₃
  exact Subtype.ext (Prod.ext h₁ (Matrix.map_injective C.injective₁ h₃))

/-- The kernel of a linear map over a ring of parameters. -/
theorem existsUnique_sum_tmul {V U β : Type*} [AddCommGroup V] [Module k V] [AddCommGroup U]
    [Module k U] [Fintype β] {δ : V →ₗ[k] U} (b : Module.Basis β k (LinearMap.ker δ)) {R : Type*}
    [CommRing R] [Algebra k R] {z : R ⊗[k] V} (hz : δ.lTensor R z = 0) :
    ∃! r : β → R, ∑ l, r l ⊗ₜ[k] (b l : V) = z := by
  classical
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact R (LinearMap.exact_subtype_ker_map δ) z).1 hz
  let bR : Module.Basis β R (R ⊗[k] LinearMap.ker δ) := Algebra.TensorProduct.basis R b
  have hsum (r : β → R) : (LinearMap.ker δ).subtype.lTensor R (∑ l, r l • bR l) =
      ∑ l, r l ⊗ₜ[k] (b l : V) := by
    simp [bR, TensorProduct.smul_tmul']
  have hinj : Function.Injective ((LinearMap.ker δ).subtype.lTensor R) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  refine ⟨bR.repr w, ?_, fun r hr => ?_⟩
  · exact (hsum _).symm.trans ((congrArg _ (bR.sum_repr w)).trans hw)
  · replace hr := hinj ((hsum r).trans (hr.trans hw.symm))
    rw [← hr]
    exact funext fun l => by simp [Finsupp.single_apply]

variable (k) in
/-- Matrices over a tensor product. -/
def matrixTensorEquiv (R B : Type*) [CommRing R] [Algebra k R] [AddCommGroup B] [Module k B] :
    R ⊗[k] Matrix I I B ≃ₗ[k] Matrix I I (R ⊗[k] B) :=
  (TensorProduct.piRight k k R fun _ : I => I → B).trans
    (LinearEquiv.piCongrRight fun _ => TensorProduct.piRight k k R fun _ : I => B)

@[simp]
theorem matrixTensorEquiv_tmul {R B : Type*} [CommRing R] [Algebra k R] [AddCommGroup B]
    [Module k B] (r : R) (P : Matrix I I B) (i j : I) :
    matrixTensorEquiv k R B (r ⊗ₜ P) i j = r ⊗ₜ P i j :=
  rfl

/-- The kernel over a ring of parameters. -/
theorem matrixTensorEquiv_gluingDifference {R : Type u} [CommRing R] [Algebra k R]
    (z : R ⊗[k] (Matrix I I C.A₀ × Matrix I I C.A₁)) :
    matrixTensorEquiv k R C.A ((gluingDifference g).lTensor R z) =
      (matrixTensorEquiv k R C.A₀ (prodRight k k R _ _ z).1).map (C.res₀ R) *
          g.map (1 ⊗ₜ[k] ·) -
        g.map (1 ⊗ₜ[k] ·) *
          (matrixTensorEquiv k R C.A₁ (prodRight k k R _ _ z).2).map (C.res₁ R) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r p =>
    obtain ⟨P, Q⟩ := p
    ext i j
    have h : gluingDifference g (P, Q) = P.map C.i₀ * g - g * Q.map C.i₁ := by
      rw [gluingDifference, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg]
      rfl
    rw [LinearMap.lTensor_tmul, h, matrixTensorEquiv_tmul, prodRight_tmul]
    simp only [Matrix.sub_apply, mul_apply, map_apply, matrixTensorEquiv_tmul, tmul_sub, tmul_sum,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, map_add, Prod.fst_add, Prod.snd_add, map_add, map_add,
      Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.mul_add]
    abel

end Pairs


variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {m : ℕ}
  {n : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A} {t : Fin (m + 1) → C.Aˣ}
  (hn : ∀ i j, j ≤ i → n i j = (1 : Matrix _ _ C.A) i j)
  (hne : ∀ (i : Fin m) (a : C.A₀) (b : C.A₁),
    C.i₀ a + (t i.castSucc / t i.succ : C.Aˣ) * C.i₁ b ≠ n i.castSucc i.succ)
  (hs : ∀ i : Fin m, ∃ (a : C.A₀) (b : C.A₁), a ≠ 0 ∧
    C.i₀ a = (t i.castSucc / t i.succ : C.Aˣ) * C.i₁ b)

include hn hne hs

/-- **Coordinates of the endomorphisms** of a bundle with a flag of lines that does not split, over
every ring of parameters: a constant and finitely many strictly upper triangular parts. -/
theorem exists_basis_of_flag : ∃ (r : ℕ) (P : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₀)
    (Q : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₁),
    (∀ l, (P l).map C.i₀ * (n * diagonal fun i => (t i : C.A)) =
      n * diagonal (fun i => (t i : C.A)) * (Q l).map C.i₁) ∧
    (∀ l i j, j ≤ i → P l i j = 0 ∧ Q l i j = 0) ∧
    ∀ (R : Type u) [CommRing R] [Algebra k R]
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₀))
      (N : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₁)),
      M.map (C.res₀ R) * (n * diagonal fun i => (t i : C.A)).map (1 ⊗ₜ[k] ·) =
        (n * diagonal fun i => (t i : C.A)).map (1 ⊗ₜ[k] ·) * N.map (C.res₁ R) →
      ∃! x : R × (Fin r → R),
        (∀ i j, M i j = x.1 ⊗ₜ (1 : Matrix _ _ C.A₀) i j + ∑ l, x.2 l ⊗ₜ P l i j) ∧
          ∀ i j, N i j = x.1 ⊗ₜ (1 : Matrix _ _ C.A₁) i j + ∑ l, x.2 l ⊗ₜ Q l i j := by
  set g := n * diagonal fun i => (t i : C.A) with hg
  have hdet : IsUnit g.det := by
    rw [hg, det_mul, det_diagonal, det_of_isUpperTriangular fun i j h => (hn i j h.le).trans
      (one_apply_ne h.ne')]
    exact ⟨∏ i, t i, by simp [hn _ _ le_rfl]⟩
  have := finite_ker_gluingDifference hdet
  let K := LinearMap.ker (gluingDifference g)
  let T : Submodule k
      (Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₀ × Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₁) :=
    { carrier := {p | ∀ i j, j ≤ i → p.1 i j = 0 ∧ p.2 i j = 0}
      add_mem' := fun hp hq i j h => by simp [hp i j h, hq i j h]
      zero_mem' := fun i j h => ⟨rfl, rfl⟩
      smul_mem' := fun c p hp i j h => by simp [hp i j h] }
  let K₀ := K ⊓ T
  have : Module.Finite k K₀ := Submodule.finiteDimensional_inf_left K T
  let b₀ := Module.finBasis k K₀
  let one : K := ⟨(1, 1), mem_ker_gluingDifference.2 (by simp)⟩
  let f : k × K₀ →ₗ[k] K :=
    (LinearMap.toSpanSingleton k K one).coprod (Submodule.inclusion inf_le_left)
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun ⟨c, p⟩ h => ?_, fun p => ?_⟩
    · have h' : c • (1, 1) + p.1 = 0 := congrArg Subtype.val h
      have hc : c = 0 := by
        have := congr_fun₂ (congrArg Prod.fst h') 0 0
        simpa [(p.2.2 0 0 le_rfl).1] using this
      rw [hc, zero_smul, zero_add] at h'
      exact Prod.ext hc (Subtype.ext h')
    · obtain ⟨c, hc⟩ := exists_eq_smul_one_of_flag hn hne hs (mem_ker_gluingDifference.1 p.2)
      refine ⟨(c, ⟨p.1 - c • (1, 1), K.sub_mem p.2 (K.smul_mem c one.2), fun i j h => ?_⟩), ?_⟩
      · exact ⟨sub_eq_zero.2 (hc i j h).1, sub_eq_zero.2 (hc i j h).2⟩
      · exact Subtype.ext (add_sub_cancel _ _)
  let b := ((Module.Basis.singleton Unit k).prod b₀).map (LinearEquiv.ofBijective f hf)
  refine ⟨_, fun l => (b₀ l).1.1, fun l => (b₀ l).1.2,
    fun l => mem_ker_gluingDifference.1 (b₀ l).2.1, fun l => (b₀ l).2.2, fun R _ _ M N h => ?_⟩
  have hb₁ : (b (.inl ())).1 = (1, 1) := by
    change (f _).1 = _
    simp [f, one]
  have hb₂ (l) : (b (.inr l)).1 = (b₀ l).1 := by
    change (f _).1 = _
    simp [f]
  let Φ := (prodRight k k R _ _).trans ((matrixTensorEquiv k R C.A₀ (I := Fin (m + 1))).prodCongr
    (matrixTensorEquiv k R C.A₁ (I := Fin (m + 1))))
  have hz : (gluingDifference g).lTensor R (Φ.symm (M, N)) = 0 := by
    refine (matrixTensorEquiv k R C.A).injective ?_
    have h₁ : matrixTensorEquiv k R C.A₀ (prodRight k k R _ _ (Φ.symm (M, N))).1 = M :=
      congrArg Prod.fst (Φ.apply_symm_apply (M, N))
    have h₂ : matrixTensorEquiv k R C.A₁ (prodRight k k R _ _ (Φ.symm (M, N))).2 = N :=
      congrArg Prod.snd (Φ.apply_symm_apply (M, N))
    rw [matrixTensorEquiv_gluingDifference, map_zero, sub_eq_zero, h₁, h₂]
    exact h
  obtain ⟨r, hr, hu⟩ := existsUnique_sum_tmul b hz
  have key (x : Unit ⊕ Fin (Module.finrank k K₀) → R) :
      ∑ l, x l ⊗ₜ[k] (b l).1 = Φ.symm (M, N) ↔
        (∀ i j, M i j = x (.inl ()) ⊗ₜ (1 : Matrix _ _ C.A₀) i j +
          ∑ l, x (.inr l) ⊗ₜ (b₀ l).1.1 i j) ∧
        ∀ i j, N i j = x (.inl ()) ⊗ₜ (1 : Matrix _ _ C.A₁) i j +
          ∑ l, x (.inr l) ⊗ₜ (b₀ l).1.2 i j := by
    have e₁ (i j) : (Φ (∑ l, x l ⊗ₜ[k] (b l).1)).1 i j = x (.inl ()) ⊗ₜ (1 : Matrix _ _ C.A₀) i j +
        ∑ l, x (.inr l) ⊗ₜ (b₀ l).1.1 i j := by
      rw [map_sum, Prod.fst_sum, Matrix.sum_apply, Fintype.sum_sum_type]
      simp only [hb₁, hb₂]
      simp [Φ]
    have e₂ (i j) : (Φ (∑ l, x l ⊗ₜ[k] (b l).1)).2 i j = x (.inl ()) ⊗ₜ (1 : Matrix _ _ C.A₁) i j +
        ∑ l, x (.inr l) ⊗ₜ (b₀ l).1.2 i j := by
      rw [map_sum, Prod.snd_sum, Matrix.sum_apply, Fintype.sum_sum_type]
      simp only [hb₁, hb₂]
      simp [Φ]
    refine Φ.eq_symm_apply.trans ⟨fun h => ⟨fun i j => ?_, fun i j => ?_⟩, fun h => Prod.ext
      (Matrix.ext fun i j => (e₁ i j).trans (h.1 i j).symm)
        (Matrix.ext fun i j => (e₂ i j).trans (h.2 i j).symm)⟩
    · rw [← e₁, h]
    · rw [← e₂, h]
  refine ⟨(r (.inl ()), r ∘ .inr), (key r).1 hr, fun x hx => ?_⟩
  have := hu (Sum.elim (fun _ => x.1) x.2) ((key _).2 hx)
  exact Prod.ext (congr_fun this (.inl ())) (funext fun l => congr_fun this (.inr l))

end MainEquivalence
