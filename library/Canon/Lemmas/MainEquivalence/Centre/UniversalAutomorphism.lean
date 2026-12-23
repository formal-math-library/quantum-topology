import Canon.Lemmas.MainEquivalence.Centre.FlagCoordinates
import Canon.Lemmas.MainEquivalence.Centre.ScalarFunctions
import Canon.Lemmas.MainEquivalence.Centre.ScalarMatrices
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The universal automorphism of a bundle with a flag of lines

The automorphisms of a bundle under a special linear group with a flag of lines that does not split
are matrices of determinant one of the form `a + ∑ x l P l` with strictly upper triangular `P l`. So
`a` is a root of unity, and the automorphisms form a union of affine spaces, one for each point of
the centre.

## Main definitions

* `MainEquivalence.flagMatrix`: the matrices `a + ∑ x l P l`.

## Main results

* `MainEquivalence.exists_isUniversal_of_flag`: the universal automorphism.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsStatement Matrix
  TensorProduct
open HopfAlgebra.SpecialLinearFunctions (entry pointMatrix pointMatrix_mul pointMatrix_pointsMap
  pointMatrix_injective det_pointMatrix exists_pointMatrix_eq)
open Multiplicative (ofAdd)
open Polynomial (nthRootsFinset mem_nthRootsFinset)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.MainEquivalence (existsUnique_algHom_pi)

namespace MainEquivalence

section Matrices

variable {k A B S S' : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] {r n : ℕ}
  (P : Fin r → Matrix (Fin n) (Fin n) A) (a : S) (x : Fin r → S)

variable (k) in
/-- The matrix `a + ∑ x l P l` over a ring of parameters. -/
def flagMatrix : Matrix (Fin n) (Fin n) (S ⊗[k] A) :=
  of fun i j => a ⊗ₜ (1 : Matrix (Fin n) (Fin n) A) i j + ∑ l, x l ⊗ₜ P l i j

theorem map_flagMatrix (θ : S →ₐ[k] S') : (flagMatrix k P a x).map
    (Algebra.TensorProduct.map θ (.id k A)) = flagMatrix k P (θ a) fun l => θ (x l) := by
  ext i j
  simp [flagMatrix]

theorem flagMatrix_map (f : A →ₐ[k] B) : (flagMatrix k P a x).map
    (Algebra.TensorProduct.map (AlgHom.id S S) f) = flagMatrix k (fun l => (P l).map f) a x := by
  ext i j
  simp [flagMatrix, one_apply, apply_ite f]

theorem det_flagMatrix (hP : ∀ l i j, j ≤ i → P l i j = 0) :
    (flagMatrix k P a x).det = (a ^ n) ⊗ₜ[k] (1 : A) := by
  rw [det_of_isUpperTriangular fun i j (h : j < i) => ?_]
  · have h (i) : flagMatrix k P a x i i = a ⊗ₜ 1 := by simp [flagMatrix, hP]
    simp [h]
  · simp [flagMatrix, hP _ i j h.le, one_apply_ne h.ne']

theorem flagMatrix_mul (g : Matrix (Fin n) (Fin n) A) : flagMatrix k P a x * g.map (1 ⊗ₜ[k] ·) =
    of fun i j => a ⊗ₜ g i j + ∑ l, x l ⊗ₜ (P l * g) i j := by
  ext i j
  simp only [flagMatrix, mul_apply, of_apply, map_apply, add_mul, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, Finset.sum_add_distrib, tmul_sum]
  rw [← tmul_sum, ← mul_apply, Matrix.one_mul, Finset.sum_comm]

theorem mul_flagMatrix (g : Matrix (Fin n) (Fin n) A) : g.map (1 ⊗ₜ[k] ·) * flagMatrix k P a x =
    of fun i j => a ⊗ₜ g i j + ∑ l, x l ⊗ₜ (g * P l) i j := by
  ext i j
  simp only [flagMatrix, mul_apply, of_apply, map_apply, mul_add, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, Finset.sum_add_distrib, tmul_sum]
  rw [← tmul_sum, ← mul_apply, Matrix.mul_one, Finset.sum_comm]

end Matrices

section Basis

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {m r : ℕ} (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H) {γ : Points k H C.A}
  {P : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₀}
  {Q : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) C.A₁}
  (hPQ : ∀ l, (P l).map C.i₀ * pointMatrix e γ = pointMatrix e γ * (Q l).map C.i₁)
  (h₀ : ∀ l i j, j ≤ i → P l i j = 0 ∧ Q l i j = 0)

include hPQ h₀

/-- The automorphism with the scalar `a` on the diagonal and the coordinates `x`. -/
theorem exists_gluingAutomorphism {R : Type u} [CommRing R] [Algebra k R] {a : R}
    (ha : a ^ (m + 1) = 1) (x : Fin r → R) : ∃ u : GluingAutomorphism γ R,
      pointMatrix e u.fst = flagMatrix k P a x ∧ pointMatrix e u.snd = flagMatrix k Q a x := by
  obtain ⟨f, hf⟩ := exists_pointMatrix_eq e (M := flagMatrix k P a x)
    (by rw [det_flagMatrix P a x fun l i j h => (h₀ l i j h).1, ha]; rfl)
  obtain ⟨s, hs⟩ := exists_pointMatrix_eq e (M := flagMatrix k Q a x)
    (by rw [det_flagMatrix Q a x fun l i j h => (h₀ l i j h).2, ha]; rfl)
  refine ⟨⟨f, s, pointMatrix_injective e ?_⟩, hf, hs⟩
  simp only [pointMatrix_mul, pointMatrix_pointsMap, hf, hs]
  refine (congrArg _ (flagMatrix_map Q a x C.i₁)).trans ((mul_flagMatrix _ a x _).trans
    (Eq.trans ?_ ((flagMatrix_mul _ a x _).symm.trans
      (congrArg (· * _) (flagMatrix_map P a x C.i₀).symm))))
  simp only [hPQ]

/-- The universal automorphism, from coordinates of the endomorphisms and the roots of unity. -/
theorem exists_isUniversal_of_basis [IsAlgClosed k] [CharZero k]
    (hu : ∀ (R : Type u) [CommRing R] [Algebra k R]
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₀))
      (N : Matrix (Fin (m + 1)) (Fin (m + 1)) (R ⊗[k] C.A₁)),
      M.map (C.res₀ R) * (pointMatrix e γ).map (1 ⊗ₜ[k] ·) =
        (pointMatrix e γ).map (1 ⊗ₜ[k] ·) * N.map (C.res₁ R) →
      ∃! x : R × (Fin r → R),
        (∀ i j, M i j = x.1 ⊗ₜ (1 : Matrix _ _ C.A₀) i j + ∑ l, x.2 l ⊗ₜ P l i j) ∧
          ∀ i j, N i j = x.1 ⊗ₜ (1 : Matrix _ _ C.A₁) i j + ∑ l, x.2 l ⊗ₜ Q l i j)
    {Γ : Type u} [DecidableEq Γ] {ζ : Γ → k} (hζ : Function.Injective ζ)
    (hr : ∀ c, c ^ (m + 1) = 1 ↔ c ∈ Set.range ζ) :
    ∃ U : GluingAutomorphism γ (Γ → MvPolynomial (Fin r) k), U.IsUniversal ∧
      ∀ z (θ : _ →ₐ[k] k), pointMatrix e (U.map θ).fst 0 0 = ζ z ⊗ₜ 1 →
        θ (Pi.single z 1) = 1 := by
  obtain ⟨c, hc⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (m + 1)
  have hΓ : Finite Γ := Finite.of_injective (fun z => (⟨ζ z, (mem_nthRootsFinset m.succ_pos _).2
    ((hr _).2 ⟨z, rfl⟩)⟩ : nthRootsFinset (m + 1) (1 : k))) fun z w h => hζ (congrArg Subtype.val h)
  have := Fintype.ofFinite Γ
  have hp : ∏ z, (Polynomial.X - Polynomial.C (ζ z)) = Polynomial.X ^ (m + 1) - 1 := by
    have h : nthRootsFinset (m + 1) (1 : k) = Finset.univ.map ⟨ζ, hζ⟩ := by
      ext c
      simp [mem_nthRootsFinset, hr]
    rw [Polynomial.X_pow_sub_one_eq_prod m.succ_pos hc, h, Finset.prod_map]
    rfl
  obtain ⟨U, h₁, h₂⟩ := exists_gluingAutomorphism e hPQ h₀
    (a := fun z : Γ => MvPolynomial.C (σ := Fin r) (ζ z))
    (funext fun z => by rw [Pi.pow_apply, ← map_pow, (hr _).2 ⟨z, rfl⟩, map_one, Pi.one_apply])
    fun l _ => MvPolynomial.X l
  have hf {S : Type u} [CommRing S] [Algebra k S] (θ : (Γ → MvPolynomial (Fin r) k) →ₐ[k] S) :
      pointMatrix e (U.map θ).fst = flagMatrix k P (θ fun z => .C (ζ z))
        fun l => θ fun _ => .X l :=
    (congrArg (fun M => M.map (Algebra.TensorProduct.map θ (.id k C.A₀))) h₁).trans
      (map_flagMatrix _ _ _ θ)
  have hs {S : Type u} [CommRing S] [Algebra k S] (θ : (Γ → MvPolynomial (Fin r) k) →ₐ[k] S) :
      pointMatrix e (U.map θ).snd = flagMatrix k Q (θ fun z => .C (ζ z))
        fun l => θ fun _ => .X l :=
    (congrArg (fun M => M.map (Algebra.TensorProduct.map θ (.id k C.A₁))) h₂).trans
      (map_flagMatrix _ _ _ θ)
  refine ⟨U, fun S _ _ u => ?_, fun z θ h => ?_⟩
  · have hc := congrArg (pointMatrix e) u.comm
    simp only [pointMatrix_mul, pointMatrix_pointsMap] at hc
    obtain ⟨⟨a, x⟩, ⟨ha, hb⟩, hux⟩ := hu S _ _ hc.symm
    have ha' : pointMatrix e u.fst = flagMatrix k P a x := Matrix.ext ha
    have hb' : pointMatrix e u.snd = flagMatrix k Q a x := Matrix.ext hb
    have h1 : (a ^ (m + 1)) ⊗ₜ[k] (1 : C.A₀) = 1 := by
      rw [← det_flagMatrix P a x fun l i j h => (h₀ l i j h).1, ← ha', det_pointMatrix]
    replace h1 : a ^ (m + 1) = 1 := Algebra.TensorProduct.includeLeft_injective (S := k)
      (FaithfulSMul.algebraMap_injective k C.A₀) h1
    obtain ⟨θ, ⟨hθ, hθ'⟩, hu'⟩ := existsUnique_algHom_pi hζ (a := a) (by simp [hp, h1]) x
    refine ⟨θ, GluingAutomorphism.ext (pointMatrix_injective e ?_) (pointMatrix_injective e ?_),
      fun θ' h => hu' _ ?_⟩
    · rw [hf, hθ, funext hθ', ha']
    · rw [hs, hθ, funext hθ', hb']
    · have hf' := hf θ'
      have hs' := hs θ'
      rw [h] at hf' hs'
      have h := hux (θ' fun z => .C (ζ z), fun l => θ' fun _ => .X l)
        ⟨fun i j => congrFun₂ hf' i j, fun i j => congrFun₂ hs' i j⟩
      exact ⟨congrArg Prod.fst h, fun l => congrFun (congrArg Prod.snd h) l⟩
  · rw [hf] at h
    have h' : θ (fun z => .C (ζ z)) = ζ z :=
      Algebra.TensorProduct.includeLeft_injective (S := k) (B := C.A₀)
        (FaithfulSMul.algebraMap_injective k C.A₀) (by simpa [flagMatrix, h₀] using h)
    have h := (existsUnique_algHom_pi hζ (a := ζ z) (by simp [hp, (hr _).2 ⟨z, rfl⟩])
      fun l => θ fun _ => .X l).unique ⟨h', fun _ => rfl⟩ (y₂ := (MvPolynomial.aeval fun l =>
        θ fun _ => .X l).comp (Pi.evalAlgHom k (fun _ : Γ => MvPolynomial (Fin r) k) z))
          ⟨by simp, fun l => by simp⟩
    exact (DFunLike.congr_fun h _).trans (by simp)

end Basis

section Flag

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {m : ℕ} {α : Fin m → Λ} {C : TwoChartCurve k}
  (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H)
  {χ : Fin (m + 1) → Λ} (he : ∀ i j, P.torus (e (entry k (m + 1) i j)) =
    diagonal (fun i => AddMonoidAlgebra.single (χ i) (1 : k)) i j)
  (hα : IsTypeA P α) (hχ : ∀ i : Fin m, χ i.castSucc - χ i.succ = α i)

include he hα hχ

open scoped Classical in
/-- **The universal automorphism** of a bundle under a group of type `A` with a flag of lines that
does not split: one affine space for each point of the centre. -/
theorem exists_isUniversal_of_flag {γ : Points k H C.A}
    {n : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A} {t : Fin (m + 1) → C.Aˣ}
    (hγ : ∀ i j, γ.toAlgHom (e (entry k (m + 1) i j)) = (n * diagonal fun i => (t i : C.A)) i j)
    (hn : ∀ i j, j ≤ i → n i j = (1 : Matrix _ _ C.A) i j)
    (hne : ∀ (i : Fin m) (a : C.A₀) (b : C.A₁),
      C.i₀ a + (t i.castSucc / t i.succ : C.Aˣ) * C.i₁ b ≠ n i.castSucc i.succ)
    (hs : ∀ i : Fin m, ∃ (a : C.A₀) (b : C.A₁), a ≠ 0 ∧
      C.i₀ a = (t i.castSucc / t i.succ : C.Aˣ) * C.i₁ b)
    (hf : ∀ f : Fin (m + 1) → kˣ, ∏ i, f i = 1 →
      ∃! s : Multiplicative Λ →* kˣ, ∀ i, s (ofAdd (χ i)) = f i) :
    ∃ (r : ℕ) (U : GluingAutomorphism γ ((𝟙_ (Over (Spec (CommRingCat.of k))) ⟶
        hopfGroup k (AddMonoidAlgebra k (Λ ⧸ AddSubgroup.closure P.simpleRoots))) →
          MvPolynomial (Fin r) k)),
      U.IsUniversal ∧ ∀ z (θ : _ →ₐ[k] k),
        (U.map θ).fst = constantPoint (z ≫ algHomEquivSpec P.centreHom) _ →
          θ (Pi.single z 1) = 1 := by
  have hg : pointMatrix e γ = n * diagonal fun i => (t i : C.A) := Matrix.ext hγ
  obtain ⟨r, Q, Q', h₁, h₀, hu⟩ := exists_basis_of_flag hn hne hs
  obtain ⟨ζ, hζ, hr, hz⟩ := exists_centreScalar e he hα hχ hf
  rw [← hg] at h₁ hu
  obtain ⟨U, hU, h⟩ := exists_isUniversal_of_basis e h₁ h₀ hu hζ hr
  refine ⟨r, U, hU, fun z θ hθ => h z θ ?_⟩
  rw [hθ, hz, diagonal_apply_eq]
  rfl

end Flag

end MainEquivalence

end
