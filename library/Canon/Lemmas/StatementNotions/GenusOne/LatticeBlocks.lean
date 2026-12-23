import Canon.Lemmas.QuantumGroup.DCK.FrobeniusForm
import Canon.Lemmas.QuantumGroup.DCK.LatticeDimension
import Canon.Lemmas.QuantumGroup.DCK.LatticeHopf
import Canon.Lemmas.QuantumGroup.DCK.LatticeRank
import Canon.Lemmas.StatementNotions.GenusOne.BlockAlgebras

/-!
# The blocks of a quantum group over a point of the torus

At a primitive `l`-th root of unity the specialised form `U` of a lattice datum is a symmetric
algebra over its `l`-centre `Z`, and has finite global dimension.  So the blocks of `R ⊗[Z] U` over
a point of the torus are symmetric algebras of finite global dimension, too.

## Main results

* `QuantumGroup.Uq.latticeSpecialization.nonempty_ringEquiv_op`: `U` is isomorphic to its opposite.
* `StatementNotions.GenusOne.exists_blocks_latticeSpecialization`: the blocks.
-/

noncomputable section

open CategoryTheory Multiplicative QuantumGroup TensorProduct

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Fintype I] [DecidableEq I]
  {k : Type*} [Field k] {R : LatticeDatum C Λ} {ζ : kˣ}

/-- **The specialised form is isomorphic to its opposite** by the antipode. -/
theorem nonempty_ringEquiv_op (hR : Function.Injective (rootSum R)) (hC : C.IsFiniteType)
    (hg : IsGoodValue C ζ) :
    Nonempty (latticeSpecialization k R ζ ≃+* (latticeSpecialization k R ζ)ᵐᵒᵖ) := by
  let S := (exists_antipode ζ hR).choose
  let μ : Λ := ∑ j, C.twoRho j • R.root j
  have hμ (i) : R.pairing i μ = R.pairing i (R.root i) := by
    have h := hC.toWeight_twoRho_apply i
    rw [CartanDatum.toWeight, Finset.sum_apply] at h
    rw [R.pairing_root, C.cartan_diag, ← h, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, R.pairing_root, C.symm, Pi.smul_apply, CartanDatum.simpleRoot]
    simp only [smul_eq_mul]
    ring
  refine ⟨RingEquiv.ofBijective S ⟨(injective_iff_map_eq_zero S).2 fun u hu => ?_, fun y => ?_⟩⟩
  · have h := antipode_antipode hR hC hg hμ u
    have h0 : K k R ζ μ * u * K k R ζ (-μ) = 0 := by
      rw [← h]
      change (S (S u).unop).unop = 0
      rw [hu, MulOpposite.unop_zero, map_zero, MulOpposite.unop_zero]
    have h1 : K k R ζ (-μ) * (K k R ζ μ * u * K k R ζ (-μ)) * K k R ζ μ = u := by
      rw [mul_assoc (K k R ζ μ), ← mul_assoc, K_mul_K, mul_assoc, mul_assoc, K_mul_K,
        neg_add_cancel, K_zero, one_mul, mul_one]
    rw [← h1, h0, mul_zero, zero_mul]
  · obtain ⟨x, hx⟩ := surjective_antipode hR hC hg y.unop
    exact ⟨x, MulOpposite.unop_injective hx⟩

end QuantumGroup.Uq.latticeSpecialization

namespace StatementNotions.GenusOne

open Uq Module

attribute [local instance] TensorProduct.Algebra.module

variable {I k Λ M : Type} [Fintype I] [DecidableEq I] [Field k] [CharZero k] [IsAlgClosed k]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {C : CartanDatum I} {D : LatticeDatum C M} {q : kˣ} {l m : ℕ} {w : List I}

/-- **The blocks of the specialised form of a quantum group** over a point of the torus. -/
theorem exists_blocks_latticeSpecialization (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hq : IsPrimitiveRoot (q : k) l) (hg : IsGoodValue C q)
    (hw : C.IsLongestWord w) (hD : Function.Injective (rootSum D))
    -- the `l`-centre
    {Z : Type} [CommRing Z] [Algebra k Z] [Algebra Z (latticeSpecialization k D q)]
    [IsScalarTower k Z (latticeSpecialization k D q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization k D q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization k D q)).range ↔
      x ∈ Submodule.span k (Set.range fun p => latticeSpecialization.monomial D hC hg hw (l • p)))
    -- the points
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {s : Multiplicative Λ →* kˣ} (hm : m ≠ 0) {ι : Type*}
    [DecidableEq ι] {c : ι → Multiplicative Λ →* kˣ} (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d)
    -- the neighbourhood
    {R : Type} [CommRing R] [Algebra k R] [Algebra Z R] [IsScalarTower k Z R] [Module.Flat Z R]
    [Algebra.FormallyUnramified Z R] [Algebra.EssFiniteType Z R]
    {χ : torusInvariants k W →+* Z} {κ : stableGerms W s →+* R}
    (hκ : ∀ f, κ (expandInvariants W s (l * m) f) = algebraMap Z R (χ f))
    {h : torusInvariants k W →+* latticeSpecialization k D q} (hh : ∀ f u, h f * u = u * h f)
    (hχ : ∀ f, h (powerInvariants W l f) = algebraMap Z _ (χ f)) :
    ∃ (F : ι → Type) (_ : ∀ i, Ring (F i)) (_ : ∀ i, Algebra k (F i)) (_ : ∀ i, Algebra R (F i))
      (_ : ∀ i, IsScalarTower k R (F i)) (_ : ∀ i, Algebra (stableGerms W (c i)) (F i))
      (p : ∀ i, R ⊗[Z] latticeSpecialization k D q →ₐ[R] F i)
      (γ : (∀ i, stableGerms W (c i)) →+* Subring.center (R ⊗[Z] latticeSpecialization k D q)),
      (∀ i, Function.Surjective (p i)) ∧
      (∀ i a, p i a = 0 ↔ (γ (Pi.single i 1) : R ⊗[Z] latticeSpecialization k D q) * a = 0) ∧
      (∀ i z, p i (γ z) = algebraMap (stableGerms W (c i)) (F i) (z i)) ∧
      (∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y :
        R ⊗[Z] latticeSpecialization k D q) = κ y ⊗ₜ 1) ∧
      (∀ f, (γ fun i => expandInvariants W (c i) m f : R ⊗[Z] latticeSpecialization k D q) =
        1 ⊗ₜ h f) ∧
      ∀ i, Module.Finite R (F i) ∧ Module.Projective R (F i) ∧
        (∃ β : F i →ₗ[R] R, (∀ a b, β (a * b) = β (b * a)) ∧
          ∀ f : F i →ₗ[R] R, ∃! d, ∀ b, f b = β (b * d)) ∧
        (∀ N : ModuleCat.{0} (F i),
          HasProjectiveDimensionLT N (2 * w.length + finrank ℤ M + 1)) ∧
        HasProjectiveDimensionLT (ModuleCat.of (F i ⊗[k] (F i)ᵐᵒᵖ) (F i))
          (2 * w.length + finrank ℤ M + 1) ∧
        ∃ n, ∀ N : ModuleCat.{0} (F i ⊗[k] (F i)ᵐᵒᵖ), HasProjectiveDimensionLT N (n + 1) := by
  let U := latticeSpecialization k D q
  obtain ⟨σ⟩ := latticeSpecialization.nonempty_ringEquiv_op hD hC hg
  obtain ⟨hfree, hfin, -⟩ :=
    latticeSpecialization.free_and_finite_and_finrank hC hl hodd hd hq hg hw hD hZ hZ'
  obtain ⟨α, hα, hα'⟩ :=
    latticeSpecialization.exists_symmetricForm hC hl hodd hd hq hg hw hD hZ hZ' R
  let _ : HopfAlgebra k U := latticeSpecialization.hopfAlgebra hD hC hg
  have hn := latticeSpecialization.hasProjectiveDimensionLT_augmentationModule hC hg hD hw
    (Bialgebra.counitAlgHom k U) (latticeSpecialization.exists_counit q hD).choose_spec.2.2
  obtain ⟨F, b1, b2, b3, b4, b5, p, γ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_blocks (Nat.ne_zero_of_lt hl) hm hc hinj hsurj hκ hh hχ hα hα' hn σ
  refine ⟨F, b1, b2, b3, b4, b5, p, γ, h1, h2, h3, h4, h5, fun i => ?_⟩
  obtain ⟨h7, h8, h9, h10, h11, h12⟩ := h6 i
  exact ⟨h7, h8, h9, h10, h11, _, h12⟩

end StatementNotions.GenusOne
