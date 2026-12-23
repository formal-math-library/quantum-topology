/-
Orders in matrix algebras over a commutative domain, localized at a central element.
-/
import Canon.RingTheory.Azumaya.Basic
import Canon.Lemmas.RingTheory.FiniteOverCenter
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integer

/-!
# Orders in matrix algebras and their central localizations

Let `S` be a commutative domain and `L` a subalgebra of the algebra of `ι × ι` matrices over `S`
that contains `d • m` for every matrix `m`, where `d ≠ 0`.  The centre of `L` consists of the
scalar matrices, and the scalar matrix `c` of `d` is central.

* `Subalgebra.zero_notMem_powers_of_coe_eq_algebraMap`: no power of `c` is zero.
* `Subalgebra.nonempty_ringEquiv_centralLocalization_of_smul_mem`: the localization `L_c` of `L`
  at the powers of `c` is the ring of `ι × ι` matrices over the localization `Z(L)_c` of the
  centre.
* `Subalgebra.not_isAzumaya_of_apply_one_zero_mem`: a subalgebra of the `2 × 2` matrices that
  contains the upper triangular matrices, and whose matrices all have lower left entry in one
  proper ideal of `S`, is not an Azumaya algebra over its centre.
-/

open scoped TensorProduct

namespace Subalgebra

section CentralLocalization

variable {S : Type*} [CommRing S] [IsDomain S] {ι : Type*} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] (L : Subalgebra S (Matrix ι ι S)) {d : S} (hd : d ≠ 0)

include hd

/-- In a subalgebra of a matrix algebra of positive size over a commutative domain, no power of
the scalar matrix of a nonzero element is zero. -/
theorem zero_notMem_powers_of_coe_eq_algebraMap (c : Subring.center L)
    (hc : (c : L) = algebraMap S L d) : (0 : Subring.center L) ∉ Submonoid.powers c := by
  rintro ⟨k, hk⟩
  have h1 : algebraMap S L (d ^ k) = 0 := by
    rw [map_pow, ← hc]
    exact congrArg Subtype.val hk
  have h2 : algebraMap S (Matrix ι ι S) (d ^ k) = 0 := congrArg Subtype.val h1
  have h3 := congrFun (congrFun h2 (Classical.arbitrary ι)) (Classical.arbitrary ι)
  rw [Matrix.algebraMap_matrix_apply, if_pos rfl] at h3
  exact pow_ne_zero k hd h3

variable (h : ∀ m : Matrix ι ι S, d • m ∈ L)

include h

/-- Let `L` be a subalgebra of the algebra of `ι × ι` matrices over a commutative domain `S` that
contains `d • m` for every matrix `m`, where `d ≠ 0`, and let `c` be the scalar matrix of `d`, an
element of the centre `Z` of `L`.  The localization `Z_c ⊗[Z] L` of `L` at the powers of `c` is
the ring of `ι × ι` matrices over `Z_c`. -/
theorem nonempty_ringEquiv_centralLocalization_of_smul_mem (c : Subring.center L)
    (hc : (c : L) = algebraMap S L d) :
    Nonempty (Ring.CentralLocalization L (Submonoid.powers c) ≃+*
      Matrix ι ι (Localization (Submonoid.powers c))) := by
  have hcen := Subalgebra.isCentral_of_smul_mem L hd h
  let σ : S →+* Subring.center L := (algebraMap S L).codRestrict (Subring.center L) fun s =>
    Subring.mem_center_iff.2 fun g => (Algebra.commutes s g).symm
  have hσ : Function.Surjective σ := fun z => by
    have hz : (z : L) ∈ Subalgebra.center S L := z.2
    obtain ⟨s, hs⟩ := Algebra.mem_bot.1 (hcen.out hz)
    exact ⟨s, Subtype.ext hs⟩
  have hσi : Function.Injective σ := fun a b hab => by
    have h1 := congrFun (congrFun (congrArg (fun z : Subring.center L =>
      ((z : L) : Matrix ι ι S)) hab) (Classical.arbitrary ι)) (Classical.arbitrary ι)
    simpa [σ, Matrix.algebraMap_matrix_apply] using h1
  have hcσ : σ d = c := Subtype.ext hc.symm
  set M := Submonoid.powers c with hM
  let K := Localization M
  let ρ : S →+* K := (algebraMap (Subring.center L) K).comp σ
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff M K (σ s)).1 hs
    have h2 : σ (d ^ k * s) = 0 := by
      rw [map_mul, map_pow, hcσ]
      exact hk
    exact (mul_eq_zero.1 (hσi (h2.trans (map_zero σ).symm))).resolve_left (pow_ne_zero k hd)
  let g : L →ₐ[Subring.center L] Matrix ι ι K :=
    { toRingHom := ρ.mapMatrix.comp (L.val : L →+* Matrix ι ι S)
      commutes' := fun z => by
        obtain ⟨s, rfl⟩ := hσ z
        ext i j
        show ρ (algebraMap S (Matrix ι ι S) s i j) =
          algebraMap (Subring.center L) (Matrix ι ι K) (σ s) i j
        rw [Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
        split_ifs
        · rfl
        · exact map_zero ρ }
  let φ : K ⊗[Subring.center L] L →ₐ[K] Matrix ι ι K :=
    Algebra.TensorProduct.lift (Algebra.ofId K (Matrix ι ι K)) g
      fun x y => Algebra.commute_algebraMap_left x (g y)
  have hφ : ∀ (a : K) (x : L), φ (a ⊗ₜ x) = a • (x : Matrix ι ι S).map ρ := fun a x => by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ a x).trans ?_
    rw [Algebra.ofId_apply, ← Algebra.smul_def]
    rfl
  have hsurj : Function.Surjective φ := by
    intro N
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M
      (fun p : ι × ι => N p.1 p.2)
    choose z hz using hb
    choose s hs using fun p => hσ (z p)
    let A : Matrix ι ι S := Matrix.of fun i j => s (i, j)
    let bc : M := b * ⟨c, Submonoid.mem_powers c⟩
    refine ⟨IsLocalization.mk' K (1 : Subring.center L) bc ⊗ₜ ⟨d • A, h A⟩, ?_⟩
    rw [hφ]
    ext i j
    rw [Matrix.smul_apply, Matrix.map_apply]
    show IsLocalization.mk' K 1 bc • ρ (d * s (i, j)) = N i j
    have hbc : algebraMap (Subring.center L) K (bc : Subring.center L) =
        algebraMap (Subring.center L) K b * algebraMap (Subring.center L) K c := map_mul _ _ _
    have h1 : ρ (d * s (i, j)) = N i j * algebraMap _ K (bc : Subring.center L) := by
      rw [map_mul]
      show algebraMap _ K (σ d) * algebraMap _ K (σ (s (i, j))) = _
      rw [hcσ, hs, hz, Algebra.smul_def, hbc]
      ring
    rw [h1, smul_eq_mul, mul_comm, mul_assoc, mul_comm _ (IsLocalization.mk' K 1 bc),
      IsLocalization.mk'_spec, map_one, mul_one]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨x, t⟩, hx⟩ :=
      IsLocalizedModule.surj M (TensorProduct.mk (Subring.center L) K L 1) y
    have hx' : (t : Subring.center L) • y = (1 : K) ⊗ₜ[Subring.center L] x := hx
    have h1 : φ ((1 : K) ⊗ₜ[Subring.center L] x) = 0 := by
      rw [← hx', ← algebraMap_smul K (t : Subring.center L) y, map_smul, hy, smul_zero]
    rw [hφ, one_smul] at h1
    have hx0 : x = 0 := Subtype.ext (by
      ext i j
      exact hρ ((congrFun (congrFun h1 i) j).trans (map_zero ρ).symm))
    rw [hx0, TensorProduct.tmul_zero, ← algebraMap_smul K (t : Subring.center L) y] at hx'
    exact (IsUnit.smul_eq_zero (IsLocalization.map_units K t)).1 hx'
  exact ⟨(AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).toRingEquiv⟩

end CentralLocalization

/-- A subalgebra `L` of the algebra of `2 × 2` matrices over a commutative ring `S` that contains
every upper triangular matrix, and all of whose matrices have lower left entry in one proper
ideal `I` of `S`, is not an Azumaya algebra over its centre.  The upper left entry modulo `I` is
a ring homomorphism `χ` from `L` to `S ⧸ I`, so every map `x ↦ ∑ aᵢ x bᵢ` multiplies `χ` by a
constant; the map `x ↦ x₂₂ e₁₁`, linear over the centre, sends `e₂₂` to `e₁₁` and does not. -/
theorem not_isAzumaya_of_apply_one_zero_mem {S : Type*} [CommRing S]
    (L : Subalgebra S (Matrix (Fin 2) (Fin 2) S))
    (hU : ∀ m : Matrix (Fin 2) (Fin 2) S, m 1 0 = 0 → m ∈ L) {I : Ideal S} (hI : I ≠ ⊤)
    (hL : ∀ m ∈ L, m 1 0 ∈ I) : ¬ Ring.IsAzumaya L := by
  intro hAz
  have hAz' : IsAzumaya (Subring.center L) L := hAz
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  let χ : L → S ⧸ I := fun m => Ideal.Quotient.mk I ((m : Matrix (Fin 2) (Fin 2) S) 0 0)
  have hχmul : ∀ a b : L, χ (a * b) = χ a * χ b := by
    intro a b
    show Ideal.Quotient.mk I
      (((a : Matrix (Fin 2) (Fin 2) S) * (b : Matrix (Fin 2) (Fin 2) S)) 0 0) = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (hL b b.2), mul_zero, add_zero]
  have hχadd : ∀ a b : L, χ (a + b) = χ a + χ b := fun a b => map_add (Ideal.Quotient.mk I) _ _
  have key : ∀ t : L ⊗[Subring.center L] Lᵐᵒᵖ, ∃ l : S ⧸ I, ∀ x : L,
      χ (AlgHom.mulLeftRight (Subring.center L) L t x) = l * χ x := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      exact ⟨0, fun x => by
        rw [map_zero, LinearMap.zero_apply, zero_mul]
        exact map_zero (Ideal.Quotient.mk I)⟩
    | tmul a b =>
      exact ⟨χ a * χ b.unop, fun x => by
        rw [AlgHom.mulLeftRight_apply, hχmul, hχmul]
        ring⟩
    | add s t hs ht =>
      obtain ⟨l, hl⟩ := hs
      obtain ⟨l', hl'⟩ := ht
      exact ⟨l + l', fun x => by rw [map_add, LinearMap.add_apply, hχadd, hl, hl', add_mul]⟩
  let e11 : L := ⟨!![1, 0; 0, 0], hU _ rfl⟩
  let e12 : L := ⟨!![0, 1; 0, 0], hU _ rfl⟩
  let e22 : L := ⟨!![0, 0; 0, 1], hU _ rfl⟩
  have hz : ∀ z : Subring.center L, ((z : L) : Matrix (Fin 2) (Fin 2) S) 1 0 = 0 ∧
      ((z : L) : Matrix (Fin 2) (Fin 2) S) 1 1 = ((z : L) : Matrix (Fin 2) (Fin 2) S) 0 0 := by
    intro z
    have h1 := congrFun (congrFun (congrArg Subtype.val (Subring.mem_center_iff.1 z.2 e11)) 1) 0
    have h2 := congrFun (congrFun (congrArg Subtype.val (Subring.mem_center_iff.1 z.2 e12)) 0) 1
    simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    exact ⟨h1.symm, h2⟩
  let T : Module.End (Subring.center L) L :=
    { toFun := fun m => ⟨!![(m : Matrix (Fin 2) (Fin 2) S) 1 1, 0; 0, 0], hU _ rfl⟩
      map_add' := fun a b => Subtype.ext (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp)
      map_smul' := fun z a => Subtype.ext (by
        obtain ⟨h10, h11⟩ := hz z
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Subring.smul_def, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]) }
  obtain ⟨t, ht⟩ := hAz'.bij.2 T
  obtain ⟨l, hl⟩ := key t
  have h3 := hl e22
  rw [ht] at h3
  have h4 : χ (T e22) = 1 := by simp [χ, T, e22]
  have h5 : χ e22 = 0 := by simp [χ, e22]
  rw [h4, h5, mul_zero] at h3
  exact one_ne_zero h3

end Subalgebra
