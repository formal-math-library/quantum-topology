import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Topology.KrullDimension

/-!
# The dimensions of the coordinate loci in affine space

In an open subset of affine space take the locus where exactly the coordinates from a given set
vanish. If it has a rational point, its dimension is the number of the other coordinates.

## Main results

* `WebsterWilliamson.topologicalKrullDim_locus`
-/

open TopologicalSpace

namespace WebsterWilliamson

/-- A space with a chain of `m` proper specialisations has dimension at least `m`. -/
theorem le_topologicalKrullDim {X : Type*} [TopologicalSpace X] {m : ℕ} (y : Fin (m + 1) → X)
    (h : ∀ i j, i < j → y j ⤳ y i ∧ ¬ y i ⤳ y j) : m ≤ topologicalKrullDim X := by
  refine Order.LTSeries.length_le_krullDim (.mk m (fun i ↦ (⟨closure {y i},
    isIrreducible_singleton.closure, isClosed_closure⟩ : IrreducibleCloseds X)) fun i j hij ↦ ?_)
  obtain ⟨h₁, h₂⟩ := h i j hij
  rw [specializes_iff_closure_subset] at h₁ h₂
  exact ⟨h₁, h₂⟩

variable {ι k : Type*} [Field k]

/-- Give the coordinates in `S` their values at the point `v`. -/
noncomputable def specialise (v : ι → k) (S : Set ι) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  open Classical in MvPolynomial.aeval fun i ↦ if i ∈ S then .C (v i) else .X i

theorem specialise_X (v : ι → k) (S : Set ι) (i : ι) [Decidable (i ∈ S)] :
    specialise v S (.X i) = if i ∈ S then .C (v i) else .X i := by
  rw [specialise, MvPolynomial.aeval_X]
  congr

theorem specialise_specialise (v : ι → k) {S S' : Set ι} (h : S ⊆ S') (p : MvPolynomial ι k) :
    specialise v S' (specialise v S p) = specialise v S' p := by
  classical
  refine congr($(MvPolynomial.algHom_ext (f := (specialise v S').comp (specialise v S))
    fun i ↦ ?_) p)
  change specialise v S' (specialise v S (.X i)) = _
  rw [specialise_X]
  split_ifs with hi
  · rw [specialise_X, if_pos (h hi)]
    exact (specialise v S').commutes _
  · rfl

theorem eval_specialise (v : ι → k) (S : Set ι) (p : MvPolynomial ι k) :
    MvPolynomial.eval v (specialise v S p) = MvPolynomial.eval v p := by
  classical
  refine congr($(MvPolynomial.algHom_ext (f := (MvPolynomial.aeval v).comp (specialise v S))
    (g := MvPolynomial.aeval v) fun i ↦ ?_) p)
  change MvPolynomial.aeval v (specialise v S (.X i)) = _
  rw [specialise_X]
  split_ifs <;> simp

variable {f : MvPolynomial ι k} {A : Type*} [CommRing A] [Algebra (MvPolynomial ι k) A]
  [IsLocalization.Away f A] {v : ι → k} (hf : MvPolynomial.eval v f ≠ 0)

include hf

variable (A) in
theorem exists_primeSpectrum_specialise (S : Set ι) :
    ∃ P : PrimeSpectrum A, ∀ p, algebraMap (MvPolynomial ι k) A p ∈ P.asIdeal ↔
      specialise v S p = 0 := by
  let K := FractionRing (MvPolynomial ι k)
  let g : MvPolynomial ι k →+* K := (algebraMap _ K).comp (specialise v S).toRingHom
  have hg (p) : g p = 0 ↔ specialise v S p = 0 :=
    FaithfulSMul.algebraMap_eq_zero_iff (MvPolynomial ι k) K
  have h : IsUnit (g f) := by
    rw [isUnit_iff_ne_zero, Ne, hg]
    intro h
    apply hf
    rw [← eval_specialise v S, h, map_zero]
  refine ⟨⟨RingHom.ker (IsLocalization.Away.lift f h : A →+* K), RingHom.ker_isPrime _⟩,
    fun p ↦ ?_⟩
  rw [RingHom.mem_ker, IsLocalization.Away.lift_eq, hg]

/-- The dimension of the locus in an open subset of affine space where exactly those of the
coordinates `t a` vanish for which `a` lies in `J`, if it has a rational point `v`. -/
theorem topologicalKrullDim_locus [Finite ι] {κ : Type*} (t : κ → ι) (J : Set κ)
    (hv : ∀ a, v (t a) = 0 ↔ a ∈ J) :
    topologicalKrullDim {P : PrimeSpectrum A //
      ∀ a, algebraMap (MvPolynomial ι k) A (.X (t a)) ∈ P.asIdeal ↔ a ∈ J} =
        Nat.card ((t '' J)ᶜ : Set ι) := by
  classical
  let T : Set ι := t '' J
  let Y : Type _ := {P : PrimeSpectrum A //
    ∀ a, algebraMap (MvPolynomial ι k) A (.X (t a)) ∈ P.asIdeal ↔ a ∈ J}
  apply le_antisymm
  · let r : MvPolynomial (Tᶜ : Set ι) k →ₐ[k] MvPolynomial ι k := MvPolynomial.rename Subtype.val
    let s : MvPolynomial ι k →ₐ[k] MvPolynomial (Tᶜ : Set ι) k :=
      MvPolynomial.aeval fun i ↦ if h : i ∈ T then 0 else .X ⟨i, h⟩
    let g (P : Y) : PrimeSpectrum (MvPolynomial (Tᶜ : Set ι) k) :=
      P.1.comap ((algebraMap (MvPolynomial ι k) A).comp r.toRingHom)
    have h : PrimeSpectrum.comap s.toRingHom ∘ g =
        PrimeSpectrum.comap (algebraMap (MvPolynomial ι k) A) ∘ Subtype.val := by
      ext P p
      let q : MvPolynomial ι k →+* A ⧸ P.1.asIdeal := (Ideal.Quotient.mk _).comp (algebraMap _ A)
      have h : (q.comp r.toRingHom).comp s.toRingHom = q := by
        refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
        · simp [r, s]
        · by_cases hi : i ∈ T
          · have : q (.X i) = 0 := by
              obtain ⟨a, ha, rfl⟩ := hi
              exact Ideal.Quotient.eq_zero_iff_mem.2 ((P.2 a).2 ha)
            simp [s, hi, this]
          · simp [r, s, hi]
      change algebraMap _ A (r (s p)) ∈ P.1.asIdeal ↔ algebraMap _ A p ∈ P.1.asIdeal
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
      exact Eq.congr_left congr($h p)
    have hg : Topology.IsInducing g := by
      refine .of_comp (g := PrimeSpectrum.comap s.toRingHom)
        ((PrimeSpectrum.continuous_comap _).comp continuous_subtype_val)
        (PrimeSpectrum.continuous_comap _) ?_
      rw [h]
      exact (PrimeSpectrum.localization_comap_isEmbedding A (Submonoid.powers f)).isInducing.comp
        .subtypeVal
    refine hg.topologicalKrullDim_le.trans_eq ?_
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  · let e : (Tᶜ : Set ι) ≃ Fin (Nat.card (Tᶜ : Set ι)) := Finite.equivFin _
    let S (j : Fin (Nat.card (Tᶜ : Set ι) + 1)) : Set ι :=
      {i | ∀ h : i ∉ T, j ≤ (e ⟨i, h⟩).castSucc}
    choose P hP using fun j ↦ exists_primeSpectrum_specialise A hf (S j)
    have hPY (j a) : algebraMap (MvPolynomial ι k) A (.X (t a)) ∈ (P j).asIdeal ↔ a ∈ J := by
      rw [hP, specialise_X]
      split_ifs with h
      · rw [MvPolynomial.C_eq_zero, hv a]
      · exact iff_of_false (MvPolynomial.X_ne_zero _) fun ha ↦ h fun h' ↦ absurd ⟨a, ha, rfl⟩ h'
    have hle {i j} (hij : i ≤ j) : P j ≤ P i := by
      intro a ha
      obtain ⟨⟨p, u⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) a
      have hu := IsLocalization.map_units A u
      rw [← Ideal.mul_unit_mem_iff_mem _ hu, h, hP] at ha ⊢
      have hS : S j ⊆ S i := fun _ h h' ↦ hij.trans (h h')
      rw [← specialise_specialise v hS, ha, map_zero]
    refine le_topologicalKrullDim (fun j ↦ (⟨P j, hPY j⟩ : Y)) fun i j hij ↦ ?_
    rw [subtype_specializes_iff, subtype_specializes_iff, ← PrimeSpectrum.le_iff_specializes,
      ← PrimeSpectrum.le_iff_specializes]
    refine ⟨hle hij.le, fun h ↦ ?_⟩
    let x := e.symm ⟨i, hij.trans_le (Fin.le_last j)⟩
    have hx (l) : specialise v (S l) (.X x.1 - .C (v x)) =
        if l ≤ i then 0 else .X x.1 - .C (v x) := by
      have hl : x.1 ∈ S l ↔ l ≤ i := by
        have h : (e x).castSucc = i := congrArg Fin.castSucc (e.apply_symm_apply _)
        exact ⟨fun h' ↦ (h' x.2).trans_eq h, fun h' _ ↦ h'.trans_eq h.symm⟩
      have hC : specialise v (S l) (.C (v x)) = .C (v x) := (specialise v (S l)).commutes _
      rw [map_sub, specialise_X, hC]
      simp_rw [hl]
      split_ifs <;> simp
    have h' := (hP j _).1 (h ((hP i _).2 ((hx i).trans (if_pos le_rfl))))
    rw [hx, if_neg hij.not_ge] at h'
    simpa using congr(MvPolynomial.eval (fun _ ↦ v x + 1) $h')

end WebsterWilliamson
