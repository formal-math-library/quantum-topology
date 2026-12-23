import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Lifting representations of order prime to the characteristic

A representation over `ZMod q` of a finite group of order prime to `q` lifts to every
`ZMod (q ^ (k + 1))`, compatibly, hence to `ℤ_[q]`, hence to the complex numbers. Each step lifts
along an ideal of square zero and kills the multiplicative two-cocycle of a set-theoretic lift by
averaging over the group.

## Main results

* `MasbaumReid.exists_monoidHom_lift`: lifting along a surjection with kernel of square zero.
* `MasbaumReid.exists_injective_complex_of_coprime`: a faithful representation over `ZMod q` of a
  finite group of order prime to `q` gives a faithful complex representation of the same dimension.
-/

open Cardinal

namespace MasbaumReid

/-- A homomorphism from a finite group of order invertible in `R` lifts along a surjection out of
`R` whose kernel has square zero. -/
theorem exists_monoidHom_lift {G R S : Type*} [Group G] [Fintype G] [Ring R] [Ring S]
    (π : R →+* S) (hπ : Function.Surjective π) (hI : ∀ x y : R, π x = 0 → π y = 0 → x * y = 0)
    (hu : IsUnit (Fintype.card G : R)) (f : G →* S) :
    ∃ F : G →* R, ∀ g, π (F g) = f g := by
  classical
  choose s hs using fun g ↦ hπ (f g)
  -- lifts of units are units, as the kernel has square zero
  have hinv : ∀ g, ∃ t : R, s g * t = 1 ∧ t * s g = 1 := by
    intro g
    have key : ∀ a b : R, π a * π b = 1 → ∃ t, a * t = 1 := fun a b h ↦ by
      refine ⟨b * (2 - a * b), ?_⟩
      have h0 : (1 - a * b) * (1 - a * b) = 0 := hI _ _ (by simp [h]) (by simp [h])
      calc a * (b * (2 - a * b)) = 1 - (1 - a * b) * (1 - a * b) := by noncomm_ring
        _ = 1 := by rw [h0, sub_zero]
    have h₁ : π (s g) * π (s g⁻¹) = 1 := by simp [hs, ← map_mul]
    have h₂ : π (s g⁻¹) * π (s g) = 1 := by simp [hs, ← map_mul]
    obtain ⟨t, ht⟩ := key _ _ h₁
    have h₃ : π t = π (s g⁻¹) := by
      calc π t = π (s g⁻¹) * π (s g) * π t := by rw [h₂, one_mul]
        _ = π (s g⁻¹) := by rw [mul_assoc, ← map_mul π (s g), ht, map_one, mul_one]
    obtain ⟨u, hu⟩ := key t (s g) (by rw [h₃]; exact h₂)
    have : u = s g := by
      calc u = s g * t * u := by rw [ht, one_mul]
        _ = s g := by rw [mul_assoc, hu, mul_one]
    exact ⟨t, ht, this ▸ hu⟩
  choose t hst hts using hinv
  obtain ⟨n, hn⟩ := hu
  -- the cocycle and its average
  let c : G → G → R := fun g h ↦ s g * s h * t (g * h) - 1
  let b : G → R := fun g ↦ (↑n⁻¹ : R) * ∑ h, c g h
  have hπc : ∀ g h, π (c g h) = 0 := fun g h ↦ by
    have h1 : π (s (g * h)) * π (t (g * h)) = 1 := by rw [← map_mul, hst, map_one]
    rw [hs] at h1
    simp only [c, map_sub, map_mul, map_one, hs]
    rw [← map_mul f, h1, sub_self]
  have hπb : ∀ g, π (b g) = 0 := fun g ↦ by
    simp [b, map_sum, hπc]
  have hmul : ∀ g h, s g * s h = (1 + c g h) * s (g * h) := fun g h ↦ by
    simp only [c, add_sub_cancel, mul_assoc, hts, mul_one]
  have hconj : ∀ g h x, π x = 0 → π (s g * x * h) = 0 := fun g h x hx ↦ by simp [hx]
  have hcocycle : ∀ g h l, c g h + c (g * h) l = s g * c h l * t g + c g (h * l) := fun g h l ↦ by
    have e₁ : s g * s h * s l = (1 + c g h) * (1 + c (g * h) l) * s (g * h * l) := by
      rw [hmul g h, mul_assoc, hmul (g * h) l, ← mul_assoc]
    have e₂ : s g * s h * s l =
        (1 + s g * c h l * t g) * (1 + c g (h * l)) * s (g * h * l) := by
      rw [mul_assoc (s g), hmul h l, mul_assoc g, ← mul_assoc (s g),
        mul_assoc (1 + s g * c h l * t g), ← hmul g (h * l), ← mul_assoc (1 + _)]
      congr 1
      simp only [add_mul, one_mul, mul_assoc, hts, mul_one, mul_add]
    have e₃ := congrArg (· * t (g * h * l)) (e₁.symm.trans e₂)
    simp only [mul_assoc, hst, mul_one] at e₃
    have z₁ := hI _ _ (hπc g h) (hπc (g * h) l)
    have z₂ := hI _ _ (hconj g (t g) _ (hπc h l)) (hπc g (h * l))
    linear_combination (norm := noncomm_ring) e₃ - z₁ + z₂
  have hb : ∀ g h, c g h + b (g * h) = s g * b h * t g + b g := fun g h ↦ by
    have hsum := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun l _ ↦ hcocycle g h l
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hn, ← Finset.sum_mul, ← Finset.mul_sum,
      show ∑ l, c g (h * l) = ∑ l, c g l from Equiv.sum_comp (Equiv.mulLeft h) (c g)] at hsum
    have hcomm : Commute (↑n⁻¹ : R) (s g) := by
      refine Commute.units_inv_left ?_
      rw [hn]
      exact Nat.cast_commute _ _
    have h1 := congrArg ((↑n⁻¹ : R) * ·) hsum
    simp only [mul_add, Units.inv_mul_cancel_left] at h1
    refine h1.trans ?_
    simp only [b, ← mul_assoc, hcomm.eq]
  have hstep : ∀ g h, (1 - b g) * s g * ((1 - b h) * s h) = (1 - b (g * h)) * s (g * h) :=
    fun g h ↦ by
      have h1 : s g * (1 - b h) = (1 - s g * b h * t g) * s g := by
        simp [sub_mul, mul_sub, mul_assoc, hts]
      have h3 : (1 - b g) * (1 - s g * b h * t g) * (1 + c g h) = 1 - b (g * h) := by
        have e : 1 - b g - s g * b h * t g + c g h = 1 - b (g * h) := by
          linear_combination (norm := noncomm_ring) hb g h
        refine Eq.trans ?_ e
        rw [sub_mul 1, one_mul, mul_sub, mul_one, hI _ _ (hπb g) (hconj g _ _ (hπb h)), sub_zero,
          mul_add, mul_one, sub_mul, sub_mul, one_mul, hI _ _ (hconj g _ _ (hπb h)) (hπc g h),
          hI _ _ (hπb g) (hπc g h), sub_zero, sub_zero]
        abel
      calc (1 - b g) * s g * ((1 - b h) * s h)
          = (1 - b g) * (s g * (1 - b h)) * s h := by simp only [mul_assoc]
        _ = (1 - b g) * (1 - s g * b h * t g) * (s g * s h) := by rw [h1]; simp only [mul_assoc]
        _ = _ := by rw [hmul, ← mul_assoc, h3]
  have hπF : ∀ g, π ((1 - b g) * s g) = f g := fun g ↦ by simp [hπb, hs]
  refine ⟨{ toFun := fun g ↦ (1 - b g) * s g, map_one' := ?_, map_mul' := fun g h ↦ ?_ }, hπF⟩
  · have h1 : IsUnit ((1 - b 1) * s 1) := by
      refine IsUnit.mul ?_ ⟨⟨s 1, t 1, hst 1, hts 1⟩, rfl⟩
      refine ⟨⟨1 - b 1, 1 + b 1, ?_, ?_⟩, rfl⟩ <;>
        simp [sub_mul, mul_sub, add_mul, mul_add, hI _ _ (hπb 1) (hπb 1)]
    exact h1.mul_eq_left.mp (by rw [hstep, one_mul])
  · exact (hstep g h).symm

/-- The kernel of the reduction from one power of `q` to the previous one has square zero. -/
theorem castHom_pow_succ_mul_eq_zero {q : ℕ} [Fact q.Prime] (k : ℕ) (x y : ZMod (q ^ (k + 2)))
    (hx : ZMod.castHom (pow_dvd_pow q (k + 1).le_succ) (ZMod (q ^ (k + 1))) x = 0)
    (hy : ZMod.castHom (pow_dvd_pow q (k + 1).le_succ) (ZMod (q ^ (k + 1))) y = 0) :
    x * y = 0 := by
  have : NeZero (q ^ (k + 2)) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx hy
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  refine dvd_trans ?_ (mul_dvd_mul hx hy)
  rw [← pow_add]
  exact pow_dvd_pow q (by omega)

/-- There is an embedding of the `q`-adic numbers into the complex numbers. -/
theorem nonempty_padic_ringHom_complex (q : ℕ) [Fact q.Prime] : Nonempty (ℚ_[q] →+* ℂ) := by
  let K := AlgebraicClosure ℚ_[q]
  have hQ : mk ℚ_[q] ≤ 𝔠 := by
    refine (mk_le_of_surjective (f := Padic.mk (p := q)) Quotient.mk_surjective).trans ?_
    refine (mk_le_of_injective (f := fun s : PadicSeq q ↦ (s : ℕ → ℚ))
      fun _ _ h ↦ Subtype.ext h).trans ?_
    simp
  have hK : mk K = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[q] K).trans (max_le hQ aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[q]).trans
      (mk_le_of_injective (algebraMap ℚ_[q] K).injective))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[q] K).injective
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := K) (L := ℂ)
    (hK ▸ aleph0_lt_continuum) (Cardinal.eq.1 (hK.trans mk_complex.symm))
  exact ⟨(e : K →+* ℂ).comp (algebraMap ℚ_[q] K)⟩

/-- A faithful representation over `ZMod q` of a finite group of order prime to `q` gives a
faithful complex representation of the same dimension. -/
theorem exists_injective_complex_of_coprime {n q : ℕ} [Fact q.Prime] {G : Type} [Group G]
    [Finite G] (hG : ¬ q ∣ Nat.card G) (f : G →* GL (Fin n) (ZMod q)) (hf : Function.Injective f) :
    ∃ F : G →* Matrix (Fin n) (Fin n) ℂ, Function.Injective F := by
  classical
  cases nonempty_fintype G
  let red : ∀ k, ZMod (q ^ (k + 2)) →+* ZMod (q ^ (k + 1)) := fun k ↦
    ZMod.castHom (pow_dvd_pow q (k + 1).le_succ) _
  have step : ∀ k (F : G →* Matrix (Fin n) (Fin n) (ZMod (q ^ (k + 1)))),
      ∃ F' : G →* Matrix (Fin n) (Fin n) (ZMod (q ^ (k + 2))),
        ∀ g, (red k).mapMatrix (F' g) = F g := fun k F ↦ by
    refine exists_monoidHom_lift (red k).mapMatrix (fun A ↦ ?_) (fun A B hA hB ↦ ?_) ?_ F
    · choose B hB using fun i j ↦ ZMod.castHom_surjective (pow_dvd_pow q (k + 1).le_succ) (A i j)
      exact ⟨Matrix.of B, Matrix.ext fun i j ↦ hB i j⟩
    · ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun l _ ↦ castHom_pow_succ_mul_eq_zero k _ _ ?_ ?_
      · exact congrFun (congrFun hA i) l
      · exact congrFun (congrFun hB l) j
    · have h : IsUnit ((Fintype.card G : ℕ) : ZMod (q ^ (k + 2))) := by
        refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ?_)
        rw [Nat.coprime_comm, (Fact.out : q.Prime).coprime_iff_not_dvd, ← Nat.card_eq_fintype_card]
        exact hG
      simpa using h.map (Matrix.scalar (Fin n))
  choose next hnext using step
  let e : ZMod q →+* ZMod (q ^ (0 + 1)) := (ZMod.ringEquivCongr (by simp)).toRingHom
  let F₀ : G →* Matrix (Fin n) (Fin n) (ZMod (q ^ (0 + 1))) :=
    e.mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp f)
  let F : ∀ k, G →* Matrix (Fin n) (Fin n) (ZMod (q ^ (k + 1))) := fun k ↦
    Nat.rec (motive := fun k ↦ G →* Matrix (Fin n) (Fin n) (ZMod (q ^ (k + 1)))) F₀ next k
  -- the ring of compatible sequences of residues
  let L : Subring (∀ k, ZMod (q ^ (k + 1))) :=
    { carrier := {x | ∀ k, red k (x (k + 1)) = x k}
      mul_mem' := fun hx hy k ↦ by simp [hx k, hy k]
      one_mem' := fun k ↦ by simp
      add_mem' := fun hx hy k ↦ by simp [hx k, hy k]
      zero_mem' := fun k ↦ by simp
      neg_mem' := fun hx k ↦ by simp [hx k] }
  let p : ∀ k, L →+* ZMod (q ^ k) := fun k ↦
    (ZMod.castHom (pow_dvd_pow q k.le_succ) _).comp ((Pi.evalRingHom _ k).comp L.subtype)
  have hcompat : ∀ (a b : ℕ) (hab : a ≤ b),
      (ZMod.castHom (pow_dvd_pow q hab) (ZMod (q ^ a))).comp (p b) = p a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => rw [ZMod.castHom_self, RingHom.id_comp]
    | succ b hab ih =>
      rw [← ih]
      ext x
      simp only [p, RingHom.comp_apply]
      rw [show Pi.evalRingHom _ b (L.subtype x) = red b (Pi.evalRingHom _ (b + 1) (L.subtype x))
        from (x.2 b).symm]
      generalize Pi.evalRingHom _ (b + 1) (L.subtype x) = y
      simp only [red, ← RingHom.comp_apply]
      exact DFunLike.congr_fun (Subsingleton.elim _ _) y
  let φ : L →+* ℤ_[q] := PadicInt.lift hcompat
  obtain ⟨ι⟩ := nonempty_padic_ringHom_complex q
  let χ : L →+* ℂ := ι.comp (PadicInt.Coe.ringHom.comp φ)
  let A : G → Matrix (Fin n) (Fin n) L := fun g ↦ Matrix.of fun i j ↦
    ⟨fun k ↦ F k g i j, fun k ↦ congrFun (congrFun (hnext k (F k) g) i) j⟩
  have hA : ∀ g h, A (g * h) = A g * A h := fun g h ↦ by
    ext i j k
    simp [A, Matrix.mul_apply, map_mul]
  have hA1 : A 1 = 1 := by
    ext i j k
    simp only [A, map_one, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> rfl
  refine ⟨χ.mapMatrix.toMonoidHom.comp { toFun := A, map_one' := hA1, map_mul' := hA }, ?_⟩
  intro g h hgh
  have h₁ : ∀ i j, φ (A g i j) = φ (A h i j) := fun i j ↦
    Subtype.ext (ι.injective (congrFun (congrFun hgh i) j))
  have h₂ : ∀ i j, p 1 (A g i j) = p 1 (A h i j) := fun i j ↦ by
    rw [← PadicInt.lift_spec hcompat 1, RingHom.comp_apply, RingHom.comp_apply]
    exact congrArg _ (h₁ i j)
  refine hf (Units.ext (Matrix.ext fun i j ↦ ?_))
  have hg := congrFun (congrFun (hnext 0 (F 0) g) i) j
  have hh := congrFun (congrFun (hnext 0 (F 0) h) i) j
  exact (ZMod.ringEquivCongr (by simp)).injective (hg.symm.trans ((h₂ i j).trans hh))

end MasbaumReid
