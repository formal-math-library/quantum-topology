import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothLocus

/-!
# Exponentials of vertical derivations

A locally nilpotent derivation of a torsor over its base has an exponential, an automorphism of the
torsor.

## Main definitions

* `SatakeTheory.CoarseFunctor.nilpotentDerivations`
* `SatakeTheory.CoarseFunctor.expHom`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open Module.End (locExp truncExp)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B}
  {P' : AffineTorsor k H B'}

variable (P) in
/-- The locally nilpotent derivations of a torsor over its base. -/
def nilpotentDerivations : Set (Module.End k P) :=
  {η | η ∈ verticalDerivations P ∧ ∀ a, ∃ n, (η ^ n) a = 0}

/-- The exponential of a locally nilpotent endomorphism on a tensor product is that of finitely many
terms. -/
theorem exists_rTensor_locExp {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {D : Module.End k V} (hD : ∀ v, ∃ n, (D ^ n) v = 0) (z : V ⊗[k] W) :
    ∃ N, ∀ I, N ≤ I → (locExp D hD).rTensor W z = (truncExp D I).rTensor W z := by
  induction z with
  | zero => exact ⟨0, fun I _ ↦ by simp⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, fun I hI ↦ by
      rw [map_add, map_add, hN I (le_trans (le_max_left _ _) hI),
        hM I (le_trans (le_max_right _ _) hI)]⟩
  | tmul v w =>
    obtain ⟨N, hN⟩ := hD v
    exact ⟨N, fun I hI ↦ by
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        Module.End.locExp_apply_eq_truncExp hD hN hI]⟩

variable [CharZero k]

/-- The exponential of a locally nilpotent derivation is multiplicative. -/
theorem locExp_mul {A : Type*} [CommRing A] [Algebra k A] {D : Module.End k A}
    (hD : ∀ a, ∃ n, (D ^ n) a = 0) (h : ∀ a b, D (a * b) = a * D b + b * D a) (a b : A) :
    locExp D hD (a * b) = locExp D hD a * locExp D hD b := by
  obtain ⟨N, hN⟩ := hD a
  obtain ⟨M, hM⟩ := hD b
  obtain ⟨K, hK⟩ := hD (a * b)
  let I := N + M + K
  have := Module.End.truncExp_bilin_sub_mem (LinearMap.mul k A) (DA := D) (DV := D) (DW := D)
    (fun a b ↦ by simp [h, mul_comm, add_comm]) a b ⊥ I fun i j hij ↦ by
      rcases le_or_gt N i with hi | hi
      · simp [Module.End.pow_map_zero_of_le hi hN]
      · simp [Module.End.pow_map_zero_of_le (show M ≤ j by omega) hM]
  rw [Submodule.mem_bot, sub_eq_zero] at this
  rw [Module.End.locExp_apply_eq_truncExp hD hN (show N ≤ I by omega),
    Module.End.locExp_apply_eq_truncExp hD hM (show M ≤ I by omega),
    Module.End.locExp_apply_eq_truncExp hD hK (show K ≤ I by omega)]
  exact this.symm

/-- **The exponential of a locally nilpotent vertical derivation**, an automorphism of the
torsor. -/
def expHom (η : nilpotentDerivations P) : AffineTorsor.Hom (AlgHom.id k B) P P where
  toAlgHom := AlgHom.ofLinearMap (locExp η.1 η.2.2)
    (by
      have h := η.2.1.leibniz 1 1
      simp only [mul_one, one_mul, map_one] at h
      have h : (η.1 ^ 1) 1 = 0 := by simpa using h
      rw [Module.End.locExp_apply_eq_truncExp η.2.2 h le_rfl, Module.End.truncExp_apply]
      simp)
    (locExp_mul η.2.2 η.2.1.leibniz)
  isEquivariant := LinearMap.ext fun a ↦ by
    have hp (n : ℕ) : P.coaction.IsEquivariant P.coaction (η.1 ^ n) := by
      induction n with
      | zero => exact LinearMap.ext fun a ↦ LinearMap.rTensor_id_apply H _ _
      | succ n ih => exact pow_succ' η.1 n ▸ η.2.1.isEquivariant.comp ih
    obtain ⟨N, hN⟩ := exists_rTensor_locExp η.2.2 (P.coaction.coact a)
    obtain ⟨M, hM⟩ := η.2.2 a
    show (locExp η.1 η.2.2).rTensor H (P.coaction.coact a) = P.coaction.coact (locExp η.1 η.2.2 a)
    rw [hN _ (le_max_left N M), Module.End.locExp_apply_eq_truncExp η.2.2 hM (le_max_right N M),
      Module.End.truncExp_apply, map_sum, truncExp]
    show LinearMap.rTensorHom H (∑ n ∈ _, _) _ = _
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact congrArg _ ((hp n).apply a)
  map_algebraMap b := by
    have h : (η.1 ^ 1) (algebraMap B P b) = 0 := by
      rw [pow_one]
      exact (η.2.1.apply_algebraMap b).trans (map_zero _)
    show locExp η.1 η.2.2 (algebraMap B P b) = _
    rw [Module.End.locExp_apply_eq_truncExp η.2.2 h le_rfl, Module.End.truncExp_apply]
    simp

/-- Maps of torsors carry exponentials to exponentials. -/
theorem apply_expHom (f : AffineTorsor.Hom ψ P P') {η : nilpotentDerivations P}
    {η' : nilpotentDerivations P'} (h : ∀ a, f.toAlgHom (η.1 a) = η'.1 (f.toAlgHom a)) (a : P) :
    f.toAlgHom ((expHom η).toAlgHom a) = (expHom η').toAlgHom (f.toAlgHom a) := by
  have hp (n : ℕ) (a : P) : f.toAlgHom ((η.1 ^ n) a) = (η'.1 ^ n) (f.toAlgHom a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  obtain ⟨N, hN⟩ := η.2.2 a
  have hN' : (η'.1 ^ N) (f.toAlgHom a) = 0 := by rw [← hp, hN, map_zero]
  show f.toAlgHom (locExp η.1 η.2.2 a) = locExp η'.1 η'.2.2 (f.toAlgHom a)
  rw [Module.End.locExp_apply_eq_truncExp η.2.2 hN le_rfl, Module.End.truncExp_apply,
    Module.End.locExp_apply_eq_truncExp η'.2.2 hN' le_rfl, Module.End.truncExp_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, hp]

omit [CharZero k] in
/-- Locally nilpotent vertical derivations extend along maps of torsors. -/
theorem exists_nilpotentDerivation (f : AffineTorsor.Hom ψ P P') (η : nilpotentDerivations P) :
    ∃ η' : nilpotentDerivations P', ∀ a, η'.1 (f.toAlgHom a) = f.toAlgHom (η.1 a) := by
  obtain ⟨η', h, hf⟩ := IsTorsorDerivation.exists_extend (d := 0) (d' := 0)
    (i' := AffineTorsor.Hom.id P') (fun _ ↦ rfl) (fun _ ↦ rfl) f (by simp) η.2.1
  refine ⟨⟨η', h, fun a ↦ ?_⟩, hf⟩
  induction a using f.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hN,
      Module.End.pow_map_zero_of_le (le_max_right _ _) hM, add_zero]⟩
  | mul x a =>
    obtain ⟨N, hN⟩ := η.2.2 a
    have hp (n : ℕ) (a : P) : (η' ^ n) (algebraMap B' P' x * f.toAlgHom a) =
        algebraMap B' P' x * f.toAlgHom ((η.1 ^ n) a) := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h.leibniz,
          h.apply_algebraMap, hf, ← ih]
        simp
    exact ⟨N, by rw [hp, hN, map_zero, mul_zero]⟩

omit [CharZero k] in
/-- Powers of the multiple of a vertical derivation by a function on the base. -/
theorem smul_pow_apply {η : Module.End k P} (h : η ∈ verticalDerivations P) (b : B) (n : ℕ)
    (a : P) :
    ((algebraMap B P b • η) ^ n) a = algebraMap B P (b ^ n) * (η ^ n) a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hb (a : P) : η (algebraMap B P b * a) = algebraMap B P b * η a := by
      rw [h.leibniz, h.apply_algebraMap]
      simp
    have hbn (n : ℕ) (a : P) : (η ^ n) (algebraMap B P b * a) = algebraMap B P b * (η ^ n) a := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hb, ih]
    rw [pow_succ, Module.End.mul_apply, ih, LinearMap.smul_apply, smul_eq_mul, hbn, pow_succ η,
      Module.End.mul_apply, pow_succ, map_mul, mul_assoc]

/-- The multiple of a locally nilpotent vertical derivation by a function on the base. -/
def scale (b : B) (η : nilpotentDerivations P) : nilpotentDerivations P :=
  ⟨algebraMap B P b • η.1, by
    have := η.2.1.smul b
    rwa [smul_zero] at this, fun a ↦ by
      obtain ⟨n, hn⟩ := η.2.2 a
      exact ⟨n, by rw [smul_pow_apply η.2.1, hn, mul_zero]⟩⟩

/-- The product of the exponentials of multiples of vertical derivations. -/
def expWord (L : List (B × nilpotentDerivations P)) : AffineTorsor.Hom (AlgHom.id k B) P P :=
  L.foldr (fun p θ ↦ (expHom (scale p.1 p.2)).comp θ fun _ ↦ rfl) (.id P)

/-- Where the coefficient vanishes the exponential is the identity, and to first order it moves by
the derivation. -/
theorem apply_expHom_scale {q : AffineTorsor.Hom ψ P P'} {b : B} (hb : ψ b = 0)
    (η : nilpotentDerivations P) {D : B →ₗ[k] B} {e : Module.End k P}
    (he : IsTorsorDerivation (AffineTorsor.Hom.id P) D e) (a : P) :
    q.toAlgHom ((expHom (scale b η)).toAlgHom a) = q.toAlgHom a ∧
      q.toAlgHom (e ((expHom (scale b η)).toAlgHom a)) =
        q.toAlgHom (e a) + algebraMap B' P' (ψ (D b)) * q.toAlgHom (η.1 a) := by
  obtain ⟨N, hN⟩ := (scale b η).2.2 a
  have h : (expHom (scale b η)).toAlgHom a = ∑ n ∈ Finset.range (N + 2),
      (n.factorial : k)⁻¹ • (algebraMap B P (b ^ n) * (η.1 ^ n) a) := by
    refine (Module.End.locExp_apply_eq_truncExp (I := N + 2) (scale b η).2.2 hN (by omega)).trans ?_
    rw [Module.End.truncExp_apply]
    exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (smul_pow_apply η.2.1 b n a)
  have hq : q.toAlgHom (algebraMap B P b) = 0 := by rw [q.map_algebraMap, hb, map_zero]
  have hq₁ (x : P) : q.toAlgHom (algebraMap B P b * x) = 0 := by rw [map_mul, hq, zero_mul]
  have hq₂ (x : P) : q.toAlgHom (e (algebraMap B P b * x)) =
      algebraMap B' P' (ψ (D b)) * q.toAlgHom x := by
    rw [he.leibniz, he.apply_algebraMap, map_add]
    simp only [AffineTorsor.Hom.id_toAlgHom, AlgHom.id_apply, map_mul, hq, zero_mul, zero_add,
      q.map_algebraMap, mul_comm]
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_succ' b, map_mul, mul_assoc, map_add, map_sum, map_smul, hq₁, hq₂]
  simp [add_comm]

/-- Where the coefficients vanish a word of exponentials is the identity, and to first order it
moves by the sum of the derivations. -/
theorem apply_expWord {q : AffineTorsor.Hom ψ P P'} {L : List (B × nilpotentDerivations P)}
    (hL : ∀ p ∈ L, ψ p.1 = 0) {D : B →ₗ[k] B} {e : Module.End k P}
    (he : IsTorsorDerivation (AffineTorsor.Hom.id P) D e) (a : P) :
    q.toAlgHom ((expWord L).toAlgHom a) = q.toAlgHom a ∧
      q.toAlgHom (e ((expWord L).toAlgHom a)) = q.toAlgHom (e a) +
        (L.map fun p ↦ algebraMap B' P' (ψ (D p.1)) * q.toAlgHom (p.2.1 a)).sum := by
  induction L with
  | nil => exact ⟨rfl, (add_zero _).symm⟩
  | cons p L ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)
    obtain ⟨h₁, h₂⟩ := apply_expHom_scale (q := q) (hL p List.mem_cons_self) p.2 he
      ((expWord L).toAlgHom a)
    obtain ⟨η', hη'⟩ := exists_nilpotentDerivation q p.2
    refine ⟨h₁.trans ih₁, h₂.trans ?_⟩
    rw [ih₂, ← hη', ih₁, hη', List.map_cons, List.sum_cons, add_assoc, add_comm (List.sum _)]

end SatakeTheory.CoarseFunctor
