/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.FrameMinors
import Canon.Lemmas.OblomkovRozansky.RootOperators

/-!
# Coordinates and their zero sets

A regular function with translations along which it grows at unit speed, and along which the
generators of the regular functions are affine, divides the regular maps that vanish on its zeros
and kills none but zero.  On spaces with trivial strongly acting group, a map that keeps the copies
carries cochains by composition and commutes with the total operators, the tori and the parities.

## Main results

* `MatrixFactorization.IsTranslation.exists_eq_smul`: division by a coordinate.
* `MatrixFactorization.BorelSpace.CopyMap.totalOp_comp`: total operators after composition.
-/

noncomputable section

open Polynomial (C)

namespace MatrixFactorization

/-! ### Coordinates -/

section Coordinate

variable {Z V : Type*} [AddCommGroup V] [Module ℂ V] {R : Subalgebra ℂ (Z → ℂ)} {a : Z → ℂ}
  {k : Z → ℂ → Z}

/-- A regular function and translations along which it grows at unit speed and the generators of
the regular functions are affine. -/
structure IsTranslation (R : Subalgebra ℂ (Z → ℂ)) (a : Z → ℂ) (k : Z → ℂ → Z) : Prop where
  mem : a ∈ R
  zero : ∀ z, k z 0 = z
  add : ∀ z t, a (k z t) = a z + t
  affine : R ≤ Algebra.adjoin ℂ {g | g ∈ R ∧ ∃ c : ℂ, ∀ z t, g (k z t) = g z + t * c}

/-- Regular functions are polynomial along the translations. -/
theorem IsTranslation.comp_mem_polyRing (h : IsTranslation R a k) {b : Z → ℂ} (hb : b ∈ R)
    (z : Z) : (fun t => b (k z t)) ∈ polyRing := by
  replace hb := h.affine hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨-, c, hc⟩ := hx
    convert add_mem (polyRing.algebraMap_mem (x z))
      (polyRing.smul_mem id_mem_polyRing c) using 1
    funext t
    simp [hc, mul_comm]
  | algebraMap c => exact polyRing.algebraMap_mem c
  | add x y _ _ hx hy => exact polyRing.add_mem hx hy
  | mul x y _ _ hx hy => exact polyRing.mul_mem hx hy

/-- A regular map killed by the coordinate is zero. -/
theorem IsTranslation.eq_zero_of_smul_eq_zero (h : IsTranslation R a k) {f : Z → V}
    (hf : f ∈ regularMaps R V) (h0 : ∀ z, a z • f z = 0) : f = 0 := by
  funext z
  rw [Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨p, hp⟩ := exists_eval_eq_of_mem_polyRing (h.comp_mem_polyRing
    (regularMaps_complex.1 (linearMap_comp_mem_regularMaps φ hf)) z)
  have hmul : (C (a z) + Polynomial.X) * p = 0 := Polynomial.funext fun t => by
    have := congrArg φ (h0 (k z t))
    rw [map_smul, map_zero, h.add, congrFun hp t, smul_eq_mul] at this
    simpa using this
  have hp0 : p = 0 := (mul_eq_zero.1 hmul).resolve_left fun e => by
    simpa using congrArg (Polynomial.coeff · 1) e
  simpa [hp0, h.zero] using congrFun hp 0

/-- A regular function is the value at the zero of the coordinate plus a multiple of it. -/
theorem IsTranslation.exists_eq_add_mul (h : IsTranslation R a k) {b : Z → ℂ} (hb : b ∈ R) :
    ∃ q ∈ R, ∀ z, b z = b (k z (-a z)) + a z * q z := by
  replace hb := h.affine hb
  suffices b ∈ R ∧ ∃ q ∈ R, ∀ z, b z = b (k z (-a z)) + a z * q z from this.2
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨hx, c, hc⟩ := hx
    exact ⟨hx, fun _ => c, R.algebraMap_mem c, fun z => by rw [hc]; ring⟩
  | algebraMap c => exact ⟨R.algebraMap_mem c, 0, R.zero_mem, fun z => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx, q, hq, hqx⟩ := hx
    obtain ⟨hy, q', hq', hqy⟩ := hy
    refine ⟨R.add_mem hx hy, q + q', R.add_mem hq hq', fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [hqx z, hqy z]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨hx, q, hq, hqx⟩ := hx
    obtain ⟨hy, q', hq', hqy⟩ := hy
    refine ⟨R.mul_mem hx hy, q * y + (x - a * q) * q', R.add_mem (R.mul_mem hq hy)
      (R.mul_mem (R.sub_mem hx (R.mul_mem h.mem hq)) hq'), fun z => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [hqx z, hqy z]
    ring

/-- A regular map vanishing on the zeros of the coordinate is a multiple of it. -/
theorem IsTranslation.exists_eq_smul (h : IsTranslation R a k) {f : Z → V}
    (hf : f ∈ regularMaps R V) (h0 : ∀ z, a z = 0 → f z = 0) :
    ∃ g ∈ regularMaps R V, ∀ z, f z = a z • g z := by
  suffices ∃ g ∈ regularMaps R V, ∀ z, f z = f (k z (-a z)) + a z • g z by
    obtain ⟨g, hg, e⟩ := this
    exact ⟨g, hg, fun z => (e z).trans (by rw [h0 _ (by rw [h.add, add_neg_cancel]), zero_add])⟩
  clear h0
  refine regularMaps_induction
    (P := fun f => ∃ g ∈ regularMaps R V, ∀ z, f z = f (k z (-a z)) + a z • g z) hf
    (fun b hb v => ?_) (fun f f' hf hf' => ?_)
  · obtain ⟨q, hq, e⟩ := h.exists_eq_add_mul hb
    exact ⟨fun z => q z • v, smul_vec_mem_regularMaps hq v,
      fun z => by rw [smul_smul, ← add_smul, ← e]⟩
  · obtain ⟨g, hg, e⟩ := hf
    obtain ⟨g', hg', e'⟩ := hf'
    refine ⟨g + g', add_mem hg hg', fun z => ?_⟩
    simp only [Pi.add_apply]
    rw [e z, e' z, smul_add]
    abel

end Coordinate

/-! ### Scalars on the Čech module -/

namespace EquivariantFactorization

open BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (P : MixedFactorization S F) {ι : Type} (φ : S.CoverFamily ι)

/-- Multiplication of the cochains by a function fixed by `G` and the root subgroups. -/
def cechScalar (a : S.rootInvariants) :
    Module.End (MvPolynomial ι ℂ) (P.cechModule φ).carrier where
  toFun m := ⟨S.potentialMul (a : S.Point → ℂ) m.1, potentialMul_mem_fixedCochains a.2.1 m.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _)

theorem cechScalar_comm (a : S.rootInvariants) :
    P.cechScalar φ a * (P.cechModule φ).differential =
      (P.cechModule φ).differential * P.cechScalar φ a :=
  LinearMap.ext fun m => Subtype.ext (P.total_potentialMul a.2 m.2.1).symm

theorem cechScalar_mul_comm (a b : S.rootInvariants) :
    P.cechScalar φ a * P.cechScalar φ b = P.cechScalar φ b * P.cechScalar φ a :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _)

/-- A semi-invariant scalar shifts the weights by its character. -/
theorem action_cechScalar (a : S.rootInvariants) (w : ScaledTorus n ℓ →* ℂˣ)
    (hw : ∀ s z, (a : S.Point → ℂ) ((torusIncl G n ℓ s)⁻¹ • z) = (w s : ℂ) * (a : S.Point → ℂ) z)
    (x : ScaledTorus n ℓ × ℤˣ) (m : (P.cechModule φ).carrier) :
    (P.cechModule φ).action x (P.cechScalar φ a m) =
      ((w.comp (MonoidHom.fst _ _)) x : ℂ) • P.cechScalar φ a ((P.cechModule φ).action x m) := by
  let ψ : S.CoverFamily Unit := ⟨fun _ => a, fun _ => w, fun _ => hw⟩
  have hψ : ∀ m : (P.cechModule ψ).carrier, ((MvPolynomial.X () : MvPolynomial Unit ℂ) • m).1 =
      S.potentialMul (a : S.Point → ℂ) m.1 := P.cechModule_smul_X ψ ()
  have h := congrArg Subtype.val ((P.cechModule ψ).action_smul x () m)
  refine Subtype.ext (Eq.trans ?_ (h.trans ?_))
  · exact congrArg (fun y : S.fixedCochains P.rep => (P.fixedAction x y).1)
      (Subtype.ext (hψ m).symm)
  · exact congrArg ((w x.1 : ℂ) • ·) (hψ _)

/-- The square of the differential is multiplication by the potential. -/
theorem differential_sq {a : S.rootInvariants} (ha : (a : S.Point → ℂ) = F) :
    (P.cechModule φ).differential * (P.cechModule φ).differential = P.cechScalar φ a :=
  LinearMap.ext fun m => Subtype.ext ((P.total_total m.1 m.2.1).trans
    (congrArg (fun f => S.potentialMul f m.1) ha.symm))

end EquivariantFactorization

/-! ### Maps keeping the copies -/

namespace BorelSpace

variable {n ℓ : ℕ} {R₀ : Subalgebra ℂ (Unit → ℂ)} {S S' : BorelSpace Unit R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- With trivial `G` every cochain is fixed. -/
theorem mem_fixedCochains_unit {ρ : Representation ℂ (EquivGroup Unit n ℓ) W}
    {m : Finset (Root n ℓ) → S.Point → W} : m ∈ S.fixedCochains ρ ↔ m ∈ S.cochains W := by
  refine ⟨And.left, fun h => ⟨h, fun g => funext fun T => ?_⟩⟩
  obtain rfl : g = 1 := Subsingleton.elim _ _
  simp [formRep, show ((1, 1, 1) : StrongGroup Unit n ℓ) = 1 from rfl]

theorem CoverFamily.eval_pull {G G' : Type} [Group G] [Group G'] {ℓ' : ℕ}
    {R₁ : Subalgebra ℂ (G → ℂ)} {R₁' : Subalgebra ℂ (G' → ℂ)} {T' : BorelSpace G' R₁' n ℓ'}
    {T : BorelSpace G R₁ n ℓ} {ι : Type} (φ : CopyMap T' T) (c : T.CoverFamily ι)
    (p : MvPolynomial ι ℂ) (z : T'.Point) :
    ((CoverFamily.pull φ c).eval p : T'.Point → ℂ) z = (c.eval p : T.Point → ℂ) (φ.toFun z) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [CoverFamily.eval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MulMemClass.coe_mul, Pi.mul_apply, hp]
    simp [CoverFamily.eval, CoverFamily.pull]

namespace CopyMap

variable (π : CopyMap S' S) (hπ : π.copies = id)

include hπ

theorem groupHom_eq_self (h : EquivGroup Unit n ℓ) : π.groupHom h = h :=
  Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun k => by simp [groupHom, hπ]) rfl)

theorem toFun_smul_self (h : EquivGroup Unit n ℓ) (z : S'.Point) :
    π.toFun (h • z) = h • π.toFun z := by
  rw [π.toFun_smul, π.groupHom_eq_self hπ]

theorem pull_eq_comp (m : Finset (Root n ℓ) → S.Point → W) :
    π.pull m = fun T z => m T (π.toFun z) := by
  show Forms.reindex (fun r : Root n ℓ => r.moveTo (π.copies r.copy)) π.toFun m = _
  rw [hπ]
  exact Forms.reindex_id fun T z => m T (π.toFun z)

/-- Composition commutes with the total operators. -/
theorem totalOp_comp {F : S.Point → ℂ} (P : MixedFactorization S F)
    {ρ : Representation ℂ (EquivGroup Unit n ℓ) P.carrier} {σ : P.carrier →ₗ[ℂ] P.carrier}
    (hρ : IsRationalRep R₀ ρ)
    (hρP : ∀ r t w, ρ (rootSubgroup r t) w = P.rep (rootSubgroup r t) w)
    (hσ : conjParity σ σ = conjParity P.sign P.sign) {d : S'.Field P.carrier P.carrier}
    (hd : d = fun T z => P.diff T (π.toFun z)) {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.cochains P.carrier) :
    S'.totalOp ρ σ d (fun T z => m T (π.toFun z)) = fun T z => P.total m T (π.toFun z) := by
  have h := π.totalOp_pull P hρ
    (fun r t w => (hρP r t w).trans (by rw [π.groupHom_eq_self hπ])) hσ hm fun r t T => by
      rw [show (π.rootPart r t : EquivGroup Unit n ℓ) = 1 from
        Prod.ext (Subsingleton.elim _ _) rfl, map_one, Module.End.one_apply]
  simp only [π.pull_eq_comp hπ] at h
  rw [hd]
  exact h

/-- Composition of the cochains with a map keeping the copies. -/
def compForms (ρ ρ' : Representation ℂ (EquivGroup Unit n ℓ) W) :
    S.fixedCochains ρ →ₗ[ℂ] S'.fixedCochains ρ' where
  toFun m := ⟨fun T z => m.1 T (π.toFun z),
    mem_fixedCochains_unit.2 fun T => comp_mem_regularMaps π.toFun π.regular (m.2.1 T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Composition commutes with the tori up to the character between the representations. -/
theorem formsAction_comp {ρ ρ' : Representation ℂ (EquivGroup Unit n ℓ) W} {s : ScaledTorus n ℓ}
    {c : ℂ} (hc : ∀ w, ρ' (torusIncl Unit n ℓ s) w = c • ρ (torusIncl Unit n ℓ s) w)
    (m : Finset (Root n ℓ) → S.Point → W) :
    formsAction S' ρ' s (fun T z => m T (π.toFun z)) =
      c • fun T z => formsAction S ρ s m T (π.toFun z) := by
  funext T z
  simp only [formsAction_apply, Pi.smul_apply, mapRep_apply, hc, π.toFun_smul_self hπ]
  exact smul_comm _ _ _

end CopyMap

end BorelSpace

end MatrixFactorization
