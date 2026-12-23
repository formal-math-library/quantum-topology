import Canon.Lemmas.RepresentationTheory.GrothendieckRingTrace
import Canon.RepresentationTheory.RepresentationRingZTwo
import Mathlib.Tactic.Module

/-!
# The real representation ring of the group of order two

A finite-dimensional real representation of `ℤ/2` is the sum of its fixed vectors and of the
vectors that the generator negates, so every class in `RO(ℤ/2)` is `a + b σ` for integers `a` and
`b`, where `σ` is the class of the sign representation. The classes of virtual dimension zero are
therefore the multiples of `δ = σ - 1`, each in one way only.

## Main results

* `FDRep.realRepresentationRing.exists_eq_add_zsmul`: every class is `a + b σ`.
* `FDRep.realRepresentationRing.existsUnique_eq_zsmul_delta`: a class of virtual dimension zero
  is `k δ` for a single integer `k`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace FDRep.GrothendieckRing

variable {G : Type} [Monoid G]

/-- The representation on `W` in which `g` is the homothety of ratio `c g`. -/
def scalarRep (c : G →* ℝ) (W : Type) [AddCommGroup W] [Module ℝ W] : Representation ℝ G W :=
  (DistribMulAction.toModuleEnd ℝ W).comp c

/-- A linear isomorphism commutes with the homotheties. -/
def scalarRepEquiv (c : G →* ℝ) {W W' : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
    [Module ℝ W'] (e : W ≃ₗ[ℝ] W') : (scalarRep c W).Equiv (scalarRep c W') :=
  .mk e fun g => LinearMap.ext fun w => e.map_smul (c g) w

/-- The class of a representation by homotheties is its dimension times the class of the
representation by the same homotheties on the line. -/
theorem of_scalarRep (c : G →* ℝ) (n : ℕ) (W : Type) [AddCommGroup W] [Module ℝ W]
    [Module.Finite ℝ W] (h : Module.finrank ℝ W = n) :
    GrothendieckRing.of (FDRep.of (scalarRep c W)) =
      n • GrothendieckRing.of (FDRep.of (scalarRep c ℝ)) := by
  induction n generalizing W with
  | zero =>
    have : Subsingleton W := Module.finrank_zero_iff.1 h
    have h2 := of_prod (scalarRep c W) (scalarRep c W)
    have h3 : GrothendieckRing.of (FDRep.of ((scalarRep c W).prod (scalarRep c W))) =
        GrothendieckRing.of (FDRep.of (scalarRep c W)) :=
      of_eq_of_equiv (.mk (LinearEquiv.ofSubsingleton (W × W) W)
        fun g => LinearMap.ext fun _ => Subsingleton.elim _ _)
    rw [h3] at h2
    rw [zero_smul]
    exact left_eq_add.1 h2
  | succ n ih =>
    have hd : Module.finrank ℝ W = Module.finrank ℝ (ℝ × (Fin n → ℝ)) := by
      rw [h, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm n 1]
    have e : (scalarRep c W).Equiv ((scalarRep c ℝ).prod (scalarRep c (Fin n → ℝ))) :=
      .mk (LinearEquiv.ofFinrankEq _ _ hd) fun g => LinearMap.ext fun w =>
        (LinearEquiv.ofFinrankEq _ _ hd).map_smul (c g) w
    rw [of_eq_of_equiv e, of_prod, ih _ (Module.finrank_fin_fun ℝ), succ_nsmul']

end FDRep.GrothendieckRing

namespace FDRep.realRepresentationRing

open FDRep.GrothendieckRing

/-- The sign of an element of `ℤ/2`, as a real number. -/
def signChar : Multiplicative (ZMod 2) →* ℝ where
  toFun g := (-1 : ℝ) ^ (Multiplicative.toAdd g).val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The sign class squares to the unit. -/
theorem of_signZTwo_sq :
    GrothendieckRing.of (FDRep.of Representation.signZTwo) *
      GrothendieckRing.of (FDRep.of Representation.signZTwo) = 1 := by
  have e : FDRep.of Representation.signZTwo ⊗ FDRep.of Representation.signZTwo ≅
      𝟙_ (FDRep ℝ (Multiplicative (ZMod 2))) :=
    Action.mkIso (λ_ (𝟙_ (FGModuleCat ℝ))) fun g => by
      ext x
      induction x using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | tmul a b =>
        change ((-1 : ℝ) ^ (Multiplicative.toAdd g).val * a) *
          ((-1 : ℝ) ^ (Multiplicative.toAdd g).val * b) = a * b
        rw [mul_mul_mul_comm, ← pow_add, ← two_mul, pow_mul]
        norm_num
      | add x y hx hy =>
        exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  rw [of_mul_of, GrothendieckRing.of, congr_toSkeleton_of_iso e, ← Skeleton.one_eq,
    FreeAbelianGroup.of_one, map_one]

/-- The class of a representation of `ℤ/2` counts its fixed and its negated vectors. -/
theorem exists_of_eq (V : FDRep ℝ (Multiplicative (ZMod 2))) :
    ∃ a b : ℕ, GrothendieckRing.of V =
      a • (1 : GrothendieckRing (Multiplicative (ZMod 2))) +
        b • GrothendieckRing.of (FDRep.of Representation.signZTwo) := by
  set s : V →ₗ[ℝ] V := V.ρ (Multiplicative.ofAdd (1 : ZMod 2)) with hs
  have hss : ∀ v, s (s v) = v := fun v => by
    rw [hs, ← Module.End.mul_apply, ← map_mul]
    rw [show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 from rfl,
      map_one]
    rfl
  let P := LinearMap.ker (s - LinearMap.id)
  let N := LinearMap.ker (s + LinearMap.id)
  have memP : ∀ v : P, s v = v := fun v => sub_eq_zero.1 v.2
  have memN : ∀ v : N, s v = -v := fun v => eq_neg_of_add_eq_zero_left v.2
  let f : V →ₗ[ℝ] P := ((1 / 2 : ℝ) • (LinearMap.id + s)).codRestrict P fun v => by
    simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, hss]
    module
  let g : V →ₗ[ℝ] N := ((1 / 2 : ℝ) • (LinearMap.id - s)).codRestrict N fun v => by
    simp only [N, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub, hss]
    module
  let e : V ≃ₗ[ℝ] P × N := LinearEquiv.ofLinearMap (f.prod g) (P.subtype.coprod N.subtype)
    (LinearMap.ext fun q => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (1 / 2 : ℝ) • (((q.1 : V) + q.2) + s ((q.1 : V) + q.2)) = (q.1 : V)
        rw [map_add, memP, memN]
        module
      · change (1 / 2 : ℝ) • (((q.1 : V) + q.2) - s ((q.1 : V) + q.2)) = (q.2 : V)
        rw [map_add, memP, memN]
        module)
    (LinearMap.ext fun v => by
      change (1 / 2 : ℝ) • (v + s v) + (1 / 2 : ℝ) • (v - s v) = v
      module)
  have key : ∀ k : ZMod 2, e.toLinearMap ∘ₗ V.ρ (Multiplicative.ofAdd k) =
      (scalarRep 1 P).prod (scalarRep signChar N) (Multiplicative.ofAdd k) ∘ₗ e.toLinearMap := by
    intro k
    refine LinearMap.ext fun v => ?_
    have h01 : k = 0 ∨ k = 1 := (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) k
    rcases h01 with rfl | rfl
    · simp only [ofAdd_zero, map_one]
      rfl
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (1 / 2 : ℝ) • (s v + s (s v)) = (1 : ℝ) • ((1 / 2 : ℝ) • (v + s v))
        rw [hss]
        module
      · change (1 / 2 : ℝ) • (s v - s (s v)) =
          ((-1 : ℝ) ^ (1 : ZMod 2).val) • ((1 / 2 : ℝ) • (v - s v))
        rw [hss, show (1 : ZMod 2).val = 1 from rfl, pow_one]
        module
  refine ⟨Module.finrank ℝ P, Module.finrank ℝ N, ?_⟩
  have h1 : GrothendieckRing.of V = GrothendieckRing.of (FDRep.of V.ρ) := rfl
  rw [h1, of_eq_of_equiv (.mk e fun x => key (Multiplicative.toAdd x)), of_prod,
    of_scalarRep 1 _ P rfl, of_scalarRep signChar _ N rfl]
  congr 2
  exact (of_eq_of_equiv (Representation.Equiv.mk (LinearEquiv.refl ℝ ℝ)
    fun g => LinearMap.ext fun x => one_smul ℝ x)).trans of_trivial_eq_one

/-- Every class of `RO(ℤ/2)` is `a + b σ` for integers `a` and `b`. -/
theorem exists_eq_add_zsmul (x : realRepresentationRing (Multiplicative (ZMod 2))) :
    ∃ a b : ℤ, (x : GrothendieckRing (Multiplicative (ZMod 2))) =
      a • (1 : GrothendieckRing (Multiplicative (ZMod 2))) +
        b • GrothendieckRing.of (FDRep.of Representation.signZTwo) := by
  obtain ⟨x, hx⟩ := x
  change ∃ a b : ℤ, x = _
  induction hx using Subring.closure_induction with
  | mem y hy =>
    obtain ⟨V, -, rfl⟩ := hy
    obtain ⟨a, b, h⟩ := exists_of_eq V
    exact ⟨a, b, by rw [h, natCast_zsmul, natCast_zsmul]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    exact ⟨a + c, b + d, by rw [add_smul, add_smul]; abel⟩
  | neg y _ hy =>
    obtain ⟨a, b, rfl⟩ := hy
    exact ⟨-a, -b, by rw [neg_smul, neg_smul]; abel⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, b, rfl⟩ := hy
    obtain ⟨c, d, rfl⟩ := hz
    refine ⟨a * c + b * d, a * d + b * c, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_mul]
    linear_combination ((b : GrothendieckRing (Multiplicative (ZMod 2))) *
      (d : GrothendieckRing (Multiplicative (ZMod 2)))) * of_signZTwo_sq

/-- The character of `σ - 1` at the generator is `-2`. -/
theorem traceHom_generator_delta :
    traceHom (Multiplicative.ofAdd (1 : ZMod 2))
      (gammaDelta.2 : GrothendieckRing (Multiplicative (ZMod 2))) = -2 := by
  change traceHom _ (GrothendieckRing.of (FDRep.of Representation.signZTwo) -
    GrothendieckRing.of (FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ))) = -2
  rw [map_sub, of_trivial_eq_one, (traceHom _).map_one, traceHom_of_of]
  change LinearMap.trace ℝ ℝ ((-1 : ℝ) ^ (1 : ZMod 2).val • LinearMap.id) - 1 = -2
  rw [trace_smul_id, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  norm_num

/-- A class of virtual dimension zero is a single multiple of `δ = σ - 1`. -/
theorem existsUnique_eq_zsmul_delta (x : realRepresentationRing (Multiplicative (ZMod 2)))
    (hx : traceHom 1 (x : GrothendieckRing (Multiplicative (ZMod 2))) = 0) :
    ∃! k : ℤ, x = k • gammaDelta.2 := by
  obtain ⟨a, b, h⟩ := exists_eq_add_zsmul x
  have hab : a + b = 0 := by
    rw [h, map_add, map_zsmul, map_zsmul, map_one, traceHom_of_of, map_one] at hx
    rw [show ((1 : Module.End ℝ ℝ)) = LinearMap.id from rfl, LinearMap.trace_id,
      Module.finrank_self, Nat.cast_one, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one] at hx
    exact_mod_cast hx
  refine ⟨b, Subtype.ext ?_, fun k hk => ?_⟩
  · change (x : GrothendieckRing (Multiplicative (ZMod 2))) = b •
      (GrothendieckRing.of (FDRep.of Representation.signZTwo) -
        GrothendieckRing.of (FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ)))
    rw [h, of_trivial_eq_one, show a = -b by omega, neg_smul, smul_sub]
    abel
  · have h2 : b • gammaDelta.2 = k • gammaDelta.2 := by
      rw [← hk]
      refine Subtype.ext ?_
      change b • (GrothendieckRing.of (FDRep.of Representation.signZTwo) -
          GrothendieckRing.of (FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ))) =
        (x : GrothendieckRing (Multiplicative (ZMod 2)))
      rw [h, of_trivial_eq_one, show a = -b by omega, neg_smul, smul_sub]
      abel
    have h3 : traceHom (Multiplicative.ofAdd (1 : ZMod 2))
        (b • (gammaDelta.2 : GrothendieckRing (Multiplicative (ZMod 2)))) =
      traceHom (Multiplicative.ofAdd (1 : ZMod 2))
        (k • (gammaDelta.2 : GrothendieckRing (Multiplicative (ZMod 2)))) :=
      congrArg (fun y : realRepresentationRing (Multiplicative (ZMod 2)) =>
        traceHom (Multiplicative.ofAdd (1 : ZMod 2)) (y : GrothendieckRing _)) h2
    rw [map_zsmul, map_zsmul, traceHom_generator_delta, zsmul_eq_mul, zsmul_eq_mul] at h3
    have h4 : (b : ℝ) = k := by linarith
    exact_mod_cast h4.symm

/-- `δ = σ - 1` has virtual dimension zero. -/
theorem traceHom_one_delta :
    traceHom 1 (gammaDelta.2 : GrothendieckRing (Multiplicative (ZMod 2))) = 0 := by
  change traceHom 1 (GrothendieckRing.of (FDRep.of Representation.signZTwo) -
    GrothendieckRing.of (FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ))) = 0
  rw [map_sub, of_trivial_eq_one, (traceHom 1).map_one, traceHom_of_of, map_one,
    LinearMap.trace_one, Module.finrank_self, Nat.cast_one, sub_self]

/-- `γ = 1 - σ` has virtual dimension zero. -/
theorem traceHom_one_gamma :
    traceHom 1 (gammaDelta.1 : GrothendieckRing (Multiplicative (ZMod 2))) = 0 := by
  change traceHom 1 (GrothendieckRing.of
      (FDRep.of (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ)) -
    GrothendieckRing.of (FDRep.of Representation.signZTwo)) = 0
  rw [map_sub, of_trivial_eq_one, (traceHom 1).map_one, traceHom_of_of, map_one,
    LinearMap.trace_one, Module.finrank_self, Nat.cast_one, sub_self]

end FDRep.realRepresentationRing
