import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Modules over Frobenius algebras

Over a Frobenius algebra, a finite module of finite projective dimension is projective if it is
projective over the base.

## Main definitions and results

* `StatementNotions.GenusOne.IsProjectiveUpTo`: finite projective modules up to members of a monoid.
* `StatementNotions.GenusOne.IsProjectiveUpTo.of_frobenius`: modules over Frobenius algebras.
-/

universe u

open CategoryTheory

namespace StatementNotions.GenusOne

/-- The identity of `L`, up to a member of `S`, factors through a finite free module. -/
def IsProjectiveUpTo {R : Type*} [CommRing R] (S : Submonoid R) (B L : Type*) [Ring B]
    [AddCommGroup L] [Module B L] [Module R L] : Prop :=
  ∃ s ∈ S, ∃ (m : ℕ) (ι : L →ₗ[B] Fin m → B) (π : (Fin m → B) →ₗ[B] L), ∀ x, π (ι x) = s • x

section Functionals

variable {R B N : Type*} [CommRing R] [Ring B] [Algebra R B] {τ : B →ₗ[R] R}
  (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c)) [AddCommGroup N] [Module B N]

include hτ

/-- Maps to a Frobenius algebra are determined by their values at the form. -/
theorem eq_of_forall_form_eq {f g : N →ₗ[B] B} (h : ∀ x, τ (f x) = τ (g x)) : f = g := by
  ext x
  refine (hτ (τ ∘ₗ LinearMap.mulRight R (f x))).unique (fun b => rfl) fun b => ?_
  have := h (b • x)
  rwa [f.map_smul, g.map_smul] at this

/-- **Functionals on modules over a Frobenius algebra** come from maps to the algebra. -/
theorem exists_forall_form_eq [Module R N] [IsScalarTower R B N] (g : N →ₗ[R] R) :
    ∃ f : N →ₗ[B] B, ∀ x, τ (f x) = g x := by
  choose c hc using fun x => (hτ (g ∘ₗ (LinearMap.toSpanSingleton B N x).restrictScalars R)).exists
  have hu {x y} (h : ∀ b, τ (b * x) = τ (b * y)) : x = y :=
    (hτ (τ ∘ₗ LinearMap.mulRight R x)).unique (fun b => rfl) h
  have hc (x : N) (b : B) : g (b • x) = τ (b * c x) := hc x b
  refine ⟨⟨⟨c, fun x y => hu fun b => ?_⟩, fun a x => hu fun b => ?_⟩, fun x => ?_⟩
  · rw [← hc, smul_add, map_add, mul_add, map_add, ← hc, ← hc]
  · rw [← hc, smul_smul, hc, RingHom.id_apply, smul_eq_mul, mul_assoc]
  · rw [← one_smul B x, hc, one_mul, one_smul]
    rfl

end Functionals

/-- Over a Frobenius algebra, a finite module of finite projective dimension that is projective over
the base is projective. -/
theorem IsProjectiveUpTo.of_frobenius {R : Type*} {B L : Type u} [CommRing R] [Ring B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B] (τ : B →ₗ[R] R)
    (hτ : ∀ f : B →ₗ[R] R, ∃! c : B, ∀ b, f b = τ (b * c)) [AddCommGroup L] [Module B L]
    [Module R L] [IsScalarTower R B L] [IsNoetherianRing B] [Module.Finite B L] {n : ℕ}
    (hn : HasProjectiveDimensionLE (ModuleCat.of B L) n) {S : Submonoid R}
    (hL : IsProjectiveUpTo S R L) : IsProjectiveUpTo S B L := by
  induction n generalizing L with
  | zero =>
    have : Module.Projective B L := (IsProjective.iff_projective (R := B) L).2
      (projective_iff_hasProjectiveDimensionLT_one.2 hn)
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' B L
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p .id hp
    exact ⟨1, S.one_mem, m, σ, p, fun x => (LinearMap.congr_fun hσ x).trans (one_smul R x).symm⟩
  | succ n ih =>
    obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' B L
    have hK : HasProjectiveDimensionLE (ModuleCat.of B p.ker) n :=
      ((LinearMap.shortExact_shortComplexKer hp).hasProjectiveDimensionLT_X₃_iff _
        ((IsProjective.iff_projective _).1 inferInstance)).1 hn
    obtain ⟨s, hs, _, ι, π, h⟩ := hL
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (p.restrictScalars R) π hp
    have hσ (y) : p (σ y) = π y := LinearMap.congr_fun hσ y
    -- A retraction to the kernel over `R`.
    let ρ : (Fin m → B) →ₗ[R] p.ker :=
      { toFun x := ⟨s • x - σ (ι (p x)), by
          rw [LinearMap.mem_ker, map_sub, hσ, h, p.map_smul_of_tower, sub_self]⟩
        map_add' x y := Subtype.ext (by simp; abel)
        map_smul' r x := Subtype.ext (by simp [smul_sub, smul_comm s r]) }
    have hρ (x : p.ker) : ρ x = s • x := Subtype.ext (by simp [ρ])
    have : Module.Projective R (Fin m → B) := .of_equiv DFinsupp.linearEquivFunOnFintype
    obtain ⟨k, q, hq⟩ := Module.Finite.exists_fin' R (Fin m → B)
    obtain ⟨j, hj⟩ := Module.projective_lifting_property q .id hq
    obtain ⟨t, ht, l, ι', π', h'⟩ := ih hK ⟨s, hs, k, j ∘ₗ p.ker.subtype.restrictScalars R, ρ ∘ₗ q,
      fun x => (congrArg ρ (LinearMap.congr_fun hj x.1)).trans (hρ x)⟩
    choose g hg using fun i => exists_forall_form_eq hτ
      (τ ∘ₗ (LinearMap.proj i ∘ₗ ι').restrictScalars R ∘ₗ ρ)
    have hg' (i) (x : p.ker) : g i x = s • ι' x i := by
      have e : g i ∘ₗ p.ker.subtype = s • (LinearMap.proj i ∘ₗ ι') := by
        refine eq_of_forall_form_eq hτ fun y => (hg i y).trans (congrArg τ ?_)
        exact (congrArg (ι' · i) (hρ y)).trans (congrFun (ι'.map_smul_of_tower s y) i)
      exact LinearMap.congr_fun e x
    let e : (Fin m → B) →ₗ[B] p.ker := π' ∘ₗ LinearMap.pi g
    have he (x : p.ker) : e x = (s * t) • x := by
      have : LinearMap.pi g x = s • ι' x := funext fun i => hg' i x
      rw [mul_smul, ← h', ← π'.map_smul_of_tower, ← this]
      rfl
    let f : (Fin m → B) →ₗ[B] Fin m → B := (s * t) • .id - p.ker.subtype ∘ₗ e
    have hf : p.ker ≤ f.ker := fun x hx => sub_eq_zero.2 (congrArg Subtype.val (he ⟨x, hx⟩)).symm
    refine ⟨s * t, S.mul_mem hs ht, m, p.ker.liftQ f hf ∘ₗ (p.quotKerEquivOfSurjective hp).symm, p,
      fun x => ?_⟩
    obtain ⟨x, rfl⟩ := hp x
    have hx : p (f x) = (s * t) • p x - p (e x).1 :=
      (map_sub p _ _).trans (congrArg (· - _) (p.map_smul_of_tower (s * t) x))
    rw [(e x).2, sub_zero] at hx
    exact (congrArg (fun y => p (p.ker.liftQ f hf y))
      (p.quotKerEquivOfSurjective_symm_apply hp x)).trans hx

end StatementNotions.GenusOne
