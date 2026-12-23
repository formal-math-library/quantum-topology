import Canon.Lemmas.Supergeometry.Line.FermionVacuum
import Canon.Lemmas.Supergeometry.Line.HarmonicSpinors

/-!
# The fermionic twist is unique over the point

## Main results

* `Supermanifold.LineBordism.IsFockModule.comap`: a Fock module over isomorphic algebras.
* `Supermanifold.Fermion.existsUnique_linearEquiv`: two fermionic twists have the same values over
  the point.
-/

open TopologicalSpace
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- A Fock module is one over isomorphic algebras too. -/
theorem LineBordism.IsFockModule.comap {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {A₀ A₁ A₀' A₁' V : Type u} [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁]
    [AddCommGroup A₀'] [Module ℝ A₀'] [AddCommGroup A₁'] [Module ℝ A₁'] [AddCommGroup V]
    [Module ℝ V] {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
    {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁}
    {m₀' : A₀' →ₗ[ℝ] A₀' →ₗ[ℝ] A₀'} {e₀' : A₀'} {j₀' : Y₀.Spinor →ₗ[ℝ] A₀'}
    {m₁' : A₁' →ₗ[ℝ] A₁' →ₗ[ℝ] A₁'} {e₁' : A₁'} {j₁' : Y₁.Spinor →ₗ[ℝ] A₁'}
    {l : A₁' →ₗ[ℝ] V →ₗ[ℝ] V} {r : V →ₗ[ℝ] A₀' →ₗ[ℝ] V} {k : ℕ}
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
    (h : B.IsFockModule m₀' e₀' j₀' m₁' e₁' j₁' l r v) (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) {φ₀ : A₀ ≃ₗ[ℝ] A₀'} {φ₁ : A₁ ≃ₗ[ℝ] A₁'}
    (hφ₀ : φ₀ e₀ = e₀' ∧ (∀ a b, φ₀ (m₀ a b) = m₀' (φ₀ a) (φ₀ b)) ∧ ∀ a, φ₀ (j₀ a) = j₀' a)
    (hφ₁ : φ₁ e₁ = e₁' ∧ (∀ a b, φ₁ (m₁ a b) = m₁' (φ₁ a) (φ₁ b)) ∧ ∀ a, φ₁ (j₁ a) = j₁' a) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ (l ∘ₗ φ₁.toLinearMap) (r.compl₂ φ₀.toLinearMap) v := by
  obtain ⟨-, -, hk, hb, hv, hu⟩ := h
  obtain ⟨rfl, hm₀, hj₀⟩ := hφ₀
  obtain ⟨rfl, hm₁, hj₁⟩ := hφ₁
  refine ⟨h₀, h₁, hk, ⟨hb.1, fun a b x => ?_, fun x a b => ?_, fun a x b => hb.2.2.2 _ _ _⟩,
    fun d a₁ a₀ ha => ?_, fun {W} _ _ l' r' hb' v' hv' => ?_⟩
  · exact (congrArg (l · x) (hm₁ a b)).trans (hb.2.1 _ _ _)
  · exact (congrArg (r x) (hm₀ a b)).trans (hb.2.2.1 _ _ _)
  · exact (congrArg (l · (v d)) (hj₁ a₁)).trans ((hv d a₁ a₀ ha).trans
      (congrArg (fun a => (-1 : ℤ) ^ k • r (v d) a) (hj₀ a₀).symm))
  · have s₀ (a) : φ₀.symm (j₀' a) = j₀ a := φ₀.symm_apply_eq.2 (hj₀ a).symm
    have s₁ (a) : φ₁.symm (j₁' a) = j₁ a := φ₁.symm_apply_eq.2 (hj₁ a).symm
    have t₀ (a b) : φ₀.symm (m₀' a b) = m₀ (φ₀.symm a) (φ₀.symm b) :=
      φ₀.symm_apply_eq.2 (by rw [hm₀, φ₀.apply_symm_apply, φ₀.apply_symm_apply])
    have t₁ (a b) : φ₁.symm (m₁' a b) = m₁ (φ₁.symm a) (φ₁.symm b) :=
      φ₁.symm_apply_eq.2 (by rw [hm₁, φ₁.apply_symm_apply, φ₁.apply_symm_apply])
    obtain ⟨L, ⟨hl, hr, hL⟩, hL'⟩ := hu (l' ∘ₗ φ₁.symm.toLinearMap)
      (r'.compl₂ φ₀.symm.toLinearMap) ⟨fun x => ⟨(congrArg (l' · x) (φ₁.symm_apply_apply e₁)).trans
        (hb'.1 x).1, (congrArg (r' x) (φ₀.symm_apply_apply e₀)).trans (hb'.1 x).2⟩,
        fun a b x => (congrArg (l' · x) (t₁ a b)).trans (hb'.2.1 _ _ _),
        fun x a b => (congrArg (r' x) (t₀ a b)).trans (hb'.2.2.1 _ _ _),
        fun a x b => hb'.2.2.2 _ _ _⟩ v' fun d a₁ a₀ ha =>
          (congrArg (l' · (v' d)) (s₁ a₁)).trans ((hv' d a₁ a₀ ha).trans
            (congrArg (fun a => (-1 : ℤ) ^ k • r' (v' d) a) (s₀ a₀).symm))
    refine ⟨L, ⟨fun a x => (hl (φ₁ a) x).trans (congrArg (l' · (L x)) (φ₁.symm_apply_apply a)),
      fun x a => (hr x (φ₀ a)).trans (congrArg (r' (L x)) (φ₀.symm_apply_apply a)), hL⟩,
      fun M ⟨gl, gr, gM⟩ => hL' M ⟨fun a x => ?_, fun x a => ?_, gM⟩⟩
    · exact (congrArg (fun a => M (l a x)) (φ₁.apply_symm_apply a).symm).trans (gl _ x)
    · exact (congrArg (fun a => M (r x a)) (φ₀.apply_symm_apply a).symm).trans (gr x _)

namespace Fermion

open LineBordism.Over

variable {T T' : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : Fermion T) (F' : Fermion T')
  {S : Supermanifold.{0}} (hS : S.IsPoint)

/-- Given the isomorphisms of the algebras, there is exactly one isomorphism between the bimodules
of a bordism over the point that preserves vacua. -/
theorem existsUnique_linearEquiv_bordism {A₀ A₁ : LineObject.OverPoint S}
    (B : LineBordism.Over A₀ A₁)
    {φ₀ : (T.obj (refl A₀)).sections ⊤ ≃ₗ[ℝ] (T'.obj (refl A₀)).sections ⊤}
    {φ₁ : (T.obj (refl A₁)).sections ⊤ ≃ₗ[ℝ] (T'.obj (refl A₁)).sections ⊤}
    (h₀ : φ₀ (T.one A₀) = T'.one A₀ ∧ (∀ a b, φ₀ ((T.glue (.reflRight (refl A₀))).app ⊤ a b) =
      (T'.glue (.reflRight (refl A₀))).app ⊤ (φ₀ a) (φ₀ b)) ∧
        ∀ a, φ₀ (F.spinor hS A₀ a) = F'.spinor hS A₀ a)
    (h₁ : φ₁ (T.one A₁) = T'.one A₁ ∧ (∀ a b, φ₁ ((T.glue (.reflRight (refl A₁))).app ⊤ a b) =
      (T'.glue (.reflRight (refl A₁))).app ⊤ (φ₁ a) (φ₁ b)) ∧
        ∀ a, φ₁ (F.spinor hS A₁ a) = F'.spinor hS A₁ a) :
    ∃! φ : (T.obj B).sections ⊤ ≃ₗ[ℝ] (T'.obj B).sections ⊤,
      (∀ k hk d, φ (F.vacuum hS B k hk d) = F'.vacuum hS B k hk d) ∧
        (∀ a x, φ ((T.glue (.reflRight B)).app ⊤ a x) =
          (T'.glue (.reflRight B)).app ⊤ (φ₁ a) (φ x)) ∧
        ∀ x a, φ ((T.glue (.reflLeft B)).app ⊤ x a) =
          (T'.glue (.reflLeft B)).app ⊤ (φ x) (φ₀ a) := by
  have : Subsingleton S.space := let ⟨_, _, ⟨_⟩⟩ := hS; inferInstance
  have := B.1.finiteDimensional_closedSpinors hS.2.1
  have hk := (Module.finrank_eq_rank ℝ B.closedSpinors).symm
  have h := F.isFockModule hS (.reflRight _) (.reflRight _) (.reflRight B) (.reflLeft B) rfl rfl rfl
    rfl _ hk
  have h' := F'.isFockModule hS (.reflRight _) (.reflRight _) (.reflRight B) (.reflLeft B) rfl rfl
    rfl rfl _ hk
  obtain ⟨φ, ⟨hl, hr, hv⟩, hu⟩ := h.existsUnique_linearEquiv (h'.comap h.1 h.2.1 h₀ h₁)
  refine ⟨φ, ⟨fun k hk' d => ?_, hl, hr⟩, fun ψ ⟨hv', hl', hr'⟩ => hu ψ ⟨hl', hr', hv' _ hk⟩⟩
  obtain rfl := Nat.cast_injective (hk'.symm.trans hk)
  exact hv d

/-- The vacua of an identity bordism are the multiples of the unit. -/
theorem vacuum_refl_eq_smul (A : LineObject.OverPoint S) (k : ℕ)
    (hk : Module.rank ℝ (refl A).closedSpinors = k) (d) :
    F.vacuum hS (refl A) k hk d = d (fun _ => 0) • T.one A := by
  obtain rfl : k = 0 :=
    Nat.cast_injective (hk.symm.trans (LineBordism.rank_closedSpinors_refl hS A.1))
  rw [← F.vacuum_refl hS A hk, ← map_smul]
  refine congrArg _ (AlternatingMap.ext fun a => ?_)
  rw [Subsingleton.elim a fun _ => 0]
  exact (mul_one _).symm

/-- Isomorphisms of the values over the point that preserve spinors, vacua and the actions of the
algebras are equal on the algebras. -/
theorem linearEquiv_refl_unique (A : LineObject.OverPoint S)
    {φ χ : (T.obj (refl A)).sections ⊤ ≃ₗ[ℝ] (T'.obj (refl A)).sections ⊤}
    (hφ : φ (T.one A) = T'.one A ∧ (∀ a b, φ ((T.glue (.reflRight (refl A))).app ⊤ a b) =
      (T'.glue (.reflRight (refl A))).app ⊤ (φ a) (φ b)) ∧
        ∀ a, φ (F.spinor hS A a) = F'.spinor hS A a)
    (hs : ∀ a, χ (F.spinor hS A a) = F'.spinor hS A a)
    (hv : ∀ k hk d, χ (F.vacuum hS (refl A) k hk d) = F'.vacuum hS (refl A) k hk d)
    (hm : ∀ a b, χ ((T.glue (.reflRight (refl A))).app ⊤ a b) =
      (T'.glue (.reflRight (refl A))).app ⊤ (χ a) (χ b)) : χ = φ := by
  refine ((F.isCliffordAlgebra hS (.reflRight (refl A)) rfl).existsUnique_linearEquiv
    (F'.isCliffordAlgebra hS (.reflRight (refl A)) rfl)).unique ⟨?_, hm, hs⟩ hφ
  have hk : Module.rank ℝ (refl A).closedSpinors = (0 : ℕ) :=
    LineBordism.rank_closedSpinors_refl hS A.1
  exact (congrArg χ (F.vacuum_refl hS A hk)).symm.trans ((hv 0 hk _).trans
    (F'.vacuum_refl hS A hk))

variable {ψ : ∀ A : LineObject.OverPoint S,
    (T.obj (refl A)).sections ⊤ ≃ₗ[ℝ] (T'.obj (refl A)).sections ⊤}
  (hψ : ∀ A, ψ A (T.one A) = T'.one A ∧ (∀ a b, ψ A ((T.glue (.reflRight (refl A))).app ⊤ a b) =
    (T'.glue (.reflRight (refl A))).app ⊤ (ψ A a) (ψ A b)) ∧
      ∀ a, ψ A (F.spinor hS A a) = F'.spinor hS A a)

include hψ in
/-- The isomorphisms of the algebras extend to all bimodules over the point. -/
theorem exists_linearEquiv : ∃ φ : ∀ {A₀ A₁ : LineObject.OverPoint S} (B : LineBordism.Over A₀ A₁),
      (T.obj B).sections ⊤ ≃ₗ[ℝ] (T'.obj B).sections ⊤,
    (∀ A, φ (refl A) = ψ A) ∧ ∀ {A₀ A₁ : LineObject.OverPoint S} (B : LineBordism.Over A₀ A₁),
      (∀ k hk d, φ B (F.vacuum hS B k hk d) = F'.vacuum hS B k hk d) ∧
        (∀ a x, φ B ((T.glue (.reflRight B)).app ⊤ a x) =
          (T'.glue (.reflRight B)).app ⊤ (ψ A₁ a) (φ B x)) ∧
        ∀ x a, φ B ((T.glue (.reflLeft B)).app ⊤ x a) =
          (T'.glue (.reflLeft B)).app ⊤ (φ B x) (ψ A₀ a) := by
  have h {A₀ A₁ : LineObject.OverPoint S} (B : LineBordism.Over A₀ A₁) :=
    F.existsUnique_linearEquiv_bordism F' hS B (hψ A₀) (hψ A₁)
  refine ⟨fun B => (h B).choose, fun A => ((h (refl A)).choose_spec.2 (ψ A) ⟨fun k hk d => ?_,
    (hψ A).2.1, ?_⟩).symm, fun B => (h B).choose_spec.1⟩
  · rw [F.vacuum_refl_eq_smul, F'.vacuum_refl_eq_smul, map_smul, (hψ A).1]
  · rw [reflLeft_refl]
    exact (hψ A).2.1

/-- Two fermionic twists have the same algebras and bimodules over the point: there is exactly one
family of isomorphisms that preserves spinors, vacua and the actions of the algebras. -/
theorem existsUnique_linearEquiv :
    ∃! φ : ∀ (A₀ A₁ : LineObject.OverPoint S) (B : LineBordism.Over A₀ A₁),
        (T.obj B).sections ⊤ ≃ₗ[ℝ] (T'.obj B).sections ⊤,
      (∀ A a, φ A A (refl A) (F.spinor hS A a) = F'.spinor hS A a) ∧
      (∀ A₀ A₁ (B : LineBordism.Over A₀ A₁) k hk d,
        φ A₀ A₁ B (F.vacuum hS B k hk d) = F'.vacuum hS B k hk d) ∧
      ∀ A₀ A₁ (B : LineBordism.Over A₀ A₁),
        (∀ a x, φ A₀ A₁ B ((T.glue (.reflRight B)).app ⊤ a x) =
          (T'.glue (.reflRight B)).app ⊤ (φ A₁ A₁ (refl A₁) a) (φ A₀ A₁ B x)) ∧
        ∀ x a, φ A₀ A₁ B ((T.glue (.reflLeft B)).app ⊤ x a) =
          (T'.glue (.reflLeft B)).app ⊤ (φ A₀ A₁ B x) (φ A₀ A₀ (refl A₀) a) := by
  have hC A := (F.isCliffordAlgebra hS (.reflRight (refl A)) rfl).existsUnique_linearEquiv
    (F'.isCliffordAlgebra hS (.reflRight (refl A)) rfl)
  obtain ⟨φ, e, hφ⟩ := F.exists_linearEquiv F' hS fun A => (hC A).choose_spec.1
  refine ExistsUnique.intro (fun _ _ => φ) ⟨fun A a => ?_, fun _ _ B => (hφ B).1,
    fun A₀ A₁ B => ?_⟩ fun χ hχ => ?_
  · exact (congrArg (· (F.spinor hS A a)) (e A)).trans ((hC A).choose_spec.1.2.2 a)
  · have h := (hφ B).2
    rw [← e, ← e] at h
    exact h
  · have e' (A : LineObject.OverPoint S) (a) : χ A A (refl A) a = (hC A).choose a :=
      congrArg (· a) (F.linearEquiv_refl_unique F' hS A (φ := (hC A).choose) (χ := χ A A (refl A))
        (hC A).choose_spec.1 (hχ.1 A) (hχ.2.1 A A (refl A)) (hχ.2.2 A A (refl A)).1)
    refine funext fun A₀ => funext fun A₁ => funext fun B =>
      (F.existsUnique_linearEquiv_bordism F' hS B (hC A₀).choose_spec.1
        (hC A₁).choose_spec.1).unique ⟨hχ.2.1 A₀ A₁ B, fun a x => ?_, fun x a => ?_⟩ (hφ B)
    exacts [((hχ.2.2 A₀ A₁ B).1 a x).trans (congrArg (fun b => (T'.glue (.reflRight B)).app ⊤ b
      (χ A₀ A₁ B x)) (e' A₁ a)), ((hχ.2.2 A₀ A₁ B).2 x a).trans (congrArg ((T'.glue
        (.reflLeft B)).app ⊤ (χ A₀ A₁ B x)) (e' A₀ a))]

end Fermion

end Supermanifold

end
