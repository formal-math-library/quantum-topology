import Canon.Other.Proofs.Lemmas.FiniteGauge.Bundle
import Canon.Other.Proofs.TQFT.FiniteGauge.Bundle
import Canon.Other.Proofs.Lemmas.FiniteGauge.HomConj
import Canon.Other.Proofs.TQFT.FiniteGauge.HomConj
import Mathlib.Topology.Homotopy.Lifting

/-!
# Monodromy of a principal bundle

A point `e` in the fibre over `x` determines a homomorphism `h : π₁(X, x) → G` by the rule that the
lift of a loop `γ` starting at `e` ends at `e · h γ`. Moving `e` within its fibre conjugates `h`.
-/

universe u v

open MulOpposite

namespace Canon.FiniteGauge.PrincipalBundle

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] {P Q : PrincipalBundle G X}

theorem exists_mem_fiber (P : PrincipalBundle G X) (x : X) : Nonempty (P.proj ⁻¹' {x}) :=
  ⟨⟨_, (P.isQuotientCoveringMap.surjective x).choose_spec⟩⟩

/-- The monodromy transport along a path class. -/
noncomputable abbrev transport (P : PrincipalBundle G X) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : P.proj ⁻¹' {x} → P.proj ⁻¹' {y} :=
  P.isCoveringMap.monodromy γ

/-- The translate of a fibre point by a group element. -/
def fiberSMul (P : PrincipalBundle G X) {x : X} (g : Gᵐᵒᵖ) (e : P.proj ⁻¹' {x}) :
    P.proj ⁻¹' {x} :=
  ⟨g • e.1, (P.proj_smul g e.1).trans e.2⟩

theorem fiberSMul_one {x : X} (e : P.proj ⁻¹' {x}) : P.fiberSMul 1 e = e :=
  Subtype.ext (one_smul _ _)

theorem fiberSMul_mul {x : X} (g h : Gᵐᵒᵖ) (e : P.proj ⁻¹' {x}) :
    P.fiberSMul (g * h) e = P.fiberSMul g (P.fiberSMul h e) :=
  Subtype.ext (mul_smul _ _ _)

theorem fiberSMul_left_injective {x : X} (e : P.proj ⁻¹' {x}) :
    Function.Injective fun g ↦ P.fiberSMul g e := fun _ _ h ↦
  P.isQuotientCoveringMap.isCancelSMul.right_cancel _ _ e.1 (congrArg Subtype.val h)

theorem exists_fiberSMul_eq {x : X} (e e' : P.proj ⁻¹' {x}) : ∃ g, P.fiberSMul g e = e' :=
  ⟨_, Subtype.ext (P.isQuotientCoveringMap.fiberEquivGroup_smul_self e)⟩

theorem transport_fiberSMul {x y : X} (γ : Path.Homotopic.Quotient x y) (g : Gᵐᵒᵖ)
    (e : P.proj ⁻¹' {x}) : P.transport γ (P.fiberSMul g e) = P.fiberSMul g (P.transport γ e) :=
  P.isQuotientCoveringMap.monodromy_toPermFiber

theorem transport_trans {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) (e : P.proj ⁻¹' {x}) :
    P.transport (γ.trans δ) e = P.transport δ (P.transport γ e) :=
  P.isCoveringMap.monodromy_trans_apply γ δ e

theorem transport_refl {x : X} (e : P.proj ⁻¹' {x}) :
    P.transport (Path.Homotopic.Quotient.refl x) e = e :=
  congr_fun P.isCoveringMap.monodromy_refl e

theorem transport_symm {x y : X} (γ : Path.Homotopic.Quotient x y) (e : P.proj ⁻¹' {x}) :
    P.transport γ.symm (P.transport γ e) = e := by
  rw [← transport_trans, Path.Homotopic.Quotient.trans_symm, transport_refl]

/-- The monodromy homomorphism at a point `e` of the fibre over `x`: the lift of `γ` from `e` ends
at `e · monodromyHom P e γ`. -/
noncomputable def monodromyHom (P : PrincipalBundle G X) {x : X} (e : P.proj ⁻¹' {x}) :
    FundamentalGroup X x →* G :=
  (MulEquiv.opOp G).symm.toMonoidHom.comp
    (P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e)

theorem transport_eq_fiberSMul {x : X} (e : P.proj ⁻¹' {x}) (γ : FundamentalGroup X x) :
    P.transport γ e = P.fiberSMul (op (P.monodromyHom e γ)) e :=
  Subtype.ext (P.isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul).symm

theorem monodromyHom_eq_iff {x : X} (e : P.proj ⁻¹' {x}) (γ : FundamentalGroup X x) (g : G) :
    P.monodromyHom e γ = g ↔ P.transport γ e = P.fiberSMul (op g) e := by
  rw [transport_eq_fiberSMul e γ]
  exact ⟨fun h ↦ by rw [h], fun h ↦ op_injective (P.fiberSMul_left_injective e h)⟩

theorem monodromyHom_fiberSMul {x : X} (e : P.proj ⁻¹' {x}) (g : G) (γ : FundamentalGroup X x) :
    P.monodromyHom (P.fiberSMul (op g) e) γ = g⁻¹ * P.monodromyHom e γ * g := by
  rw [monodromyHom_eq_iff, transport_fiberSMul, transport_eq_fiberSMul, ← fiberSMul_mul,
    ← fiberSMul_mul]
  simp [← op_mul, mul_assoc]

theorem isConjHom_monodromyHom {x : X} (e e' : P.proj ⁻¹' {x}) :
    IsConjHom (P.monodromyHom e) (P.monodromyHom e') := by
  obtain ⟨g, rfl⟩ := P.exists_fiberSMul_eq e e'
  exact ⟨g.unop⁻¹, fun γ ↦ by simpa using monodromyHom_fiberSMul e g.unop γ⟩

namespace Iso

/-- The restriction of an isomorphism to a fibre. -/
def mapFiber (φ : Iso P Q) {x : X} (e : P.proj ⁻¹' {x}) : Q.proj ⁻¹' {x} :=
  ⟨φ e.1, (φ.proj_apply e.1).trans e.2⟩

theorem mapFiber_fiberSMul (φ : Iso P Q) {x : X} (g : Gᵐᵒᵖ) (e : P.proj ⁻¹' {x}) :
    φ.mapFiber (P.fiberSMul g e) = Q.fiberSMul g (φ.mapFiber e) :=
  Subtype.ext (φ.map_smul g e.1)

theorem mapFiber_transport (φ : Iso P Q) {x y : X} (γ : Path.Homotopic.Quotient x y)
    (e : P.proj ⁻¹' {x}) : φ.mapFiber (P.transport γ e) = Q.transport γ (φ.mapFiber e) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  apply Subtype.ext
  have key := (Q.isCoveringMap.eq_liftPath_iff' (γ := γ.toContinuousMap) (e := φ e.1)
    (γ_0 := γ.source.trans ((φ.proj_apply e.1).trans e.2).symm)
    (Γ := (ContinuousMap.mk φ φ.toHomeomorph.continuous).comp
      (P.isCoveringMap.liftPath γ e.1 (γ.source.trans e.2.symm)))).mpr
    ⟨funext fun t ↦ (φ.proj_apply _).trans
      (congr_fun (P.isCoveringMap.liftPath_lifts _ _ _) t),
      by simp [P.isCoveringMap.liftPath_zero]⟩
  exact DFunLike.congr_fun key 1

theorem monodromyHom_mapFiber (φ : Iso P Q) {x : X} (e : P.proj ⁻¹' {x}) :
    Q.monodromyHom (φ.mapFiber e) = P.monodromyHom e := by
  ext γ
  rw [monodromyHom_eq_iff, ← mapFiber_fiberSMul, ← transport_eq_fiberSMul, mapFiber_transport]

/-- Over a path connected base, an isomorphism is determined by one value. -/
theorem eq_of_mapFiber_eq [PathConnectedSpace X] {φ ψ : Iso P Q} {x : X} (e : P.proj ⁻¹' {x})
    (h : φ.mapFiber e = ψ.mapFiber e) : φ = ψ := by
  refine Iso.ext fun p ↦ ?_
  let γ : Path.Homotopic.Quotient x (P.proj p) :=
    .mk (PathConnectedSpace.somePath x (P.proj p))
  obtain ⟨g, hg⟩ := P.exists_fiberSMul_eq (P.transport γ e) ⟨p, rfl⟩
  have := congrArg (fun f ↦ Q.fiberSMul g (Q.transport γ f)) h
  simp only [← mapFiber_transport, ← mapFiber_fiberSMul, hg] at this
  exact congrArg Subtype.val this

end Iso

end Canon.FiniteGauge.PrincipalBundle
