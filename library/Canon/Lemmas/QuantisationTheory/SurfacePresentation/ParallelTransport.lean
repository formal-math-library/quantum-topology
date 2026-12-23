/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Basic

/-!
# Parallel transport of the flat connections of a surface

Let the loops of a space be those of a surface with boundary circles. The flat connections
`KTheory.ConjugationTwisting.SurfaceConnection` are then the parallel transports along the paths
between the base points of the outgoing circles.

## Main definitions

* `QuantisationTheory.SurfacePresentation.transportAlong`: the parallel transport.

## Main results

* `transportAlong_trans`, `transportAlong_smul`: parallel transport is multiplicative, and gauge
  transformations act at the ends of a path.
* `existsUnique_transportAlong`: every parallel transport is that of one flat connection.
* `exists_leftInverse_transportAlong`: the topology is that of pointwise convergence.
-/

noncomputable section

namespace QuantisationTheory.SurfacePresentation

open KTheory KTheory.ConjugationTwisting
open FreeGroup (of lift lift_apply_of)
open FundamentalGroup (Concat fromPath)
open Path.Homotopic (Quotient)

variable {G : Type*} [Group G] {g p m : ℕ} {X : Type*} [TopologicalSpace X]

/-- The class of a loop as an element of the group in which the first loop comes first. -/
def loopClass {x : X} (α : Quotient x x) : Concat X x :=
  MulOpposite.op (fromPath α)

theorem loopClass_trans {x : X} (α β : Quotient x x) :
    loopClass (α.trans β) = loopClass α * loopClass β :=
  rfl

theorem loopClass_symm {x : X} (α : Quotient x x) : loopClass α.symm = (loopClass α)⁻¹ :=
  rfl

theorem exists_loopClass {x : X} (w : Concat X x) : ∃ α : Quotient x x, loopClass α = w :=
  ⟨FundamentalGroup.toPath w.unop, rfl⟩

theorem trans_symm_cancel {a b c : X} (α : Quotient a b) (β : Quotient a c) :
    α.trans (α.symm.trans β) = β := by
  rw [← Quotient.trans_assoc, Quotient.trans_symm, Quotient.refl_trans]

theorem symm_trans_cancel {a b c : X} (α : Quotient a b) (β : Quotient b c) :
    α.symm.trans (α.trans β) = β := by
  rw [← Quotient.trans_assoc, Quotient.symm_trans, Quotient.refl_trans]

theorem symm_trans_eq {a b c : X} (α : Quotient a b) (β : Quotient b c) :
    (α.trans β).symm = β.symm.trans α.symm := by
  obtain ⟨α, rfl⟩ := Quotient.mk_surjective α
  obtain ⟨β, rfl⟩ := Quotient.mk_surjective β
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm α β)

theorem symm_symm_eq {a b : X} (α : Quotient a b) : α.symm.symm = α := by
  obtain ⟨α, rfl⟩ := Quotient.mk_surjective α
  exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm α)

variable {x₀ : X} {y : Fin (m + 1) → X} (e : Loops g p m ≃* Concat X x₀)
  (d : ∀ k, Quotient x₀ (y k))

/-- The **parallel transport** of a flat connection along a path between two base points of a
surface whose loops at the first base point are identified with `Loops g p m` by `e`, with paths
`d k` to the others. -/
def transportAlong {k l : Fin (m + 1)} (α : Quotient (y k) (y l)) (x : SurfaceConnection G g p m) :
    G :=
  (outPath x k)⁻¹ * loopHom x (e.symm (loopClass ((d k).trans (α.trans (d l).symm)))) *
    outPath x l

variable {e d}

theorem transportAlong_trans {k l n : Fin (m + 1)} (α : Quotient (y k) (y l))
    (β : Quotient (y l) (y n)) (x : SurfaceConnection G g p m) :
    transportAlong e d (α.trans β) x = transportAlong e d α x * transportAlong e d β x := by
  have h : (d k).trans ((α.trans β).trans (d n).symm) =
      ((d k).trans (α.trans (d l).symm)).trans ((d l).trans (β.trans (d n).symm)) := by
    simp only [Quotient.trans_assoc, symm_trans_cancel]
  rw [transportAlong, h, loopClass_trans, map_mul, map_mul, transportAlong, transportAlong]
  group

theorem transportAlong_smul {k l : Fin (m + 1)} (α : Quotient (y k) (y l))
    (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) :
    transportAlong e d α (u • x) = u k * transportAlong e d α x * (u l)⁻¹ := by
  rw [transportAlong, transportAlong, outPath_smul, outPath_smul, loopHom_smul]
  group

/-- The outgoing circles. -/
theorem transportAlong_outLoop {ℓ : ∀ k, Quotient (y k) (y k)}
    (hℓ : ∀ k, e (outLoop k) = loopClass ((d k).trans ((ℓ k).trans (d k).symm))) (k : Fin (m + 1))
    (x : SurfaceConnection G g p m) : transportAlong e d (ℓ k) x = outHolonomy x k := by
  rw [transportAlong, ← hℓ, e.symm_apply_apply, loopHom_outLoop]
  group

/-- A loop at the base point. -/
theorem transportAlong_loop (w : Quotient x₀ x₀) (x : SurfaceConnection G g p m) :
    transportAlong e d ((d 0).symm.trans (w.trans (d 0))) x =
      loopHom x (e.symm (loopClass w)) := by
  rw [transportAlong, outPath_zero, inv_one, one_mul, mul_one]
  congr 3
  simp only [Quotient.trans_assoc, trans_symm_cancel, Quotient.trans_symm, Quotient.trans_refl]

/-- A path from the first circle. -/
theorem transportAlong_path (k : Fin (m + 1)) (x : SurfaceConnection G g p m) :
    transportAlong e d ((d 0).symm.trans (d k)) x = outPath x k := by
  rw [transportAlong, outPath_zero, inv_one, one_mul]
  have : (d 0).trans (((d 0).symm.trans (d k)).trans (d k).symm) = .refl x₀ := by
    simp only [Quotient.trans_assoc, trans_symm_cancel, Quotient.trans_symm]
  rw [this]
  change loopHom x (e.symm 1) * _ = _
  rw [map_one, map_one, one_mul]

/-- **Flat connections are parallel transports.** -/
theorem existsUnique_transportAlong {ℓ : ∀ k, Quotient (y k) (y k)}
    (hℓ : ∀ k, e (outLoop k) = loopClass ((d k).trans ((ℓ k).trans (d k).symm)))
    (F : ∀ {k l}, Quotient (y k) (y l) → G)
    (hF : ∀ {k l n} (α : Quotient (y k) (y l)) (β : Quotient (y l) (y n)),
      F (α.trans β) = F α * F β) :
    ∃! x : SurfaceConnection G g p m, ∀ {k l} (α : Quotient (y k) (y l)),
      transportAlong e d α x = F α := by
  have hF1 : ∀ k, F (.refl (y k)) = 1 := fun k => by
    have h := hF (.refl (y k)) (.refl (y k))
    rw [Quotient.refl_trans] at h
    exact (mul_eq_left.1 h.symm)
  have hFi : ∀ {k l} (α : Quotient (y k) (y l)), F α.symm = (F α)⁻¹ := fun {k l} α =>
    eq_inv_of_mul_eq_one_left (by rw [← hF, Quotient.symm_trans, hF1])
  let φ : Concat X x₀ →* G := MonoidHom.mk'
    (fun w => F ((d 0).symm.trans ((FundamentalGroup.toPath w.unop).trans (d 0)))) fun v w => by
      rw [← hF, show FundamentalGroup.toPath (v * w).unop =
        (FundamentalGroup.toPath v.unop).trans (FundamentalGroup.toPath w.unop) from rfl]
      simp only [Quotient.trans_assoc, trans_symm_cancel]
  let x : SurfaceConnection G g p m := (Sum.elim (fun h => φ (e (of (.inl h))))
    (Sum.elim (fun j => φ (e (of (.inr (.inl j))))) fun k => F ((d 0).symm.trans (d k.succ))),
    fun k => F (ℓ k.succ))
  have hp : ∀ k, outPath x k = F ((d 0).symm.trans (d k)) := fun k => by
    induction k using Fin.cases with
    | zero => rw [outPath_zero, Quotient.symm_trans, hF1]
    | succ k => rfl
  have hx : loopHom x = φ.comp e.toMonoidHom := FreeGroup.ext_hom _ _ fun s => by
    rcases s with h | j | k
    · exact loopHom_inl x h
    · exact loopHom_inLoop x j
    · refine (loopHom_outLoop x k.succ).trans ?_
      change _ = φ (e (outLoop k.succ))
      rw [hℓ, hp]
      change F _ * F (ℓ k.succ) * (F _)⁻¹ = F _
      rw [← hFi, ← hF, ← hF, show FundamentalGroup.toPath (loopClass ((d k.succ).trans
        ((ℓ k.succ).trans (d k.succ).symm))).unop = (d k.succ).trans ((ℓ k.succ).trans
          (d k.succ).symm) from rfl]
      simp only [Quotient.trans_assoc, symm_trans_eq, symm_symm_eq]
  have h1 : ∀ {k l} (α : Quotient (y k) (y l)), transportAlong e d α x = F α := fun {k l} α => by
    rw [transportAlong, hx, hp, hp]
    change (F _)⁻¹ * φ (e (e.symm _)) * F _ = _
    rw [e.apply_symm_apply]
    change (F _)⁻¹ * F _ * F _ = _
    rw [← hFi, ← hF, ← hF, show FundamentalGroup.toPath (loopClass ((d k).trans
      (α.trans (d l).symm))).unop = (d k).trans (α.trans (d l).symm) from rfl]
    simp only [Quotient.trans_assoc, symm_trans_eq, symm_symm_eq, symm_trans_cancel,
      trans_symm_cancel, Quotient.symm_trans, Quotient.trans_refl]
  refine ⟨x, h1, fun x' hx' => ?_⟩
  have h2 : ∀ w, loopHom x' w = loopHom x w := fun w => by
    obtain ⟨α, hα⟩ := exists_loopClass (e w)
    rw [← e.symm_apply_apply w, ← hα, ← transportAlong_loop (d := d),
      ← transportAlong_loop (d := d), hx', h1]
  refine connection_ext (fun h => ?_) (fun j => ?_) (fun k => ?_) fun k => ?_
  · rw [← loopHom_inl, h2, loopHom_inl]
  · rw [← loopHom_inLoop, h2, loopHom_inLoop]
  · rw [← transportAlong_path (e := e) (d := d), hx', hp]
  · rw [← outHolonomy_succ, ← transportAlong_outLoop hℓ, hx']
    rfl

variable [TopologicalSpace G]

theorem continuous_transportAlong [IsTopologicalGroup G] {k l : Fin (m + 1)}
    (α : Quotient (y k) (y l)) : Continuous (transportAlong (G := G) e d α) := by
  have hp : ∀ i, Continuous fun x : SurfaceConnection G g p m => outPath x i := by
    intro i
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ k =>
      exact (continuous_apply (Sum.inr (Sum.inr k) : SurfaceSlot g p m)).comp continuous_fst
  exact ((hp k).inv.mul (PathChange.continuous_loopHom _)).mul (hp l)

/-- The topology of the flat connections is that of pointwise convergence of the parallel
transports, from which a connection can be found continuously. -/
theorem exists_leftInverse_transportAlong {ℓ : ∀ k, Quotient (y k) (y k)}
    (hℓ : ∀ k, e (outLoop k) = loopClass ((d k).trans ((ℓ k).trans (d k).symm))) :
    ∃ f : ((Σ k l, Quotient (y k) (y l)) → G) → SurfaceConnection G g p m, Continuous f ∧
      ∀ x, f (fun α => transportAlong e d α.2.2 x) = x := by
  choose a ha using fun s => exists_loopClass (e (of s))
  refine ⟨fun P => (Sum.elim (fun h => P ⟨0, 0, (d 0).symm.trans ((a (.inl h)).trans (d 0))⟩)
    (Sum.elim (fun j => P ⟨0, 0, (d 0).symm.trans ((a (.inr (.inl j))).trans (d 0))⟩)
      fun k => P ⟨0, k.succ, (d 0).symm.trans (d k.succ)⟩), fun k => P ⟨k.succ, k.succ, ℓ k.succ⟩),
    ?_, fun x => connection_ext (fun h => ?_) (fun j => ?_) (fun k => ?_) fun k => ?_⟩
  · refine (continuous_pi fun s => ?_).prodMk (continuous_pi fun k => continuous_apply _)
    rcases s with h | j | k <;> exact continuous_apply _
  · exact (transportAlong_loop _ x).trans (by rw [ha, e.symm_apply_apply, loopHom_inl])
  · exact (transportAlong_loop _ x).trans (by rw [ha, e.symm_apply_apply, loopHom_inLoop])
  · induction k using Fin.cases with
    | zero => rfl
    | succ k => exact transportAlong_path k.succ x
  · exact transportAlong_outLoop hℓ k.succ x

end QuantisationTheory.SurfacePresentation
