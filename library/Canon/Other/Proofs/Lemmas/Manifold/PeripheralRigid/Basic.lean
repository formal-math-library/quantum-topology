import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Path

/-!
# Peripherally rigid sides

Two spaces with given boundaries have the same peripheral path structure along a map of the
boundaries when their classes of paths between boundary points correspond, composition and
boundary paths included. This is the base-point free form of an isomorphism of fundamental groups
that respects the peripheral structure. A side is peripherally rigid for a manifold when every
proper side of that manifold with the same structure is carried onto it by a homeomorphism that
extends the one of the edges and induces the correspondence of the classes.

## Main definitions

* `Canon.BoundaryPathIso`
* `Canon.Chartwise.IsPeripherallyRigid`

## Main results

* `Canon.Chartwise.IsPeripherallyRigid.of_homeomorph`
* `Canon.quotientHomeomorphEquiv_of_homotopy`: homotopic homeomorphisms carry classes to classes
  conjugated by the tracks.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

section

variable {A M A' M' A'' M'' : Type*} [TopologicalSpace A] [TopologicalSpace M]
  [TopologicalSpace A'] [TopologicalSpace M'] [TopologicalSpace A''] [TopologicalSpace M'']

/-- The classes of paths in `M` between points of `A` correspond to those in `M'` between their
images, composition and paths in `A` included. -/
structure BoundaryPathIso (i : C(A, M)) (i' : C(A', M')) (b : C(A, A')) where
  /-- The correspondence of the classes. -/
  toEquiv : ∀ x y, Quotient (i x) (i y) ≃ Quotient (i' (b x)) (i' (b y))
  map_trans : ∀ x y z (γ : Quotient (i x) (i y)) (δ : Quotient (i y) (i z)),
    toEquiv x z (γ.trans δ) = (toEquiv x y γ).trans (toEquiv y z δ)
  map_boundary : ∀ x y (α : Quotient x y), toEquiv x y (α.map i) = (α.map b).map i'

/-- A homeomorphism carries classes of paths to classes of paths between given points. -/
def quotientHomeomorphEquiv (Φ : M ≃ₜ M') {x y : M} {x' y' : M'} (hx : Φ x = x')
    (hy : Φ y = y') : Quotient x y ≃ Quotient x' y' where
  toFun γ := (γ.map (Φ : C(M, M'))).cast hx.symm hy.symm
  invFun δ := (δ.map (Φ.symm : C(M', M))).cast (by simp [← hx]) (by simp [← hy])
  left_inv γ := by
    induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => Φ.symm_apply_apply (a t)))
  right_inv δ := by
    induction δ using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => Φ.apply_symm_apply (a t)))

/-- The class of a path goes to that of any path that runs through the images of its points. -/
theorem quotientHomeomorphEquiv_mk (Φ : M ≃ₜ M') {x y : M} {x' y' : M'} (hx : Φ x = x')
    (hy : Φ y = y') (p : Path x y) {q : Path x' y'} (h : ∀ t, q t = Φ (p t)) :
    quotientHomeomorphEquiv Φ hx hy (.mk p) = .mk q :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (h t).symm))

/-- A homeomorphism carries composites to composites. -/
theorem quotientHomeomorphEquiv_trans (Φ : M ≃ₜ M') {x y z : M} {x' y' z' : M'} (hx : Φ x = x')
    (hy : Φ y = y') (hz : Φ z = z') (γ : Quotient x y) (δ : Quotient y z) :
    quotientHomeomorphEquiv Φ hx hz (γ.trans δ) =
      (quotientHomeomorphEquiv Φ hx hy γ).trans (quotientHomeomorphEquiv Φ hy hz δ) := by
  subst hx hy hz
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk c => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans a c Φ.continuous)

/-- A homeomorphism carries reversed classes to reversed classes. -/
theorem quotientHomeomorphEquiv_symm (Φ : M ≃ₜ M') {x y : M} {x' y' : M'} (hx : Φ x = x')
    (hy : Φ y = y') (γ : Quotient x y) :
    quotientHomeomorphEquiv Φ hy hx γ.symm = (quotientHomeomorphEquiv Φ hx hy γ).symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))

/-- Homotopic homeomorphisms carry classes to classes conjugated by the tracks. -/
theorem quotientHomeomorphEquiv_of_homotopy {Φ Ψ : M ≃ₜ M'}
    (P : ContinuousMap.Homotopy (Φ : C(M, M')) (Ψ : C(M, M'))) {x y : M} {x' y' x₁ y₁ : M'}
    (hx : Φ x = x') (hy : Φ y = y') (hx₁ : Ψ x = x₁) (hy₁ : Ψ y = y₁) (γ : Quotient x y) :
    quotientHomeomorphEquiv Ψ hx₁ hy₁ γ =
      (Path.Homotopic.Quotient.mk ((P.evalAt x).cast hx.symm hx₁.symm)).symm.trans
        ((quotientHomeomorphEquiv Φ hx hy γ).trans
          (.mk ((P.evalAt y).cast hy.symm hy₁.symm))) := by
  subst hx hy hx₁ hy₁
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  have e := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt P a)
  simp only [Path.Homotopic.Quotient.mk_trans] at e
  show Path.Homotopic.Quotient.mk (a.map Ψ.continuous) =
    (Path.Homotopic.Quotient.mk (P.evalAt x)).symm.trans
      ((Path.Homotopic.Quotient.mk (a.map Φ.continuous)).trans
        (.mk (P.evalAt y)))
  rw [e, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Trivial classes correspond. -/
theorem BoundaryPathIso.map_refl {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')}
    (Θ : BoundaryPathIso i i' b) (u : A) :
    Θ.toEquiv u u (.refl (i u)) = .refl (i' (b u)) := by
  refine (congrArg (Θ.toEquiv u u) ?_).trans ((Θ.map_boundary u u (.refl u)).trans ?_) <;>
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))

/-- Reversed classes correspond. -/
theorem BoundaryPathIso.map_symm {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')}
    (Θ : BoundaryPathIso i i' b) {x y : A} (γ : Quotient (i x) (i y)) :
    Θ.toEquiv y x γ.symm = (Θ.toEquiv x y γ).symm := by
  have h := (Θ.map_trans x y x γ γ.symm).symm
  rw [Path.Homotopic.Quotient.trans_symm, Θ.map_refl] at h
  have := congrArg (fun r => (Θ.toEquiv x y γ).symm.trans r) h
  simpa [← Path.Homotopic.Quotient.trans_assoc] using this

/-- The structure followed by a homeomorphism of pairs. -/
def BoundaryPathIso.compHomeomorph {i : C(A, M)} {i' : C(A', M')} {i'' : C(A'', M'')}
    {b : C(A, A')} (Θ : BoundaryPathIso i i' b) (Φ : M' ≃ₜ M'') (b' : C(A', A''))
    (h : ∀ x, Φ (i' x) = i'' (b' x)) : BoundaryPathIso i i'' (b'.comp b) where
  toEquiv x y := (Θ.toEquiv x y).trans (quotientHomeomorphEquiv Φ (h _) (h _))
  map_trans x y z γ δ := by
    show ((Θ.toEquiv x z (γ.trans δ)).map (Φ : C(M', M''))).cast (h _).symm (h _).symm =
      (((Θ.toEquiv x y γ).map (Φ : C(M', M''))).cast (h _).symm (h _).symm).trans
        (((Θ.toEquiv y z δ).map (Φ : C(M', M''))).cast (h _).symm (h _).symm)
    rw [Θ.map_trans]
    generalize Θ.toEquiv x y γ = γ'
    generalize Θ.toEquiv y z δ = δ'
    induction γ' using Path.Homotopic.Quotient.ind with | mk c => ?_
    induction δ' using Path.Homotopic.Quotient.ind with | mk d => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans, quotient_cast_trans _ _ _ (h _).symm]
    rfl
  map_boundary x y α := by
    show ((Θ.toEquiv x y (α.map i)).map (Φ : C(M', M''))).cast (h _).symm (h _).symm = _
    rw [Θ.map_boundary]
    induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h (b (a t))))

/-- The structure preceded by a homeomorphism of pairs. -/
def BoundaryPathIso.precompHomeomorph {i : C(A, M)} {i' : C(A', M')} {i'' : C(A'', M'')}
    {b : C(A, A')} (Θ : BoundaryPathIso i i' b) (Φ : M'' ≃ₜ M) (r : C(A'', A))
    (h : ∀ x, Φ (i'' x) = i (r x)) : BoundaryPathIso i'' i' (b.comp r) where
  toEquiv x y := (quotientHomeomorphEquiv Φ (h x) (h y)).trans (Θ.toEquiv (r x) (r y))
  map_trans x y z γ δ := by
    show Θ.toEquiv (r x) (r z) (((γ.trans δ).map (Φ : C(M'', M))).cast (h _).symm (h _).symm) =
      (Θ.toEquiv (r x) (r y) ((γ.map (Φ : C(M'', M))).cast (h _).symm (h _).symm)).trans
        (Θ.toEquiv (r y) (r z) ((δ.map (Φ : C(M'', M))).cast (h _).symm (h _).symm))
    rw [← Θ.map_trans]
    induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans, quotient_cast_trans _ _ _ (h _).symm]
    rfl
  map_boundary x y α := by
    show Θ.toEquiv (r x) (r y) (((α.map i'').map (Φ : C(M'', M))).cast (h _).symm (h _).symm) = _
    induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
    refine (congrArg (Θ.toEquiv (r x) (r y)) ?_).trans
      (Θ.map_boundary (r x) (r y) (Path.Homotopic.Quotient.mk (a.map r.continuous)))
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => h (a t)))

end

namespace Chartwise

section

variable {N : Type*} [TopologicalSpace N]

/-- The edge of a side in the side. -/
def edgeIncl (h : N → ℝ) : C({x // h x = 0}, {x // 0 ≤ h x}) :=
  ⟨fun x => ⟨x.1, x.2.ge⟩, by fun_prop⟩

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- For every proper compact side of `M` in which spheres bound balls, a correspondence of its
paths between edge points with those of `h'` along a homeomorphism of the edges is induced by a
homeomorphism onto the side of `h'` that extends that of the edges. A side that is all of `M` has
no edge, so is left out. -/
def IsPeripherallyRigid (h' : N → ℝ) : Prop :=
  ∀ h : M → ℝ, IsCompactSide h → SpheresBoundBalls {x | 0 < h x} → {x | 0 ≤ h x} ≠ univ →
    ∀ (b : {x // h x = 0} ≃ₜ {x // h' x = 0})
      (Θ : BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _))),
        ∃ (H : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h' x})
          (hH : ∀ x, H (edgeIncl h x) = edgeIncl h' (b x)),
          ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv H (hH x) (hH y) γ

variable {M}

/-- A homeomorphism of sides carrying edge to edge carries rigidity. -/
theorem IsPeripherallyRigid.of_homeomorph {h' k : N → ℝ} (hk : IsPeripherallyRigid M k)
    (Φ : {x // 0 ≤ h' x} ≃ₜ {x // 0 ≤ k x}) (hΦ : ∀ x, k (Φ x) = 0 ↔ h' x = 0) :
    IsPeripherallyRigid M h' := by
  intro h hh hb hne b Θ
  have h₁ : ∀ y : {x // k x = 0}, h' (Φ.symm (edgeIncl k y)).1 = 0 := fun y =>
    (hΦ _).1 (by rw [Φ.apply_symm_apply]; exact y.2)
  let e : {x // h' x = 0} ≃ₜ {x // k x = 0} :=
    { toFun := fun x => ⟨Φ (edgeIncl h' x), (hΦ _).2 x.2⟩
      invFun := fun y => ⟨Φ.symm (edgeIncl k y), h₁ y⟩
      left_inv := fun x => Subtype.ext ((congrArg (fun w => (Φ.symm w).1)
        (Subtype.ext rfl)).trans (congrArg Subtype.val (Φ.symm_apply_apply (edgeIncl h' x))))
      right_inv := fun y => Subtype.ext ((congrArg (fun w => (Φ w).1)
        (Subtype.ext rfl)).trans (congrArg Subtype.val (Φ.apply_symm_apply (edgeIncl k y))))
      continuous_toFun :=
        (continuous_subtype_val.comp (Φ.continuous.comp (edgeIncl h').continuous)).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp
          (Φ.symm.continuous.comp (edgeIncl k).continuous)).subtype_mk _ }
  obtain ⟨H, hH, hHΘ⟩ := hk h hh hb hne (b.trans e)
    (Θ.compHomeomorph (i'' := edgeIncl k) Φ
      (e : C({x // h' x = 0}, {x // k x = 0})) fun x => Subtype.ext rfl)
  refine ⟨H.trans Φ.symm, fun x => Φ.injective ((Φ.apply_symm_apply _).trans (hH x)),
    fun x y γ => ?_⟩
  refine (quotientHomeomorphEquiv Φ (x' := edgeIncl k (e (b x))) (y' := edgeIncl k (e (b y)))
    (Subtype.ext rfl) (Subtype.ext rfl)).injective ((hHΘ x y γ).trans ?_)
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact congrArg Path.Homotopic.Quotient.mk
    (Path.ext (funext fun t => (Φ.apply_symm_apply (H (p t))).symm))

end

end Chartwise

end Canon
