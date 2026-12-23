/-
Labels of a subspace given by an angle on it.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Labelling
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast

/-!
# Labels given by an angle

A path connected subspace has an angle, a map to the circle.  Lifted to the real line along the
paths from a base point and multiplied by a whole number `L`, it gives every path class a height
that a loop shifts by `L` times its winding.  A function of the height that the loops of the
subspace carry along gives a labelling by every part of the subspace on whose heights it is
locally constant.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_height`
* `NormalSurfaces.TorusUniqueness.exists_labelling_of_height`
-/

open Set Function
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped unitInterval Real

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- The end of a lift of a path is the monodromy of its start. -/
theorem monodromy_exp_eq {z z' : Circle} (γ : Path z z') (Γ : C(I, ℝ))
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) (e : Circle.exp ⁻¹' {z}) (h0 : Γ 0 = e.1) :
    (Circle.isCoveringMap_exp.monodromy (qmk γ) e).1 = Γ 1 :=
  (DFunLike.congr_fun ((Circle.isCoveringMap_exp.eq_liftPath_iff'
    (γ_0 := γ.source.trans e.2.symm)).2 ⟨funext hΓ, h0⟩) 1).symm

variable {Y : Type*} [TopologicalSpace Y] (θ : C(Y, Circle)) (L : ℕ)

/-- **The height of a path class.**  It lies over the angle at the end, a loop in front shifts it
by `L` times its winding, and along a path it moves continuously. -/
theorem exists_height (hL : 0 < L) (y₀ : Y) :
    ∃ u : ∀ y : Y, Quotient y₀ y → ℝ,
      (∀ y q, Circle.exp (2 * π / L * u y q) = θ y) ∧
      (∀ y (q : Quotient y₀ y) (a : FundamentalGroup Y y₀), u y (a.toPath.trans q) =
        u y q + L * ((Circle.fundamentalGroupEquiv _ (FundamentalGroup.map θ y₀ a)).toAdd : ℤ)) ∧
      ∀ y z (q : Quotient y₀ y) (η : Path y z), ∃ f : C(I, ℝ), f 0 = u y q ∧
        f 1 = u z (q.trans (qmk η)) ∧ ∀ t, Circle.exp (2 * π / L * f t) = θ (η t) := by
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (θ y₀)
  let cov := Circle.isCoveringMap_exp
  let e₀ : Circle.exp ⁻¹' {θ y₀} := ⟨a₀, ha₀⟩
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hcancel : ∀ r : ℝ, 2 * π / L * (L / (2 * π) * r) = r := fun r => by field_simp
  refine ⟨fun y q => L / (2 * π) * (cov.monodromy (q.map θ) e₀).1, fun y q => ?_,
    fun y q a => ?_, fun y z q η => ?_⟩
  · rw [hcancel]
    exact (cov.monodromy (q.map θ) e₀).2
  · induction q using Path.Homotopic.Quotient.ind with | mk δ => ?_
    obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    let w : Circle.exp ⁻¹' {θ y} → ℝ := fun e => L / (2 * π) * e.1
    show w (cov.monodromy ((Path.Homotopic.Quotient.trans (qmk α) (qmk δ)).map θ) e₀) = _
    rw [Canon.quotient_map_trans, cov.monodromy_trans_apply]
    obtain ⟨A, hA0, hA⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift_from
      (α.map θ.continuous) a₀ ha₀
    obtain ⟨D, hD0, hD⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift_from
      (δ.map θ.continuous) a₀ ha₀
    set k : ℤ := (Circle.fundamentalGroupEquiv _ (FundamentalGroup.map θ y₀
      (FundamentalGroup.fromPath (qmk α)))).toAdd
    have hA1 : A 1 = A 0 + k * (2 * π) :=
      (Circle.fundamentalGroupEquiv_apply_eq_iff (α.map θ.continuous) A hA k).1 rfl
    let D' : C(I, ℝ) := ⟨fun t => D t + k * (2 * π), by fun_prop⟩
    have hend : (cov.monodromy ((qmk α).map θ) e₀).1 = a₀ + k * (2 * π) := by
      rw [← Path.Homotopic.Quotient.mk_map, monodromy_exp_eq _ A hA e₀ hA0, hA1, hA0]
    show L / (2 * π) * (cov.monodromy ((qmk δ).map θ)
      (cov.monodromy ((qmk α).map θ) e₀)).1 =
        L / (2 * π) * (cov.monodromy ((qmk δ).map θ) e₀).1 + L * (k : ℝ)
    rw [← Path.Homotopic.Quotient.mk_map δ, monodromy_exp_eq _ D hD e₀ hD0,
      monodromy_exp_eq _ D' (fun t => (Circle.exp_add _ _).trans (by
        rw [show Circle.exp (k * (2 * π)) = 1 from Circle.exp_int_mul_two_pi k, mul_one, hD]))
        _ (by show D 0 + _ = _; rw [hend, hD0])]
    show L / (2 * π) * (D 1 + k * (2 * π)) = _
    field_simp
  · induction q using Path.Homotopic.Quotient.ind with | mk δ => ?_
    set e : Circle.exp ⁻¹' {θ y} := cov.monodromy ((qmk δ).map θ) e₀
    obtain ⟨E, hE0, hE⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift_from
      (η.map θ.continuous) e.1 e.2
    refine ⟨⟨fun t => L / (2 * π) * E t, by fun_prop⟩, congrArg _ hE0, ?_, fun t => ?_⟩
    · show _ = L / (2 * π) * _
      rw [Canon.quotient_map_trans, cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_map η,
        monodromy_exp_eq _ E hE e hE0]
      rfl
    · show Circle.exp (2 * π / L * (L / (2 * π) * E t)) = _
      rw [hcancel]
      exact hE t

variable {M : Type*} [TopologicalSpace M] {C : Set M} [PathConnectedSpace ↥C] (y₀ : ↥C)
  {V : Type*} [MulAction (FundamentalGroup M (y₀ : M)) V]

/-- **The labelling of a height.**  A function of the path classes of the subspace that its loops
carry along and that is constant along paths in the part `W` is a labelling of `W`. -/
theorem exists_labelling_of_height {W : Set M} (hW : W ⊆ C) (F : ∀ y : ↥C, Quotient y₀ y → V)
    (hF : ∀ y (q : Quotient y₀ y) (a : FundamentalGroup ↥C y₀),
      F y (a.toPath.trans q) = (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, M)) y₀ a)⁻¹ • F y q)
    (hconst : ∀ y z (q : Quotient y₀ y) (η : Path y z), (∀ t, (η t : M) ∈ W) →
      F z (q.trans (qmk η)) = F y q) :
    ∃ Lab : Canon.Labelling (fun (g : FundamentalGroup M (y₀ : M)) (v : V) => g • v) W,
      ∀ (y : ↥C) (hy : (y : M) ∈ W) (q : Quotient y₀ y),
        Lab.toFun y hy (q.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C, M))) = F y q := by
  let ι : C(↥C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let q₀ : ∀ y : ↥C, Quotient y₀ y := fun y => qmk (PathConnectedSpace.somePath y₀ y)
  let lab : ∀ x ∈ W, Quotient (y₀ : M) x → V := fun x hx p =>
    (FundamentalGroup.fromPath (p.trans ((q₀ ⟨x, hW hx⟩).map ι).symm))⁻¹ • F _ (q₀ ⟨x, hW hx⟩)
  -- the label may be computed along any path of the subspace
  have key : ∀ (y : ↥C) (hy : (y : M) ∈ W) (g : FundamentalGroup M (y₀ : M)) (q : Quotient y₀ y),
      lab y hy (g.toPath.trans (q.map ι)) = g⁻¹ • F y q := fun y hy g q => by
    let a : FundamentalGroup ↥C y₀ := FundamentalGroup.fromPath (q.trans (q₀ y).symm)
    have hq : a.toPath.trans (q₀ y) = q := by
      show (q.trans (q₀ y).symm).trans (q₀ y) = q
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have hg : FundamentalGroup.fromPath ((g.toPath.trans (q.map ι)).trans ((q₀ y).map ι).symm) =
        FundamentalGroup.map ι y₀ a * g := by
      show _ = Path.Homotopic.Quotient.trans g.toPath ((q.trans (q₀ y).symm).map ι)
      rw [Path.Homotopic.Quotient.trans_assoc]
      refine congrArg (Path.Homotopic.Quotient.trans g.toPath) ?_
      rw [Canon.quotient_map_trans]
      induction q₀ y using Path.Homotopic.Quotient.ind with | mk δ => ?_
      rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm, Path.map_symm]
    show (FundamentalGroup.fromPath _)⁻¹ • F y (q₀ y) = _
    rw [hg, mul_inv_rev, mul_smul, ← hF, hq]
  have hsplit : ∀ (y : ↥C) (p : Quotient (y₀ : M) y),
      ∃ g : FundamentalGroup M (y₀ : M), g.toPath.trans ((q₀ y).map ι) = p := fun y p =>
    ⟨FundamentalGroup.fromPath (p.trans ((q₀ y).map ι).symm), by
      show (p.trans ((q₀ y).map ι).symm).trans ((q₀ y).map ι) = p
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]⟩
  refine ⟨⟨lab, fun x hx g p => ?_, fun x z hx hz p η hη => ?_⟩, fun y hy q => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y : ↥C, (y : M) = x := ⟨⟨x, hW hx⟩, rfl⟩
    obtain ⟨g', rfl⟩ := hsplit y p
    rw [← Path.Homotopic.Quotient.trans_assoc,
      show g.toPath.trans g'.toPath = (g' * g).toPath from rfl, key y hx, key y hx, mul_inv_rev,
      mul_smul]
  · obtain ⟨y, rfl⟩ : ∃ y : ↥C, (y : M) = x := ⟨⟨x, hW hx⟩, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w : ↥C, (w : M) = z := ⟨⟨z, hW hz⟩, rfl⟩
    obtain ⟨g, rfl⟩ := hsplit y p
    let η' : Path y w := ⟨⟨fun t => ⟨η t, hW (hη t)⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩
    rw [show qmk η = (qmk η').map ι from rfl, Path.Homotopic.Quotient.trans_assoc,
      ← Canon.quotient_map_trans, key w hz, key y hx, hconst y w _ η' hη]
  · have h := key y hy 1 q
    rw [inv_one, one_smul] at h
    rwa [show (1 : FundamentalGroup M (y₀ : M)).toPath = Path.Homotopic.Quotient.refl _ from rfl,
      Path.Homotopic.Quotient.refl_trans] at h

end NormalSurfaces.TorusUniqueness
