import Canon.Lemmas.Alexander.TorusBundleSpace
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.TorusBundle.TorusProj
import Canon.Manifold3.TorusBundle

/-!
# A torus bundle as a quotient of space and as a mapping torus

The torus bundle `Alexander.TorusBundle.Space` is the quotient of `ℝ² × ℝ` by the lattice and by
`(x, s) ↦ (A x, s + 1)`, where `A` is the matrix with rows `(0, -1)` and `(1, 1)`.  The torus
bundle `Manifold3.TorusBundle B` of a matrix `B` of `SL(2, ℤ)` is the quotient of `T² × ℝ` in
which `(x, t + 1)` is identified with `(B x, t)`.  The first is the second for `B = A⁻¹`: the
class of `(x, s)` goes to the class of the point `(exp (2πix₀), exp (2πix₁))` at height `s`.

## Main results

* `SharedLemmasB.TorusBundleSpace.exists_homeomorph`: the homeomorphism.
-/

open Alexander.TorusBundle Manifold3 Matrix Real Topology
open _root_.TorusBundle (torusProj torusProj_eq_iff isOpenQuotientMap_torusProj)

noncomputable section

namespace SharedLemmasB.TorusBundleSpace

/-- The monodromy of `Alexander.TorusBundle.Space` as an element of `SL(2, ℤ)`. -/
def monodromySL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The projection onto the torus carries the monodromy of the plane to that of the torus. -/
theorem torusProj_realMonodromy_one (x : Fin 2 → ℝ) :
    torusProj (realMonodromy 1 *ᵥ x) = torusAutomorphism monodromySL (torusProj x) := by
  have h : realMonodromy 1 *ᵥ x = ![-x 1, x 0 + x 1] := by
    funext i
    fin_cases i <;> simp [realMonodromy, monodromy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h]
  change _ = Torus.linMap 0 (-1) 1 1 (torusProj x)
  simp [torusProj, Torus.linMap, mul_add, Circle.exp_add, Circle.exp_neg]

/-- The projection onto the torus carries the powers of the monodromy of the plane to those of the
monodromy of the torus. -/
theorem torusProj_realMonodromy (n : ℤ) (x : Fin 2 → ℝ) :
    torusProj (realMonodromy n *ᵥ x) =
      ((torusAutomorphism monodromySL).toHomeomorph ^ n) (torusProj x) := by
  induction n with
  | zero => rw [realMonodromy_zero, one_mulVec, zpow_zero, Homeomorph.one_apply]
  | succ n ih =>
    rw [add_comm, realMonodromy_add, ← mulVec_mulVec, torusProj_realMonodromy_one, ih, zpow_add,
      zpow_one]
    rfl
  | pred n ih =>
    apply (torusAutomorphism monodromySL).injective
    refine (torusProj_realMonodromy_one _).symm.trans ?_
    rw [mulVec_mulVec, ← realMonodromy_add, add_sub_cancel, ih]
    conv_lhs => rw [← add_sub_cancel 1 (-(n : ℤ)), zpow_add, zpow_one]
    rfl

/-- Two points of `ℝ² × ℝ` have the same class in the quotient by the deck transformations exactly
when their images have the same class in the mapping torus. -/
theorem proj_eq_iff (p p' : (Fin 2 → ℝ) × ℝ) : proj p = proj p' ↔
    MappingTorusB.mk (torusAutomorphism monodromySL).toHomeomorph (torusProj p.1, p.2) =
      MappingTorusB.mk (torusAutomorphism monodromySL).toHomeomorph (torusProj p'.1, p'.2) := by
  rw [isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit, eq_comm (a := MappingTorusB.mk _ _),
    MappingTorusB.mk_eq_mk_iff]
  simp only [Prod.mk.injEq, ← torusProj_realMonodromy, torusProj_eq_iff]
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨γ.right.toAdd, ⟨Lattice.vec γ.left.toAdd, rfl⟩, rfl⟩
  · rintro ⟨n, ⟨v, hv⟩, hn⟩
    exact ⟨⟨Multiplicative.ofAdd (Lattice.vec.symm v), Multiplicative.ofAdd n⟩,
      Prod.ext hv.symm hn.symm⟩

/-- **The two torus bundles are homeomorphic**, by the projection of the plane onto the torus at
every height. -/
theorem exists_homeomorph : ∃ e : Space ≃ₜ TorusBundle monodromySL⁻¹, ∀ (x : Fin 2 → ℝ) (s : ℝ),
    e (proj (x, s)) =
      MappingTorusB.mk (torusAutomorphism monodromySL⁻¹⁻¹).toHomeomorph
        ((Circle.exp (2 * π * x 0), Circle.exp (2 * π * x 1)), s) := by
  have hg := (MappingTorusB.isQuotientMap_mk (torusAutomorphism monodromySL⁻¹⁻¹).toHomeomorph).comp
    (isOpenQuotientMap_torusProj.prodMap .id).isQuotientMap
  have hk : ∀ A, A = monodromySL → ∀ p p', proj p = proj p' ↔
      MappingTorusB.mk (torusAutomorphism A).toHomeomorph (torusProj p.1, p.2) =
        MappingTorusB.mk (torusAutomorphism A).toHomeomorph (torusProj p'.1, p'.2) := by
    rintro _ rfl
    exact proj_eq_iff
  exact ⟨isQuotientCoveringMap_proj.toIsQuotientMap.homeomorphOfKerEq hg (hk _ (inv_inv _)),
    fun x s => IsQuotientMap.homeomorphOfKerEq_apply _ _ _ (x, s)⟩

end SharedLemmasB.TorusBundleSpace
