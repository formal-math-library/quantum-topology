import Canon.Lemmas.Braid.SphereOrbifoldTwists
import Canon.Lemmas.Links3.Proofs.Surface.SphereOrbifold
import Canon.Published3.Braid.SphereHalfTwist

/-!
# The half twists of the sphere with six cone points of order two

The proofs on braid groups of the sphere number the six cone points periodically and have a half
twist of each of the six pairs of neighbours. These are the official half twists: the isomorphism of
the orbifold groups that starts the numbering at the cone point `j` carries the half twist of the
cone points `j + i` and `j + i + 1` to the official half twist `i`.
-/

namespace Published3.Links

open Quandle SphereOrbifold

/-- The isomorphism of `SphereOrbifold 5` to the official orbifold group carries the six involutions
to the loops round the cone points. -/
theorem sphereOrbifoldEquiv_point (m : Fin 6) :
    sphereOrbifoldEquiv 5 (point m) = Seifert.coneLoop _ m := by
  induction m using Fin.lastCases with
  | last => exact (congrArg _ point_five).trans sphereOrbifoldEquiv_last
  | cast i => exact (congrArg _ (point_val i)).trans (sphereOrbifoldEquiv_gen i)

/-- The isomorphism of `SphereOrbifold 5` to the official orbifold group that starts the numbering
of the cone points at `j`. -/
noncomputable def sphereEquivFrom (j : ℕ) :
    SphereOrbifold 5 ≃* Seifert.OrbifoldGroup true 0 fun _ : Fin 6 => 2 :=
  (rot ^ j)⁻¹.trans (sphereOrbifoldEquiv 5)

/-- The isomorphism carries the involution `j + m` to the loop round the cone point `m`. -/
theorem sphereEquivFrom_point (j : ℕ) (m : Fin 6) :
    sphereEquivFrom j (point (j + m)) = Seifert.coneLoop _ m := by
  rw [← sphereOrbifoldEquiv_point, add_comm, ← rot_pow_point]
  exact congrArg _ (MulAut.inv_apply_self _ _ _)

/-- The official half twist sends the tuple of the loops round the cone points to its Hurwitz
move. -/
theorem seifertHalfTwist_coneLoop {n k : ℕ} (i : Fin (n - 1)) (m : Fin n) :
    Seifert.halfTwist i (Seifert.coneLoop (fun _ => k) m) =
      hurwitzMove (Conj _) i (Seifert.coneLoop fun _ => k) m :=
  Seifert.sphereLift_coneLoop (p := fun _ => k) _ (hurwitzMove_pow i Seifert.coneLoop_pow)
    ((prod_hurwitzMove i _).trans Seifert.prod_coneLoop) m

/-- The values of the half twist of the pair `j + i`, `j + i + 1` on the six involutions. -/
theorem sphereEquivFrom_halfTwist_point (j : ℕ) (i : Fin (6 - 1)) (m : Fin 6) :
    sphereEquivFrom j (SphereOrbifold.halfTwist (j + i + 1) (point (j + m))) =
      hurwitzMove (Conj _) i (Seifert.coneLoop _) m := by
  have hi := i.isLt
  rw [halfTwist_point]
  simp only [point_mod]
  rcases eq_or_ne m ⟨i, by omega⟩ with rfl | h1
  · have h : (Seifert.coneLoop (fun _ : Fin 6 => 2) ⟨i, by omega⟩)⁻¹ =
        Seifert.coneLoop _ ⟨i, by omega⟩ :=
      inv_eq_of_mul_eq_one_left ((sq _).symm.trans (Seifert.coneLoop_pow _))
    rw [if_pos (by dsimp only; omega), hurwitzMove_left, h, map_mul, map_mul, sphereEquivFrom_point]
    exact congrArg (_ * · * _) (sphereEquivFrom_point j ⟨i + 1, by omega⟩)
  rcases eq_or_ne m ⟨i + 1, by omega⟩ with rfl | h2
  · rw [if_neg (by dsimp only; omega), if_pos (by dsimp only; omega), hurwitzMove_right,
      ← sphereEquivFrom_point j]
    exact congrArg _ (point_congr (by dsimp only; omega))
  · have hm := m.isLt
    rw [if_neg, if_neg, hurwitzMove_of_ne h1 h2, sphereEquivFrom_point]
    all_goals
      rw [Ne, Fin.ext_iff] at h1 h2
      dsimp only at h1 h2
      omega

/-- **Half twists.** The isomorphism carries the half twist of the pair `j + i`, `j + i + 1` to the
official half twist `i`. -/
theorem sphereEquivFrom_halfTwist (j : ℕ) (i : Fin (6 - 1)) (x : SphereOrbifold 5) :
    sphereEquivFrom j (SphereOrbifold.halfTwist (j + i + 1) x) =
      Seifert.halfTwist i (sphereEquivFrom j x) := by
  have H : (sphereEquivFrom j).toMonoidHom.comp
      (SphereOrbifold.halfTwist (j + i + 1)).toMonoidHom =
      (Seifert.halfTwist i).toMonoidHom.comp (sphereEquivFrom j).toMonoidHom := by
    refine hom_ext_point fun k _ => ?_
    obtain ⟨m, hm⟩ : ∃ m : Fin 6, point k = point (j + m) :=
      ⟨⟨(k + 5 * j) % 6, Nat.mod_lt _ (by norm_num)⟩, point_congr (by dsimp only; omega)⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, hm, sphereEquivFrom_halfTwist_point,
      sphereEquivFrom_point, seifertHalfTwist_coneLoop]
  exact DFunLike.congr_fun H x

end Published3.Links
