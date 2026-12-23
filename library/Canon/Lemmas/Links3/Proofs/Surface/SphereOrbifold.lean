import Canon.Lemmas.Braid.SphereOrbifold
import Canon.Published3.Seifert.Orbifold

/-!
# The group of the sphere with cone points of order two

The proofs on braid groups of the sphere use `SphereOrbifold n`, the free product of `n` groups of
order two modulo the square of the product of the generators. It is the official orbifold group of
the sphere with `n + 1` cone points of order two: the generators are the loops round the first `n`
cone points, and their product is the loop round the last one.

## Main definitions and results

* `sphereOrbifoldEquiv`: the isomorphism.
* `sphereOrbifoldEquiv_gen`, `sphereOrbifoldEquiv_last`: the loops round the cone points.
-/

noncomputable section

namespace Published3.Links

open InvolutionProduct Published3.Seifert

/-- The official orbifold group of the sphere with `n` cone points of order two. -/
abbrev SphereGroup (n : ℕ) : Type := OrbifoldGroup true 0 fun _ : Fin n => 2

variable {n : ℕ}

/-- The loop round a cone point. -/
def coneLoop (i : Fin n) : SphereGroup n := PresentedGroup.of (.a i)

/-- The loops round the cone points are involutions. -/
theorem coneLoop_mul_coneLoop (i : Fin n) : coneLoop i * coneLoop i = 1 := by
  rw [← pow_two, coneLoop, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (Or.inr ⟨i, rfl⟩)

/-- The product of the loops round all cone points is trivial. -/
theorem prod_coneLoop : (List.ofFn fun i : Fin n => coneLoop i).prod = 1 := by
  have h : PresentedGroup.mk (orbifoldRelators true 0 fun _ : Fin n => 2) (orbifoldWord 0 n true) =
      1 := PresentedGroup.one_of_mem (Or.inl rfl)
  rw [orbifoldWord, List.ofFn_zero, List.prod_nil, mul_one, map_list_prod, List.map_ofFn] at h
  exact h

/-- The loop round the last cone point is the product of the others. -/
theorem prod_coneLoop_castSucc :
    (List.ofFn fun i : Fin n => coneLoop i.castSucc).prod = coneLoop (Fin.last n) := by
  have h := prod_coneLoop (n := n + 1)
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at h
  rw [eq_inv_of_mul_eq_one_left h]
  exact inv_eq_of_mul_eq_one_left (coneLoop_mul_coneLoop _)

/-- The map to the official group. -/
private def toOfficial (n : ℕ) : SphereOrbifold n →* SphereGroup (n + 1) :=
  SphereOrbifold.descend (lift (fun i : Fin n => coneLoop i.castSucc) fun _ =>
    coneLoop_mul_coneLoop _) <| by
      rw [allProd, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, lift_gen, prod_coneLoop_castSucc, coneLoop_mul_coneLoop]

private theorem toOfficial_gen (i : Fin n) :
    toOfficial n (SphereOrbifold.mk (gen i)) = coneLoop i.castSucc :=
  (SphereOrbifold.descend_mk _ _ _).trans (lift_gen _ _ i)

private theorem toOfficial_last : toOfficial n (SphereOrbifold.last n) = coneLoop (Fin.last n) := by
  rw [SphereOrbifold.last, toOfficial, SphereOrbifold.descend_mk, allProd, map_list_prod,
    List.map_ofFn]
  simp only [Function.comp_def, lift_gen, prod_coneLoop_castSucc]

/-- The map from the official group. -/
private def ofOfficial (n : ℕ) : SphereGroup (n + 1) →* SphereOrbifold n :=
  PresentedGroup.toGroup (f := fun
      | .a i => Fin.lastCases (SphereOrbifold.last n) (fun j => SphereOrbifold.mk (gen j)) i
      | .u j => j.elim0
      | .v j => j.elim0) <| by
    rintro w (rfl | ⟨i, rfl⟩)
    · rw [orbifoldWord, List.ofFn_zero, List.prod_nil, mul_one, map_list_prod, List.map_ofFn,
        List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      simp only [Function.comp_def, FreeGroup.lift_apply_of, Fin.lastCases_castSucc,
        Fin.lastCases_last]
      have h : (List.ofFn fun i : Fin n => SphereOrbifold.mk (gen i)).prod =
          SphereOrbifold.last n := by
        show _ = SphereOrbifold.mk (List.ofFn gen).prod
        rw [map_list_prod, List.map_ofFn]
        rfl
      rw [h, SphereOrbifold.last_mul_last]
    · rw [map_pow, FreeGroup.lift_apply_of, pow_two]
      induction i using Fin.lastCases with
      | last => simp only [Fin.lastCases_last, SphereOrbifold.last_mul_last]
      | cast j => simp only [Fin.lastCases_castSucc, ← map_mul, gen_mul_gen, map_one]

private theorem ofOfficial_coneLoop_castSucc (i : Fin n) :
    ofOfficial n (coneLoop i.castSucc) = SphereOrbifold.mk (gen i) :=
  (PresentedGroup.toGroup.of _).trans (Fin.lastCases_castSucc i)

private theorem ofOfficial_coneLoop_last :
    ofOfficial n (coneLoop (Fin.last n)) = SphereOrbifold.last n :=
  (PresentedGroup.toGroup.of _).trans Fin.lastCases_last

/-- **The orbifold group of the sphere.** The group `SphereOrbifold n` of the proofs is isomorphic
to the official orbifold group of the sphere with `n + 1` cone points of order two. -/
def sphereOrbifoldEquiv (n : ℕ) :
    SphereOrbifold n ≃* OrbifoldGroup true 0 fun _ : Fin (n + 1) => 2 :=
  MonoidHom.toMulEquiv (toOfficial n) (ofOfficial n)
    (by
      refine MonoidHom.cancel_right SphereOrbifold.mk_surjective |>.1 (hom_ext fun i => ?_)
      exact (congrArg _ (toOfficial_gen i)).trans (ofOfficial_coneLoop_castSucc i))
    (PresentedGroup.ext fun x => by
      cases x with
      | a i =>
        induction i using Fin.lastCases with
        | last => exact (congrArg _ ofOfficial_coneLoop_last).trans toOfficial_last
        | cast j => exact (congrArg _ (ofOfficial_coneLoop_castSucc j)).trans (toOfficial_gen j)
      | u j => exact j.elim0
      | v j => exact j.elim0)

/-- The isomorphism carries the generators to the loops round the first `n` cone points. -/
theorem sphereOrbifoldEquiv_gen (i : Fin n) :
    sphereOrbifoldEquiv n (SphereOrbifold.mk (gen i)) = PresentedGroup.of (.a i.castSucc) :=
  toOfficial_gen i

/-- The isomorphism carries the product of the generators to the loop round the last cone point. -/
theorem sphereOrbifoldEquiv_last :
    sphereOrbifoldEquiv n (SphereOrbifold.last n) = PresentedGroup.of (.a (Fin.last n)) :=
  toOfficial_last

end Published3.Links
