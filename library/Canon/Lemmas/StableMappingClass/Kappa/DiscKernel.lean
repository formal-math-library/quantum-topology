/-
The kernel of forgetting the second disc on the group of two discs.
-/
import Canon.Lemmas.StableMappingClass.Closing.BirmanKernel
import Canon.Lemmas.StableMappingClass.Kappa.Pushes

/-!
# The kernel of forgetting the second disc

The free group with a disc is the group of a surface with two holes, the discs being the holes:
the second disc is the first hole and the relator times its loop the inverse of the last.  A pair
that forgets to the trivial transformation then gives a framed automorphism killed by filling,
so it is a power of the twist round the second disc.

## Main results

* `StableMappingClass.Kappa.discEquiv`: the two groups.
* `StableMappingClass.Kappa.eq_disc_zpow`: the kernel.
-/

open Surface Surface.Johnson StableMappingClass.Closing

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The free group with a disc as the group of a surface with two holes, the loop of the last
hole being the conjugate of the disc by the relator. -/
def discHom (g : ℕ) : DiscFree g →* holedGroup g 1 :=
  FreeGroup.lift fun o => o.elim
    ((handleHom g 1 (surfaceRelator g))⁻¹ * (FreeGroup.of (Sum.inr 0))⁻¹)
    fun s => FreeGroup.of (Sum.inl s)

/-- Its inverse. -/
def holesHom (g : ℕ) : holedGroup g 1 →* DiscFree g :=
  FreeGroup.lift (Sum.elim (fun s => FreeGroup.of (some s)) fun _ =>
    (incl (surfaceRelator g) * disc)⁻¹)

/-- On the surface it is the inclusion of the handles. -/
theorem discHom_incl (v : FreeGroup (Fin g ⊕ Fin g)) :
    discHom g (incl v) = handleHom g 1 v := by
  refine DFunLike.congr_fun (f := (discHom g).comp incl) (g := handleHom g 1)
    (FreeGroup.ext_hom _ _ fun s => ?_) v
  simp [discHom, handleHom]

/-- The inverse on the surface. -/
theorem holesHom_handleHom (v : FreeGroup (Fin g ⊕ Fin g)) :
    holesHom g (handleHom g 1 v) = incl v := by
  refine DFunLike.congr_fun (f := (holesHom g).comp (handleHom g 1)) (g := incl)
    (FreeGroup.ext_hom _ _ fun s => ?_) v
  simp [holesHom, handleHom]

variable (g) in
/-- The isomorphism of the free group with a disc with the group of two holes. -/
def discEquiv : DiscFree g ≃* holedGroup g 1 :=
  (discHom g).toMulEquiv (holesHom g)
    (hom_ext (fun v => by simp [discHom_incl, holesHom_handleHom]) (by
      change holesHom g (discHom g disc) = disc
      rw [disc, discHom, FreeGroup.lift_apply_of, Option.elim_none, map_mul, map_inv, map_inv,
        holesHom_handleHom, holesHom, FreeGroup.lift_apply_of]
      simp [disc]))
    (FreeGroup.ext_hom _ _ fun x => by
      rcases x with s | j
      · simp [discHom, holesHom]
      · rw [MonoidHom.comp_apply, MonoidHom.id_apply, holesHom, FreeGroup.lift_apply_of,
          Sum.elim_inr, map_inv, map_mul, discHom_incl, disc, discHom, FreeGroup.lift_apply_of,
          Option.elim_none, Fin.eq_zero j]
        group)

@[simp] theorem discEquiv_apply (y : DiscFree g) : discEquiv g y = discHom g y := rfl

/-- The loop of the first hole. -/
theorem discEquiv_circle_zero :
    discEquiv g (incl (surfaceRelator g) * disc)⁻¹ = circle g 1 0 := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, circle_castSucc, discEquiv_apply, map_inv,
    map_mul, discHom_incl, disc, discHom, FreeGroup.lift_apply_of, Option.elim_none]
  group

/-- The loop of the last hole. -/
theorem discEquiv_circle_last :
    discEquiv g (incl (surfaceRelator g) * disc * (incl (surfaceRelator g))⁻¹) =
      circle g 1 (Fin.last 1) := by
  rw [discEquiv_apply, map_mul, map_mul, map_inv, discHom_incl, disc, discHom,
    FreeGroup.lift_apply_of, Option.elim_none, circle, Fin.lastCases_last, handleProd]
  simp

/-- Filling the last hole is forgetting the second disc. -/
theorem holedMap_skip_discHom (y : DiscFree g) :
    holedMap g (skipMap 0 (Fin.last 1)) (discHom g y) = handleHom g 0 (forget y) := by
  refine DFunLike.congr_fun (f := (holedMap g (skipMap 0 (Fin.last 1))).comp (discHom g))
    (g := (handleHom g 0).comp forget) (hom_ext (fun v => ?_) ?_) y
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, discHom_incl, forget_incl]
    refine DFunLike.congr_fun (f := (holedMap g (skipMap 0 (Fin.last 1))).comp (handleHom g 1))
      (g := handleHom g 0) (FreeGroup.ext_hom _ _ fun s => ?_) v
    simp [handleHom, holedMap_handle]
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, forget_disc, map_one]
    have hd : discHom g disc = (handleHom g 1 (surfaceRelator g))⁻¹ * (circle g 1 0)⁻¹ := by
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, circle_castSucc]
      simp [discHom, disc]
    have hf : fibre (skipMap 0 (Fin.last 1)) (0 : Fin 2) = [(0 : Fin 1)] :=
      (pairwise_fibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by
        simp [Fin.eq_zero x, skipMap]
    have hh : holedMap g (skipMap 0 (Fin.last 1)) (handleHom g 1 (surfaceRelator g)) =
        handleHom g 0 (surfaceRelator g) := by
      refine DFunLike.congr_fun (f := (holedMap g (skipMap 0 (Fin.last 1))).comp (handleHom g 1))
        (g := handleHom g 0) (FreeGroup.ext_hom _ _ fun s => ?_) _
      simp [handleHom, holedMap_handle]
    rw [hd, map_mul, map_inv, map_inv, hh, holedMap_circle, fibreProd, hf]
    have h0 : circle g 0 0 = (handleHom g 0 (surfaceRelator g))⁻¹ := by
      rw [show (0 : Fin (0 + 1)) = Fin.last 0 from rfl, circle, Fin.lastCases_last]
      simp [handleProd]
    simp [h0]

/-- **The kernel of forgetting the second disc**: a pair that forgets to the trivial
transformation is a power of the twist round the disc. -/
theorem eq_disc_zpow (hT : TwistKernel (g + 1)) {x : DiscPair g} (hx : x ∈ discGroup g)
    (hw : pushPart x = 1) (hφ : ∀ v, forgetEnd x v = v) :
    ∃ n : ℤ, x = ⟨disc ^ n, 1⟩ := by
  classical
  let E := discEquiv g
  let u : DiscFree g := incl (surfaceRelator g) * x.left * (x.right (incl (surfaceRelator g)))⁻¹
  let s : framedAut g 1 := ⟨⟨Fin.lastCases (E u) fun _ => 1, MulAut.congr E x.right⟩, fun j => by
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      rw [← discEquiv_circle_last]
      simp only [E, MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
        ← map_inv, ← map_mul, u]
      refine congrArg _ ?_
      simp only [map_mul, map_inv, hx.2]
      group
    | cast j =>
      simp only [Fin.lastCases_castSucc, inv_one, one_mul, mul_one]
      rw [Fin.eq_zero j, show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, ← discEquiv_circle_zero]
      simp only [E, MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      rw [map_inv x.right, hx.1]⟩
  have hs : framedMap g (skipMap 0 (Fin.last 1)) s = 1 := by
    refine framedAut_ext (fun j => ?_) fun y => ?_
    · rw [framedMap_left, show skipMap 0 (Fin.last 1) j = j.castSucc from
        Fin.succAbove_last_apply j]
      simp [s]
    · have e : (FreeGroup.of (Sum.inl y) : holedGroup g 0) =
          holedMap g (skipMap 0 (Fin.last 1)) (E (incl (FreeGroup.of y))) := by
        simp only [E, discEquiv_apply, holedMap_skip_discHom, forget_incl]
        simp [handleHom]
      rw [framedMap_right, e, transportEnd_holedMap]
      simp only [s, MulAut.congr_apply, MulEquiv.trans_apply, E]
      rw [MulEquiv.symm_apply_apply]
      simp only [discEquiv_apply, holedMap_skip_discHom, forget_right hx, forget_incl, hφ]
      simp [handleHom]
  have hloop : holedMap g (skipMap 0 (Fin.last 1)) (s.1.left (Fin.last 1)) = 1 := by
    have hw' : forget x.left = 1 := hw
    simp only [s, Fin.lastCases_last, E, discEquiv_apply, holedMap_skip_discHom, u, map_mul,
      map_inv, forget_incl, forget_right hx, hφ, hw']
    simp
  obtain ⟨n, hn⟩ := exists_eq_holeTwist_zpow hT hs hloop
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
  obtain ⟨z, hz⟩ := hn
  have hst : holeTwist g 1 (Fin.last 1) ^ n = s * innerPair g 1 z := by
    rw [hz, mul_inv_cancel_left]
  have hz1 : z = 1 := by
    have h := congrArg (fun t : framedAut g 1 => t.1.left (Fin.last 1).rev) hst
    have hne : (Fin.last 1).rev ≠ Fin.last 1 := by decide
    simp only [SubgroupClass.coe_zpow, holeTwist_zpow, Subgroup.coe_mul,
      SemidirectProduct.mul_left, Pi.mul_apply, tupleAut_apply, innerPair_left,
          Pi.mulSingle_eq_of_ne hne] at h
    rw [show (Fin.last 1).rev = (0 : Fin 1).castSucc from rfl] at h
    simp only [s, Fin.lastCases_castSucc, one_mul] at h
    simpa using h.symm
  subst hz1
  rw [map_one, mul_one] at hst
  have hright : x.right = 1 := MulEquiv.ext fun y => by
    have h := congrArg (fun t : framedAut g 1 => t.1.right (E y)) hst
    simp only [SubgroupClass.coe_zpow, holeTwist_zpow, MulAut.one_apply, s, MulAut.congr_apply,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
    exact E.injective h.symm
  refine ⟨n, SemidirectProduct.ext ?_ hright⟩
  have h := congrArg (fun t : framedAut g 1 => t.1.left (Fin.last 1)) hst
  simp only [SubgroupClass.coe_zpow, holeTwist_zpow, Pi.mulSingle_eq_same, s,
    Fin.lastCases_last] at h
  rw [← discEquiv_circle_last, ← map_zpow] at h
  have h' := E.injective h
  simp only [u, hright, MulAut.one_apply, conj_zpow] at h'
  exact mul_left_cancel (mul_right_cancel h'.symm)

end StableMappingClass.Kappa
