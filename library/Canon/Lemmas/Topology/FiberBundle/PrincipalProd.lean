/-
The product of a space with a principal bundle.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The product of a space with a principal bundle

* `PrincipalBundle.prod P T h`: for a principal bundle `P` over `B`, a space `T` and a
  homeomorphism `h` of `T × B` onto `B'`, the principal bundle over `B'` with the total space
  `T × P.E`, the group acting on the second factor, and the projection
  `(t, p) ↦ h (t, P.proj p)`: the pull-back of `P` along the second coordinate of `h⁻¹`.
-/

open Bundle MulOpposite Set

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  {B' : Type*} [TopologicalSpace B']

/-- The right action of the group on the product `T × P.E` through the second factor. -/
@[reducible]
def prodMulAction (P : PrincipalBundle.{u} G B) (T : Type u) : MulAction Gᵐᵒᵖ (T × P.E) where
  smul g p := (p.1, g • p.2)
  one_smul _ := Prod.ext rfl (one_smul _ _)
  mul_smul _ _ _ := Prod.ext rfl (mul_smul _ _ _)

/-- The product of a space `T` with the principal bundle `P` over `B`, as a principal bundle
over `B'` along a homeomorphism `h` of `T × B` onto `B'`: the total space is `T × P.E`, the
group acts on the second factor, and the point `(t, p)` lies over `h (t, P.proj p)`.  It is the
pull-back of `P` along the second coordinate of `h⁻¹`. -/
def prod (P : PrincipalBundle.{u} G B) (T : Type u) [TopologicalSpace T] (h : T × B ≃ₜ B') :
    PrincipalBundle.{u} G B' where
  E := T × P.E
  mulAction := P.prodMulAction T
  continuousSMul :=
    letI := P.prodMulAction T
    ⟨(continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd))⟩
  proj p := h (p.1, P.proj p.2)
  proj_smul g p := congrArg (fun b => h (p.1, b)) (P.proj_smul g p.2)
  exists_trivialization b' := by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization (h.symm b').2
    have hsrc : MapsTo Prod.snd {tp : T × P.E | P.proj tp.2 ∈ e.baseSet} e.source :=
      fun tp htp => e.mem_source.mpr htp
    have htgt : MapsTo (fun bg : B' × G => ((h.symm bg.1).2, bg.2))
        ((h.symm ⁻¹' (univ ×ˢ e.baseSet)) ×ˢ univ) e.target := fun bg hbg =>
      e.mem_target.mpr hbg.1.2
    have hcont : ContinuousOn (fun tp : T × P.E => e tp.2)
        {tp : T × P.E | P.proj tp.2 ∈ e.baseSet} :=
      e.continuousOn_toFun.comp continuous_snd.continuousOn hsrc
    have hcont' : ContinuousOn
        (fun bg : B' × G => e.toOpenPartialHomeomorph.symm ((h.symm bg.1).2, bg.2))
        ((h.symm ⁻¹' (univ ×ˢ e.baseSet)) ×ˢ univ) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp
        ((continuous_snd.comp (h.symm.continuous.comp continuous_fst)).prodMk
          continuous_snd).continuousOn htgt
    refine ⟨{ toFun := fun tp => (h (tp.1, P.proj tp.2), (e tp.2).2)
              invFun := fun bg =>
                ((h.symm bg.1).1, e.toOpenPartialHomeomorph.symm ((h.symm bg.1).2, bg.2))
              source := {tp | P.proj tp.2 ∈ e.baseSet}
              target := (h.symm ⁻¹' (univ ×ˢ e.baseSet)) ×ˢ univ
              map_source' := fun tp htp =>
                ⟨by simpa using htp, mem_univ _⟩
              map_target' := fun bg hbg => by
                change P.proj (e.toOpenPartialHomeomorph.symm ((h.symm bg.1).2, bg.2)) ∈ e.baseSet
                rw [e.proj_symm_apply' hbg.1.2]
                exact hbg.1.2
              left_inv' := fun tp htp => by
                refine Prod.ext (by simp) ?_
                change e.toOpenPartialHomeomorph.symm
                  ((h.symm (h (tp.1, P.proj tp.2))).2, (e tp.2).2) = tp.2
                rw [h.symm_apply_apply]
                exact e.symm_apply_mk_proj (e.mem_source.mpr htp)
              right_inv' := fun bg hbg => by
                refine Prod.ext ?_ ?_
                · change h ((h.symm bg.1).1,
                    P.proj (e.toOpenPartialHomeomorph.symm ((h.symm bg.1).2, bg.2))) = bg.1
                  rw [e.proj_symm_apply' hbg.1.2]
                  exact h.apply_symm_apply bg.1
                · change (e (e.toOpenPartialHomeomorph.symm ((h.symm bg.1).2, bg.2))).2 = bg.2
                  rw [e.apply_symm_apply' hbg.1.2]
              open_source := e.open_baseSet.preimage (P.continuous_proj.comp continuous_snd)
              open_target :=
                ((isOpen_univ.prod e.open_baseSet).preimage h.symm.continuous).prod isOpen_univ
              continuousOn_toFun :=
                (h.continuous.comp (continuous_fst.prodMk
                  (P.continuous_proj.comp continuous_snd))).continuousOn.prodMk
                  (continuous_snd.comp_continuousOn hcont)
              continuousOn_invFun :=
                (continuous_fst.comp (h.symm.continuous.comp continuous_fst)).continuousOn.prodMk
                  hcont'
              baseSet := h.symm ⁻¹' (univ ×ˢ e.baseSet)
              open_baseSet := (isOpen_univ.prod e.open_baseSet).preimage h.symm.continuous
              source_eq := by
                ext tp
                simp
              target_eq := rfl
              proj_toFun := fun _ _ => rfl }, ⟨mem_univ _, hb⟩, fun tp htp g => ?_⟩
    exact he tp.2 (e.mem_source.mpr htp) g

/-- The point `(t, p)` of the product bundle lies over `h (t, P.proj p)`. -/
theorem prod_proj (P : PrincipalBundle.{u} G B) (T : Type u) [TopologicalSpace T]
    (h : T × B ≃ₜ B') (p : T × P.E) : (P.prod T h).proj p = h (p.1, P.proj p.2) :=
  rfl

/-- The group acts on the product bundle through the second factor. -/
theorem prod_smul (P : PrincipalBundle.{u} G B) (T : Type u) [TopologicalSpace T]
    (h : T × B ≃ₜ B') (g : Gᵐᵒᵖ) (p : T × P.E) :
    (g • (show (P.prod T h).E from p) : (P.prod T h).E) = (p.1, g • p.2) :=
  rfl

end PrincipalBundle
