import Canon.Braid.Homological.Representation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pairs of boundary points and the lifts to the Lawrence–Krammer cover

The pairs of distinct points of the circle form a path connected space, so the lift of a
homeomorphism of the punctured unit disc that fixes the base point of the cover fixes every
point above every pair of boundary points.

## Main results

* `StandardForms.LawrenceKrammer.isPathConnected_circle_ne`: the pairs of distinct points of the
  circle are path connected.
* `StandardForms.LawrenceKrammer.lift_eq_self_of_norm_eq_one`: a lift fixes what lies above a
  pair of boundary points.
-/

open Set Metric

namespace StandardForms.LawrenceKrammer

/-- The ordered pairs of distinct points of the circle are the pairs
`(exp (i a), exp (i (a + g)))` with `0 < g < 2 π`, so they form a path connected space. -/
theorem isPathConnected_circle_ne : IsPathConnected {p : Circle × Circle | p.1 ≠ p.2} := by
  have himage : {p : Circle × Circle | p.1 ≠ p.2} =
      (fun r : ℝ × ℝ => (Circle.exp r.1, Circle.exp (r.1 + r.2))) ''
        (univ ×ˢ Ioo 0 (2 * Real.pi)) := by
    refine Subset.antisymm ?_ ?_
    · rintro ⟨u, v⟩ (huv : u ≠ v)
      obtain ⟨a, rfl⟩ := Circle.exp_surjective u
      obtain ⟨b, rfl⟩ := Circle.exp_surjective v
      have hb : Circle.exp (a + toIcoMod Real.two_pi_pos 0 (b - a)) = Circle.exp b := by
        rw [Circle.exp_eq_exp]
        refine ⟨-toIcoDiv Real.two_pi_pos 0 (b - a), ?_⟩
        rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
        push_cast
        ring
      have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (b - a)
      refine ⟨(a, toIcoMod Real.two_pi_pos 0 (b - a)), ⟨mem_univ _, lt_of_le_of_ne hmem.1
        fun h => huv ?_, by simpa using hmem.2⟩, by simp only [hb]⟩
      rw [← hb, show toIcoMod Real.two_pi_pos 0 (b - a) = 0 from h.symm, add_zero]
    · rintro _ ⟨⟨a, g⟩, ⟨-, hg⟩, rfl⟩ h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h : Circle.exp a = Circle.exp (a + g))
      have h1 : (m : ℝ) < 0 := by
        by_contra hcon
        nlinarith [hg.1, Real.pi_pos]
      have h2 : (-1 : ℝ) < m := by
        by_contra hcon
        nlinarith [hg.2, Real.pi_pos]
      have h3 : m < 0 := by exact_mod_cast h1
      have h4 : -1 < m := by exact_mod_cast h2
      omega
  rw [himage]
  have hne : ((univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi)).Nonempty :=
    ⟨(0, Real.pi), mem_univ _, Real.pi_pos, by linarith [Real.pi_pos]⟩
  refine ((convex_univ.prod (convex_Ioo 0 (2 * Real.pi))).isPathConnected hne).image ?_
  exact (Circle.exp.continuous.comp continuous_fst).prodMk
    (Circle.exp.continuous.comp (continuous_fst.add continuous_snd))

/-- The lift to the cover of a homeomorphism of the punctured disc that fixes the circle fixes
every point above every pair of points of the circle, not only the base point. -/
theorem lift_eq_self_of_norm_eq_one {P : Finset (ball (0 : ℂ) 1)}
    (h : Braid.discHomeoGroup P) (x : Braid.LKCover P) {u v : closedBall (0 : ℂ) 1}
    (hu : ‖(u : ℂ)‖ = 1) (hv : ‖(v : ℂ)‖ = 1) (huv : u ≠ v)
    (hx : Braid.LKCover.proj P x = Braid.PairConfig.mk P u v
      (Braid.not_mem_punctures_of_norm_eq_one P hu)
      (Braid.not_mem_punctures_of_norm_eq_one P hv) huv) :
    Braid.LKCover.lift P h x = x := by
  let pt : Circle → closedBall (0 : ℂ) 1 := fun z =>
    ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hpt : Continuous pt := continuous_subtype_val.subtype_mk _
  have hpinj : Function.Injective pt := fun a b e =>
    Subtype.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) e)
  have hnorm : ∀ z, ‖(pt z : ℂ)‖ = 1 := fun z => Circle.norm_coe z
  let u' : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  let v' : Circle := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  let west : Circle := ⟨Braid.baseWest, mem_sphere_zero_iff_norm.2 Braid.norm_baseWest⟩
  let east : Circle := ⟨Braid.baseEast, mem_sphere_zero_iff_norm.2 Braid.norm_baseEast⟩
  have hu'v' : u' ≠ v' := fun e => huv (Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) e))
  have hwe : west ≠ east := fun e =>
    Braid.baseWest_ne_baseEast (congrArg (fun z : Circle => (z : ℂ)) e)
  obtain ⟨γ, hγ⟩ := isPathConnected_circle_ne.joinedIn (u', v') hu'v' (west, east) hwe
  let c : C(unitInterval, Braid.PairConfig P) :=
    ⟨fun s => Braid.PairConfig.mk P (pt (γ s).1) (pt (γ s).2)
        (Braid.not_mem_punctures_of_norm_eq_one P (hnorm _))
        (Braid.not_mem_punctures_of_norm_eq_one P (hnorm _)) (hpinj.ne (hγ s)),
      continuous_quotient_mk'.comp (Continuous.subtype_mk
        ((hpt.comp (continuous_fst.comp γ.continuous)).prodMk
          (hpt.comp (continuous_snd.comp γ.continuous))) _)⟩
  have hc0 : c 0 = Braid.LKCover.proj P x := by
    rw [hx]
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ ?_))
    · show pt (γ 0).1 = u
      rw [γ.source]
    · show pt (γ 0).2 = v
      rw [γ.source]
  have hc1 : c 1 = Braid.PairConfig.base P := by
    refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · show ((γ 1).1 : ℂ) = _
      rw [γ.target]
    · show ((γ 1).2 : ℂ) = _
      rw [γ.target]
  have hfix : ∀ s, Braid.PairConfig.map P h (c s) = c s := fun s =>
    congrArg (Quotient.mk _) (Subtype.ext (Prod.ext (h.2.1 _ (hnorm _)) (h.2.1 _ (hnorm _))))
  obtain ⟨Γ, hΓ0, hΓ⟩ := Braid.LKCover.exists_path_lift P c x hc0.symm
  have hend : Braid.LKCover.lift P h (Γ 1) = Γ 1 := by
    obtain ⟨b, hb⟩ := Braid.LKCover.exists_deck_eq P (Braid.LKCover.base P) (Γ 1)
      (show Braid.PairConfig.base P = _ by rw [hΓ, hc1])
    rw [← hb, Braid.LKCover.lift_deck]
    exact congrArg _ (Braid.LKCover.isLift_liftFun P h).2.2.2
  have heq := (Braid.LKCover.isCoveringMap_proj P).eq_of_comp_eq
    ((Braid.LKCover.lift P h).continuous.comp Γ.continuous) Γ.continuous
    (funext fun s => show Braid.LKCover.proj P (Braid.LKCover.lift P h (Γ s)) = _ by
      rw [show Braid.LKCover.proj P (Braid.LKCover.lift P h (Γ s)) =
        Braid.PairConfig.map P h (Braid.LKCover.proj P (Γ s)) from
        (Braid.LKCover.isLift_liftFun P h).2.1 _, hΓ, hfix]
      exact (hΓ s).symm) 1 hend
  rw [← hΓ0]
  exact congrFun heq 0

end StandardForms.LawrenceKrammer
