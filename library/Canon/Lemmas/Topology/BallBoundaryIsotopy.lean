/-
Isotopies of a ball with prescribed values on the boundary sphere.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.SphereCone
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Isotopies of a ball with prescribed boundary values

Let `X` be a space with a homeomorphism `Θ` onto the closed unit ball of a proper real normed
space; its *boundary* is the set of the points sent by `Θ` to the unit sphere.  A homeomorphism
`φ` of `X` whose restriction to the boundary is joined to the identity by a continuous family `b`
of bijections of the boundary is isotopic to the identity through homeomorphisms which agree with
`b` on the boundary.

The isotopy is the radial extension of the family `b`, followed by the stages of the Alexander
trick for the homeomorphism that remains, which fixes the boundary pointwise.

## Main statement

* `Homeomorph.exists_isotopy_of_boundary_family`
-/

open Metric Set Topology

namespace Homeomorph

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Isotopy with prescribed boundary values.**  Let `Θ` be a homeomorphism from a space `X`
onto the closed unit ball of a proper normed space, `φ` a homeomorphism of `X`, and `b` a
continuous family of self-maps of `X`, each of which is a bijection of the boundary of `X` (the
points sent by `Θ` to the unit sphere), with `b 0` the identity and `b 1` equal to `φ` on the
boundary.  Then there is a continuous family `G` of homeomorphisms of `X` from the identity to
`φ` whose stages agree with those of `b` on the boundary. -/
theorem exists_isotopy_of_boundary_family [ProperSpace E] (Θ : X ≃ₜ closedBall (0 : E) 1)
    (φ : X ≃ₜ X) (b : C(unitInterval × X, X))
    (hb : ∀ s, BijOn (fun x => b (s, x)) {x | ‖(Θ x : E)‖ = 1} {x | ‖(Θ x : E)‖ = 1})
    (h0 : ∀ x, ‖(Θ x : E)‖ = 1 → b (0, x) = x)
    (h1 : ∀ x, ‖(Θ x : E)‖ = 1 → b (1, x) = φ x) :
    ∃ G : C(unitInterval × X, X), (∀ x, G (0, x) = x) ∧ (∀ x, G (1, x) = φ x) ∧
      (∀ s, IsHomeomorph fun x => G (s, x)) ∧
      ∀ s x, ‖(Θ x : E)‖ = 1 → G (s, x) = b (s, x) := by
  -- the point of the ball under a point of the sphere
  let ι : sphere (0 : E) 1 → closedBall (0 : E) 1 := fun u => ⟨u, sphere_subset_closedBall u.2⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hΘι : ∀ u : sphere (0 : E) 1, ‖(Θ (Θ.symm (ι u)) : E)‖ = 1 := by
    intro u
    rw [Θ.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 u.2
  -- the family of self-maps of the sphere
  let β : unitInterval × sphere (0 : E) 1 → sphere (0 : E) 1 := fun p =>
    ⟨Θ (b (p.1, Θ.symm (ι p.2))), mem_sphere_zero_iff_norm.2 ((hb p.1).mapsTo (hΘι p.2))⟩
  have hβ : Continuous β := by
    refine Continuous.subtype_mk
      (continuous_subtype_val.comp (Θ.continuous.comp (b.continuous.comp ?_))) _
    exact continuous_fst.prodMk (Θ.symm.continuous.comp (hι.comp continuous_snd))
  have hβbij : ∀ s, Function.Bijective fun u => β (s, u) := by
    intro s
    constructor
    · intro u v huv
      have h : (Θ (b (s, Θ.symm (ι u))) : E) = Θ (b (s, Θ.symm (ι v))) :=
        congrArg (fun w : sphere (0 : E) 1 => (w : E)) huv
      have h' := (hb s).injOn (hΘι u) (hΘι v) (Θ.injective (Subtype.ext h))
      exact Subtype.ext
        (congrArg (fun w : closedBall (0 : E) 1 => (w : E)) (Θ.symm.injective h'))
    · intro v
      obtain ⟨x, hx, hxv⟩ := (hb s).surjOn (hΘι v)
      refine ⟨⟨Θ x, mem_sphere_zero_iff_norm.2 hx⟩, Subtype.ext ?_⟩
      have hxv' : b (s, x) = Θ.symm (ι v) := hxv
      change (Θ (b (s, Θ.symm (Θ x))) : E) = v
      rw [Θ.symm_apply_apply, hxv', Θ.apply_symm_apply]
  -- its radial extension
  let c : unitInterval × closedBall (0 : E) 1 → closedBall (0 : E) 1 := fun p =>
    ⟨SphereCone.cone (fun u => β (p.1, u)) (p.2 : E), SphereCone.cone_mem_closedBall _ p.2.2⟩
  have hc : Continuous c :=
    ((SphereCone.continuous_cone_family hβ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hcbij : ∀ s, Function.Bijective fun x => c (s, x) := by
    intro s
    let k := Equiv.ofBijective _ (hβbij s)
    refine Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨SphereCone.cone k.symm (x : E),
      SphereCone.cone_mem_closedBall _ x.2⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
    · change SphereCone.cone k.symm (SphereCone.cone (fun u => β (s, u)) (x : E)) = x
      have h : (k.symm ∘ fun u => β (s, u)) = id := funext fun u => k.symm_apply_apply u
      rw [SphereCone.cone_cone, h, SphereCone.cone_id]
    · change SphereCone.cone (fun u => β (s, u)) (SphereCone.cone k.symm (x : E)) = x
      have h : ((fun u => β (s, u)) ∘ k.symm) = id := funext fun u => k.apply_symm_apply u
      rw [SphereCone.cone_cone, h, SphereCone.cone_id]
  have hc0 : ∀ x, c (0, x) = x := by
    intro x
    apply Subtype.ext
    change SphereCone.cone (fun u => β (0, u)) (x : E) = x
    have h : (fun u => β (0, u)) = id := funext fun u => Subtype.ext (by
      change (Θ (b (0, Θ.symm (ι u))) : E) = u
      rw [h0 _ (hΘι u), Θ.apply_symm_apply])
    rw [h, SphereCone.cone_id]
  have hcnorm : ∀ s x, ‖(c (s, x) : E)‖ = ‖(x : E)‖ := fun s x =>
    SphereCone.norm_cone (fun u => β (s, u)) (x : E)
  have hcsphere : ∀ s (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      c (s, x) = Θ (b (s, Θ.symm x)) := by
    intro s x hx
    apply Subtype.ext
    change SphereCone.cone (fun u => β (s, u)) (x : E) = _
    rw [SphereCone.cone_of_norm_eq_one _ hx]
  -- the stages of the radial extension are homeomorphisms
  let cs : unitInterval → closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 := fun s =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hcbij s))
      (hc.comp (continuous_const.prodMk continuous_id))
  have hcs : ∀ s x, cs s x = c (s, x) := fun s x => rfl
  -- what remains of `φ` after the last stage fixes the sphere
  let k : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
    (cs 1).symm.trans (Θ.symm.trans (φ.trans Θ))
  have hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x := by
    intro x hx
    have hxy : cs 1 ((cs 1).symm x) = x := (cs 1).apply_symm_apply x
    have hyn : ‖(((cs 1).symm x : closedBall (0 : E) 1) : E)‖ = 1 := by
      rw [← hcnorm 1, ← hcs, hxy, hx]
    have hΘy : ‖(Θ (Θ.symm ((cs 1).symm x)) : E)‖ = 1 := by
      rw [Θ.apply_symm_apply]
      exact hyn
    change Θ (φ (Θ.symm ((cs 1).symm x))) = x
    rw [← h1 _ hΘy, ← hcsphere 1 _ hyn, ← hcs, hxy]
  obtain ⟨A, hA0, hA1, hAhom, hAfix⟩ := exists_isotopy_of_forall_norm_eq_one k hk
  refine ⟨⟨fun p => Θ.symm (A (p.1, c (p.1, Θ p.2))), Θ.symm.continuous.comp
    (A.continuous.comp (continuous_fst.prodMk
      (hc.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd)))))⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    change Θ.symm (A (0, c (0, Θ x))) = x
    rw [hA0, hc0, Θ.symm_apply_apply]
  · intro x
    change Θ.symm (A (1, c (1, Θ x))) = φ x
    rw [hA1, ← hcs]
    change Θ.symm (Θ (φ (Θ.symm ((cs 1).symm (cs 1 (Θ x)))))) = φ x
    rw [(cs 1).symm_apply_apply, Θ.symm_apply_apply, Θ.symm_apply_apply]
  · intro s
    exact Θ.symm.isHomeomorph.comp ((hAhom s).comp ((cs s).isHomeomorph.comp Θ.isHomeomorph))
  · intro s x hx
    change Θ.symm (A (s, c (s, Θ x))) = b (s, x)
    have hn : ‖(c (s, Θ x) : E)‖ = 1 := by rw [hcnorm, hx]
    rw [hAfix s _ hn, hcsphere s _ hx, Θ.symm_apply_apply, Θ.symm_apply_apply]

end Homeomorph
