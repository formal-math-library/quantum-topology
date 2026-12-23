import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.SlopeHomotopy
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# The slope of a loop in a boundary torus

Essential simple closed curves on a torus that miss each other are freely homotopic up to
direction.  So a fibration has the slope of a loop of a boundary torus if it has that of a loop
beside it, and the slope does not change under a reparametrisation of the loop.

## Main results

* `NormalSurfaces.TorusUniqueness.homotopic_or_of_disjoint`: disjoint curves on a torus.
* `NormalSurfaces.TorusUniqueness.HasSlope.comp`: reparametrisation.
* `NormalSurfaces.TorusUniqueness.HasSlope.of_disjoint`: a loop beside it.
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

/-- Two essential simple closed curves on a torus that miss each other are freely homotopic, up
to direction. -/
theorem homotopic_or_of_disjoint {A : Type*} [TopologicalSpace A] (e : A ≃ₜ Circle × Circle)
    {c c' : C(Circle, A)} (hc : Injective c) (hc' : Injective c') (hn : ¬ c.Nullhomotopic)
    (hn' : ¬ c'.Nullhomotopic) (hd : Disjoint (range c) (range c')) :
    c.Homotopic c' ∨ c.Homotopic (c'.comp (circlePower (-1))) := by
  let eC : C(A, Circle × Circle) := e
  let d := eC.comp c
  let d' := eC.comp c'
  have hback : ∀ k : C(Circle, A), (e.symm : C(Circle × Circle, A)).comp (eC.comp k) = k :=
    fun k => ContinuousMap.ext fun z => e.symm_apply_apply (k z)
  have hsimple : ∀ k : C(Circle, A), Injective k → ¬ k.Nullhomotopic →
      Canon.IsNontrivialSimpleClosedCurve (range (eC.comp k)) := fun k hk hkn =>
    ⟨eC.comp k, ((eC.comp k).continuous.isClosedEmbedding (e.injective.comp hk)).isEmbedding, rfl,
      fun h => hkn (hback k ▸ h.comp_right _)⟩
  obtain ⟨r, hr⟩ := Canon.exists_ofRat_isRepresentedBy (hsimple c hc hn)
  have hd' : Disjoint (range d) (range d') := by
    rw [show range d = e '' range c from range_comp e c,
      show range d' = e '' range c' from range_comp e c']
    exact (disjoint_image_iff e.injective).2 hd
  obtain ⟨T, hT, hT0, hT1⟩ := Canon.Slope.IsRepresentedBy.exists_free_homotopy
    (d.continuous.isClosedEmbedding (e.injective.comp hc)).isEmbedding
    (d'.continuous.isClosedEmbedding (e.injective.comp hc')).isEmbedding hr
    (hr.of_disjoint (hsimple c' hc' hn') hd')
  -- the square descends to the cylinder
  let q : I × I → I × Circle := fun p => (p.1, Circle.exp (2 * Real.pi * p.2))
  have hqs : Surjective q := fun p => by
    obtain ⟨t, ht⟩ := Canon.surjective_exp_two_pi p.2
    exact ⟨(p.1, t), Prod.ext rfl ht⟩
  have hq : Continuous q := by fun_prop
  have hfib : ∀ a b, q a = q b → T a = T b := by
    rintro ⟨u, s⟩ ⟨v, t⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h
    have hj' : (s : ℝ) = t + j := by nlinarith [Real.two_pi_pos]
    rcases lt_trichotomy j 0 with hneg | rfl | hpos
    · have : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have hs : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])
      have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])
      rw [hs, ht, hT u]
    · rw [show s = t from Subtype.ext (by simpa using hj')]
    · have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have hs : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith [t.2.1, s.2.2])
      have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1, s.2.2])
      rw [hs, ht, hT u]
  let F : I × Circle → Circle × Circle := fun p => T (surjInv hqs p)
  have hF : ∀ p, F (q p) = T p := fun p => hfib _ _ (surjInv_eq hqs (q p))
  have hFc : Continuous F :=
    ((hq.isClosedMap.isQuotientMap hq hqs).continuous_iff).2
      (T.continuous.congr fun p => (hF p).symm)
  have key : ∀ k : C(Circle, Circle),
      (∀ t : I, T (1, t) = d' (k (Circle.exp (2 * Real.pi * t)))) →
        c.Homotopic (c'.comp k) := fun k hk => by
    refine ⟨⟨⟨fun p => e.symm (F p), e.symm.continuous.comp hFc⟩, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      show e.symm (F (q (0, t))) = _
      rw [hF, hT0]
      exact e.symm_apply_apply _
    · obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      show e.symm (F (q (1, t))) = _
      rw [hF, hk]
      exact e.symm_apply_apply _
  rcases hT1 with h | h
  · exact .inl (by simpa using key (ContinuousMap.id Circle) h)
  · refine .inr (key (circlePower (-1)) fun t => (h t).trans (congrArg d' ?_))
    show Circle.exp (2 * Real.pi * (σ t : ℝ)) = Circle.exp (2 * Real.pi * t) ^ (-1 : ℤ)
    rw [zpow_neg_one]
    rw [unitInterval.coe_symm_eq, mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add,
      Circle.exp_two_pi, one_mul, Circle.exp_neg]

variable {X : Type*} [TopologicalSpace X] {S : Manifold3.SeifertFibration X} {γ γ' : Circle → X}

/-- The slope does not change when the loop is reparametrised by an injective map. -/
theorem HasSlope.comp (h : HasSlope S γ) (r : C(Circle, Circle)) (hr : Injective r) :
    HasSlope S (γ ∘ r) := by
  obtain ⟨f, g, hf, ⟨H⟩, hg, hcl⟩ := h
  refine ⟨f.comp r, g.comp r, fun z => hf (r z),
    ⟨H.comp (ContinuousMap.Homotopy.refl r)⟩, hg.comp hr, ?_⟩
  rwa [show range (fun z => ((g.comp r) z : X)) = range fun z => (g z : X) from
    (Canon.surjective_of_injective_circle r.continuous hr).range_comp fun z => (g z : X)]

/-- A loop beside one whose slope a fibration has, in the same boundary torus, has that slope. -/
theorem HasSlope.of_disjoint (h : HasSlope S γ) {D : Set X}
    (hD : D ⊆ Canon.manifoldBoundary 3 X) (e : D ≃ₜ Circle × Circle) (hγ : ∀ z, γ z ∈ D)
    (hγ' : ∀ z, γ' z ∈ D) (hc : Continuous γ) (hc' : Continuous γ') (hi : Injective γ)
    (hi' : Injective γ')
    (hn : ¬ (⟨γ, hc⟩ : C(Circle, X)).Nullhomotopic)
    (hn' : ¬ (⟨γ', hc'⟩ : C(Circle, X)).Nullhomotopic)
    (hd : Disjoint (range γ) (range γ')) : HasSlope S γ' := by
  let k : C(Circle, D) := ⟨fun z => ⟨γ z, hγ z⟩, hc.subtype_mk _⟩
  let k' : C(Circle, D) := ⟨fun z => ⟨γ' z, hγ' z⟩, hc'.subtype_mk _⟩
  let j : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(D, Canon.manifoldBoundary 3 X) := ⟨inclusion hD, continuous_inclusion hD⟩
  have hdk : Disjoint (range k) (range k') := disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
    disjoint_left.1 hd ⟨z, rfl⟩ ⟨z', congrArg Subtype.val (hz'.trans hz.symm)⟩
  obtain ⟨f, g, hf, hfg, hg, hcl⟩ := h
  have hfk : f = i.comp k := ContinuousMap.ext fun z => Subtype.ext (hf z)
  have hrev := injective_circlePower_neg_one
  rcases homotopic_or_of_disjoint e (c := k') (c' := k)
    (fun x y h => hi' (congrArg Subtype.val h)) (fun x y h => hi (congrArg Subtype.val h))
    (fun h' => hn' (h'.comp_right j)) (fun h' => hn (h'.comp_right j)) hdk.symm with h' | h'
  · exact ⟨i.comp k', g, fun z => rfl,
      ((ContinuousMap.Homotopic.refl i).comp h').trans (hfk ▸ hfg), hg, hcl⟩
  · refine ⟨i.comp k', g.comp (circlePower (-1)), fun z => rfl, ?_, hg.comp hrev, ?_⟩
    · refine ((ContinuousMap.Homotopic.refl i).comp h').trans ?_
      rw [← ContinuousMap.comp_assoc, ← hfk]
      exact hfg.comp (.refl _)
    · rwa [show range (fun z => ((g.comp (circlePower (-1))) z : X)) = range fun z => (g z : X) from
        (Canon.surjective_of_injective_circle (circlePower (-1)).continuous hrev).range_comp
          fun z => (g z : X)]

end NormalSurfaces.TorusUniqueness

end
