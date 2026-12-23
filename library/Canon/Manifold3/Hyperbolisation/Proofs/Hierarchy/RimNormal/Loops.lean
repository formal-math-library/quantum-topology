/-
Closed curves from loops, and two arcs with a common third.
-/
import Canon.Lemmas.Port.Topology.CircleMapLoop

/-!
# Closed curves made of arcs

A loop parametrised by the unit interval is a closed curve, a family of such loops a homotopy of
closed curves. If two arcs of a closed curve from one of its points to another each bound a null
closed curve with a third arc, the closed curve is null.

## Main results

* `Manifold3.Hyperbolisation.exists_circleMap_of_loop`: the closed curve of a loop.
* `Manifold3.Hyperbolisation.homotopic_of_loops`: a family of loops.
* `Manifold3.Hyperbolisation.nullhomotopic_of_two_arcs`: the two arcs.
-/

noncomputable section

open Set Function Topology
open scoped Real unitInterval

namespace Manifold3.Hyperbolisation

variable {X : Type*} [TopologicalSpace X]

/-- The closed curve of a loop. -/
theorem exists_circleMap_of_loop {l : ℝ → X} (hl : ContinuousOn l (Icc 0 1)) (he : l 0 = l 1) :
    ∃ k : C(Circle, X), (∀ t ∈ Icc (0 : ℝ) 1, k (Circle.exp (2 * π * t)) = l t) ∧
      range k = l '' Icc 0 1 ∧ (InjOn l (Ico 0 1) → Injective k) := by
  let p : Path (l 0) (l 0) :=
    { toFun := fun t => l t
      continuous_toFun := hl.comp_continuous continuous_subtype_val fun t => t.2
      source' := rfl
      target' := he.symm }
  refine ⟨p.circleCurve', fun t ht => p.circleCurve_exp' ⟨t, ht⟩, ?_, fun hi u v huv => ?_⟩
  · rw [← Port.surjective_exp_two_pi.range_comp, image_eq_range]
    exact congrArg range (funext fun t => p.circleCurve_exp' t)
  obtain ⟨s, rfl⟩ := Port.surjective_exp_two_pi u
  obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi v
  have key : ∀ s : I, ∃ s' : I, (s' : ℝ) ∈ Ico (0 : ℝ) 1 ∧
      Circle.exp (2 * π * s') = Circle.exp (2 * π * s) := fun s => by
    rcases s.2.2.lt_or_eq with h | h
    · exact ⟨s, ⟨s.2.1, h⟩, rfl⟩
    · exact ⟨0, by simp, by simp [h]⟩
  obtain ⟨s', hs', hes⟩ := key s
  obtain ⟨t', ht', het⟩ := key t
  show Circle.exp (2 * π * s) = Circle.exp (2 * π * t)
  simp only at huv
  rw [← hes, ← het] at huv ⊢
  rw [p.circleCurve_exp', p.circleCurve_exp'] at huv
  rw [hi hs' ht' huv]

/-- A family of loops is a homotopy of their closed curves. -/
theorem homotopic_of_loops {L : ℝ × ℝ → X} (hL : ContinuousOn L (Icc 0 1 ×ˢ Icc 0 1))
    (he : ∀ r ∈ Icc (0 : ℝ) 1, L (r, 0) = L (r, 1)) {f g : C(Circle, X)}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, f (Circle.exp (2 * π * t)) = L (0, t))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g (Circle.exp (2 * π * t)) = L (1, t)) : f.Homotopic g := by
  have hsec : ∀ r : I, ContinuousOn (fun t => L (r, t)) (Icc 0 1) := fun r =>
    hL.comp (by fun_prop) fun t ht => ⟨r.2, ht⟩
  choose k hk hkr hki using fun r : I => exists_circleMap_of_loop (hsec r) (he r r.2)
  have hq : IsQuotientMap fun w : I × I => (w.1, Circle.exp (2 * π * w.2)) :=
    IsQuotientMap.of_surjective_continuous
      (Function.surjective_id.prodMap Port.surjective_exp_two_pi) (by fun_prop)
  refine ⟨⟨⟨fun w => k w.1 w.2, hq.continuous_iff.2 ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact (hL.comp_continuous (f := fun w : I × I => ((w.1 : ℝ), (w.2 : ℝ))) (by fun_prop)
      fun w => ⟨w.1.2, w.2.2⟩).congr fun w => (hk w.1 w.2 w.2.2).symm
  · obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z
    exact (hk 0 t t.2).trans (hf t t.2).symm
  · obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z
    exact (hk 1 t t.2).trans (hg t t.2).symm

/-- A point of the loop that goes along one arc and back along the other. -/
theorem trans_symm_apply {a b : X} (p q : Path a b) (t : I) :
    (p.trans q.symm) t = if (t : ℝ) ≤ 1 / 2 then p.extend (2 * t) else q.extend (2 - 2 * t) := by
  rw [Path.trans_apply]
  split_ifs with h
  · exact (p.extend_apply _).symm
  · have h2 : 2 * (t : ℝ) - 1 ∈ I := ⟨by linarith [not_le.1 h], by linarith [t.2.2]⟩
    rw [Path.symm_apply]
    refine (q.extend_extends' (σ ⟨_, h2⟩)).symm.trans (congrArg q.extend ?_)
    show 1 - (2 * (t : ℝ) - 1) = 2 - 2 * t
    ring

/-- **Two arcs.** A closed curve with parameter `γ` of period one is null when, for a third arc
`δ` from `γ 0` to `γ β`, both closed curves made of it and an arc of `γ` are. -/
theorem nullhomotopic_of_two_arcs {γ δ : ℝ → X} (hγ : Continuous γ) {β : ℝ}
    (hper : Periodic γ 1) (hδ : ContinuousOn δ (Icc 0 1)) (hδ0 : δ 0 = γ 0) (hδ1 : δ 1 = γ β)
    {k₁ k₂ c : C(Circle, X)}
    (hk₁ : ∀ t ∈ Icc (0 : ℝ) 1, k₁ (Circle.exp (2 * π * t)) =
      if t ≤ 1 / 2 then δ (2 * t) else γ (β * (2 - 2 * t)))
    (hk₂ : ∀ t ∈ Icc (0 : ℝ) 1, k₂ (Circle.exp (2 * π * t)) =
      if t ≤ 1 / 2 then δ (2 * t) else γ ((β - 1) * (2 - 2 * t)))
    (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t)
    (h₁ : k₁.Nullhomotopic) (h₂ : k₂.Nullhomotopic) : c.Nullhomotopic := by
  have hβ : γ (β - 1) = γ β := hper.sub_eq β
  let d : Path (γ 0) (γ β) :=
    { toFun := fun t => δ t
      continuous_toFun := hδ.comp_continuous continuous_subtype_val fun t => t.2
      source' := hδ0
      target' := hδ1 }
  let p : Path (γ 0) (γ β) :=
    { toFun := fun t => γ (β * t)
      continuous_toFun := hγ.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let q : Path (γ 0) (γ β) :=
    { toFun := fun t => γ ((β - 1) * t)
      continuous_toFun := hγ.comp (by fun_prop)
      source' := by simp
      target' := by simp [hβ] }
  -- a null curve makes its two arcs homotopic
  have key : ∀ (r : Path (γ 0) (γ β)) (k : C(Circle, X)),
      (∀ t : I, k (Circle.exp (2 * π * t)) = (d.trans r.symm) t) → k.Nullhomotopic →
      d.Homotopic r := fun r k hk hn => by
    have hcurve : (d.trans r.symm).circleCurve' = k := ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z
      exact ((d.trans r.symm).circleCurve_exp' t).trans (hk t).symm
    have h := Port.homotopic_refl_of_nullhomotopic_circleCurve (hcurve ▸ hn)
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h' := Path.Homotopic.Quotient.eq.2 h
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h'
    calc Path.Homotopic.Quotient.mk d
        = ((Path.Homotopic.Quotient.mk d).trans (Path.Homotopic.Quotient.mk r).symm).trans
            (Path.Homotopic.Quotient.mk r) := by
          simp [Path.Homotopic.Quotient.trans_assoc]
      _ = Path.Homotopic.Quotient.mk r := by
          rw [h', ← Path.Homotopic.Quotient.mk_trans]
          exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reflTrans r⟩
  have hext : ∀ {a b : X} (r : Path a b) (f : ℝ → X), (∀ t : I, r t = f t) →
      ∀ s ∈ Icc (0 : ℝ) 1, r.extend s = f s := fun r f hf s hs =>
    (r.extend_apply hs).trans (hf ⟨s, hs⟩)
  have hdp : d.Homotopic p := key p k₁ (fun t => by
    rw [hk₁ t t.2, trans_symm_apply]
    split_ifs with h
    · rw [hext d δ (fun _ => rfl) _ ⟨by linarith [t.2.1], by linarith⟩]
    · rw [hext p (fun s => γ (β * s)) (fun _ => rfl) _ ⟨by linarith [t.2.2], by linarith⟩]) h₁
  have hdq : d.Homotopic q := key q k₂ (fun t => by
    rw [hk₂ t t.2, trans_symm_apply]
    split_ifs with h
    · rw [hext d δ (fun _ => rfl) _ ⟨by linarith [t.2.1], by linarith⟩]
    · rw [hext q (fun s => γ ((β - 1) * s)) (fun _ => rfl) _ ⟨by linarith [t.2.2], by linarith⟩]) h₂
  -- once round `γ` is homotopic to the first arc and back along the second
  let full : Path (γ 0) (γ 0) :=
    { toFun := fun t => γ t
      continuous_toFun := hγ.comp continuous_subtype_val
      source' := by simp
      target' := by simpa using (hper 0) }
  have hfull : full.Homotopic (p.trans q.symm) := by
    let u : Path (0 : ℝ) 1 :=
      { toFun := fun t => t
        continuous_toFun := continuous_subtype_val
        source' := rfl
        target' := rfl }
    let v : Path (0 : ℝ) β :=
      { toFun := fun t => β * t
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    let w : Path β (1 : ℝ) :=
      { toFun := fun t => (β - 1) * (σ t : ℝ) + 1
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have h := (SimplyConnectedSpace.paths_homotopic u (v.trans w)).map ⟨γ, hγ⟩
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h' := Path.Homotopic.Quotient.eq.2 (h.pathCast (show γ 0 = γ 0 from rfl)
      (show γ 0 = γ 1 from by simpa using (hper 0).symm))
    convert h' using 2
    · exact Path.ext (funext fun t => rfl)
    refine Path.ext (funext fun t => ?_)
    show (p.trans q.symm) t = γ ((v.trans w) t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · rw [Path.symm_apply]
      exact (hper _).symm
  have hnull : full.Homotopic (Path.refl _) := by
    refine hfull.trans ?_
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.eq.2 hdp, ← Path.Homotopic.Quotient.eq.2 hdq,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    exact (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reflTransSymm d⟩).symm
  have hcurve : full.circleCurve' = c := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z
    exact (full.circleCurve_exp' t).trans (hc t).symm
  have hrefl : (Path.refl (γ 0)).circleCurve' = ContinuousMap.const Circle (γ 0) :=
    ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := Port.surjective_exp_two_pi z
      exact (Path.refl (γ 0)).circleCurve_exp' t
  exact hcurve ▸ ⟨γ 0, hrefl ▸ Port.homotopic_circleCurve hnull⟩

end Manifold3.Hyperbolisation

end
