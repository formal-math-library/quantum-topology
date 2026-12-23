import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# An orientation extends over a point

In dimension at least two a punctured ball is connected, so oriented charts off an interior point
read a chart around that point with one local class. Correcting the chart by a change of that
class gives an oriented atlas of the whole manifold.
-/

noncomputable section

open Set Metric Topology Filter Module

namespace Canon

variable {n : ℕ}

/-- The inverse of a change of coordinates that preserves orientation preserves orientation. -/
theorem isOrientationPreservingAt_symm
    (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ g.source) (h : IsOrientationPreservingAt g p) :
    IsOrientationPreservingAt g.symm (g p) := by
  obtain ⟨K, hK⟩ := exists_hasLocalClass g.continuousOn_symm g.symm.injOn
    (g.open_target.mem_nhds (g.map_source hp))
  have hcomp := HasLocalClass.comp hK h (g.continuousAt hp)
    (OpenPartialHomeomorph.eventually_continuousAt g.symm (g.map_source hp)) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_target.mem_nhds (g.map_source hp)),
        self_mem_nhdsWithin] with y hy hne h
      exact hne (g.symm.injOn hy (g.map_source hp) h))
  rw [sphereClassComp_sphereToPunctured] at hcomp
  exact hK.of_homotopic (HasLocalClass.homotopic
    (hcomp.congr ((g.open_source.eventually_mem hp).mono fun y hy => g.left_inv hy))
    (isOrientationPreservingAt_id p))

/-- The local class of a composite of two partial homeomorphisms of Euclidean space. -/
theorem hasLocalClass_trans
    (f g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ (f.trans g).source)
    {F G : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (hF : HasLocalClass f p F) (hG : HasLocalClass g (f p) G) :
    HasLocalClass (f.trans g) p (sphereClassComp G F) := by
  have hp2 : f p ∈ g.source := hp.2
  show HasLocalClass (g ∘ f) p _
  refine HasLocalClass.comp hG hF (f.continuousAt hp.1)
    (OpenPartialHomeomorph.eventually_continuousAt g hp2) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_source.mem_nhds hp2),
    self_mem_nhdsWithin] with y hy hne h
  exact hne (g.injOn hy hp2 h)

variable [NeZero n] {M : Type*} [TopologicalSpace M]

/-- An oriented atlas of the interior without one of its points, in dimension at least two, shows
that the manifold is orientable. -/
theorem isOrientableManifold_of_puncture (hn : 1 < n)
    (hM : IsTopologicalManifoldWithBoundary n M) {c : M} (hc : c ∈ manifoldInterior n M)
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))))
    (hA : ∀ x ∈ manifoldInterior n M, x ≠ c → ∃ e ∈ A, x ∈ e.source)
    (hcA : ∀ e ∈ A, c ∉ e.source)
    (hAA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      IsOrientationPreservingAt (e' ∘ e.symm) (e x)) :
    IsOrientableManifold n M := by
  obtain ⟨ψ₀, hcψ⟩ := hc
  obtain ⟨R, hR, hRt⟩ :=
    Metric.mem_nhds_iff.1 (ψ₀.open_target.mem_nhds (ψ₀.map_source hcψ))
  set a := ψ₀ c
  let D : Set (EuclideanSpace ℝ (Fin n)) := ball a R \ {a}
  have hD : IsPreconnected D := isPreconnected_ball_diff_center
    (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn) a R
  -- each point of the punctured ball is a point off `c`, read by some chart
  let t (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) := ψ₀.symm.trans e
  have hcov : ∀ p ∈ D, ∃ e ∈ A, p ∈ (t e).source := fun p hp => by
    have hpt := hRt hp.1
    obtain ⟨e, he, hpe⟩ := hA (ψ₀.symm p)
      ⟨ψ₀, ψ₀.map_target hpt⟩ fun h => hp.2 (by
        rw [mem_singleton_iff, ← ψ₀.right_inv hpt, h])
    exact ⟨e, he, hpt, hpe⟩
  have hany : ∀ e ∈ A, ∀ e' ∈ A, ∀ p, p ∈ (t e).source → p ∈ (t e').source → ∀ F,
      HasLocalClass (t e) p F → HasLocalClass (t e') p F := by
    intro e he e' he' p hp hp' F hF
    have hsrc : p ∈ ((t e).trans (e.symm.trans e')).source :=
      ⟨hp, e.map_source hp.2, show e.symm (e (ψ₀.symm p)) ∈ e'.source by
        rw [e.left_inv (show ψ₀.symm p ∈ e.source from hp.2)]; exact hp'.2⟩
    refine ((hasLocalClass_trans (t e) (e.symm.trans e') hsrc hF
      (hAA e he e' he' (ψ₀.symm p) ⟨hp.2, hp'.2⟩)).of_homotopic
        (sphereClassComp_left_homotopic F)).congr ?_
    filter_upwards [(t e).open_source.mem_nhds hp] with q hq
    exact congrArg e' (e.left_inv hq.2)
  obtain ⟨p₀, hp₀⟩ : D.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
    have hv' := norm_pos_iff.2 hv
    refine ⟨a + (R / 2 * ‖v‖⁻¹) • v, ?_, by simp [hv, hR.ne']⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith
  obtain ⟨e₀, he₀, hpe₀⟩ := hcov p₀ hp₀
  obtain ⟨F, hF⟩ := exists_hasLocalClass (t e₀).continuousOn (t e₀).injOn
    ((t e₀).open_source.mem_nhds hpe₀)
  have hall : ∀ p ∈ D, ∀ e ∈ A, p ∈ (t e).source → HasLocalClass (t e) p F := by
    let P (p : EuclideanSpace ℝ (Fin n)) : Prop :=
      ∀ e ∈ A, p ∈ (t e).source → HasLocalClass (t e) p F
    have hP : ∀ x ∈ D, ∀ y ∈ D, (P x ↔ P y) := fun x hx y hy => by
      refine hD.induction₂ (fun x y => P x ↔ P y) (fun x hx => ?_)
        (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hx hy
      obtain ⟨e, he, hxe⟩ := hcov x hx
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((t e).open_source.mem_nhds hxe)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
      have key := hasLocalClass_iff_of_isPreconnected (F := F) isOpen_ball
        (convex_ball x r).isPreconnected ((t e).continuousOn.mono hsub) ((t e).injOn.mono hsub)
        (mem_ball_self hr) hy
      exact ⟨fun h e' he' hy' => hany e he e' he' y (hsub hy) hy' F (key.1 (h e he hxe)),
        fun h e' he' hx' => hany e he e' he' x hxe hx' F (key.2 (h e he (hsub hy)))⟩
    exact fun p hp => (hP p₀ hp₀ p hp).1 fun e he he' => hany e₀ he₀ e he p₀ hpe₀ he' F hF
  -- the corrected chart
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 ((t e₀).open_source.mem_nhds hpe₀)
  let s : ℝ := ρ / R
  have hs : 0 < s := div_pos hρ hR
  let α : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    ((Homeomorph.addRight (-a)).trans (Homeomorph.smulOfNeZero s hs.ne')).trans
      (Homeomorph.addRight p₀)
  have hα : ∀ p, α p = s • (p - a) + p₀ := fun p => by
    simp [α, sub_eq_add_neg]
  have hαball : ∀ p ∈ ball a R, α p ∈ ball p₀ ρ := fun p hp => by
    rw [mem_ball_iff_norm, hα, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖p - a‖ < s * R := mul_lt_mul_of_pos_left (mem_ball_iff_norm.1 hp) hs
      _ = ρ := div_mul_cancel₀ ρ hR.ne'
  let g := (t e₀).restrOpen (ball p₀ ρ) isOpen_ball
  let χ := ((ψ₀.trans (OpenPartialHomeomorph.ofSet (ball a R) isOpen_ball)).trans
    α.toOpenPartialHomeomorph).trans g
  have hχs : ∀ x, x ∈ χ.source ↔ x ∈ ψ₀.source ∧ ψ₀ x ∈ ball a R := fun x => by
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, -⟩, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨h1, h2⟩, trivial⟩, hρt (hαball _ h2), hαball _ h2⟩
  have hχa : ∀ x, χ x = t e₀ (α (ψ₀ x)) := fun x => rfl
  obtain ⟨K, hK⟩ := exists_hasLocalClass g.continuousOn_symm g.symm.injOn
    (g.open_target.mem_nhds (g.map_source (show p₀ ∈ g.source from ⟨hpe₀, mem_ball_self hρ⟩)))
  have hgF : HasLocalClass g p₀ F := hF.congr (Eventually.of_forall fun _ => rfl)
  have hFK : (sphereClassComp F K).Homotopic (sphereToPunctured n) := by
    have hm : g p₀ ∈ (g.symm.trans g).source :=
      ⟨g.map_source ⟨hpe₀, mem_ball_self hρ⟩, show g.symm (g p₀) ∈ g.source by
        rw [g.left_inv ⟨hpe₀, mem_ball_self hρ⟩]; exact ⟨hpe₀, mem_ball_self hρ⟩⟩
    have := hasLocalClass_trans g.symm g hm hK
      (by rwa [g.left_inv ⟨hpe₀, mem_ball_self hρ⟩])
    exact HasLocalClass.homotopic (this.congr
      ((g.open_target.eventually_mem hm.1).mono fun y hy => g.right_inv hy))
      (isOrientationPreservingAt_id _)
  have hgK : ∀ q ∈ g.target, HasLocalClass g.symm q K := fun q hq => by
    have hsrc : g.source = ball p₀ ρ := inter_eq_right.2 hρt
    have hpre : IsPreconnected g.target := by
      rw [← g.image_source_eq_target, hsrc]
      exact (convex_ball p₀ ρ).isPreconnected.image _ (g.continuousOn.mono hsrc.ge)
    exact (hasLocalClass_iff_of_isPreconnected g.open_target hpre g.continuousOn_symm
      g.symm.injOn (g.map_source ⟨hpe₀, mem_ball_self hρ⟩) hq).1 hK
  have hαs : ∀ p, HasLocalClass α.symm p (sphereToPunctured n) := fun p => by
    have hlin : ∀ q, α.symm q = s⁻¹ • (q - p₀) + a := fun q => α.injective (by
      rw [α.apply_symm_apply, hα, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hs.ne',
        one_smul, sub_add_cancel])
    let F' : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
      ⟨fun u => ⟨s⁻¹ • (u : EuclideanSpace ℝ (Fin n)),
        smul_ne_zero (inv_ne_zero hs.ne') (ne_of_mem_sphere u.2 one_ne_zero)⟩,
        (continuous_subtype_val.const_smul s⁻¹).subtype_mk _⟩
    refine (hasLocalClass_of_injOn (F := F') one_pos α.symm.continuous.continuousOn
      α.symm.injective.injOn fun u => ?_).of_homotopic ?_
    · simp only [hlin, one_smul]
      show s⁻¹ • (u : EuclideanSpace ℝ (Fin n)) = _
      module
    · refine homotopic_of_family (fun τ u => ((1 - τ) * s⁻¹ + τ) • (u : EuclideanSpace ℝ (Fin n)))
        (by fun_prop) (fun τ u => smul_ne_zero ?_ (ne_of_mem_sphere u.2 one_ne_zero))
        (fun u => by simp [F']) (fun u => by simp [sphereToPunctured])
      have : 0 < s⁻¹ := inv_pos.2 hs
      rcases τ.2.2.lt_or_eq with h | h
      · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) this) τ.2.1).ne'
      · simp [h]
  -- the corrected chart against the others
  have hχe : ∀ e ∈ A, ∀ x ∈ χ.source ∩ e.source,
      IsOrientationPreservingAt (e ∘ χ.symm) (χ x) := by
    rintro e he x ⟨hxχ, hxe⟩
    obtain ⟨hx0, hxb⟩ := (hχs x).1 hxχ
    have hxc : x ≠ c := fun h => hcA e he (h ▸ hxe)
    have hpD : ψ₀ x ∈ D := ⟨hxb, fun h => hxc (ψ₀.injOn hx0 hcψ h)⟩
    have hpe : ψ₀ x ∈ (t e).source :=
      ⟨ψ₀.map_source hx0, show ψ₀.symm (ψ₀ x) ∈ e.source by rwa [ψ₀.left_inv hx0]⟩
    have hg : α (ψ₀ x) ∈ g.source := ⟨hρt (hαball _ hxb), hαball _ hxb⟩
    have hq : χ x ∈ g.target := g.map_source hg
    have hback : α.symm (g.symm (χ x)) = ψ₀ x := by
      rw [hχa]
      show α.symm (g.symm (g (α (ψ₀ x)))) = _
      rw [g.left_inv hg, α.symm_apply_apply]
    let u := g.symm.trans α.symm.toOpenPartialHomeomorph
    have hu : χ x ∈ u.source := ⟨hq, trivial⟩
    have hux : u (χ x) = ψ₀ x := hback
    have hu' := hasLocalClass_trans g.symm α.symm.toOpenPartialHomeomorph hu (hgK _ hq) (hαs _)
    have hm : χ x ∈ (u.trans (t e)).source := ⟨hu, show u (χ x) ∈ (t e).source by rwa [hux]⟩
    have h := (hasLocalClass_trans u (t e) hm (hu'.of_homotopic (sphereClassComp_left_homotopic K))
      (by rw [hux]; exact hall _ hpD e he hpe)).of_homotopic hFK
    exact h.congr (Eventually.of_forall fun q => rfl)
  refine ⟨hM, insert χ A, fun x hx => ?_, ?_⟩
  · rcases eq_or_ne x c with rfl | h
    · exact ⟨χ, mem_insert _ _, (hχs x).2 ⟨hcψ, mem_ball_self hR⟩⟩
    · obtain ⟨e, he, hxe⟩ := hA x hx h
      exact ⟨e, mem_insert_of_mem _ he, hxe⟩
  · rintro e (rfl | he) e' (rfl | he') x hx
    · exact HasLocalClass.congr (isOrientationPreservingAt_id _)
        ((χ.open_target.eventually_mem (χ.map_source hx.1)).mono fun y hy => (χ.right_inv hy).symm)
    · exact hχe e' he' x hx
    · have hs' : χ x ∈ (χ.symm.trans e).source :=
        ⟨χ.map_source hx.2, show χ.symm (χ x) ∈ e.source by rw [χ.left_inv hx.2]; exact hx.1⟩
      have := isOrientationPreservingAt_symm (χ.symm.trans e) hs' (hχe e he x hx.symm)
      rwa [show (χ.symm.trans e) (χ x) = e x from congrArg e (χ.left_inv hx.2)] at this
    · exact hAA e he e' he' x hx

end Canon

end
