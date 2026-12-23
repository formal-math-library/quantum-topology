/-
Diffeomorphisms of the annulus and motions of its boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.BoundaryAngle
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Motion
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.TopManifold.Boundary

/-!
# Diffeomorphisms of the annulus

An orientation-preserving diffeomorphism of the annulus which carries each boundary circle to itself
is homotopic to the identity through maps that do so, and so ends a motion of the boundary.

## Main results

* `StatementNotions.OpenModuli.hasMotion_of_annulus`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A self-map of the cylinder which keeps both ends and turns the points of the lower end by a
continuous angle is homotopic to the identity through maps that keep both ends. -/
theorem exists_homotopy_cylinder {Φ : C(Circle × I, Circle × I)} (h0 : ∀ y, (Φ (y, 0)).2 = 0)
    (h1 : ∀ y, (Φ (y, 1)).2 = 1) {v : C(Circle, ℝ)}
    (hv : ∀ y, (Φ (y, 0)).1 = Circle.exp (v y) * y) :
    ∃ H : C(I × (Circle × I), Circle × I), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = Φ x) ∧
      ∀ t y, (H (t, (y, 0))).2 = 0 ∧ (H (t, (y, 1))).2 = 1 := by
  let G : C(I × Circle, Circle) := ⟨fun w => (Φ (w.2, w.1)).1 / w.2, by fun_prop⟩
  have hG : ∀ y, G (0, y) = Circle.exp (v y) := fun y => by
    show (Φ (y, 0)).1 / y = _
    rw [hv, mul_div_cancel_right]
  obtain ⟨V, hV0, hV⟩ : ∃ V : C(I × Circle, ℝ), (∀ y, V (0, y) = v y) ∧
      ∀ w, Circle.exp (V w) = G w :=
    ⟨Circle.isCoveringMap_exp.liftHomotopy G v hG, Circle.isCoveringMap_exp.liftHomotopy_zero _ _ _,
      congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G v hG)⟩
  have hmem : ∀ w : I × (Circle × I), (1 - w.1 : ℝ) * w.2.2 + w.1 * (Φ w.2).2 ∈ I := fun w =>
    convex_Icc (0 : ℝ) 1 w.2.2.2 (Φ w.2).2.2 (sub_nonneg.2 w.1.2.2) w.1.2.1 (sub_add_cancel _ _)
  refine ⟨⟨fun w => (Circle.exp (w.1 * V (w.2.2, w.2.1)) * w.2.1, ⟨_, hmem w⟩), ?_⟩, fun x => ?_,
    fun x => ?_, fun t y => ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · exact Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) hmem)
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · show Circle.exp ((0 : ℝ) * V (x.2, x.1)) * x.1 = x.1
      rw [zero_mul, Circle.exp_zero, one_mul]
    · show (1 - 0 : ℝ) * x.2 + 0 * (Φ x).2 = x.2
      ring
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · show Circle.exp ((1 : ℝ) * V (x.2, x.1)) * x.1 = (Φ x).1
      rw [one_mul, hV]
      exact div_mul_cancel _ _
    · show (1 - 1 : ℝ) * x.2 + 1 * (Φ x).2 = (Φ x).2
      ring
  · show (1 - t : ℝ) * (0 : I) + t * (Φ (y, 0)).2 = (0 : I)
    rw [h0]
    simp
  · show (1 - t : ℝ) * (1 : I) + t * (Φ (y, 1)).2 = (1 : I)
    rw [h1]
    simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The boundary of a cylinder consists of its ends. -/
theorem mem_boundary_cylinder_iff (e : S ≃ₜ Circle × I) (x : S) :
    x ∈ (𝓡∂ 2).boundary S ↔ (e x).2 = 0 ∨ (e x).2 = 1 := by
  have h := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 1) (x := (e x).1) (y := (e x).2)
    (TopManifold.exists_chart_circle _) ⟨chartAt (EuclideanHalfSpace 1) _, mem_chart_source _ _⟩
  rw [TopManifold.boundary_unitInterval] at h
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.preimage_boundary e]
  exact h

/-- A homotopy from the identity through maps that keep the boundary is a motion of it. -/
theorem hasMotion_of_homotopy (H : C(I × S, S)) (h0 : ∀ x, H (0, x) = x)
    (hb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, H (t, x) ∈ (𝓡∂ 2).boundary S) :
    HasMotion ∅ fun x => H (1, x) :=
  ⟨fun w => ⟨H (w.1, w.2), hb _ _ w.2.2⟩, Continuous.subtype_mk (by fun_prop) _,
    fun x => Subtype.ext (h0 x), fun _ => rfl, fun _ _ hx => hx.elim, fun x y p =>
      ⟨⟨fun w => H (w.1, p w.2), by fun_prop⟩, fun _ => h0 _, fun _ => rfl,
        fun t => congrArg (fun z => H (t, z)) p.source,
        fun t => congrArg (fun z => H (t, z)) p.target⟩⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Motions of annuli.** -/
theorem hasMotion_of_annulus (e : S ≃ₜ Circle × I) {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (hφ : o.Preserves o φ)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x) :
    HasMotion ∅ φ := by
  have hbd := mem_boundary_cylinder_iff e
  -- connected parts of the boundary have constant height
  have hheight : ∀ {A : Set S}, IsPreconnected A → A ⊆ (𝓡∂ 2).boundary S → ∀ x ∈ A, ∀ y ∈ A,
      (e x).2 = (e y).2 := fun {A} hA hAb x hx y hy =>
    (toFinite ({0, 1} : Set I)).countable.isTotallyDisconnected _
      (image_subset_iff.2 fun z hz => (hbd z).1 (hAb hz))
      (hA.image (fun x => (e x).2) (continuous_snd.comp e.continuous).continuousOn)
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have hφ2 : ∀ x ∈ (𝓡∂ 2).boundary S, (e (φ x)).2 = (e x).2 := fun x hx =>
    hheight isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _ (hb x hx) _
      (mem_connectedComponentIn hx)
  -- the lower end is a boundary circle
  obtain ⟨c, hc, hinj, -, hsurj⟩ := exists_circle_collars o
  let k : Circle → S := fun z => e.symm (z, 0)
  have hk : Continuous k := e.symm.continuous.comp (by fun_prop)
  have hk2 : ∀ z, e (k z) = (z, 0) := fun z => e.apply_symm_apply _
  have hkb : ∀ z, (𝓡∂ 2).IsBoundaryPoint (k z) := fun z => (hbd _).2 (Or.inl (by rw [hk2]))
  obtain ⟨i, y₀, hy₀⟩ := hsurj (k 1) (hkb 1)
  have hcc : Continuous fun y => c i (halfLineMk 0, y) :=
    (hc i).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hc2 : ∀ y, (e (c i (halfLineMk 0, y))).2 = 0 := fun y => by
    rw [hheight (isPreconnected_range hcc) (range_subset_iff.2 (isBoundaryPoint_end (hc i))) _
      (mem_range_self y) _ (mem_range_self y₀), hy₀, hk2]
  have hlow : ∀ x, (e x).2 = 0 → ∃ y, x = c i (halfLineMk 0, y) := fun x hx => by
    obtain ⟨y, hy⟩ := exists_eq_end (hc i) hk hkb hy₀.symm (e x).1
    exact ⟨y, (e.injective ((show e x = ((e x).1, 0) from Prod.ext rfl hx).trans
      (hk2 _).symm)).trans hy⟩
  -- coordinates of the annulus that extend the angle of this circle
  let α : Circle → Circle := fun y => (e (c i (halfLineMk 0, y))).1
  have hα : Bijective α := ⟨fun y y' h => congrArg Prod.snd (hinj i (e.injective
    (Prod.ext h ((hc2 y).trans (hc2 y').symm)))), fun z => by
      obtain ⟨y, hy⟩ := hlow (k z) (by rw [hk2])
      exact ⟨y, congrArg Prod.fst ((congrArg e hy).symm.trans (hk2 z))⟩⟩
  let β : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective α hα)
    (continuous_fst.comp (e.continuous.comp hcc))
  let e' : S ≃ₜ Circle × I := e.trans (β.symm.prodCongr (Homeomorph.refl I))
  have he' : ∀ y, e' (c i (halfLineMk 0, y)) = (y, 0) := fun y =>
    Prod.ext (β.symm_apply_apply y) (hc2 y)
  have he'' : ∀ y, e'.symm (y, 0) = c i (halfLineMk 0, y) := fun y => by
    rw [← he', e'.symm_apply_apply]
  have hbd' : ∀ p : Circle × I, e'.symm p ∈ (𝓡∂ 2).boundary S ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [mem_boundary_cylinder_iff e', e'.apply_symm_apply]
  have hφ2' : ∀ p : Circle × I, p.2 = 0 ∨ p.2 = 1 → (e' (φ (e'.symm p))).2 = p.2 := fun p hp =>
    (hφ2 _ ((hbd' p).2 hp)).trans (show (e' (e'.symm p)).2 = p.2 by rw [e'.apply_symm_apply])
  obtain ⟨y₁, hy₁⟩ := hlow (φ (c i (halfLineMk 0, 1)))
    ((hφ2 _ (isBoundaryPoint_end (hc i) 1)).trans (hc2 1))
  obtain ⟨v, hv, hφv, -⟩ := exists_boundary_turn (hc i) (hinj i) hφ hy₁
  obtain ⟨H, hH0, hH1, hHb⟩ := exists_homotopy_cylinder
    (Φ := ⟨fun p => e' (φ (e'.symm p)), e'.continuous.comp (φ.continuous.comp e'.symm.continuous)⟩)
    (v := ⟨v, hv⟩) (fun y => hφ2' _ (Or.inl rfl)) (fun y => hφ2' _ (Or.inr rfl)) fun y => by
      show (e' (φ (e'.symm (y, 0)))).1 = Circle.exp (v y) * y
      rw [he'', hφv, he']
  have h := hasMotion_of_homotopy (⟨fun w => e'.symm (H (w.1, e' w.2)), by fun_prop⟩ : C(I × S, S))
    (fun x => (congrArg e'.symm (hH0 _)).trans (e'.symm_apply_apply x)) fun t x hx => by
      refine (hbd' _).2 (((hbd x).1 hx).imp (fun h => ?_) fun h => ?_)
      · exact (congrArg (fun p => (H (t, p)).2) (show e' x = ((e' x).1, 0) from
          Prod.ext rfl h)).trans (hHb t _).1
      · exact (congrArg (fun p => (H (t, p)).2) (show e' x = ((e' x).1, 1) from
          Prod.ext rfl h)).trans (hHb t _).2
  convert h using 1
  funext x
  show φ x = e'.symm (H (1, e' x))
  rw [hH1]
  show φ x = e'.symm (e' (φ (e'.symm (e' x))))
  rw [e'.symm_apply_apply, e'.symm_apply_apply]

end StatementNotions.OpenModuli
