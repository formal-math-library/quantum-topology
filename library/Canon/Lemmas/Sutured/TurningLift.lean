/-
The lift to the line of a map to the circle dual to `R(γ)`.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Sutured.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of maps dual to `R(γ)`

A surface homologous to `R(γ)` is the fibre of a map to the circle whose lifts along paths turn by
twice the change of the indicator of `R₊`, and not at all along loops.  So the map lifts to the
line, with the value `0` on `R₋` and `4π` on `R₊`, and the surface falls into the levels of the
lift.

## Main results

* `Circle.exists_lift_exp_of_forall_loop`: a map without turning along loops lifts on a path
  connected space.
* `Sutured.SuturedManifold.exists_turningLift`: the lift of a map dual to `R(γ)`.
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Circle

/-- On a path connected, locally path connected space a map to the circle whose lifts along loops
close up has a lift to the line with any given value at a point. -/
theorem exists_lift_exp_of_forall_loop {A : Type*} [TopologicalSpace A] [PathConnectedSpace A]
    [LocallyPathConnectedSpace A] (f : C(A, Circle))
    (hf : ∀ (c : C(I, A)) (θ : C(I, ℝ)), (∀ t, Circle.exp (θ t) = f (c t)) → c 0 = c 1 →
      θ 1 = θ 0)
    {a : A} {r : ℝ} (hr : Circle.exp r = f a) :
    ∃ θ : C(A, ℝ), θ a = r ∧ ∀ x, Circle.exp (θ x) = f x := by
  obtain ⟨θ, ⟨h0, h1⟩, -⟩ :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.existsUnique_continuousMap_lifts f a r hr
      (fun γ hγ => by
        obtain ⟨Γ, h, h'⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp γ) r
          (by simp [hγ, hr])
        exact ⟨Γ, h', h⟩)
      (fun γ γ' Γ Γ' hγ hγ' hΓ hΓ' hl hl' h1 => by
        have hexp : Circle.exp (Γ 1 - Γ' 1) = 1 := by
          have e := congrFun hl 1
          have e' := congrFun hl' 1
          simp only [Function.comp_apply, ContinuousMap.comp_apply] at e e'
          rw [Circle.exp_sub, e, e', h1, div_self']
        let p : Path a (γ 1) := ⟨γ, hγ, rfl⟩
        let p' : Path a (γ 1) := ⟨γ', hγ', h1.symm⟩
        let q : Path r (Γ 1) := ⟨Γ, hΓ, rfl⟩
        let q' : Path (Γ 1) (r + (Γ 1 - Γ' 1)) :=
          { toFun := fun t => Γ' (σ t) + (Γ 1 - Γ' 1)
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp [hΓ'] }
        have h := hf (p.trans p'.symm).toContinuousMap (q.trans q').toContinuousMap (fun t => by
            show Circle.exp ((q.trans q') t) = f ((p.trans p'.symm) t)
            simp only [Path.trans_apply]
            split_ifs with ht
            · exact congrFun hl _
            · show Circle.exp (Γ' _ + (Γ 1 - Γ' 1)) = f (γ' _)
              rw [Circle.exp_add, hexp, mul_one]
              exact congrFun hl' _)
          ((p.trans p'.symm).source.trans (p.trans p'.symm).target.symm)
        have h' : r + (Γ 1 - Γ' 1) = r :=
          ((q.trans q').target.symm.trans h).trans (q.trans q').source
        linarith)
  exact ⟨θ, h0, congrFun h1⟩

end Circle

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

open Classical in
/-- A map to the circle that is `1` on `R(γ)` and turns along paths as `R(γ)` asks has a lift to
the line that is `0` on `R₋` and `4π` on `R₊`. -/
theorem exists_turningLift (f : C(M, Circle))
    (h1 : ∀ x ∈ γ.surfaceR, f x = 1)
    (hturn : ∀ (c : C(I, M)) (θ : C(I, ℝ)), (∀ t, Circle.exp (θ t) = f (c t)) →
      (c 0 = c 1 → θ 1 = θ 0) ∧
        (c 0 ∈ γ.surfaceR → c 1 ∈ γ.surfaceR →
          θ 1 - θ 0 = 2 * Real.pi * (2 * ((if c 1 ∈ γ.rPlus then 1 else 0) -
            (if c 0 ∈ γ.rPlus then 1 else 0))))) :
    ∃ θ : C(M, ℝ), (∀ x, Circle.exp (θ x) = f x) ∧ (∀ x ∈ γ.rMinus, θ x = 0) ∧
      ∀ x ∈ γ.rPlus, θ x = 4 * Real.pi := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  let w : M → ℝ := fun x => if x ∈ γ.rPlus then 4 * Real.pi else 0
  have hw : ∀ x ∈ γ.surfaceR, Circle.exp (w x) = f x := fun x hx => by
    rw [h1 x hx]
    show Circle.exp (if x ∈ γ.rPlus then 4 * Real.pi else 0) = 1
    split_ifs
    · exact Circle.exp_eq_one.2 ⟨2, by push_cast; ring⟩
    · exact Circle.exp_zero
  -- the lift on one component
  have key : ∀ K : ConnectedComponents M,
      ∃ θ : C(ConnectedComponents.mk ⁻¹' {K}, ℝ),
        (∀ x, Circle.exp (θ x) = f x.1) ∧ ∀ x, x.1 ∈ γ.surfaceR → θ x = w x.1 := by
    intro K
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K
    let C : Set M := ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk a}
    have hC : C = connectedComponent a := connectedComponents_preimage_singleton
    have : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.1 (by
      rw [hC, ← pathComponent_eq_connectedComponent]
      exact isPathConnected_pathComponent)
    have : LocallyPathConnectedSpace C :=
      (hC ▸ isOpen_connectedComponent : IsOpen C).locallyPathConnectedSpace
    -- a base point, in `R(γ)` if possible
    have hb : ∃ b ∈ C, ∀ x ∈ C, x ∈ γ.surfaceR → b ∈ γ.surfaceR := by
      by_cases h : ∃ x ∈ C, x ∈ γ.surfaceR
      · obtain ⟨b, hb, hbR⟩ := h
        exact ⟨b, hb, fun _ _ _ => hbR⟩
      · exact ⟨a, rfl, fun x hx hxR => absurd ⟨x, hx, hxR⟩ h⟩
    obtain ⟨b, hbC, hbR⟩ := hb
    obtain ⟨r, hr, hrw⟩ : ∃ r, Circle.exp r = f b ∧ (b ∈ γ.surfaceR → r = w b) := by
      by_cases h : b ∈ γ.surfaceR
      · exact ⟨w b, hw b h, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := Circle.isAddQuotientCoveringMap_exp.surjective (f b)
        exact ⟨r, hr, fun h' => absurd h' h⟩
    obtain ⟨θ, hθb, hθ⟩ := Circle.exists_lift_exp_of_forall_loop (A := C)
      (f.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (fun c τ hτ hc => (hturn ⟨fun t => (c t).1, by fun_prop⟩ τ hτ).1 (congrArg Subtype.val hc))
      (a := ⟨b, hbC⟩) hr
    refine ⟨θ, hθ, fun x hx => ?_⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined (⟨b, hbC⟩ : C) x
    have h := (hturn ⟨fun t => (p t).1, by fun_prop⟩ ⟨fun t => θ (p t), by fun_prop⟩
      fun t => hθ _).2 (by simpa using hbR x.1 x.2 hx) (by simpa using hx)
    simp only [ContinuousMap.coe_mk, Path.source, Path.target, hθb] at h
    rw [hrw (hbR x.1 x.2 hx)] at h
    simp only [w] at h ⊢
    split_ifs at h ⊢ <;> linarith
  choose θ hθ hθR using key
  let T : M → ℝ := fun x => θ (ConnectedComponents.mk x) ⟨x, rfl⟩
  have hT : Continuous T := continuous_iff_continuousAt.2 fun x => by
    have hopen : IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) := by
      rw [connectedComponents_preimage_singleton]
      exact isOpen_connectedComponent
    refine (hopen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, rfl⟩)).1 ?_
    refine (θ (ConnectedComponents.mk x)).continuous.continuousAt.congr
      (Filter.Eventually.of_forall fun y => ?_)
    show θ (ConnectedComponents.mk x) y = T y.1
    have : ∀ (K : ConnectedComponents M) (hK : y.1 ∈ ConnectedComponents.mk ⁻¹' {K}),
        θ K ⟨y.1, hK⟩ = T y.1 := by
      rintro _ rfl
      rfl
    exact this _ y.2
  refine ⟨⟨T, hT⟩, fun x => hθ _ _, fun x hx => ?_, fun x hx => ?_⟩
  · exact (hθR _ _ (.inr hx)).trans (if_neg fun h =>
      disjoint_left.1 γ.disjoint_rPlus_rMinus h hx)
  · exact (hθR _ _ (.inl hx)).trans (if_pos hx)

end Sutured.SuturedManifold
