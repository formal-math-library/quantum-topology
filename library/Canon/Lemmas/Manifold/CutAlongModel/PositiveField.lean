/-
A field on the positive side of an oriented hypersurface.
-/
import Canon.Lemmas.Manifold.Orientation.ConvexCombination
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.VectorFieldThrough
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The positive side of an oriented hypersurface

Let `e` be an embedding of a compact oriented manifold in an oriented manifold of one dimension
more.  A vector at a point of it is on the positive side if, followed by a positive frame of the
hypersurface, it gives a positive frame.  There is a field which is on the positive side everywhere.

## Main results

* `Manifold.exists_push`: the hypersurface is moved along a field.
* `Manifold.exists_positiveField`: the field.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [CompactSpace Y]

/-- **A compact part of the interior is moved along a field.** -/
theorem exists_push {V : ∀ x : X, TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle I X)) {e : Y → X}
    (he : ContMDiff J I ∞ e) (hint : ∀ y, I.IsInteriorPoint (e y)) :
    ∃ β : ℝ × Y → X, ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ β ∧ (∀ y, β (0, y) = e y) ∧
      ∀ y, (mfderiv (𝓘(ℝ, ℝ).prod J) I β ((0 : ℝ), y) : ℝ × F →L[ℝ] E) =
        (ContinuousLinearMap.toSpanSingleton ℝ (V (e y) : E)).coprod (mfderiv J I e y) := by
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  have hec := isCompact_range he.continuous
  obtain ⟨K, hK, heK, hKi⟩ := exists_compact_between hec (I.isOpen_interior (M := X) (n := ∞)
    (by simp)) (range_subset_iff.2 hint)
  -- the field is cut off
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed I (n := (⊤ : ℕ∞))
    (isOpen_interior (s := K)).isClosed_compl hec.isClosed
    (disjoint_left.2 fun y hy hyA => hy (heK hyA))
  have hW : ContMDiff I I.tangent ∞ (fun x => (⟨x, χ x • V x⟩ : TangentBundle I X)) :=
    χ.contMDiff.smul_section hV
  obtain ⟨Θ, hΘ, hΘ0, hΘW, -⟩ := exists_contMDiff_flow hW hK (fun x hx => hKi hx) fun x hx => by
    rw [hχ0 fun h => hx (interior_subset h)]
    exact zero_smul ℝ _
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ fun p : ℝ × Y => Θ p.1 (e p.2) :=
    hΘ.comp (contMDiff_fst.prodMk (he.comp contMDiff_snd))
  refine ⟨fun p => Θ p.1 (e p.2), hβ, fun y => hΘ0 _, fun y => ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  refine (mfderiv_prod_eq_add_apply (hβ.mdifferentiableAt (by simp))).trans ?_
  have h1 : ∀ z, z = e y → (χ z • V z : E) = V (e y) := by
    rintro _ rfl
    rw [hχ1 ⟨y, rfl⟩]
    exact one_smul ℝ (V (e y) : E)
  refine congrArg₂ (fun a b : E => a + b) ?_ ?_
  · rw [(hΘW (e y) 0).mfderiv]
    exact congrArg (fun a : E => v.1 • a) (h1 (Θ 0 (e y)) (hΘ0 _))
  · rw [show (fun z => Θ 0 (e z)) = e from funext fun z => hΘ0 _]
    rfl

section Linear

variable [FiniteDimensional ℝ F] {w : _root_.Orientation ℝ (ℝ × F) (Fin (finrank ℝ (ℝ × F)))}
  {w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {L : F →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- The vectors on one side of a hyperplane are convex. -/
theorem convex_setOf_carriesOrientation : Convex ℝ {N : E | CarriesOrientation w w'
    ((ContinuousLinearMap.toSpanSingleton ℝ N).coprod L)} := by
  intro N hN N' hN' a b ha hb hab
  have h := CarriesOrientation.combo hN hN' (l := LinearMap.fst ℝ ℝ F) (v := N - N')
    (fun u => by
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        LinearMap.fst_apply]
      module) ⟨hb, by linarith⟩
  refine (congrArg (CarriesOrientation w w') (ContinuousLinearMap.ext fun u => ?_)).mp h
  obtain rfl := eq_sub_of_add_eq hab
  simp
  module

/-- There are such vectors. -/
theorem exists_carriesOrientation_coprod (hL : Injective L) (hd : finrank ℝ F + 1 = finrank ℝ E) :
    ∃ N : E, CarriesOrientation w w' ((ContinuousLinearMap.toSpanSingleton ℝ N).coprod L) := by
  obtain ⟨N, hN⟩ : ∃ N, N ∉ range L := by
    by_contra! h
    have := (LinearEquiv.ofBijective (L : F →ₗ[ℝ] E) ⟨hL, h⟩).finrank_eq
    omega
  have hb : ∀ c : ℝ, c ≠ 0 →
      Bijective ((ContinuousLinearMap.toSpanSingleton ℝ (c • N)).coprod L) := fun c hc => by
    have hi : Injective ((ContinuousLinearMap.toSpanSingleton ℝ (c • N)).coprod L) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      obtain ⟨s, v⟩ := u
      replace hu : s • c • N + L v = 0 := hu
      have hs : s = 0 := by
        by_contra hs
        refine hN ⟨-(s * c)⁻¹ • v, ?_⟩
        rw [map_smul, eq_neg_of_add_eq_zero_right hu, smul_smul, smul_neg, neg_smul, neg_neg,
          smul_smul, inv_mul_cancel₀ (mul_ne_zero hs hc), one_smul]
      subst hs
      rw [zero_smul, zero_add] at hu
      exact Prod.ext rfl (hL (hu.trans L.map_zero.symm))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((ContinuousLinearMap.toSpanSingleton ℝ (c • N)).coprod L : ℝ × F →ₗ[ℝ] E))
        (by simp [← hd, add_comm])).1 hi⟩
  rcases carriesOrientation_or_neg w w' (hb 1 one_ne_zero) with h | h
  · exact ⟨_, h⟩
  rcases carriesOrientation_or_neg w w' (hb (-1) (neg_ne_zero.2 one_ne_zero)) with h' | h'
  · exact ⟨_, h'⟩
  -- the two vectors cannot be on the same side
  obtain ⟨A, hA, -⟩ := convex_setOf_carriesOrientation h h' one_half_pos.le one_half_pos.le
    (add_halves 1)
  have h0 : A (1, 0) = A 0 := by
    rw [hA, hA]
    simp
  exact absurd (congrArg Prod.fst (A.injective h0)) one_ne_zero

end Linear

/-- **A field on the positive side of an oriented hypersurface.** -/
theorem exists_positiveField [FiniteDimensional ℝ F] [IsManifold J ∞ Y] (oX : Orientation I X)
    (oY : Orientation J Y) {e : Y → X} (he : ContMDiff J I ∞ e) (hinj : Injective e)
    (hed : ∀ y, Injective (mfderiv J I e y)) (hd : finrank ℝ F + 1 = finrank ℝ E)
    (hint : ∀ y, I.IsInteriorPoint (e y)) :
    ∃ V : ∀ x : X, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I X)) ∧
      ∀ y, CarriesOrientation (E := ℝ × F) (E' := E) ((lineOrientation.prod oY).toFun ((0 : ℝ), y))
        (oX.toFun (e y))
        ((ContinuousLinearMap.toSpanSingleton ℝ (V (e y) : E)).coprod (mfderiv J I e y)) := by
  let P : Y → E → Prop := fun y N => CarriesOrientation (E := ℝ × F) (E' := E)
    ((lineOrientation.prod oY).toFun ((0 : ℝ), y)) (oX.toFun (e y))
    ((ContinuousLinearMap.toSpanSingleton ℝ N).coprod (mfderiv J I e y))
  have hconv : ∀ x, Convex ℝ {N : TangentSpace I x | ∀ y, e y = x → P y N} :=
    fun x N hN N' hN' a b ha hb hab y hy =>
      convex_setOf_carriesOrientation (hN y hy) (hN' y hy) ha hb hab
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := (⊤ : ℕ∞))
    (F_fiber := E) (TangentSpace I : X → Type _) _ hconv fun x₀ => by
      by_cases hx₀ : x₀ ∈ range e
      · obtain ⟨y₀, rfl⟩ := hx₀
        obtain ⟨N, hN⟩ : ∃ N, P y₀ N :=
          exists_carriesOrientation_coprod (E := E) (F := F) (hed y₀) hd
        obtain ⟨V, hV, hVN⟩ := exists_contMDiff_vectorField_apply_eq (I := I) (e y₀) N
        obtain ⟨β, hβ, hβ0, hβd⟩ := exists_push hV he hint
        -- the field stays on the positive side
        have hβP : ∀ y, CarriesOrientation (E := ℝ × F) (E' := E)
            ((lineOrientation.prod oY).toFun ((0 : ℝ), y)) (oX.toFun (β (0, y)))
            (mfderiv (𝓘(ℝ, ℝ).prod J) I β ((0 : ℝ), y)) ↔ P y (V (e y)) := fun y => by
          have h : ∀ z, z = e y → (oX.toFun z : _root_.Orientation ℝ E _) = oX.toFun (e y) := by
            rintro _ rfl
            rfl
          rw [hβd, h _ (hβ0 y)]
          exact Iff.rfl
        have hev : ∀ᶠ y in 𝓝 y₀, P y (V (e y)) := by
          have h := Orientation.eventually_carriesOrientation_mfderiv
            (o := lineOrientation.prod oY) (o' := oX) ((hβ ((0 : ℝ), y₀)).of_le (by simp))
            ((hβP y₀).2 (hVN ▸ hN))
          exact ((Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually h).mono
            fun y hy => (hβP y).1 hy
        refine ⟨_, he.continuous.isClosedMap.eventually_nhds_fiber
          (p := fun y => P y (V (e y))) (e y₀) fun y hy => ?_, V, hV.contMDiffOn,
          fun x hx y hy => ?_⟩
        · obtain rfl : y = y₀ := hinj hy
          exact hev
        · subst hy
          exact hx y rfl
      · refine ⟨(range e)ᶜ, (isCompact_range he.continuous).isClosed.isOpen_compl.mem_nhds hx₀,
          fun _ => 0, ?_, fun x hx y hy => absurd ⟨y, hy⟩ hx⟩
        exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : X → Type _)).contMDiffOn
  exact ⟨fun x => V x, V.contMDiff, fun y => hV (e y) y rfl⟩

end Manifold

end
