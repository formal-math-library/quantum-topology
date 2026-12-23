import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspPotential
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndPotentials
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndPrimitive

/-!
# Cocycles that vanish on the ends

The potentials of such a cocycle change under the group by constants. Subtracting these makes the
cochain of their differences equivariant. The square integrability of the primitive in the cusps
makes its classes vanish.

## Main results

* `Canon.IsCoreCover.exists_coboundary_eq_of_eq_zero_endMeets`
-/

noncomputable section

open Set Topology MeasureTheory Filter
open scoped MatrixGroups ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon

open UpperHalfSpace3 EquivariantForm CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- A property that holds almost everywhere holds at some point of a nonempty open set. -/
theorem EquivariantForm.exists_mem_of_ae {S : Set Space} (hS : IsOpen S) (hne : S.Nonempty)
    {P : Space → Prop} (hP : ∀ᵐ v : Space, v ∈ S → P v) : ∃ v ∈ S, P v := by
  by_contra hno
  push Not at hno
  refine (hS.measure_pos volume hne).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hP] with v hv hvS
  exact hno v hvS (hv hvS)

namespace CoreCover

/-- A point in coordinates lies in the translate of a cell exactly when its preimage does. -/
theorem chartMap_mem_image_cell_iff (γ : Γ) (x : Γ × V) {v : Space} (hv : v ∈ upperHalf) :
    chartMap γ.1 v ∈ toEuclidean '' cell g h c r (γ * x.1, x.2) ↔
      v ∈ toEuclidean '' cell g h c r x := by
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
  simp only [chartMap_toEuclidean, toEuclidean_injective.mem_set_image]
  exact smul_mem_cell_iff γ x

/-- The preimage of the translate of a cell in coordinates. -/
theorem inter_preimage_image_cell (γ : Γ) (x : Γ × V) :
    upperHalf ∩ chartMap γ.1 ⁻¹' (toEuclidean '' cell g h c r (γ * x.1, x.2)) =
      toEuclidean '' cell g h c r x := by
  ext v
  refine ⟨fun hv => (chartMap_mem_image_cell_iff γ x hv.1).1 hv.2, fun hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hv
  exact ⟨toEuclidean_mem_upperHalf p,
    (chartMap_mem_image_cell_iff γ x (toEuclidean_mem_upperHalf p)).2 (mem_image_of_mem _ hp)⟩

/-- The potentials change under the group by constants, and subtracting these makes the cochain of
their differences equivariant. -/
theorem IsPartition.exists_equivariant_cochain [Finite ι] {χ : Γ × V → Space → ℝ}
    (hχ : IsPartition g h c r χ) (hD : IsCuspData Γ g h m l τ) (hC : IsCoreCover Γ g h c r)
    {y : (Fin 3 → Γ × V) → Sl2} (hy : y ∈ cochains g h c r 2) {η : Form 1}
    (hη : IsEquivariant Γ η) (hηi : ∀ u, LocallyIntegrableOn (fun v => η v u) upperHalf)
    {e : (Fin 2 → Γ × V) → Sl2} {f : Γ × V → Form 0}
    (hf : ∀ x, IsWeakPrimitive (toEuclidean '' cell g h c r x)
      (fun v => homotopy χ (step χ (constForm y)) ![x] v - η v) (f x))
    (he : ∀ (s : Fin 2 → Γ × V) (v : Space), v ∈ toEuclidean '' cell g h c r (s 0) →
      v ∈ toEuclidean '' cell g h c r (s 1) →
        e s = homotopy χ (constForm y) s v ![] - f (s 1) v ![] + f (s 0) v ![])
    (hye : ∀ (s : Fin 3 → Γ × V) (v : Space), (∀ j, v ∈ toEuclidean '' cell g h c r (s j)) →
      y s = alternatingSum e s) :
    ∃ (e' : (Fin 2 → Γ × V) → Sl2) (C : Γ × V → Sl2), e' ∈ cochains g h c r 1 ∧
      coboundary g h c r 1 e' = y ∧ (∀ s, Meets g h c r s → e' s = e s + C (s 1) - C (s 0)) ∧
      ∀ (γ : Γ) (x : Γ × V), (cell g h c r x).Nonempty →
        ∀ᵐ v : Space, v ∈ toEuclidean '' cell g h c r x →
          f (γ * x.1, x.2) (chartMap γ.1 v) ![] =
            Sl2.adjoint γ.1 (f x v ![]) + (C (γ * x.1, x.2) - Sl2.adjoint γ.1 (C x)) := by
  classical
  have hA := hχ.isAdapted hD
  let U : Γ × V → Set Space := fun x => toEuclidean '' cell g h c r x
  have hUo : ∀ x, IsOpen (U x) := hA.isOpen_apply
  have hUu : ∀ x, U x ⊆ upperHalf := fun x => (hA.apply_subset x).trans hA.subset_upperHalf
  have hχσ : ∀ (γ : Γ) (x : Γ × V), ∀ v ∈ upperHalf,
      χ (((Equiv.mulLeft γ).prodCongr (Equiv.refl V)) x) (chartMap γ.1 v) = χ x v := by
    intro γ x v hv
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    rw [chartMap_toEuclidean]
    exact hχ.translate γ x p
  have hK : ∀ γ : Γ, IsEquivariantFamily γ.1 ((Equiv.mulLeft γ).prodCongr (Equiv.refl V))
      (homotopy χ (constForm y)) := fun γ => hA.isEquivariantFamily_homotopy (hχσ γ)
    (isEquivariantFamily_constForm fun s => hy.2 γ s)
  have hZ : ∀ γ : Γ, IsEquivariantFamily γ.1 ((Equiv.mulLeft γ).prodCongr (Equiv.refl V))
      (homotopy χ (step χ (constForm y))) := fun γ => hA.isEquivariantFamily_homotopy (hχσ γ)
    (hA.isEquivariantFamily_step (hχσ γ) (fun s => contDiffOn_constForm y s _)
      (isEquivariantFamily_constForm fun s => hy.2 γ s))
  have hζi : ∀ x u, LocallyIntegrableOn
      (fun v => (homotopy χ (step χ (constForm y)) ![x] v - η v) u) (U x) := fun x u => by
    simp only [ContinuousAlternatingMap.sub_apply]
    exact (((ContinuousAlternatingMap.apply ℝ Space Sl2 u).continuous.comp_continuousOn
      (hA.contDiffOn_homotopy (hA.contDiffOn_step fun s => contDiffOn_constForm y s _)
        ![x]).continuousOn).mono (hUu x)).locallyIntegrableOn (hUo x).measurableSet
      |>.sub ((hηi u).mono_set (hUu x))
  -- the potentials change by constants
  have hΔ : ∀ (γ : Γ) (x : Γ × V), ∃ D : Sl2, ∀ᵐ v : Space, v ∈ U x →
      f (γ * x.1, x.2) (chartMap γ.1 v) ![] = Sl2.adjoint γ.1 (f x v ![]) + D := by
    intro γ x
    have h1 := (hf (γ * x.1, x.2)).comp_chartMap γ.1 (hUo _) (hUu _) (hζi _)
    rw [inter_preimage_image_cell γ x] at h1
    have h2 := (hf x).map (hζi x) (Sl2.adjoint γ.1)
    have h3 : IsWeakPrimitive (U x) (0 : Form 1) fun v => f (γ * x.1, x.2) (chartMap γ.1 v) -
        (Sl2.adjoint γ.1).compContinuousAlternatingMap (f x v) := by
      refine (h1.sub h2 (fun u => (locallyIntegrableOn_pullback γ.1 (hUo _) (hζi _) u).mono_set
          (inter_preimage_image_cell γ x).ge) fun u v hv => ?_).congr fun v hv => ?_
      · obtain ⟨N, hN, hi⟩ := hζi x u v hv
        exact ⟨N, hN, (Sl2.adjoint γ.1).integrable_comp hi⟩
      · ext1 u
        have hZv := congrArg (fun a => a u) (hZ γ ![x] v (hUu x hv))
        rw [show ((Equiv.mulLeft γ).prodCongr (Equiv.refl V)) ∘ ![x] = ![(γ * x.1, x.2)] from
          funext fun j => by fin_cases j; rfl] at hZv
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at hZv
        have hηv : η (chartMap γ.1 v) (fderiv ℝ (chartMap γ.1) v ∘ u) = Sl2.adjoint γ.1 (η v u) :=
          hη γ v (hUu x hv) u
        simp only [ContinuousAlternatingMap.sub_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, map_sub]
        rw [hηv, hZv, sub_self]
        rfl
    have hconn : IsPreconnected (U x) :=
      (hC.isPreconnected_cell x).image _ continuous_toEuclidean.continuousOn
    obtain ⟨D, hD'⟩ := h3.exists_ae_eq_const (hUo x) hconn
    refine ⟨D, ?_⟩
    rw [EventuallyEq, ae_restrict_iff' (hUo x).measurableSet] at hD'
    filter_upwards [hD'] with v hv hvx
    rw [← hv hvx]
    simp
  choose Δ hΔ using hΔ
  have hne : ∀ (γ : Γ) (x : Γ × V), (cell g h c r x).Nonempty →
      (cell g h c r (γ * x.1, x.2)).Nonempty := fun γ x ⟨z, hz⟩ =>
    ⟨γ • z, (smul_mem_cell_iff γ x).2 hz⟩
  have hcocycle : ∀ (γ δ : Γ) (x : Γ × V), (cell g h c r x).Nonempty →
      Δ (γ * δ) x = Δ γ (δ * x.1, x.2) + Sl2.adjoint γ.1 (Δ δ x) := by
    intro γ δ x hx
    obtain ⟨v, hv, h1, h2, h3⟩ := exists_mem_of_ae (hUo x) (hx.image _)
      (P := fun v =>
        f ((γ * δ) * x.1, x.2) (chartMap (γ * δ).1 v) ![] =
            Sl2.adjoint (γ * δ).1 (f x v ![]) + Δ (γ * δ) x ∧
          f (δ * x.1, x.2) (chartMap δ.1 v) ![] = Sl2.adjoint δ.1 (f x v ![]) + Δ δ x ∧
          f (γ * (δ * x.1), x.2) (chartMap γ.1 (chartMap δ.1 v)) ![] =
            Sl2.adjoint γ.1 (f (δ * x.1, x.2) (chartMap δ.1 v) ![]) + Δ γ (δ * x.1, x.2)) (by
        filter_upwards [hΔ (γ * δ) x, hΔ δ x, ae_comp_chartMap δ.1 (hΔ γ (δ * x.1, x.2))]
          with v h1 h2 h3 hv
        exact ⟨h1 hv, h2 hv,
          h3 (hUu x hv) ((chartMap_mem_image_cell_iff δ x (hUu x hv)).2 hv)⟩)
    rw [h2, map_add, ← Sl2.adjoint_mul, ← Subgroup.coe_mul, ← chartMap_mul, ← Subgroup.coe_mul,
      ← mul_assoc, h1, add_assoc] at h3
    rw [add_left_cancel h3, add_comm]
  set C : Γ × V → Sl2 := fun x => Δ x.1 (1, x.2)
  have hCγ : ∀ (γ : Γ) (x : Γ × V), (cell g h c r x).Nonempty →
      C (γ * x.1, x.2) = Δ γ x + Sl2.adjoint γ.1 (C x) := by
    intro γ x hx
    have hx1 : (cell g h c r ((1 : Γ), x.2)).Nonempty := by
      simpa using hne x.1⁻¹ x hx
    have := hcocycle γ x.1 (1, x.2) hx1
    simpa [C] using this
  set e' : (Fin 2 → Γ × V) → Sl2 := fun s =>
    if Meets g h c r s then e s + C (s 1) - C (s 0) else 0
  have he' : ∀ s, Meets g h c r s → e' s = e s + C (s 1) - C (s 0) := fun s hs => if_pos hs
  refine ⟨e', C, ⟨fun s hs => if_neg hs, fun γ s => ?_⟩, funext fun s => ?_, he',
    fun γ x hx => ?_⟩
  · by_cases hs : Meets g h c r s
    · obtain ⟨z, hz⟩ := hs
      rw [mem_iInter] at hz
      rw [he' _ ((meets_translate_iff γ s).2 ⟨z, mem_iInter.2 hz⟩),
        he' _ ⟨z, mem_iInter.2 hz⟩]
      obtain ⟨v, ⟨hv0, hv1⟩, h0, h1⟩ := exists_mem_of_ae ((hUo (s 0)).inter (hUo (s 1)))
        ⟨z.toEuclidean, mem_image_of_mem _ (hz 0), mem_image_of_mem _ (hz 1)⟩
        (P := fun v =>
          f (γ * (s 0).1, (s 0).2) (chartMap γ.1 v) ![] =
              Sl2.adjoint γ.1 (f (s 0) v ![]) + Δ γ (s 0) ∧
            f (γ * (s 1).1, (s 1).2) (chartMap γ.1 v) ![] =
              Sl2.adjoint γ.1 (f (s 1) v ![]) + Δ γ (s 1)) (by
          filter_upwards [hΔ γ (s 0), hΔ γ (s 1)] with v h0 h1 hv
          exact ⟨h0 hv.1, h1 hv.2⟩)
      have hKv := congrArg (fun a => a ![]) (hK γ s v (hUu _ hv0))
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at hKv
      rw [Subsingleton.elim (fderiv ℝ (chartMap γ.1) v ∘ ![]) ![],
        show ((Equiv.mulLeft γ).prodCongr (Equiv.refl V)) ∘ s = CoreCover.translate γ s from rfl]
        at hKv
      rw [he (CoreCover.translate γ s) (chartMap γ.1 v)
          ((chartMap_mem_image_cell_iff γ (s 0) (hUu _ hv0)).2 hv0)
          ((chartMap_mem_image_cell_iff γ (s 1) (hUu _ hv0)).2 hv1), hKv,
        he s v hv0 hv1,
        show CoreCover.translate γ s 0 = (γ * (s 0).1, (s 0).2) from rfl,
        show CoreCover.translate γ s 1 = (γ * (s 1).1, (s 1).2) from rfl, h0, h1,
        hCγ γ (s 0) ⟨z, hz 0⟩, hCγ γ (s 1) ⟨z, hz 1⟩]
      simp only [map_sub, map_add]
      abel
    · simp [e', if_neg hs, if_neg (mt (meets_translate_iff γ s).1 hs)]
  · by_cases hs : Meets g h c r s
    · have h2 : ∀ j k : Fin 3, Meets g h c r ![s j, s k] := fun j k => by
        convert hs.comp ![j, k] using 1
        funext a
        fin_cases a <;> rfl
      obtain ⟨z, hz⟩ := hs
      have hys := hye s z.toEuclidean fun j => mem_image_of_mem _ (mem_iInter.1 hz j)
      rw [alternatingSum, Fin.sum_univ_three] at hys
      rw [coboundary_one_apply _ ⟨z, hz⟩, he' _ (h2 _ _), he' _ (h2 _ _), he' _ (h2 _ _), hys]
      have e0 : s ∘ (0 : Fin 3).succAbove = ![s 1, s 2] := funext fun a => by fin_cases a <;> rfl
      have e1 : s ∘ (1 : Fin 3).succAbove = ![s 0, s 2] := funext fun a => by fin_cases a <;> rfl
      have e2 : s ∘ (2 : Fin 3).succAbove = ![s 0, s 1] := funext fun a => by fin_cases a <;> rfl
      simp only [e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
        Fin.val_two, pow_zero, pow_one, one_smul, neg_one_sq, neg_one_smul]
      abel
    · rw [hy.1 s hs]
      simp [coboundary, hs]
  · filter_upwards [hΔ γ x] with v hv hvx
    rw [hv hvx, hCγ γ x hx, add_sub_cancel_right]

end CoreCover

namespace IsCuspData

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- The change of a potential of a square integrable form along the meridian, corrected by the
constants that relate it to the potential in the horoball, has no class. -/
theorem frameAdjoint_two_eq_zero_of_potential [Finite ι] {i : ι} {η : Form 1}
    (hη : IsSquareIntegrable Γ η)
    (hηi : ∀ u, LocallyIntegrableOn (fun v => η v u) upperHalf) {k : Form 0}
    (hk : IsWeakPrimitive (endHoroball g h r i) η k) (hr : 0 ≤ r) {x : Γ × V}
    (hx : (toEuclidean '' cell g h c r x ∩ endHoroball g h r i).Nonempty) {f₀ f₁ : Form 0}
    {a₀ a₁ C : Sl2}
    (h0 : ∀ v ∈ toEuclidean '' cell g h c r x ∩ endHoroball g h r i,
      f₀ v ![] + k v ![] = a₀)
    (h1 : ∀ v ∈ toEuclidean '' cell g h c r (m i * x.1, x.2) ∩ endHoroball g h r i,
      f₁ v ![] + k v ![] = a₁)
    (hf : ∀ᵐ v : Space, v ∈ toEuclidean '' cell g h c r x →
      f₁ (chartMap (m i).1 v) ![] = Sl2.adjoint (m i).1 (f₀ v ![]) + C) :
    Sl2.frameAdjoint (g i) (C - a₁ + Sl2.adjoint (m i).1 a₀) 2 = 0 := by
  set A : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := toIsometryEquiv (g i)
  set H₀ : Set Space := {w | h i * Real.exp (-r) < w 2}
  have hH₀u : H₀ ⊆ upperHalf := fun w hw =>
    (mul_pos (hD.height_pos i) (Real.exp_pos _)).trans hw
  have hH₀o : IsOpen H₀ :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hH₀c : IsPreconnected H₀ :=
    (convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _).isPreconnected
  have hHu : endHoroball g h r i ⊆ upperHalf := inter_subset_left
  have hmem : ∀ w ∈ H₀, chartMap A w ∈ endHoroball g h r i := fun w hw =>
    ⟨mapsTo_chartMap _ (hH₀u hw),
      by rwa [mem_preimage, ← chartMap_mul, inv_mul_cancel, chartMap_one (hH₀u hw)]⟩
  have hpre : upperHalf ∩ chartMap A ⁻¹' endHoroball g h r i = H₀ := by
    refine Set.ext fun w => ⟨fun hw => ?_, fun hw => ⟨hH₀u hw, hmem w hw⟩⟩
    have := hw.2.2
    rwa [mem_preimage, ← chartMap_mul, inv_mul_cancel, chartMap_one hw.1] at this
  set e₀ : Space := EuclideanSpace.single 0 1
  have he₀ : ∀ w ∈ H₀, w + e₀ ∈ H₀ := fun w hw => by simpa [H₀, e₀] using hw
  have hkA := hk.comp_chartMap A (isOpen_endHoroball i) hHu fun u => (hηi u).mono_set hHu
  rw [hpre] at hkA
  have hiA : ∀ u, LocallyIntegrableOn (fun w => (η (chartMap A w)).compContinuousLinearMap
      (fderiv ℝ (chartMap A) w) u) H₀ := fun u =>
    (locallyIntegrableOn_pullback A (isOpen_endHoroball i)
      (fun u => (hηi u).mono_set hHu) u).mono_set hpre.ge
  -- the unit translation
  set T : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := toIsometryEquiv (translationMatrix 1)
  have hT : ∀ w ∈ upperHalf, chartMap T w = w + e₀ := fun w hw => by
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hw
    rw [chartMap_toEuclidean]
    refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [T, e₀, toIsometryEquiv_apply, UpperHalfSpace3.toEuclidean,
      translationMatrix_smul_base, translationMatrix_smul_height]
  have hTfd : ∀ w ∈ upperHalf, ∀ u : Space, fderiv ℝ (chartMap T) w u = u := fun w hw u => by
    have hev : chartMap T =ᶠ[𝓝 w] fun z => z + e₀ :=
      Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hw) hT
    rw [hev.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    rfl
  have hpreT : upperHalf ∩ chartMap T ⁻¹' H₀ = H₀ := Set.ext fun w =>
    ⟨fun hw => by simpa [H₀, e₀, hT w hw.1] using hw.2,
      fun hw => ⟨hH₀u hw, by rw [mem_preimage, hT w (hH₀u hw)]; exact he₀ w hw⟩⟩
  have hAT : ∀ w ∈ H₀, ∀ u : Space, fderiv ℝ (chartMap A) (w + e₀) u =
      fderiv ℝ (chartMap (m i).1) (chartMap A w) (fderiv ℝ (chartMap A) w u) := by
    intro w hw u
    have hd : ∀ (δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {z : Space}, z ∈ upperHalf →
        DifferentiableAt ℝ (chartMap δ) z := fun δ z hz =>
      ((contDiffOn_chartMap δ).differentiableOn (by simp)).differentiableAt
        (isOpen_upperHalf.mem_nhds hz)
    have hev : (fun z => chartMap A (z + e₀)) =ᶠ[𝓝 w] chartMap (m i).1 ∘ chartMap A :=
      Filter.eventually_of_mem (hH₀o.mem_nhds hw) fun z hz =>
        hD.chartMap_add_single i (hH₀u hz)
    have := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right, fderiv_comp w (hd _ (mapsTo_chartMap A (hH₀u hw)))
      (hd A (hH₀u hw))] at this
    exact DFunLike.congr_fun this u
  -- the potential changes along the translation by a constant
  have hk1 := hkA.comp_chartMap T hH₀o hH₀u hiA
  rw [hpreT] at hk1
  have hk2 := hkA.map hiA (Sl2.adjoint (m i).1)
  have h3 : IsWeakPrimitive H₀ (0 : Form 1) fun w => k (chartMap A (chartMap T w)) -
      (Sl2.adjoint (m i).1).compContinuousAlternatingMap (k (chartMap A w)) := by
    refine (hk1.sub hk2
      (fun u => (locallyIntegrableOn_pullback T hH₀o hiA u).mono_set hpreT.ge)
      fun u v hv => ?_).congr fun w hw => ?_
    · obtain ⟨N, hN, hi⟩ := hiA u v hv
      exact ⟨N, hN, (Sl2.adjoint (m i).1).integrable_comp hi⟩
    · ext1 u
      simp only [ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply]
      have hu : fderiv ℝ (chartMap A) (chartMap T w) ∘ (fderiv ℝ (chartMap T) w ∘ u) =
          fun j => fderiv ℝ (chartMap (m i).1) (chartMap A w) (fderiv ℝ (chartMap A) w (u j)) :=
        funext fun j => by
          simp only [Function.comp_apply, hTfd w (hH₀u hw), hT w (hH₀u hw), hAT w hw]
      rw [hu, hT w (hH₀u hw), hD.chartMap_add_single i (hH₀u hw),
        hη.isEquivariant (m i) _ (mapsTo_chartMap A (hH₀u hw))]
      exact sub_self _
  obtain ⟨B, hB⟩ := h3.exists_ae_eq_const hH₀o hH₀c
  rw [EventuallyEq, ae_restrict_iff' hH₀o.measurableSet] at hB
  have hinc : ∀ᵐ w : Space, w ∈ H₀ →
      k (chartMap A (w + e₀)) ![] = Sl2.adjoint (m i).1 (k (chartMap A w) ![]) + B := by
    filter_upwards [hB] with w hw hw'
    rw [← hw hw', hT w (hH₀u hw')]
    simp
  -- the constant, read where the cell meets the horoball
  have hS' : IsOpen (upperHalf ∩ chartMap A ⁻¹' (toEuclidean '' cell g h c r x) ∩ H₀) :=
    ((contDiffOn_chartMap A).continuousOn.isOpen_inter_preimage isOpen_upperHalf
      (isOpenEmbedding_toEuclidean.isOpenMap _
        (Metric.isOpen_ball.inter hD.isOpen_coreRegion))).inter hH₀o
  obtain ⟨v₀, hv₀, hv₀'⟩ := hx
  obtain ⟨w, ⟨⟨hwu, hwU⟩, hwH⟩, hw1, hw2⟩ := exists_mem_of_ae hS'
    ⟨chartMap A⁻¹ v₀, ⟨mapsTo_chartMap _ (hHu hv₀'), by
      rwa [mem_preimage, ← chartMap_mul, mul_inv_cancel, chartMap_one (hHu hv₀')]⟩, hv₀'.2⟩
    (P := fun w => k (chartMap A (w + e₀)) ![] = Sl2.adjoint (m i).1 (k (chartMap A w) ![]) + B ∧
      f₁ (chartMap (m i).1 (chartMap A w)) ![] =
        Sl2.adjoint (m i).1 (f₀ (chartMap A w) ![]) + C) (by
      filter_upwards [hinc, ae_comp_chartMap A hf] with w hw1 hw2 hw
      exact ⟨hw1 hw.2, hw2 hw.1.1 hw.1.2⟩)
  have hm : chartMap A (w + e₀) = chartMap (m i).1 (chartMap A w) :=
    hD.chartMap_add_single i hwu
  have e1 := h1 (chartMap A (w + e₀)) ⟨by
    rw [hm]
    exact (chartMap_mem_image_cell_iff (m i) x (mapsTo_chartMap A hwu)).2 hwU,
    hmem _ (he₀ w hwH)⟩
  have e2 := h0 (chartMap A w) ⟨hwU, hmem w hwH⟩
  rw [hm, hw2, ← hm, hw1] at e1
  have hB' : B = -(C - a₁ + Sl2.adjoint (m i).1 a₀) := by
    rw [← e1, ← e2, map_add]
    abel
  -- the increment has no class
  have hle : {v : Space | h i < v 2} ⊆ H₀ := fun v hv =>
    lt_of_le_of_lt (mul_le_of_le_one_right (hD.height_pos i).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 hr))) hv
  have hzero := hD.frameAdjoint_two_eq_zero_of_increment hη i (le_refl (h i))
    (k := fun w => k (chartMap A w)) (hkA.mono hle) ?_ (D := B) ?_
  · rwa [hB', map_neg, PiLp.neg_apply, neg_eq_zero] at hzero
  · refine LocallyIntegrableOn.mono_set ?_ hle
    convert hiA ![e₀] using 2 with w
    show η (chartMap A w) _ = η (chartMap A w) _
    exact congrArg _ (funext fun j => by fin_cases j; rfl)
  · filter_upwards [hinc] with w hw hwa
    exact hw (hle hwa)

end IsCuspData

/-- **A closed two-cochain that vanishes on the ends is exact**, by a cochain whose meridian
classes vanish. -/
theorem IsCoreCover.exists_coboundary_eq_of_eq_zero_endMeets [Finite ι] [Finite V]
    (hC : IsCoreCover Γ g h c r) (hD : IsCuspData Γ g h m l τ) {x₀ : ι → Γ × V}
    {P : ι → List (Γ × V)}
    (hP : ∀ i, IsEndPath g h c r i (x₀ i) (m i * (x₀ i).1, (x₀ i).2) (P i))
    {y : (Fin 3 → Γ × V) → Sl2} (hy : y ∈ cochains g h c r 2)
    (hd : coboundary g h c r 2 y = 0) (hyv : ∀ i s, EndMeets g h c r i s → y s = 0) :
    ∃ e ∈ cochains g h c r 1, coboundary g h c r 1 e = y ∧
      ∀ i, cuspClass (g i) e (pathWord (P i)) = 0 := by
  obtain ⟨χ, hχ⟩ := hC.exists_partition hD
  obtain ⟨η, e, f, k, hη, hηi, hf, hk, ha, he, hye⟩ := hχ.exists_potentials hC hD hy hd hyv
  obtain ⟨e', C, he'mem, hde', he', hCf⟩ :=
    hχ.exists_equivariant_cochain hD hC hy hη.isEquivariant hηi hf he hye
  refine ⟨e', he'mem, hde', fun i => ?_⟩
  choose a ha using fun p => ha i p
  have hpair : ∀ p q, EndMeets g h c r i ![p, q] → e' ![p, q] = (C q - a q) - (C p - a p) := by
    intro p q hpq
    obtain ⟨z, hz, hzs⟩ := hpq
    rw [mem_iInter] at hz
    have hzH : z.toEuclidean ∈ endHoroball g h r i := toEuclidean_mem_endHoroball.2 hzs.1
    have hp : z.toEuclidean ∈ toEuclidean '' cell g h c r p := mem_image_of_mem _ (hz 0)
    have hq : z.toEuclidean ∈ toEuclidean '' cell g h c r q := mem_image_of_mem _ (hz 1)
    rw [he' ![p, q] ⟨z, mem_iInter.2 hz⟩, he ![p, q] z.toEuclidean hp hq,
      hχ.homotopy_eq_zero_endHoroball hD hyv (s := ![p, q]) hp hq hzH, ← ha p _ ⟨hp, hzH⟩,
      ← ha q _ ⟨hq, hzH⟩]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]
    abel
  rw [cuspClass, ← Sl2.frameAdjoint, edgeSum_pathWord_eq_sub hpair (hP i), map_sub,
    PiLp.sub_apply]
  set x := x₀ i
  obtain ⟨z, hz, hzs⟩ : (cell g h c r x ∩ endStrip g h r i).Nonempty := by
    obtain ⟨hch, hh, -⟩ := hP i
    match hPi : P i, hch, hh with
    | [], _, hh => simp at hh
    | [p], _, _ =>
      have h1 := hP i
      rw [hPi] at h1
      obtain ⟨z, hz, hzs⟩ := h1.endMeets_head fun hxx => by
        have h1 := (mul_eq_right.1 (congrArg Prod.fst hxx).symm : m i = 1)
        have h2 : m i ^ (1 : ℤ) * l i ^ (0 : ℤ) = m i ^ (0 : ℤ) * l i ^ (0 : ℤ) := by simp [h1]
        exact one_ne_zero (hD.lattice_injective i h2).1
      exact ⟨z, mem_iInter.1 hz 0, hzs⟩
    | p :: q :: L, hch, hh =>
      obtain rfl : p = x := by simpa using hh
      obtain ⟨z, ⟨hzp, -⟩, hzs⟩ := (List.isChain_cons_cons.1 hch).1
      exact ⟨z, hzp, hzs⟩
  have hkey := hD.frameAdjoint_two_eq_zero_of_potential (i := i) hη hηi (hk i) hC.radius_pos.le
    ⟨z.toEuclidean, mem_image_of_mem _ hz, toEuclidean_mem_endHoroball.2 hzs.1⟩ (ha x)
    (ha (m i * x.1, x.2)) (hCf (m i) x ⟨z, hz⟩)
  have hm2 : ∀ X, Sl2.frameAdjoint (g i) (Sl2.adjoint (m i).1 X) 2 =
      Sl2.frameAdjoint (g i) X 2 := fun X => by
    simpa using hD.frameAdjoint_lattice_two i 1 0 X
  simp only [map_add, map_sub, PiLp.add_apply, PiLp.sub_apply, hm2] at hkey ⊢
  rw [← hkey]
  ring

end Canon

end
