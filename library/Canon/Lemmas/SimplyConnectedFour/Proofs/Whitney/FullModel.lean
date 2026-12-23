/-
Generic models of whole Whitney discs.
-/
import Canon.Lemmas.DiscEmbedding.Generic.Transversality
import Canon.Lemmas.DiscEmbedding.Proofs.WhitneyMove
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Arc
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.GoodModel

/-!
# Models of immersed Whitney discs

A model outside a circle in the disc and a disc bounded by that circle fit together to a local
diffeomorphism near the whole disc which reads the two spheres as the two sheets and is one to one
near the frontier.  A small push of the open disc makes it generic: transverse double points and
no triple points.

## Main definitions

* `SimplyConnectedFour.whitneyInterior`: the open disc.
* `SimplyConnectedFour.IsFullModel`: a model near the whole disc.
* `SimplyConnectedFour.IsGenericModel`: a full model whose open disc is generic.

## Main results

* `SimplyConnectedFour.exists_fullModel`, `SimplyConnectedFour.exists_genericModel`: existence.
* `SimplyConnectedFour.IsGenericModel.shrink`: a smaller neighbourhood of the frontier.
-/

open Set Function Filter Topology Metric Module MeasureTheory DiscEmbedding Canon HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-! ### The open disc -/

/-- The open disc. -/
def whitneyInterior : Set ℂ := {x | 0 < x.im ∧ x.im < 1 - x.re ^ 2}

/-- The open disc is open. -/
theorem isOpen_whitneyInterior : IsOpen whitneyInterior :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im (continuous_const.sub (Complex.continuous_re.pow 2)))

/-- The open disc lies in the disc. -/
theorem whitneyInterior_subset : whitneyInterior ⊆ whitneyDisc := fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- A point of the disc is on the frontier or inside. -/
theorem mem_edge_or_mem_interior {x : ℂ} (hx : x ∈ whitneyDisc) :
    x ∈ whitneyEdge ∨ x ∈ whitneyInterior := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact Or.inl ⟨hx, Or.inl h.symm⟩
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · exact Or.inl ⟨hx, Or.inr h'⟩
  · exact Or.inr ⟨h, h'⟩

/-- The open disc avoids the sheets. -/
theorem notMem_sheets {x : ℂ} (hx : x ∈ whitneyInterior) :
    ((x, 0) : ℂ × ℂ) ∉ sheet ∪ sheet' :=
  fun h => h.elim (fun h => hx.1.ne' h.1) fun h => hx.2.ne h.1

/-- The frontier lies in the sheets. -/
theorem edge_subset_sheets : whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ sheet ∪ sheet' := fun w hw => by
  obtain ⟨⟨-, h⟩, h0⟩ := hw
  rcases h with h | h
  · exact Or.inl ⟨h, by simp [show w.2 = 0 from h0]⟩
  · exact Or.inr ⟨h, by simp [show w.2 = 0 from h0]⟩

/-- The sheets are closed. -/
theorem isClosed_sheets : IsClosed (sheet ∪ sheet') :=
  ((isClosed_eq (Complex.continuous_im.comp continuous_fst) continuous_const).inter
    (isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const)).union
  ((isClosed_eq (Complex.continuous_im.comp continuous_fst)
    (continuous_const.sub ((Complex.continuous_re.comp continuous_fst).pow 2))).inter
    (isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const))

/-! ### Full models -/

variable {X : ClosedFour}

/-- A local diffeomorphism near the whole disc into `S` with the two cores, seen as the sheets,
added; it is one to one on a neighbourhood `U` of the frontier. -/
structure IsFullModel (S : Set X.carrier) (F F' : SphereModel → X.carrier)
    (Φ : ℂ × ℂ → X.carrier) (U N : Set (ℂ × ℂ)) : Prop where
  isOpen : IsOpen N
  isOpen_nhd : IsOpen U
  edge_subset : whitneyEdge ×ˢ {0} ⊆ U
  disc_subset : whitneyDisc ×ˢ {0} ⊆ N
  subset : U ⊆ N
  sheets_subset : N ∩ (sheet ∪ sheet') ⊆ U
  isLocalDiffeomorphAt : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Φ z
  injOn : InjOn Φ U
  mem_core_iff : ∀ z ∈ U, (Φ z ∈ sphereCore F ↔ z ∈ sheet)
  mem_core_iff' : ∀ z ∈ U, (Φ z ∈ sphereCore F' ↔ z ∈ sheet')
  mem_iff : ∀ z ∈ N, (Φ z ∈ S ↔ z ∉ sheet ∪ sheet')

/-- A full model whose open disc has only transverse double points and no triple points. -/
structure IsGenericModel (S : Set X.carrier) (F F' : SphereModel → X.carrier)
    (Φ : ℂ × ℂ → X.carrier) (U N : Set (ℂ × ℂ)) : Prop extends IsFullModel S F F' Φ U N where
  transverse : ∀ x ∈ whitneyInterior, ∀ y ∈ whitneyInterior, x ≠ y → Φ (x, 0) = Φ (y, 0) →
    ∀ u w : ℂ, (show EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z : ℂ => Φ (z, 0)) x u) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun z : ℂ => Φ (z, 0)) y w → u = 0 ∧ w = 0
  not_triple : ∀ x ∈ whitneyInterior, ∀ y ∈ whitneyInterior, ∀ z ∈ whitneyInterior,
    x ≠ y → x ≠ z → y ≠ z → Φ (x, 0) = Φ (z, 0) → Φ (y, 0) ≠ Φ (z, 0)

variable {S : Set X.carrier} {F F' : SphereModel → X.carrier} {Φ : ℂ × ℂ → X.carrier}
  {U N : Set (ℂ × ℂ)}

/-- A full model with a smaller neighbourhood of the frontier. -/
theorem IsFullModel.shrink (h : IsFullModel S F F' Φ U N) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hVU : V ⊆ U) (he : whitneyEdge ×ˢ {0} ⊆ V) :
    IsFullModel S F F' Φ V (V ∪ N \ (sheet ∪ sheet')) where
  isOpen := hV.union (h.isOpen.sdiff isClosed_sheets)
  isOpen_nhd := hV
  edge_subset := he
  disc_subset := fun z ⟨hx, h0⟩ => (mem_edge_or_mem_interior hx).imp (fun hx => he ⟨hx, h0⟩)
    fun hx => ⟨h.disc_subset ⟨whitneyInterior_subset hx, h0⟩,
      (show z = (z.1, 0) from Prod.ext rfl h0) ▸ notMem_sheets hx⟩
  subset := subset_union_left
  sheets_subset := fun _ ⟨hz, hs⟩ => hz.resolve_right fun h => h.2 hs
  isLocalDiffeomorphAt := fun z hz =>
    h.isLocalDiffeomorphAt z (hz.elim (fun h' => h.subset (hVU h')) fun h' => h'.1)
  injOn := h.injOn.mono hVU
  mem_core_iff := fun z hz => h.mem_core_iff z (hVU hz)
  mem_core_iff' := fun z hz => h.mem_core_iff' z (hVU hz)
  mem_iff := fun z hz => h.mem_iff z (hz.elim (fun h' => h.subset (hVU h')) fun h' => h'.1)

/-- A generic model with a smaller neighbourhood of the frontier. -/
theorem IsGenericModel.shrink (h : IsGenericModel S F F' Φ U N) {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hVU : V ⊆ U) (he : whitneyEdge ×ˢ {0} ⊆ V) :
    IsGenericModel S F F' Φ V (V ∪ N \ (sheet ∪ sheet')) :=
  ⟨h.toIsFullModel.shrink hV hVU he, h.transverse, h.not_triple⟩

/-! ### The whole disc -/

/-- The direction of a point seen from the centre. -/
private def direction (x : ℂ) : Circle :=
  if h : x = whitneyCentre then 1
  else (⟨(x - whitneyCentre) / (‖x - whitneyCentre‖ : ℝ),
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 h))])⟩ : Submonoid.unitSphere ℂ)

/-- The direction as a complex number. -/
private theorem coe_direction {x : ℂ} (h : x ≠ whitneyCentre) :
    (direction x : ℂ) = (x - whitneyCentre) / (‖x - whitneyCentre‖ : ℝ) := by
  exact congrArg Subtype.val (dif_neg h)

/-- A point in its direction at its distance. -/
private theorem radialPoint_direction (x : ℂ) :
    radialPoint (direction x) ‖x - whitneyCentre‖ = x := by
  by_cases h : x = whitneyCentre
  · simp [h, radialPoint]
  · have hne : ((‖x - whitneyCentre‖ : ℝ) : ℂ) ≠ 0 := by simpa [sub_eq_zero] using h
    rw [radialPoint, coe_direction h, mul_div_cancel₀ _ hne, add_sub_cancel]

/-- The direction is continuous off the centre. -/
private theorem continuousAt_direction {x : ℂ} (hx : x ≠ whitneyCentre) :
    ContinuousAt direction x := by
  refine (IsInducing.subtypeVal.continuousAt_iff).2 ?_
  have h : (fun y => ((direction y : Circle) : ℂ)) =ᶠ[𝓝 x]
      fun y => (y - whitneyCentre) / (‖y - whitneyCentre‖ : ℝ) :=
    (isOpen_ne.eventually_mem hx).mono fun y hy => coe_direction hy
  refine ContinuousAt.congr ?_ h.symm
  exact (continuousAt_id.sub continuousAt_const).div
    (Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const).norm)
    (by simpa [sub_eq_zero] using hx)

/-- **A full model.**  A simply connected open set meeting a Whitney model off the sheets and spin
near the middle of the upper arc when spin gives a model near the whole disc. -/
theorem exists_fullModel (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → X.carrier} {N₀ : Set (ℂ × ℂ)}
    (hm : IsWhitneyModel F F' p q Θ N₀) (hoff : ∀ z ∈ N₀, Θ z ∈ S ↔ z ∉ sheet ∪ sheet')
    (hgood : IsSpinOn X.orientation S → IsSpinNear X S (Θ (Complex.I, 0))) :
    ∃ (Φ : ℂ × ℂ → X.carrier) (U N : Set (ℂ × ℂ)), IsFullModel S F F' Φ U N ∧
      Φ '' U ⊆ Θ '' N₀ ∧ ∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), Φ z = Θ z := by
  classical
  obtain ⟨Θ₁, N₁, ρ, r, τ, E, W, hm₁, hP, hoff₁, himg, hedge, hE, -, hES, hW, hQW, hEW⟩ :=
    exists_boundingModel hS hm hoff hgood
  have hρc : Continuous ρ := hP.contMDiff.continuous
  let B : Set ℂ := {x | ‖x - whitneyCentre‖ < ρ (direction x)}
  let C : Set ℂ := {x | ρ (direction x) < ‖x - whitneyCentre‖}
  have hd : ∀ x, x ≠ whitneyCentre →
      ContinuousAt (fun y => ρ (direction y) - ‖y - whitneyCentre‖) x := fun x hx =>
    (hρc.continuousAt.comp (continuousAt_direction hx)).sub
      (continuousAt_id.sub continuousAt_const).norm
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases hxc : x = whitneyCentre
    · subst hxc
      exact mem_of_superset (ball_mem_nhds _ hP.pos) fun y hy =>
        (mem_ball_iff_norm.1 hy).trans (hP.radius_lt _)
    · filter_upwards [(hd x hxc).eventually (Ioi_mem_nhds (sub_pos.2 hx))] with y hy
      exact sub_pos.1 hy
  have hC : IsOpen C := isOpen_iff_mem_nhds.2 fun x hx => by
    have hxc : x ≠ whitneyCentre := fun h => by
      subst h
      have h0 : ρ (direction whitneyCentre) < ‖whitneyCentre - whitneyCentre‖ := hx
      rw [sub_self, norm_zero] at h0
      exact h0.not_gt (hP.pos.trans (hP.radius_lt _))
    filter_upwards [(hd x hxc).eventually (Iio_mem_nhds (sub_neg.2 hx))] with y hy
    exact sub_neg.1 hy
  have hBC : Disjoint B C := disjoint_left.2 fun x hb hc => (lt_asymm hb : ¬ ρ (direction x) < ‖x - whitneyCentre‖) hc
  let Φ : ℂ × ℂ → X.carrier := fun z => if z.1 ∈ B then E z else Θ₁ z
  let U : Set (ℂ × ℂ) := (Prod.fst ⁻¹' C) ∩ N₁
  let N : Set (ℂ × ℂ) :=
    ((Prod.fst ⁻¹' B) ∪ W ∩ N₁) \ (sheet ∪ sheet') ∪ U
  have hU : IsOpen U := (hC.preimage continuous_fst).inter hm₁.isOpen
  have hΦU : ∀ z ∈ U, Φ z = Θ₁ z := fun z hz => if_neg fun h => disjoint_left.1 hBC h hz.1
  have hΦW : ∀ z ∈ W, Φ z = Θ₁ z := fun z hz => by
    show (if z.1 ∈ B then E z else Θ₁ z) = _
    split_ifs
    · exact hEW hz
    · rfl
  refine ⟨Φ, U, N, ⟨(((hB.preimage continuous_fst).union (hW.inter hm₁.isOpen)).sdiff
    isClosed_sheets).union hU, hU, fun z hz => ?_, fun z hz => ?_, subset_union_right,
    fun z hz => hz.1.resolve_left fun h => h.2 hz.2, fun z hz => ?_,
    fun y hy z hz h => hm₁.injOn hy.2 hz.2 (by rwa [hΦU y hy, hΦU z hz] at h),
    fun z hz => by rw [hΦU z hz]; exact hm₁.mem_core_iff z hz.2,
    fun z hz => by rw [hΦU z hz]; exact hm₁.mem_core_iff' z hz.2, fun z hz => ?_⟩, ?_, ?_⟩
  · refine ⟨?_, hm₁.edge_subset hz⟩
    by_contra h
    have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _)
      (not_lt.1 h)
    rw [radialPoint_direction] at h'
    rcases hz.1.2 with h0 | h0
    · exact h'.1.ne' h0
    · exact h'.2.ne h0
  · obtain ⟨hx, h0 : z.2 = 0⟩ := hz
    rcases lt_trichotomy ‖z.1 - whitneyCentre‖ (ρ (direction z.1)) with h | h | h
    · have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _) h.le
      rw [radialPoint_direction] at h'
      exact Or.inl ⟨Or.inl h, (show z = (z.1, 0) from Prod.ext rfl h0) ▸ notMem_sheets h'⟩
    · have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _) h.le
      rw [radialPoint_direction] at h'
      refine Or.inl ⟨Or.inr ⟨?_, ?_⟩, (show z = (z.1, 0) from Prod.ext rfl h0) ▸ notMem_sheets h'⟩
      · rw [show z = (radialPoint (direction z.1) (ρ (direction z.1)), 0) from
          Prod.ext (h ▸ (radialPoint_direction z.1).symm) h0]
        exact hQW _
      · have := hP.between_subset (direction z.1) ‖z.1 - whitneyCentre‖ h.ge
          (by rwa [radialPoint_direction])
        rwa [radialPoint_direction, ← h0] at this
    · refine Or.inr ⟨h, ?_⟩
      have := hP.between_subset (direction z.1) ‖z.1 - whitneyCentre‖ h.le
        (by rwa [radialPoint_direction])
      rwa [radialPoint_direction, ← h0] at this
  · rcases hz with ⟨hz, -⟩ | hz
    · rcases hz with hz | hz
      · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hE z)
          (eventually_of_mem ((hB.preimage continuous_fst).mem_nhds hz) fun y hy => (if_pos hy).symm)
      · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hm₁.isLocalDiffeomorphAt z hz.2)
          (eventually_of_mem (hW.mem_nhds hz.1) fun y hy => (hΦW y hy).symm)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hm₁.isLocalDiffeomorphAt z hz.2)
        (eventually_of_mem (hU.mem_nhds hz) fun y hy => (hΦU y hy).symm)
  · rcases hz with ⟨hz, hs⟩ | hz
    · rcases hz with hz | hz
      · refine iff_of_true ?_ hs
        rw [show Φ z = E z from if_pos hz]
        exact hES (mem_range_self z)
      · rw [hΦW z hz.1]
        exact hoff₁ z hz.2
    · rw [hΦU z hz]
      exact hoff₁ z hz.2
  · rintro _ ⟨z, hz, rfl⟩
    rw [hΦU z hz]
    exact himg ⟨z, hz.2, rfl⟩
  · intro z hz
    have hzU : z ∈ U := by
      refine ⟨?_, hm₁.edge_subset hz⟩
      by_contra h
      have h' := hP.mem_interior (direction z.1) ‖z.1 - whitneyCentre‖ (norm_nonneg _)
        (not_lt.1 h)
      rw [radialPoint_direction] at h'
      rcases hz.1.2 with h0 | h0
      · exact h'.1.ne' h0
      · exact h'.2.ne h0
    rw [hΦU z hzU, hedge z hz]

/-! ### General position -/

/-- **A generic model.** -/
theorem exists_genericModel (h : IsFullModel S F F' Φ U N) :
    ∃ (Φ' : ℂ × ℂ → X.carrier) (U' N' : Set (ℂ × ℂ)), IsGenericModel S F F' Φ' U' N' ∧
      U' ⊆ U ∧ EqOn Φ' Φ U' := by
  -- the cutoff
  let K₀ : Set ℂ := whitneyDisc \ (fun x : ℂ => (x, (0 : ℂ))) ⁻¹' U
  have hK₀ : IsCompact K₀ :=
    isCompact_whitneyDisc.diff (h.isOpen_nhd.preimage (by fun_prop))
  have hK₀i : K₀ ⊆ whitneyInterior := fun x hx =>
    (mem_edge_or_mem_interior hx.1).resolve_left fun he => hx.2 (h.edge_subset ⟨he, rfl⟩)
  obtain ⟨V, hVo, hK₀V, hVi, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK₀ isOpen_whitneyInterior hK₀i
  obtain ⟨χ, hχV, hχ, -⟩ := hVo.exists_contDiff_support_eq (n := ⊤)
  have hχne : ∀ {x}, χ x ≠ 0 ↔ x ∈ V := fun {x} => by rw [← hχV, mem_support]
  -- the moved disc
  let sh : (Fin 6 → ℂ × ℂ) → ℂ × ℂ → ℂ × ℂ := fun A z => push χ A z.1 + ((0 : ℂ), z.2)
  have hsh : ContDiff ℝ ∞ fun a : (Fin 6 → ℂ × ℂ) × (ℂ × ℂ) => sh a.1 a.2 := by
    refine ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const |>.add (ContDiff.sum
      fun j _ => ?_)).add (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
    exact ((contDiff_pi.1 (contDiff_quadFeatures hχ) j).comp
      (contDiff_fst.comp contDiff_snd)).smul ((contDiff_apply ℝ (ℂ × ℂ) j).comp contDiff_fst)
  have hshA : ∀ A, ContDiff ℝ ∞ (sh A) := fun A => hsh.comp (contDiff_const.prodMk contDiff_id)
  have hsh0 : sh 0 = id := funext fun z => by
    simp [sh, push, featurePerturb]
  have hfix : ∀ A z, z.1 ∉ V → sh A z = z := fun A z hz => by
    show push χ A z.1 + _ = z
    rw [push_eq_of_eq_zero A (not_not.1 fun hc => hz (hχne.1 hc))]
    simp
  have hshp : ∀ A x, sh A (x, 0) = push χ A x := fun A x => by simp [sh]
  -- small coefficients
  have hsmall : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ x ∈ closure V,
      sh A (x, 0) ∈ N \ (sheet ∪ sheet') ∧ Injective (fderiv ℝ (sh A) (x, 0)) := by
    refine IsCompact.eventually_forall_of_forall_eventually hVc fun x hx => ?_
    have hx0 : ((x, 0) : ℂ × ℂ) ∈ N \ (sheet ∪ sheet') :=
      ⟨h.disc_subset ⟨whitneyInterior_subset (hVi hx), rfl⟩, notMem_sheets (hVi hx)⟩
    refine Eventually.and ?_ ?_
    · have hc : Continuous fun a : (Fin 6 → ℂ × ℂ) × ℂ => sh a.1 (a.2, 0) :=
        hsh.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      refine hc.continuousAt.eventually_mem ((h.isOpen.sdiff isClosed_sheets).mem_nhds ?_)
      rwa [hsh0]
    · have hc : ContDiff ℝ 0 fun a : (Fin 6 → ℂ × ℂ) × ℂ => fderiv ℝ (sh a.1) (a.2, 0) :=
        ContDiff.fderiv (m := ∞) (hsh.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
          (contDiff_snd.prodMk contDiff_const) (by simp)
      refine hc.continuous.continuousAt.preimage_mem_nhds
        (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      show Injective (fderiv ℝ (sh 0) (x, 0))
      rw [hsh0, fderiv_id]
      exact injective_id
  let μ : Measure (Fin 6 → ℂ × ℂ) := Measure.addHaar
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨O, hO, hOo, hO0⟩ := _root_.eventually_nhds_iff.1 hsmall
  obtain ⟨A, ⟨hAt, hA3⟩, hAO⟩ := (Measure.dense_of_ae
    ((ae_transverse_double (I := 𝓡∂ 4) h.isOpen h.isLocalDiffeomorphAt hdim hχ1 μ).and
      (ae_not_triple (I := 𝓡∂ 4) h.isOpen h.isLocalDiffeomorphAt hdim hχ1 μ))).exists_mem_open
    hOo ⟨0, hO0⟩
  have hA := hO A hAO
  -- the new model
  let U' : Set (ℂ × ℂ) := U ∩ Prod.fst ⁻¹' (closure V)ᶜ
  have hU' : IsOpen U' := h.isOpen_nhd.inter (isClosed_closure.isOpen_compl.preimage continuous_fst)
  have hfixU : ∀ z ∈ U', sh A z = z := fun z hz => hfix A z fun hv => hz.2 (subset_closure hv)
  let R : Set (ℂ × ℂ) := {z | sh A z ∈ N \ (sheet ∪ sheet') ∧ Injective (fderiv ℝ (sh A) z) ∧
    z ∉ sheet ∪ sheet'}
  have hR : IsOpen R := ((h.isOpen.sdiff isClosed_sheets).preimage (hshA A).continuous).inter
    ((ContinuousLinearMap.isOpen_injective.preimage
      ((hshA A).continuous_fderiv (by simp))).inter isClosed_sheets.isOpen_compl)
  have hloc : ∀ z ∈ U' ∪ R, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (Φ ∘ sh A) z := by
    rintro z (hz | hz)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h.isLocalDiffeomorphAt z (h.subset hz.1))
        (eventually_of_mem (hU'.mem_nhds hz) fun y hy => (congrArg Φ (hfixU y hy)).symm)
    · exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_of_injective_fderiv
        (Eventually.of_forall fun y => (hshA A).contDiffAt) hz.2.1)
        (h.isLocalDiffeomorphAt _ hz.1.1)
  have hU'e : whitneyEdge ×ˢ {0} ⊆ U' := fun z hz => ⟨h.edge_subset hz, fun hc => by
    have h' := hVi hc
    rcases hz.1.2 with h0 | h0
    · exact h'.1.ne' h0
    · exact h'.2.ne h0⟩
  have hpN : ∀ x ∈ whitneyInterior, push χ A x ∈ N := fun x hx => by
    by_cases hxV : x ∈ V
    · exact hshp A x ▸ (hA x (subset_closure hxV)).1.1
    · rw [← hshp, hfix A _ hxV]
      exact h.disc_subset ⟨whitneyInterior_subset hx, rfl⟩
  have hstill : ∀ x ∈ whitneyInterior, χ x = 0 → ((x, 0) : ℂ × ℂ) ∈ U ∧ push χ A x = (x, 0) :=
    fun x hx h0 => ⟨not_not.1 fun hc => hχne.2 (hK₀V ⟨whitneyInterior_subset hx, hc⟩) h0,
      push_eq_of_eq_zero A h0⟩
  have hfun : (fun z : ℂ => (Φ ∘ sh A) (z, 0)) = fun z => Φ (push χ A z) :=
    funext fun z => congrArg Φ (hshp A z)
  refine ⟨Φ ∘ sh A, U', U' ∪ R, ⟨⟨hU'.union hR, hU', hU'e, fun z hz => ?_, subset_union_left,
    fun z hz => hz.1.resolve_right fun hr => hr.2.2 hz.2, hloc, fun y hy z hz he =>
      h.injOn hy.1 hz.1 (by rwa [comp_apply, comp_apply, hfixU y hy, hfixU z hz] at he),
    fun z hz => by rw [comp_apply, hfixU z hz]; exact h.mem_core_iff z hz.1,
    fun z hz => by rw [comp_apply, hfixU z hz]; exact h.mem_core_iff' z hz.1, fun z hz => ?_⟩,
    fun x hx y hy hne he u w huw => ?_, fun x hx y hy z hz hxy hxz hyz h1 h2 => ?_⟩,
    inter_subset_left, fun z hz => congrArg Φ (hfixU z hz)⟩
  · obtain ⟨hx, h0 : z.2 = 0⟩ := hz
    rcases mem_edge_or_mem_interior hx with he | hi
    · exact Or.inl (hU'e ⟨he, h0⟩)
    rw [show z = (z.1, 0) from Prod.ext rfl h0]
    by_cases hzV : z.1 ∈ closure V
    · exact Or.inr ⟨(hA _ hzV).1, (hA _ hzV).2, notMem_sheets hi⟩
    · refine Or.inl ⟨?_, hzV⟩
      exact not_not.1 fun hc => hzV (subset_closure (hK₀V ⟨hx, hc⟩))
  · rcases hz with hz | hz
    · rw [comp_apply, hfixU z hz]
      exact h.mem_iff z (h.subset hz.1)
    · exact iff_of_true ((h.mem_iff _ hz.1.1).2 hz.1.2) hz.2.2
  · rw [comp_apply, comp_apply, hshp, hshp] at he
    rw [hfun] at huw
    by_cases hχx : χ x = 0
    · by_cases hχy : χ y = 0
      · obtain ⟨hxU, hpx⟩ := hstill x hx hχx
        obtain ⟨hyU, hpy⟩ := hstill y hy hχy
        rw [hpx, hpy] at he
        exact absurd (congrArg Prod.fst (h.injOn hxU hyU he)) hne
      · exact (hAt y x hne.symm hχy (hpN y hy) (hpN x hx) he.symm w u huw.symm).symm
    · exact hAt x y hne hχx (hpN x hx) (hpN y hy) he u w huw
  · simp only [comp_apply, hshp] at h1 h2
    have hmain : ∀ a ∈ whitneyInterior, ∀ b ∈ whitneyInterior, ∀ c ∈ whitneyInterior, a ≠ b →
        a ≠ c → b ≠ c → χ a ≠ 0 → χ b ≠ 0 → Φ (push χ A a) = Φ (push χ A c) →
        Φ (push χ A b) ≠ Φ (push χ A c) := fun a ha b hb c hc h1 h2 h3 h4 h5 =>
      hA3 a b c h1 h2 h3 h4 h5 (hpN a ha) (hpN b hb) (hpN c hc)
    have htwo : ∀ a ∈ whitneyInterior, ∀ b ∈ whitneyInterior, a ≠ b → χ a = 0 → χ b = 0 →
        Φ (push χ A a) ≠ Φ (push χ A b) := fun a ha b hb hab ha0 hb0 he => by
      obtain ⟨haU, hpa⟩ := hstill a ha ha0
      obtain ⟨hbU, hpb⟩ := hstill b hb hb0
      rw [hpa, hpb] at he
      exact hab (congrArg Prod.fst (h.injOn haU hbU he))
    by_cases hcx : χ x = 0
    · by_cases hcy : χ y = 0
      · exact htwo x hx y hy hxy hcx hcy (h1.trans h2.symm)
      · by_cases hcz : χ z = 0
        · exact htwo x hx z hz hxz hcx hcz h1
        · exact hmain y hy z hz x hx hyz hxy.symm hxz.symm hcy hcz (h2.trans h1.symm) h1.symm
    · by_cases hcy : χ y = 0
      · by_cases hcz : χ z = 0
        · exact htwo y hy z hz hyz hcy hcz h2
        · exact hmain x hx z hz y hy hxz hxy hyz.symm hcx hcz (h1.trans h2.symm) h2.symm
      · exact hmain x hx y hy z hz hxy hxz hyz hcx hcy h1 h2

end SimplyConnectedFour
