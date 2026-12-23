import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Orientation
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointShear

/-!
# Normal objects are framed points

A normal object does not change with any time, so it is the product of the cube with its slice at
one time. The slice is compact and, the tangent spaces being the spaces of times, discrete: so it
is finite, and the object is that of finitely many framed points.

## Main results

* `Canon.Bordism.IsNormalCell.exists_eq_shearObject`
-/

open CategoryTheory Set Filter Topology Opposite Simplicial

namespace Canon.Bordism

variable {r : ℕ}

namespace IsNormalCell

variable {σ : StructuredFamily (framingStructure (r + 1)) 1 (fun _ ↦ 0) ⦋0⦌}

/-- Times in the cube are the same for a normal object. -/
theorem _root_.Canon.Bordism.normalRel_zero {t u : Fin (r + 1) → ℝ} (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) : NormalRel 0 t u :=
  ⟨fun i ↦ ⟨ht i, hu i⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- The tangent spaces of a normal object are the spaces of times. -/
theorem verticalTangent_eq_range_inr (h : IsNormalCell 0 σ) {p : Point (r + 1) 0}
    (hp : p ∈ σ.family.total) :
    verticalTangent σ.family.total p =
      LinearMap.range (LinearMap.inr ℝ (ℕ → ℝ) (Fin (r + 1) → ℝ)) := by
  have hle : LinearMap.range (LinearMap.inr ℝ (ℕ → ℝ) (Fin (r + 1) → ℝ)) ≤
      verticalTangent σ.family.total p := by
    rintro _ ⟨v, rfl⟩
    exact h.time_mem_verticalTangent hp fun _ ↦ Or.inr (Or.inl (Nat.zero_le _))
  have hfin : Module.finrank ℝ (verticalTangent σ.family.total p) = r + 1 := by
    rw [← σ.str.span_eq ⟨p, hp⟩,
      finrank_span_eq_card (σ.str.linearIndependent ⟨p, hp⟩), Fintype.card_fin]
  have : FiniteDimensional ℝ (verticalTangent σ.family.total p) :=
    Module.finite_of_finrank_eq_succ hfin
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hfin, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun]

/-- The slice of a normal object at a time is finite. -/
theorem finite_slice (h : IsNormalCell 0 σ) (q : (Fin (r + 1) → ℝ) × TopologicalSimplex 0)
    (hq : ∀ i, q.1 i ∈ Ioo (0 : ℝ) 1) :
    (Set.ofPred fun x : ℕ → ℝ ↦ ((x, q.1), q.2) ∈ σ.family.total).Finite := by
  classical
  have hM := σ.family.isBordismFamily 0
  rw [← σ.family.total_one] at hM
  obtain ⟨N, hN, hsub⟩ := hM.exists_chart
  have hK : IsCompact (σ.family.total ∩ timeParam ⁻¹' {q}) :=
    hM.proper {q} isCompact_singleton (singleton_subset_iff.2 (by
      rw [h.intervals_eq, mem_box_bandGrid_iff]
      exact hq))
  have : σ.family.total ∩ timeParam ⁻¹' {q} =
      (fun x ↦ ((x, q.1), q.2)) '' (Set.ofPred fun x ↦ ((x, q.1), q.2) ∈ σ.family.total) := by
    ext ⟨⟨x, t⟩, s⟩
    constructor
    · rintro ⟨hm, hts⟩
      obtain rfl : (t, s) = q := hts
      exact ⟨x, hm, rfl⟩
    · rintro ⟨x, hx, e⟩
      exact e ▸ ⟨hx, rfl⟩
  rw [← Set.finite_image_iff (Function.Injective.injOn (f := fun x : ℕ → ℝ ↦ ((x, q.1), q.2))
    fun _ _ e ↦ congrArg (fun p : Point (r + 1) 0 ↦ p.1.1) e), ← this]
  refine hK.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p ⟨hp, hpq⟩ ↦ ?_)
  obtain ⟨q', rfl⟩ := exists_inclPoint (hN p hp)
  let S := inclPoint N ⁻¹' σ.family.total
  let T := Submodule.span ℝ (tangentConeAt ℝ (Set.ofPred fun e ↦ (e, q'.2) ∈ S) q'.1)
  have hmap : T.map (inclLinear (r + 1) N).toLinearMap =
      LinearMap.range (LinearMap.inr ℝ (ℕ → ℝ) (Fin (r + 1) → ℝ)) :=
    (verticalTangent_inclPoint hN q').symm.trans (h.verticalTangent_eq_range_inr hp)
  have hincl : ∀ v : Fin (r + 1) → ℝ, inclLinear (r + 1) N (0, v) = (0, v) := fun v ↦
    Prod.ext (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, hj]) rfl
  have hT : T = LinearMap.range (LinearMap.inr ℝ (Fin N → ℝ) (Fin (r + 1) → ℝ)) :=
    Submodule.map_injective_of_injective
      (Function.LeftInverse.injective projLinear_inclLinear) (hmap.trans (by
        rw [← LinearMap.range_comp]
        exact congrArg LinearMap.range (LinearMap.ext fun v ↦ (hincl v).symm)))
  let π : (Fin N → ℝ) × (Fin (r + 1) → ℝ) →L[ℝ] T :=
    ((ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin (r + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ _)).codRestrict T fun e ↦ hT ▸ ⟨e.2, rfl⟩
  have hπ : ∀ y : T, π y = y := fun y ↦ by
    obtain ⟨v, hv⟩ := hT.le y.2
    exact Subtype.ext (show ((0 : Fin N → ℝ), (y : (Fin N → ℝ) × (Fin (r + 1) → ℝ)).2) = _ by
      rw [← hv]; rfl)
  obtain ⟨O, W, f, -, hW, hqW, -, -, huniq⟩ := hsub.exists_graph (p := q') hp rfl π hπ
  refine ⟨(fun z : Point (r + 1) 0 ↦ (projLinear (r + 1) N z.1, z.2)) ⁻¹' W,
    hW.preimage (((projLinear (r + 1) N).continuous.comp continuous_fst).prodMk continuous_snd),
    ?_⟩
  refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨?_, hp, hpq⟩)
  · rintro z ⟨hzW, hz, hzq⟩
    obtain ⟨z', rfl⟩ := exists_inclPoint (hN z hz)
    have hz' : (projLinear (r + 1) N (inclPoint N z').1, (inclPoint N z').2) = z' := by
      rw [inclPoint_eq, projLinear_inclLinear]
    rw [mem_preimage, hz'] at hzW
    have ht : (z'.1.2, z'.2) = (q'.1.2, q'.2) := (show timeParam _ = q from hzq).trans hpq.symm
    obtain ⟨ht₁, ht₂⟩ := Prod.ext_iff.1 ht
    have hπe : π z'.1 = π q'.1 := Subtype.ext (Prod.ext rfl ht₁)
    refine congrArg (inclPoint N) (Prod.ext ?_ ht₂)
    exact (huniq z' hzW hz).2.symm.trans
      ((congrArg f (Prod.ext hπe ht₂)).trans (huniq q' hqW hp).2)
  · rw [mem_preimage, inclPoint_eq, projLinear_inclLinear]
    exact hqW

/-- A normal object is the object of finitely many framed points. -/
theorem exists_eq_shearObject (h : IsNormalCell 0 σ) :
    ∃ X : FramedPoints r, σ = X.shearObject 0 0 := by
  classical
  let t₀ : Fin (r + 1) → ℝ := fun _ ↦ 1 / 2
  have ht₀ : ∀ i, t₀ i ∈ Ioo (0 : ℝ) 1 := fun _ ↦ by norm_num [t₀]
  let s₀ : TopologicalSimplex 0 := Classical.arbitrary _
  have hs : ∀ s : TopologicalSimplex 0, s = s₀ := fun s ↦
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  have hF := h.finite_slice (t₀, s₀) ht₀
  have hmem : ∀ {x : ℕ → ℝ} {t : Fin (r + 1) → ℝ}, (∀ i, t i ∈ Ioo (0 : ℝ) 1) →
      ∀ s, (((x, t), s) ∈ σ.family.total ↔ ((x, t₀), s₀) ∈ σ.family.total) := fun ht s ↦ by
    rw [hs s]
    exact h.mem_iff (normalRel_zero ht ht₀)
  obtain ⟨N, hN, -⟩ := (σ.family.isBordismFamily 0).exists_chart
  have hvec : ∀ (p : σ.family.total) i, ∃ v, σ.str.vec p i = ((0, v) : Ambient (r + 1)) := by
    intro p i
    obtain ⟨v, hv⟩ := (h.verticalTangent_eq_range_inr p.2).le
      ((σ.str.span_eq p).le (Submodule.subset_span (mem_range_self i)))
    exact ⟨v, hv.symm⟩
  let X : FramedPoints r :=
    { points := hF.toFinset
      eventually_zero := fun x hx ↦ ⟨N, fun j hj ↦ hN ((x, t₀), s₀)
        (by rw [← σ.family.total_one]; exact hF.mem_toFinset.1 hx) j hj⟩
      frame := fun x i ↦ if hx : ((x, t₀), s₀) ∈ σ.family.total then
        (σ.str.vec ⟨_, hx⟩ i).2 else 0
      linearIndependent := fun x hx ↦ by
        have hx' : ((x, t₀), s₀) ∈ σ.family.total := hF.mem_toFinset.1 hx
        have e : σ.str.vec ⟨_, hx'⟩ =
            LinearMap.inr ℝ (ℕ → ℝ) (Fin (r + 1) → ℝ) ∘ fun i ↦ (σ.str.vec ⟨_, hx'⟩ i).2 :=
          funext fun i ↦ by
            obtain ⟨v, hv⟩ := hvec ⟨_, hx'⟩ i
            show _ = ((0, (σ.str.vec ⟨_, hx'⟩ i).2) : Ambient (r + 1))
            rw [hv]
        simp only [dif_pos hx']
        exact LinearIndependent.of_comp (LinearMap.inr ℝ (ℕ → ℝ) (Fin (r + 1) → ℝ))
          (e ▸ σ.str.linearIndependent ⟨_, hx'⟩) }
  have hheight : ∀ x (q : (Fin (r + 1) → ℝ) × TopologicalSimplex 0),
      shearHeight (ContinuousMap.const _ 0) (ContinuousMap.const _ 0) x q = x := fun x q ↦
    funext fun j ↦ by cases j <;> simp [shearHeight, shiftMix]
  refine ⟨X, StructuredFamily.eq_of_vec_eq
    (BordismFamily.ext ?_ (funext fun γ ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ funext fun i ↦ ?_⟩
  · rw [h.intervals_eq]
    exact funext fun i ↦ IntervalFamily.ext
      (funext fun p ↦ funext fun s ↦ by
        simp [Fin.fin_one_eq_zero p, bandGrid, bandIntervals, FramedPoints.shearObject,
          FramedPoints.shear, unitGrid])
      (funext fun p ↦ funext fun s ↦ by
        simp [Fin.fin_one_eq_zero p, bandGrid, bandIntervals, FramedPoints.shearObject,
          FramedPoints.shear, unitGrid])
  · rw [Fin.fin_one_eq_zero γ, ← σ.family.total_one]
    obtain ⟨⟨x, t⟩, s⟩ := p
    refine ⟨fun hp ↦ ⟨?_, x, hF.mem_toFinset.2 ((hmem (h.mem_Ioo hp) s).1 hp), (hheight _ _).symm⟩,
      fun ⟨hbox, y, hy, hxy⟩ ↦ ?_⟩
    · simpa [IntervalGrid.box, unitGrid, timeParam] using h.mem_Ioo hp
    · obtain rfl : x = y := hxy.trans (hheight _ _)
      refine (hmem (fun i ↦ ?_) s).2 (hF.mem_toFinset.1 hy)
      simpa [unitGrid, timeParam] using hbox i
  · obtain ⟨⟨x, t⟩, s⟩ := p
    have ht := h.mem_Ioo hp
    have hx₀ := (hmem ht s).1 hp
    obtain ⟨v, hv⟩ := hvec ⟨_, hp⟩ i
    have e : FramedPoints.shearPoint (ContinuousMap.const _ 0) (ContinuousMap.const _ 0)
        (((x, t), s) : Point (r + 1) 0) = x := FramedPoints.shearPoint_eq (hheight _ _).symm
    have hrel := congrFun (h.vec_eq_of_rel ⟨_, hp⟩ ⟨_, hx₀⟩ rfl (hs s)
      (normalRel_zero ht ht₀)) i
    show σ.str.vec ⟨_, hp⟩ i = shearTangent 0 (X.frame (FramedPoints.shearPoint _ _ _) i)
    simp only [X, e, dif_pos hx₀, ← hrel, hv, shearTangent, LinearMap.coe_mk, AddHom.coe_mk,
      zero_mul, Pi.single_zero]

end IsNormalCell

end Canon.Bordism
