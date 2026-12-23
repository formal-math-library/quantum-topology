import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendBound
import Mathlib.Analysis.Convex.StdSimplex

/-!
# One step of blending a family with fields

A family of bordisms with fields, normal in a direction, and two nearby maps of parameters give a
family over a band in that direction which agrees with the pullback along the first map where a
weight of the time is `0`, along the second where it is `1`, and with both where they agree. The
value at a point is that at the parameter between the two, brought over by a linear map, so
that values need not be interpolated.

## Main results

* `Canon.Bordism.StructuredFamily.exists_blend`
-/

open CategoryTheory Set Filter
open scoped Topology ContDiff

namespace Canon.Bordism

/-- The point at the fraction `c` of the way from `p` to `q` in a simplex. -/
def segmentPoint {l : ℕ} (p q : TopologicalSimplex l) (c : unitInterval) : TopologicalSimplex l :=
  ⟨(1 - (c : ℝ)) • p.1 + (c : ℝ) • q.1,
    convex_stdSimplex ℝ _ p.2 q.2 (sub_nonneg.2 c.2.2) c.2.1 (sub_add_cancel _ _)⟩

/-- The segment starts at its first end. -/
theorem segmentPoint_zero {l : ℕ} (p q : TopologicalSimplex l) : segmentPoint p q 0 = p := by
  ext : 1; simp [segmentPoint]

/-- The segment ends at its second end. -/
theorem segmentPoint_one {l : ℕ} (p q : TopologicalSimplex l) : segmentPoint p q 1 = q := by
  ext : 1; simp [segmentPoint]

/-- A segment between equal points is constant. -/
theorem segmentPoint_self {l : ℕ} (p : TopologicalSimplex l) (c : unitInterval) :
    segmentPoint p p c = p := by
  apply Subtype.ext
  simp [segmentPoint, ← add_smul]

/-- The segment stays as near to its first end as the second end is. -/
theorem dist_segmentPoint_le {l : ℕ} (p q : TopologicalSimplex l) (c : unitInterval) :
    dist p (segmentPoint p q c) ≤ dist p q := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    show p.1 - (segmentPoint p q c).1 = (c : ℝ) • (p.1 - q.1) by simp only [segmentPoint]; module,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg c.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) c.2.2

namespace StructuredFamily

variable {n m N : ℕ} {D : FieldType n} {k₀ : Fin n → ℕ} {a b : SimplexCategory}
  {Q : StructuredFamily (fieldStructure D) m k₀ b}
  {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)}
  {ρ : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len → (Fin N → ℝ) × (Fin n → ℝ)}
  {G : OpenPartialHomeomorph
    ((((Fin N → ℝ) × (Fin n → ℝ)) × ℝ) × (TopologicalSimplex b.len × TopologicalSimplex b.len))
    ((((Fin N → ℝ) × (Fin n → ℝ)) × ℝ) × (TopologicalSimplex b.len × TopologicalSimplex b.len))}
  {i : Fin n} {δ : ℝ}

/-- Nearby parameters give a blend, given a blending chart with its bound. -/
theorem exists_blend_of_bound (hi : k₀ i = 0)
    (hQ : Q.family.intervals.IsNormal i 0)
    (hN : ∀ p ∈ Q.family.total, ∀ j, N ≤ j → p.1.1 j = 0)
    (hS : IsFibrewiseSubmanifold n
      (inclPoint N ⁻¹' Q.family.total :
        Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)))
    (hG : IsBlending (inclPoint N ⁻¹' Q.family.total) (timeForm N i) U ρ G)
    (hδ : IsBlendBound Q i ρ G δ)
    (α β : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (hαβ : ∀ s, dist (α s) (β s) < δ) (χ : C(ℝ, ℝ)) (hχ : ContDiff ℝ ∞ χ)
    (hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1) :
    ∃ F : StructuredFamily (fieldStructure D) m k₀ a,
      F.family.intervals = IntervalGrid.band k₀ a.len i ∧
      ∀ (c : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (p : Point n a.len),
        timeParam p ∈ (IntervalGrid.band k₀ a.len i).box →
        ((χ (p.1.2 i) = 0 ∧ c = α) ∨ (χ (p.1.2 i) = 1 ∧ c = β) ∨ (α p.2 = β p.2 ∧ c = α)) →
          (∀ e, p ∈ F.family.part e ↔ (p.1, c p.2) ∈ Q.family.part e) ∧
          ∀ (hp : p ∈ F.family.total) (hp' : (p.1, c p.2) ∈ Q.family.total),
            (F.str : TangentField D F.family.total).value ⟨p, hp⟩ =
              (Q.str : TangentField D Q.family.total).value ⟨_, hp'⟩ := by
  set τ := timeForm N i
  set Θ := blendMap hG.apply_eq (fun _ hx ↦ hG.tau_blendPoint hx) α β χ
  set J := IntervalGrid.band k₀ a.len i
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the blending data at a point
  have hX : ∀ x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len,
      Θ x = ((blendPoint ρ ((x.1, χ (τ x.1)), (α x.2, β x.2))).1, x.2) := fun x ↦ by
    show ((G _).1.1, x.2) = _
    rw [hG.apply_eq]
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_blendMap (hG := hG.apply_eq)
    (hτ := fun _ hx ↦ hG.tau_blendPoint hx) (α := α) (β := β) hχ hG.smooth hG.smooth_symm
  have hpiece : ∀ γ, compactPiece N (Q.family.part γ) α (innerTimes k₀ 1) ⊆ Θ.source :=
    fun γ x hx ↦ hδ.mem_source _ _ _ (Q.family.mem_total_of_mem_part hx.1) hx.2 (hαβ _) _ (hχI _)
  have hCI : ∀ t ∈ innerTimes k₀ 1, ∀ s, (t, s) ∈ Q.family.intervals.box :=
    fun t ht s ↦ hQ.mem_box hi ht s
  have hsnd : ∀ x ∈ Θ.source, (Θ x).2 = x.2 := fun x _ ↦ rfl
  have hbox : ∀ x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len,
      ((Θ x).1.2, x.2) ∈ J.box →
        (blendPoint ρ ((x.1, χ (τ x.1)), (α x.2, β x.2))).1.2 ∈ innerTimes k₀ 2 := fun x hx ↦ by
    rw [hX] at hx
    exact IntervalGrid.mem_innerTimes_of_mem_box hx
  have hint : ∀ γ, ∀ x ∈ compactPiece N (Q.family.part γ) α (innerTimes k₀ 1),
      ((Θ x).1.2, x.2) ∈ J.box → x.1.2 ∈ interior (innerTimes k₀ 1) := fun γ x hx hb ↦
    hδ.mem_interior _ _ _ (Q.family.mem_total_of_mem_part hx.1) hx.2 (hαβ _) _ (hχI _) (hbox x hb)
  have hpartS : ∀ γ, IsFibrewiseSubmanifold n
      (inclPoint N ⁻¹' Q.family.part γ :
        Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)) :=
    fun γ ↦ Q.family.isFibrewiseSubmanifold_part hS γ
  have htan : ∀ γ (x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len),
      inclPoint N x ∈ Q.family.part γ →
        Submodule.span ℝ (tangentConeAt ℝ {e | inclPoint N (e, x.2) ∈ Q.family.total} x.1) =
          Submodule.span ℝ (tangentConeAt ℝ {e | inclPoint N (e, x.2) ∈ Q.family.part γ} x.1) :=
    fun γ x hx ↦ Eq.symm <| Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (tangentConeAt_mono fun e he ↦ Q.family.mem_total_of_mem_part he))
      (((hpartS γ).finrank_span_tangentConeAt (p := x) hx).trans
        (hS.finrank_span_tangentConeAt (p := x) (Q.family.mem_total_of_mem_part hx)).symm)
  -- surjectivity onto the times
  have hsub : ∀ γ, ∀ x ∈ compactPiece N (Q.family.part γ) α (innerTimes k₀ 1),
      ((Θ x).1.2, x.2) ∈ J.box → ∀ j t, (Θ x).1.2 j ∈ Icc ((J j).lo t x.2) ((J j).hi t x.2) →
        ∀ w : Fin n → ℝ, ∃ v ∈ Submodule.span ℝ
          (tangentConeAt ℝ {e | inclPoint N (e, α x.2) ∈ Q.family.part γ} x.1),
          ∀ j', j ≤ j' → (fibreDeriv (fun y ↦ (Θ y).1) x v).2 j' = w j' := by
    intro γ x hx hb j t ht w
    have hx' := hpiece γ hx
    set X := ((x.1, χ (τ x.1)), (α x.2, β x.2))
    set A := fibreDeriv (blendPoint ρ) X
    have hmem := Q.family.mem_total_of_mem_part hx.1
    obtain ⟨j₀, hj₀, hj₀i, t₀, ht₀⟩ : ∃ j₀, j₀ ≤ j ∧ j₀ ≤ i ∧ ∃ t₀,
        (blendPoint ρ X).1.2 j₀ ∈ Icc ((IntervalGrid.band k₀ b.len i j₀).lo t₀ (α x.2))
          ((IntervalGrid.band k₀ b.len i j₀).hi t₀ (α x.2)) := by
      rw [hX] at ht hb
      rcases le_total j i with hji | hij
      · refine ⟨j, le_rfl, hji, t, ?_⟩
        rw [(IntervalGrid.band_eq j t (α x.2) x.2).1, (IntervalGrid.band_eq j t (α x.2) x.2).2]
        exact ht
      · refine ⟨i, hij, le_rfl, 0, ?_⟩
        have hlast : Fin.last (k₀ i) = 0 := Fin.ext (by simp [hi])
        have := hb i
        rw [hlast] at this
        rw [(IntervalGrid.band_eq i 0 (α x.2) x.2).1, (IntervalGrid.band_eq i 0 (α x.2) x.2).2]
        exact Ioo_subset_Icc_self this
    set μ := deriv χ (τ x.1)
    set d := (A (0, 1)).1
    have hτd : τ d = 0 := by
      rw [hG.tau_fibreDeriv hx']
      exact map_zero τ
    set w' : Fin n → ℝ := fun j' ↦ w j' - μ * w i * d.2 j'
    obtain ⟨v, hv, hvw⟩ := hδ.surjective _ _ _ hmem hx.2 (hαβ _) _ (hχI _) j₀ t₀ ht₀ w'
    refine ⟨v, htan γ (x.1, α x.2) hx.1 ▸ hv, fun j' hj' ↦ ?_⟩
    have hτv : τ v = w i := by
      rw [← hG.tau_fibreDeriv hx' (v, 0), timeForm_apply, hvw i hj₀i]
      have : d.2 i = 0 := hτd
      simp [w', this]
    rw [hG.fibreDeriv_blendMap hχ hx',
      show ((v, μ * τ v) : _ × ℝ) = (v, (0 : ℝ)) + (μ * w i) • ((0 : _), (1 : ℝ)) by
        simp [hτv], map_add, map_smul]
    show (A (v, 0)).1.2 j' + (μ * w i) * d.2 j' = w j'
    rw [hvw j' (hj₀.trans hj')]
    exact sub_add_cancel _ _
  let F₀ : BordismFamily n m k₀ a.len :=
    { intervals := J
      part := fun γ ↦ compactImage J Θ (Q.family.part γ) α (innerTimes k₀ 1)
      isBordismFamily := fun γ ↦ isBordismFamily_compactImage (Q.family.isBordismFamily γ)
        (hpartS γ) (isCompact_innerTimes 1) hCI (hpiece γ) hsnd hs hs' (hint γ) (hsub γ)
      disjoint := fun γ γ' hne ↦ disjoint_left.2 fun p hp hp' ↦ by
        obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp.2
        obtain ⟨_, ⟨x', hx', rfl⟩, hxx⟩ := hp'.2
        obtain rfl := Θ.injOn (hpiece γ' hx') (hpiece γ hx) (inclPoint_injective hxx)
        exact disjoint_left.1 (Q.family.disjoint hne) hx.1 hx'.1 }
  -- the point of the piece behind a point of the blend
  have hback : ∀ γ p, p ∈ F₀.part γ → ∃ x ∈ compactPiece N (Q.family.part γ) α (innerTimes k₀ 1),
      Θ.symm (projLinear n N p.1, p.2) = x ∧ inclPoint N (Θ x) = p := fun γ p hp ↦ by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hp.2
    refine ⟨x, hx, ?_, rfl⟩
    rw [inclPoint_eq, projLinear_inclLinear]
    exact Θ.left_inv (hpiece γ hx)
  have hN₀ : ∀ p ∈ F₀.total, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp j hj ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
    obtain ⟨x, -, -, rfl⟩ := hback γ p hγ
    simp [inclPoint, not_lt.2 hj]
  -- the parameter at which the value is read, the point there and the map bringing it over
  let mid : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len → TopologicalSimplex b.len :=
    fun x ↦ segmentPoint (α x.2) (β x.2) ⟨χ (τ x.1), hχI _⟩
  set Z : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len) :=
    {x | inclPoint N (x.1, α x.2) ∈ Q.family.total ∧ x.1.2 ∈ innerTimes k₀ 1}
  have hmid : ∀ x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len,
      dist (α x.2) (mid x) < δ := fun x ↦ (dist_segmentPoint_le _ _ _).trans_lt (hαβ _)
  have hZ : ∀ x ∈ Z, x ∈ Θ.source ∧ ((x.1, (1 : ℝ)), (α x.2, mid x)) ∈ G.source :=
    fun x hx ↦ ⟨hδ.mem_source _ _ _ hx.1 hx.2 (hαβ _) _ (hχI _),
      hδ.mem_source _ _ _ hx.1 hx.2 (hmid x) _ hone⟩
  have hY : ∀ x ∈ Z, inclPoint N (ρ (x.1, mid x), mid x) ∈ Q.family.total := fun x hx ↦
    (hG.blendPoint_of_mem (hZ x hx).2 hx.1).2
  let A := fun x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len ↦
    (ContinuousLinearMap.fst ℝ ((Fin N → ℝ) × (Fin n → ℝ)) ℝ).comp
      ((fibreDeriv (fun y ↦ (G.symm y).1) (G ((x.1, 1), (α x.2, mid x)))).comp
        (ContinuousLinearMap.inl ℝ _ ℝ))
  let L : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len →
      Ambient n →ₗ[ℝ] Ambient n := fun x ↦ ((inclLinear n N).comp
    ((fibreDeriv (fun y ↦ (Θ y).1) x).comp ((A x).comp (projLinear n N)))).toLinearMap
  have hL : ∀ x z, L x (inclLinear n N z) = inclLinear n N (fibreDeriv (fun y ↦ (Θ y).1) x
      (fibreDeriv (fun y ↦ (G.symm y).1) (G ((x.1, 1), (α x.2, mid x))) (z, 0)).1) := fun x z ↦ by
    simp [L, A, projLinear_inclLinear]
  let back : F₀.total → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len := fun p ↦
    Θ.symm (projLinear n N p.1.1, p.1.2)
  have hbackZ : ∀ p, back p ∈ Z := fun p ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    obtain ⟨x, hx, hxp, -⟩ := hback γ p.1 hγ
    exact (show back p = x from hxp) ▸ ⟨Q.family.mem_total_of_mem_part hx.1, hx.2⟩
  have hbackc : Continuous back := by
    refine Θ.continuousOn_symm.comp_continuous
      (((projLinear n N).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) fun p ↦ ?_
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
    obtain ⟨x, hx, -, hxp⟩ := hback γ p.1 hγ
    rw [← hxp, inclPoint_eq, projLinear_inclLinear]
    exact Θ.map_source (hpiece γ hx)
  have hDinj : ∀ x ∈ Z, Function.Injective (fibreDeriv (fun y ↦ (Θ y).1) x) := by
    intro x hx v v' h
    have hx' := (hZ x hx).1
    rw [hG.fibreDeriv_blendMap hχ hx', hG.fibreDeriv_blendMap hχ hx'] at h
    have hτ : τ v = τ v' := by
      simpa [hG.tau_fibreDeriv hx'] using congrArg τ h
    have h' := Prod.ext h (show (fibreDeriv (blendPoint ρ) _ (v, deriv χ (τ x.1) * τ v)).2 =
      (fibreDeriv (blendPoint ρ) _ (v', deriv χ (τ x.1) * τ v')).2 by
        rw [hG.fibreDeriv_snd hx', hG.fibreDeriv_snd hx', hτ])
    exact congrArg Prod.fst ((Function.LeftInverse.injective (hG.fibreDeriv_symm_apply hx')) h')
  have hmidc : Continuous mid := Continuous.subtype_mk (by fun_prop) _
  have hc₁ : Continuous fun x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len ↦
      ((x.1, (1 : ℝ)), (α x.2, mid x)) :=
    (continuous_fst.prodMk continuous_const).prodMk
      ((α.continuous.comp continuous_snd).prodMk hmidc)
  have hYc : ContinuousOn (fun x : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len ↦
      inclPoint N (ρ (x.1, mid x), mid x)) Z := by
    refine (continuous_inclPoint N).comp_continuousOn (ContinuousOn.congr
      (((continuous_fst.comp_continuousOn (hG.smooth.continuousOn.comp hc₁.continuousOn
        fun x hx ↦ (hZ x hx).2))).prodMk hmidc.continuousOn) fun x hx ↦ ?_)
    simp only [Function.comp_apply]
    rw [(hG.blendPoint_of_mem (hZ x hx).2 hx.1).1]
  have hAc : Continuous fun p ↦ fibreDeriv (fun y ↦ (G.symm y).1)
      (G (((back p).1, 1), (α (back p).2, mid (back p)))) :=
    ((hG.smooth_symm.fibreDeriv G.open_target).continuousOn.comp
      (G.continuousOn.comp hc₁.continuousOn fun x hx ↦ (hZ x hx).2)
      fun x hx ↦ G.map_source (hZ x hx).2).comp_continuous hbackc hbackZ
  have hDc : Continuous fun p ↦ fibreDeriv (fun y ↦ (Θ y).1) (back p) :=
    ((hs.fibreDeriv Θ.open_source).continuousOn.mono fun x hx ↦ (hZ x hx).1).comp_continuous
      hbackc hbackZ
  let QV : ∀ x ∈ Z, D.Value := fun x hx ↦
    (Q.str : TangentField D Q.family.total).value ⟨_, hY x hx⟩
  let φ : TangentField D F₀.total :=
    { value := fun p ↦ D.map (L (back p)) (QV (back p) (hbackZ p))
      continuous_value := D.continuous_map
        ((inclLinear n N).continuous.comp ((hDc.comp continuous_fst).clm_apply
          (continuous_fst.comp ((hAc.comp continuous_fst).clm_apply
            (((projLinear n N).continuous.comp continuous_snd).prodMk continuous_const)))))
        ((Q.str : TangentField D Q.family.total).continuous_value.comp
          ((hYc.comp_continuous hbackc hbackZ).subtype_mk fun p ↦ hY _ (hbackZ p)))
      isAdmissible := fun p ↦ by
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 p.2
        obtain ⟨x, hx, hxp, hp⟩ := hback γ p.1 hγ
        have hxZ : x ∈ Z := ⟨Q.family.mem_total_of_mem_part hx.1, hx.2⟩
        simp only [show back p = x from hxp]
        have hb : ((Θ x).1.2, x.2) ∈ J.box := by
          have := hγ.1
          rw [← hp] at this
          exact this
        have hle := map_fibreDeriv_le_compactImage (J := J) (hpiece γ) hsnd hs hx (hint γ x hx hb)
          hb
        have hpre := fun {z} hz ↦ hG.exists_preimage_tangent hS (hZ x hxZ).2 hxZ.1 (z := z) hz
        set W := verticalTangent Q.family.total (inclPoint N (ρ (x.1, mid x), mid x))
        have hW := verticalTangent_inclPoint hN (ρ (x.1, mid x), mid x)
        have hinj : InjOn (L x) W := by
          intro v hv v' hv' h
          simp only [W, hW, SetLike.mem_coe, Submodule.mem_map] at hv hv'
          obtain ⟨z, hz, rfl⟩ := hv
          obtain ⟨z', hz', rfl⟩ := hv'
          simp only [ContinuousLinearMap.coe_coe, hL] at h
          have h' := hDinj x hxZ ((Function.LeftInverse.injective projLinear_inclLinear) h)
          show inclLinear n N z = inclLinear n N z'
          rw [← (hpre hz).2, h', (hpre hz').2]
        refine (?_ : W.map (L x) = verticalTangent F₀.total p.1) ▸
          D.isAdmissible_map ((Q.str : TangentField D Q.family.total).isAdmissible
            ⟨_, hY x hxZ⟩) hinj
        obtain ⟨hd, hfin⟩ := F₀.finrank_verticalTangent_total p.2
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rintro _ ⟨v, hv, rfl⟩
          simp only [W, hW, SetLike.mem_coe, Submodule.mem_map] at hv
          obtain ⟨z, hz, rfl⟩ := hv
          simp only [ContinuousLinearMap.coe_coe, hL]
          have hmono : verticalTangent (F₀.part γ) p.1 ≤ verticalTangent F₀.total p.1 :=
            Submodule.span_mono (tangentConeAt_mono fun e he ↦ F₀.mem_total_of_mem_part he)
          refine hmono ?_
          rw [← hp, verticalTangent_inclPoint fun q hq ↦ hN₀ q (F₀.mem_total_of_mem_part hq)]
          refine ⟨_, hle ⟨_, ?_, rfl⟩, rfl⟩
          rw [← htan γ (x.1, α x.2) hx.1]
          exact (hpre hz).1
        · rw [hd, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj
            fun v v' h ↦ Subtype.ext (hinj v.2 v'.2 h)]
          exact (Q.family.finrank_verticalTangent_total (hY x hxZ)).1 }
  refine ⟨⟨F₀, φ⟩, rfl, fun c p hp hc ↦ ?_⟩
  -- the points over the first and the second parameter
  have hkeep : ∀ x (hx : x ∈ Z),
      (∀ z ∈ Submodule.span ℝ (tangentConeAt ℝ {e | inclPoint N (e, mid x) ∈ Q.family.total}
        (ρ (x.1, mid x))), fibreDeriv (fun y ↦ (Θ y).1) x
          (fibreDeriv (fun y ↦ (G.symm y).1) (G ((x.1, 1), (α x.2, mid x))) (z, 0)).1 = z) →
      D.map (L x) (QV x hx) = QV x hx := fun x hx h ↦ by
    refine (D.map_congr ((Q.str : TangentField D Q.family.total).isAdmissible ⟨_, hY x hx⟩)
      (L' := LinearMap.id) fun v hv ↦ ?_).trans (D.map_id _)
    simp only [verticalTangent_inclPoint hN, SetLike.mem_coe, Submodule.mem_map] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    simp only [ContinuousLinearMap.coe_coe, hL, LinearMap.id_apply]
    rw [h z hz]
  have hfix : ∀ x (hx : x ∈ Z), χ (τ x.1) = 0 ∨ α x.2 = β x.2 →
      Θ x = x ∧ mid x = α x.2 ∧ ρ (x.1, mid x) = x.1 ∧ D.map (L x) (QV x hx) = QV x hx := by
    intro x hx hw
    have hx' := (hZ x hx).1
    have hbl : blendPoint ρ ((x.1, χ (τ x.1)), (α x.2, β x.2)) = (x.1, χ (τ x.1)) := by
      rcases hw with hw | hw
      · exact blendPoint_of_weight_zero hw
      · exact hG.blendPoint_of_eq hx' hw
    have hm : mid x = α x.2 := by
      rcases hw with hw | hw
      · simp only [mid, show (⟨χ (τ x.1), hχI _⟩ : unitInterval) = 0 from Subtype.ext hw,
          segmentPoint_zero]
      · simp only [mid, ← hw, segmentPoint_self]
    have h₁ := hm ▸ (hZ x hx).2
    refine ⟨by rw [hX, hbl], hm, hm ▸ hG.retraction.2.2.2 _ (hG.mem_domain _ h₁).1 hx.1,
      hkeep x hx fun z _ ↦ ?_⟩
    have hA := hG.fibreDeriv_symm_apply h₁ (z, 0)
    rw [hG.fibreDeriv_of_eq h₁ rfl, ContinuousLinearMap.id_apply] at hA
    rw [hm, hA, hG.fibreDeriv_blendMap hχ hx']
    rcases hw with hw | hw
    · rw [IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t ↦ hw ▸ (hχI t).1), zero_mul,
        hG.fibreDeriv_of_weight_zero hx' hw]
    · rw [hG.fibreDeriv_of_eq hx' hw]
      rfl
  have hend : ∀ x (hx : x ∈ Z), χ (τ x.1) = 1 →
      Θ x = (ρ (x.1, β x.2), x.2) ∧ mid x = β x.2 ∧ D.map (L x) (QV x hx) = QV x hx := by
    intro x hx hw
    have hx' := (hZ x hx).1
    have hm : mid x = β x.2 := by
      simp only [mid, show (⟨χ (τ x.1), hχI _⟩ : unitInterval) = 1 from Subtype.ext hw,
        segmentPoint_one]
    have h₁ := hm ▸ (hZ x hx).2
    refine ⟨by rw [hX, hw, (hG.blendPoint_of_mem h₁ hx.1).1], hm, hkeep x hx fun z hz ↦ ?_⟩
    rw [hG.fibreDeriv_blendMap hχ hx',
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t ↦ hw ▸ (hχI t).2), zero_mul, hw]
    rw [hm] at hz ⊢
    exact (hG.exists_preimage_tangent hS h₁ hx.1 hz).2
  have ht₀ : p.1.2 ∈ innerTimes k₀ 2 := IntervalGrid.mem_innerTimes_of_mem_box hp
  have ht₁ : p.1.2 ∈ innerTimes k₀ 1 := interior_subset (innerTimes_two_subset_interior ht₀)
  have hc' : ((χ (p.1.2 i) = 0 ∨ α p.2 = β p.2) ∧ c = α) ∨ χ (p.1.2 i) = 1 ∧ c = β := by
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [Or.inl ⟨Or.inl h, h'⟩, Or.inr ⟨h, h'⟩, Or.inl ⟨Or.inr h, h'⟩]
  -- the point behind `p`, its label and its vectors
  have key : ∀ γ x (hx : x ∈ compactPiece N (Q.family.part γ) α (innerTimes k₀ 1)),
      inclPoint N (Θ x) = p → (p.1, c p.2) ∈ Q.family.part γ ∧
        ∀ hq : (p.1, c p.2) ∈ Q.family.total,
          D.map (L x) (QV x ⟨Q.family.mem_total_of_mem_part hx.1, hx.2⟩) =
            (Q.str : TangentField D Q.family.total).value ⟨_, hq⟩ := by
    rintro γ x hx rfl
    have hxZ : x ∈ Z := ⟨Q.family.mem_total_of_mem_part hx.1, hx.2⟩
    have hτx : (inclPoint N (Θ x)).1.2 i = τ x.1 := by
      show (Θ x).1.2 i = _
      rw [hX]
      exact hG.tau_blendPoint (hZ x hxZ).1
    rw [hτx] at hc'
    have hpt : ∀ (e : (Fin N → ℝ) × (Fin n → ℝ)) (s : TopologicalSimplex b.len),
        ((inclPoint N (e, x.2)).1, s) = inclPoint N (e, s) := fun e s ↦ by
      rw [inclPoint_eq, inclPoint_eq]
    rcases hc' with ⟨hw, hcα⟩ | ⟨hw, rfl⟩
    · rw [hcα]
      obtain ⟨hΘ, hm, hr, hv⟩ := hfix x hxZ hw
      rw [hΘ]
      refine ⟨(hpt x.1 (α x.2)).symm ▸ hx.1, fun hq ↦ hv.trans ?_⟩
      exact TangentField.value_congr _ (by rw [hr, hm]; exact (hpt x.1 (α x.2)).symm) _ hq
    · obtain ⟨hΘ, hm, hv⟩ := hend x hxZ hw
      rw [hΘ]
      refine ⟨(hpt _ (c x.2)).symm ▸ hδ.mem_part _ _ _ hxZ.1 hx.2 (hαβ _) γ hx.1,
        fun hq ↦ hv.trans ?_⟩
      exact TangentField.value_congr _ (by rw [hm]; exact (hpt _ (c x.2)).symm) _ hq
  refine ⟨fun γ ↦ ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩, fun hpF hpQ ↦ ?_⟩
  · obtain ⟨x, hx, -, hxp⟩ := hback γ p hγ
    exact (key γ x hx hxp).1
  · have hzero : ∀ j, N ≤ j → p.1.1 j = 0 := fun j hj ↦
      hN (p.1, c p.2) (Q.family.mem_total_of_mem_part hγ) j hj
    have hpe : inclPoint N (projLinear n N p.1, p.2) = p := inclPoint_projLinear hzero
    have hpy : inclPoint N (projLinear n N p.1, c p.2) = (p.1, c p.2) :=
      inclPoint_projLinear (p := (p.1, c p.2)) hzero
    refine ⟨hp, (projLinear n N p.1, p.2), ?_, hpe⟩
    rcases hc' with ⟨hw, hcα⟩ | ⟨hw, rfl⟩
    · have hmem : inclPoint N (projLinear n N p.1, α p.2) ∈ Q.family.part γ := by
        rw [← hcα, hpy]
        exact hγ
      exact ⟨(projLinear n N p.1, p.2), ⟨hmem, ht₁⟩,
        (hfix (projLinear n N p.1, p.2) ⟨Q.family.mem_total_of_mem_part hmem, ht₁⟩ hw).1⟩
    · obtain ⟨e, he, het, hsrc, hρ⟩ := hδ.exists_preimage (projLinear n N p.1) (α p.2) (c p.2)
        (hpy.symm ▸ Q.family.mem_total_of_mem_part hγ) ht₀ (hαβ _)
      have hτe : τ e = p.1.2 i := by
        have h := hG.tau_blendPoint hsrc
        rw [(hG.blendPoint_of_mem hsrc he).1, hρ] at h
        exact h.symm
      obtain ⟨γ', hγ'⟩ := mem_iUnion.1 (show inclPoint N (e, α p.2) ∈ ⋃ γ, Q.family.part γ from he)
      obtain rfl : γ' = γ := by
        by_contra hne
        have h := hδ.mem_part _ _ _ he het (hαβ p.2) γ' hγ'
        rw [hρ, hpy] at h
        exact disjoint_left.1 (Q.family.disjoint hne) h hγ
      refine ⟨(e, p.2), ⟨hγ', het⟩, ?_⟩
      rw [(hend (e, p.2) ⟨he, het⟩ (by rw [hτe]; exact hw)).1]
      exact Prod.ext hρ rfl
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hpF
    obtain ⟨x, hx, hxs, hxp⟩ := hback γ p hγ
    show D.map (L (back ⟨p, hpF⟩)) (QV (back ⟨p, hpF⟩) (hbackZ ⟨p, hpF⟩)) = _
    simp only [show back ⟨p, hpF⟩ = x from hxs]
    exact (key γ x hx hxp).2 hpQ

/-- One step: nearby maps of parameters are joined by a family over a band, with the weight a
function of the time. -/
theorem exists_blend (i : Fin n) (hi : k₀ i = 0)
    (Q : StructuredFamily (fieldStructure D) m k₀ b) (hQ : Q.family.intervals.IsNormal i 0) :
    ∃ δ > 0, ∀ (a : SimplexCategory) (α β : C(TopologicalSimplex a.len, TopologicalSimplex b.len)),
      (∀ s, dist (α s) (β s) < δ) → ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ t, χ t ∈ Icc (0 : ℝ) 1) →
        ∃ G : StructuredFamily (fieldStructure D) m k₀ a,
          G.family.intervals = IntervalGrid.band k₀ a.len i ∧
          ∀ (c : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) (p : Point n a.len),
            timeParam p ∈ (IntervalGrid.band k₀ a.len i).box →
            ((χ (p.1.2 i) = 0 ∧ c = α) ∨ (χ (p.1.2 i) = 1 ∧ c = β) ∨ (α p.2 = β p.2 ∧ c = α)) →
              (∀ e, p ∈ G.family.part e ↔ (p.1, c p.2) ∈ Q.family.part e) ∧
              ∀ (hp : p ∈ G.family.total) (hp' : (p.1, c p.2) ∈ Q.family.total),
                (G.str : TangentField D G.family.total).value ⟨p, hp⟩ =
                  (Q.str : TangentField D Q.family.total).value ⟨_, hp'⟩ := by
  have hM : IsBordismFamily Q.family.intervals Q.family.total := Q.family.isBordismFamily_total
  obtain ⟨N, hN, hS⟩ := hM.exists_chart
  set K : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len) :=
    {q | inclPoint N q ∈ Q.family.total ∧ q.1.2 ∈ innerTimes k₀ 1}
  have hK : IsCompact K := isCompact_compactPiece (α := ContinuousMap.id _) hM
    (isCompact_innerTimes 1) fun t ht s ↦ hQ.mem_box hi ht s
  have hτ : ∀ p ∈ K, ∃ v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, p.2) ∈ inclPoint N ⁻¹' Q.family.total} p.1),
      timeForm N i v ≠ 0 := by
    rintro p ⟨hp, hpt⟩
    obtain ⟨u, hu, huw⟩ := hM.submersive _ hp i 0 (by
      rw [(hQ.2 _).1, (hQ.2 _).2]
      obtain ⟨h₁, h₂⟩ := hpt i trivial
      exact ⟨by simpa [inclPoint] using le_trans (by linarith [margin_pos (k₀ i)]) h₁,
        by simpa [inclPoint] using h₂.trans (by linarith [margin_pos (k₀ i)])⟩) fun _ ↦ 1
    rw [verticalTangent_inclPoint hN] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, hv, by rw [timeForm_apply, show v.2 i = 1 from huw i le_rfl]; exact one_ne_zero⟩
  obtain ⟨U, ρ, hρ, hKU⟩ := hS.exists_retraction hK (fun q hq ↦ hq.1) (timeForm N i) hτ
  obtain ⟨G, hdiag, hdom, hGapply, hGs, hGs'⟩ := exists_blendHomeomorph hρ hK (fun q hq ↦ hq.1) hKU
  have hG : IsBlending _ _ U ρ G := ⟨hρ, hdom, hGapply, hGs, hGs'⟩
  obtain ⟨δ, hδ₀, hδ⟩ := exists_blendBound hi hQ hN hS hG
    fun e a he ht c hc ↦ hdiag (e, a) ⟨he, ht⟩ c hc
  exact ⟨δ, hδ₀, fun a α β hαβ χ hχ hχI ↦
    exists_blend_of_bound hi hQ hN hS hG hδ α β hαβ ⟨χ, hχ.continuous⟩ hχ hχI⟩

end StructuredFamily

end Canon.Bordism
