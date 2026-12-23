/-
Regular position of polygons in space is stable in continuous families, with constant crossing
pattern.
-/
import Canon.Lemmas.Reidemeister.Regular
import Canon.Lemmas.Reidemeister.EdgeStability

/-!
# Stability of regular position

The notions of `Canon.Lemmas.Reidemeister.Regular` (polygons in `ℝ³`, vertical projection) are the
special case of the notions of `Canon.Lemmas.Reidemeister.EdgeData` for the projection
`Reidemeister.shadowL` onto the first two coordinates and the height `Reidemeister.heightL`.
This file records the dictionary and deduces that, in a continuous family of configurations, the
configurations near one in regular position are in regular position and have the same crossing
pattern (`Reidemeister.Regular.eventually_agree`).
-/

open Set Filter Topology Diagram

namespace Reidemeister

/-- The vertical projection of space onto the plane of the first two coordinates, as a continuous
linear map. -/
noncomputable def shadowL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

/-- The height of a point of space, its third coordinate, as a continuous linear map. -/
noncomputable def heightL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2

@[simp] theorem shadowL_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : shadowL x 0 = x 0 := by
  simp [shadowL]

@[simp] theorem shadowL_apply_one (x : EuclideanSpace ℝ (Fin 3)) : shadowL x 1 = x 1 := by
  simp [shadowL]

@[simp] theorem heightL_apply (x : EuclideanSpace ℝ (Fin 3)) : heightL x = x 2 := by
  simp [heightL]

/-- A point of space is determined by its shadow and its height. -/
theorem eq_of_shadowL_eq_of_heightL_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h : shadowL x = shadowL y) (h' : heightL x = heightL y) : x = y := by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  simp only [shadowL_apply_zero, shadowL_apply_one, heightL_apply] at h0 h1 h'
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h'

theorem hdet_eq_planeDet (x y : EuclideanSpace ℝ (Fin 3)) :
    hdet x y = planeDet (shadowL x) (shadowL y) := by
  simp [hdet, planeDet]

theorem shadowEq_iff_shadowL {x y : EuclideanSpace ℝ (Fin 3)} :
    ShadowEq x y ↔ shadowL x = shadowL y := by
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp only [shadowL_apply_zero, shadowL_apply_one] at h0 h1
    exact ⟨h0, h1⟩

variable {ι : Type*} {next : ι → ι}

theorem pdir_shadowL (v : ι → EuclideanSpace ℝ (Fin 3)) (a : ι) :
    pdir shadowL next v a = shadowL (edgeVec next v a) := by
  rw [pdir, edgeVec, map_sub]

theorem crossParam_eq_xParam (v : ι → EuclideanSpace ℝ (Fin 3)) (a b : ι) :
    crossParam next v a b = xParam shadowL next v a b := by
  rw [crossParam, xParam, lineParam, hdet_eq_planeDet, hdet_eq_planeDet, pdir_shadowL,
    pdir_shadowL, map_sub]

theorem cross_iff_crosses {v : ι → EuclideanSpace ℝ (Fin 3)} {a b : ι} :
    Cross next v a b ↔ Crosses shadowL next v a b := by
  rw [Cross, Crosses, hdet_eq_planeDet, crossParam_eq_xParam, crossParam_eq_xParam, pdir_shadowL,
    pdir_shadowL]

theorem isOver_iff_gap_pos {v : ι → EuclideanSpace ℝ (Fin 3)} {a b : ι} :
    IsOver next v a b ↔ 0 < gap shadowL heightL next v a b := by
  rw [IsOver, gap, crossParam_eq_xParam, crossParam_eq_xParam, heightL_apply, heightL_apply,
    sub_pos]

theorem isLeft_iff_planeDet_pos {v : ι → EuclideanSpace ℝ (Fin 3)} {a b : ι} :
    IsLeft next v a b ↔ 0 < planeDet (pdir shadowL next v a) (pdir shadowL next v b) := by
  rw [IsLeft, hdet_eq_planeDet, pdir_shadowL, pdir_shadowL]

/-- Regular position is the regularity of the vertical projection. -/
theorem regular_iff_projRegular {v : ι → EuclideanSpace ℝ (Fin 3)} :
    Regular next v ↔ ProjRegular shadowL next v := by
  constructor
  · intro h
    refine ⟨fun a b s hs t ht hst => ?_, fun a b c hb hc hbc heq => ?_⟩
    · rcases h.pair a b s hs t ht (shadowEq_iff_shadowL.2 hst) with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · rw [hdet_eq_planeDet, ← pdir_shadowL, ← pdir_shadowL] at h3
        exact Or.inr (crosses_iff.2 ⟨h3, s, ⟨h1, hs.2⟩, t, ⟨h2, ht.2⟩, hst⟩)
    · have e1 := shadowEq_iff_shadowL.2 hb.map_edgePoint_eq
      have e2 := shadowEq_iff_shadowL.2 hc.map_edgePoint_eq
      rw [← heq] at e2
      rcases h.triple a b c _ ⟨hb.2.1.1.le, hb.2.1.2⟩ _ ⟨hb.2.2.1.le, hb.2.2.2⟩ _
        ⟨hc.2.2.1.le, hc.2.2.2⟩ e1 e2 with h1 | h1 | h1
      · subst h1; exact not_crosses_self v a hb
      · subst h1; exact not_crosses_self v a hc
      · exact hbc h1
  · intro h
    refine ⟨fun a b s hs t ht hst => ?_, fun a b c s hs t ht u hu hst hsu => ?_⟩
    · rcases h.1 a b s hs t ht (shadowEq_iff_shadowL.1 hst) with h1 | hc
      · exact Or.inl h1
      · obtain ⟨rfl, rfl⟩ := xParam_of_map_edgePoint_eq hc.1 (shadowEq_iff_shadowL.1 hst)
        refine Or.inr ⟨hc.2.1.1, hc.2.2.1, ?_⟩
        rw [hdet_eq_planeDet, ← pdir_shadowL, ← pdir_shadowL]
        exact hc.1
    · by_contra hcon
      obtain ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c :=
        ⟨fun e => hcon (Or.inl e), fun e => hcon (Or.inr (Or.inl e)),
          fun e => hcon (Or.inr (Or.inr e))⟩
      have e1 := shadowEq_iff_shadowL.1 hst
      have e2 := shadowEq_iff_shadowL.1 hsu
      rcases h.1 a b s hs t ht e1 with ⟨h1, -⟩ | hcb
      · exact hab h1
      rcases h.1 a c s hs u hu e2 with ⟨h1, -⟩ | hcc
      · exact hac h1
      have p1 := (xParam_of_map_edgePoint_eq hcb.1 e1).1
      have p2 := (xParam_of_map_edgePoint_eq hcc.1 e2).1
      exact h.2 a b c hcb hcc hbc (p1.symm.trans p2)

/-- **Stability of regular position.**  In a continuous family of polygonal configurations in
space, all configurations near an embedded configuration in regular position are in regular
position and have the same crossing pattern. -/
theorem Regular.eventually_agree [Finite ι] {X : Type*} [TopologicalSpace X]
    {v : X → ι → EuclideanSpace ℝ (Fin 3)} {x₀ : X} (hnext : Function.Injective next)
    (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (hemb : IsEmbedded next (v x₀))
    (h : Regular next (v x₀)) :
    ∀ᶠ x in 𝓝 x₀, Regular next (v x) ∧ (pattern next (v x₀)).Agree (pattern next (v x)) := by
  have h' := regular_iff_projRegular.1 h
  filter_upwards [h'.eventually (z := heightL) hnext hv] with x ⟨hx, h1, h2, h3, h4⟩
  refine ⟨regular_iff_projRegular.2 hx, ⟨fun a b => ?_, fun a b c hb hc => ?_, fun a b hc => ?_,
    fun a b hc => ?_⟩⟩
  · show Cross next (v x₀) a b ↔ Cross next (v x) a b
    rw [cross_iff_crosses, cross_iff_crosses]
    exact (h1 a b).symm
  · show crossParam next (v x₀) a b < crossParam next (v x₀) a c ↔
      crossParam next (v x) a b < crossParam next (v x) a c
    rw [crossParam_eq_xParam, crossParam_eq_xParam, crossParam_eq_xParam, crossParam_eq_xParam]
    exact (h4 a b c (cross_iff_crosses.1 hb) (cross_iff_crosses.1 hc)).symm
  · show IsOver next (v x₀) a b ↔ IsOver next (v x) a b
    rw [isOver_iff_gap_pos, isOver_iff_gap_pos]
    have hc' := cross_iff_crosses.1 hc
    exact (h3 a b hc' (hc'.gap_ne_zero (fun _ _ => eq_of_shadowL_eq_of_heightL_eq) hemb)).symm
  · show IsLeft next (v x₀) a b ↔ IsLeft next (v x) a b
    rw [isLeft_iff_planeDet_pos, isLeft_iff_planeDet_pos]
    exact (h2 a b (cross_iff_crosses.1 hc)).symm

end Reidemeister
