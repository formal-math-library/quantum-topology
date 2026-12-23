/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Teichmuller.Penner.DecoratedPoint
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The signed length of an arc in a model by vectors

An arc whose lift runs from one cusp to another has, at a point modelled by vectors, the signed
length `2 log |det|` of the two vectors.  In particular this holds of every edge of a triangulation
whose faces lift with their corners at the named cusps.

## Main statements

* `Teichmuller.exists_geodesic_horoHeight`: the geodesic between two vectors and their horocycles.
* `Teichmuller.IsVectorModel.hasSignedLength`: the signed length.
* `Teichmuller.IsVectorModel.hasSignedLength_edgeSet`: the edges.
-/

open UpperHalfPlane Topology Filter Set FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- **The geodesic between two horocycle vectors** meets the first horocycle at time `0` and the
second one at time `2 log` of the absolute determinant. -/
theorem exists_geodesic_horoHeight {v₀ v₁ : ℝ × ℝ} (h : vecDet v₁ v₀ ≠ 0) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ horoHeight (γ 0) v₀ = 1 ∧
      horoHeight (γ (2 * Real.log |vecDet v₁ v₀|)) v₁ = 1 ∧
      Tendsto γ atBot (comap (fun z => horoHeight z v₀) (𝓝 0)) ∧
      Tendsto γ atTop (comap (fun z => horoHeight z v₁) (𝓝 0)) := by
  set d := vecDet v₁ v₀ with hd
  obtain ⟨g, h1, h2⟩ := exists_mobVec_eq (a := (1, 0)) (b := (0, d)) (a' := v₁) (b' := v₀)
    (by simpa [vecDet] using h) (by simp [vecDet, hd])
  let z : ℝ → ℍ := fun s => ⟨⟨0, Real.exp s / d ^ 2⟩, div_pos (Real.exp_pos s) (by positivity)⟩
  have hre : ∀ s, (z s).re = 0 := fun s => rfl
  have him : ∀ s, (z s).im = Real.exp s / d ^ 2 := fun s => rfl
  refine ⟨fun s => g • z s, ?_, ?_, ?_, ?_, ?_⟩
  · refine Isometry.of_dist_eq fun s t => ?_
    rw [dist_smul, dist_of_re_eq ((hre s).trans (hre t).symm), him, him, Real.dist_eq,
      Real.dist_eq, Real.log_div (Real.exp_pos s).ne' (by positivity),
      Real.log_div (Real.exp_pos t).ne' (by positivity), Real.log_exp, Real.log_exp]
    ring_nf
  · rw [← h2, horoHeight_smul]
    simp [horoHeight, hre, him]
    field_simp
  · rw [← h1, horoHeight_smul]
    simp [horoHeight, him]
    rw [two_mul, Real.exp_add, Real.exp_log_eq_abs h, abs_mul_abs_self]
    field_simp
  · refine tendsto_comap_iff.2 ?_
    have e : ∀ s, horoHeight (g • z s) v₀ = Real.exp s := fun s => by
      rw [← h2, horoHeight_smul]
      simp [horoHeight, hre, him]
      field_simp
    simpa [Function.comp_def, e] using Real.tendsto_exp_atBot
  · refine tendsto_comap_iff.2 ?_
    have e : ∀ s, horoHeight (g • z s) v₁ = d ^ 2 / Real.exp s := fun s => by
      rw [← h1, horoHeight_smul]
      simp [horoHeight, him]
    simpa [Function.comp_def, e] using Real.tendsto_exp_atTop.const_div_atTop (d ^ 2)

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ} {x : DecoratedSpace j}

/-- **The signed length of an arc in a model by vectors.** -/
theorem IsVectorModel.hasSignedLength (hx : IsVectorModel T j u Φ x) {a : C(ℝ, S)}
    (ha : IsEmbedding a) (l : C(ℝ, E)) (hl : ∀ t, p (l t) = a t) {c₀ c₁ : C}
    (h0 : Tendsto l atBot (cusp c₀)) (h1 : Tendsto l atTop (cusp c₁))
    (hne : vecDet (u c₁) (u c₀) ≠ 0) :
    DecoratedSpace.HasSignedLength x (range a) (2 * Real.log |vecDet (u c₁) (u c₀)|) := by
  obtain ⟨hp, hfor⟩ := hx.forget_eq
  obtain ⟨q₀, g₀, t₀, -, ht₀, hu₀, hq₀, hh₀⟩ := hx.exists_coordinate c₀
  obtain ⟨q₁, g₁, t₁, -, ht₁, hu₁, hq₁, hh₁⟩ := hx.exists_coordinate c₁
  obtain ⟨γ, hγ, e0, e1, hb, ht⟩ := exists_geodesic_horoHeight hne
  -- the small horoballs in the coordinates
  have key : ∀ (g : SL(2, ℝ)) (t : ℝ) (v : ℝ × ℝ), 0 < t →
      (mobVec g (t, 0) = v ∨ mobVec g (t, 0) = -v) →
      (∀ z, horoHeight (g • z) v = t ^ 2 / z.im) ∧
      ∀ {β : ℝ → ℍ} {F : Filter ℝ}, Tendsto β F (comap (fun z => horoHeight z v) (𝓝 0)) →
        Tendsto (fun s => g⁻¹ • β s) F atImInfty := by
    intro g t v ht hv
    have e : ∀ z, horoHeight z v = horoHeight z (mobVec g (t, 0)) := fun z => by
      rcases hv with h | h <;> rw [h]
      rw [horoHeight_neg]
    refine ⟨fun z => by rw [e, horoHeight_smul_fst], fun {β F} hβ => ?_⟩
    rw [funext e, comap_horoHeight_mobVec g ht.ne', map_eq_comap_of_inverse
      (n := fun z : ℍ => g⁻¹ • z) (funext fun z => smul_inv_smul g z)
      (funext fun z => inv_smul_smul g z)] at hβ
    exact tendsto_comap.comp hβ
  have hcusp : ∀ {c : C} {F : Filter ℝ}, Tendsto l F (cusp c) →
      Tendsto (fun s => Φ (l s)) F (comap (fun z => horoHeight z (u c)) (𝓝 0)) := fun {c F} h => by
    rw [← hx.map_cusp c]
    exact tendsto_map.comp h
  have hon : ∀ (g : SL(2, ℝ)) (t h : ℝ) (v : ℝ × ℝ) (z : ℍ), 0 < t → h = 1 / t ^ 2 →
      (mobVec g (t, 0) = v ∨ mobVec g (t, 0) = -v) → horoHeight z v = 1 →
      z ∈ liftedHorocycle g h := by
    intro g t h v z ht hh hv hz
    refine ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
    have e := (key g t v ht hv).1 (g⁻¹ • z)
    rw [smul_inv_smul, hz, eq_div_iff (g⁻¹ • z).im_pos.ne', one_mul] at e
    rw [Set.mem_ofPred_eq, e, hh, one_div_one_div]
  exact ⟨p ∘ Φ.symm, hp, a, ⟨Φ ∘ l, Φ.continuous.comp l.continuous⟩, γ, g₀, g₁, q₀, q₁, hfor.symm,
    ha, rfl, fun t => by simp [hl], hq₀, hq₁, hγ, (key g₀ t₀ _ ht₀ hu₀).2 (hcusp h0),
    (key g₁ t₁ _ ht₁ hu₁).2 (hcusp h1), (key g₀ t₀ _ ht₀ hu₀).2 hb,
    (key g₁ t₁ _ ht₁ hu₁).2 ht, hon g₀ t₀ _ _ _ ht₀ hh₀ hu₀ e0, hon g₁ t₁ _ _ _ ht₁ hh₁ hu₁ e1⟩

/-- A lift of a face, restricted to a side, parametrises the edge under this side by an embedded
line whose lift runs from one cusp to the other. -/
theorem exists_edge_line [T2Space S] [WeaklyLocallyCompactSpace S]
    (T : IdealTriangulation G p cusp ι) {F E' : Type*} (T₀ : Surface.IdealTriangulation S F E')
    (f : F) (k : Fin 3) {L : Surface.idealTriangle → E} (hL : Continuous L)
    (hp : ∀ z, p (L z) = T₀.faceMap f z) {v w : C}
    (hv : Tendsto L (vertexFilter k) (cusp v)) (hw : Tendsto L (vertexFilter (k + 1)) (cusp w)) :
    ∃ (a : C(ℝ, S)) (l : C(ℝ, E)), IsEmbedding a ∧ range a = T₀.edgeSet (T₀.side f k) ∧
      (∀ t, p (l t) = a t) ∧ Tendsto l atBot (cusp v) ∧ Tendsto l atTop (cusp w) := by
  let σ : ℝ → Surface.idealTriangle := fun t =>
    ⟨Surface.sideAt k (Real.sigmoid t),
      Surface.sideAt_mem k (Real.sigmoid_pos t) (Real.sigmoid_lt_one t)⟩
  have hσ : Continuous σ := Continuous.subtype_mk (continuous_pi fun i => by
    simp only [Surface.sideAt]
    split_ifs <;> fun_prop) _
  let l : C(ℝ, E) := ⟨fun t => L (σ t), hL.comp hσ⟩
  let a : C(ℝ, S) := ⟨fun t => T₀.faceMap f (σ t), (T₀.continuous_faceMap f).comp hσ⟩
  have hk : ∀ (i : Fin 3) (F : Filter ℝ), Tendsto (fun t => (σ t : Fin 3 → ℝ) i) F (𝓝 1) →
      Tendsto σ F (vertexFilter i) := fun i F h => tendsto_comap_iff.2 h
  have h0 : Tendsto l atBot (cusp v) := hv.comp (hk k _ (by
    simpa [σ] using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_sigmoid_atBot))
  have h1 : Tendsto l atTop (cusp w) := hw.comp (hk (k + 1) _ (by
    simpa [σ] using Real.tendsto_sigmoid_atTop))
  have hco : Tendsto a (cocompact ℝ) (cocompact S) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨((T.tendsto_cusp v).comp h0).congr fun t => hp _,
      ((T.tendsto_cusp w).comp h1).congr fun t => hp _⟩
  have hinj : Function.Injective a := fun s t h => by
    have hside : ∀ r, T₀.IsSidePoint f k (Real.sigmoid r) (a r) := fun r =>
      T₀.isSidePoint_faceMap_sideAt f k (Real.sigmoid_pos r) (Real.sigmoid_lt_one r)
    exact Real.sigmoid_injective ((hside s).param_eq (h ▸ hside t))
  refine ⟨a, l, ?_, ?_, fun t => hp _, h0, h1⟩
  · exact ((IsClosedEmbedding.of_continuous_injective_isClosedMap a.continuous hinj
      (isProperMap_iff_tendsto_cocompact.2 ⟨a.continuous, hco⟩).isClosedMap)).isEmbedding
  · ext s
    rw [T₀.edgeSet_side f k]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨σ t, Surface.sideAt_add_two k _, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y0, y1⟩ := Surface.idealTriangle_pos_of_side y.2 hy
      have hsum := Surface.idealTriangle_sum y.2 k
      rw [hy, add_zero] at hsum
      obtain ⟨r, hr⟩ : (y : Fin 3 → ℝ) (k + 1) ∈ range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨y1, by linarith⟩
      refine ⟨r, ?_⟩
      change T₀.faceMap f (σ r) = T₀.faceMap f y
      congr 1
      refine Subtype.ext ?_
      change Surface.sideAt k (Real.sigmoid r) = _
      rw [hr]
      exact (Surface.eq_sideAt y.2 hy).symm

/-- **The signed lengths of the edges in a model by vectors.**  If the faces of `T₀` lift with
their corners at the cusps named by `π` and `lam` gives the lambda lengths of the vectors along
the edges, the signed length of the edge `e` is `2 log (lam e)`. -/
theorem IsVectorModel.hasSignedLength_edgeSet [T2Space S] [WeaklyLocallyCompactSpace S]
    (hx : IsVectorModel T j u Φ x) {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hπ : IsCornerMap G T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) {lam : ι → ℝ} (hlam : ∀ e, 0 < lam e)
    (hlen : ∀ a b e, T.label s(a, b) = some e → |vecDet (u a) (u b)| = lam e) (e : ι) :
    DecoratedSpace.HasSignedLength x (T₀.edgeSet e) (2 * Real.log (lam e)) := by
  obtain ⟨f, k, hfk⟩ := T₀.side_surjective e
  obtain ⟨v, w, y, hc, hvw⟩ := hπ.surj (f, k)
  have hlab := hπ.label_eq v w y hc
  rw [hvw, hfk] at hlab
  obtain ⟨L, hLc, hLp, hv, hw, -⟩ := hL v w y hc
  rw [hvw] at hLp hv hw
  obtain ⟨a, l, ha, hrange, hl, h0, h1⟩ := exists_edge_line T T₀ f k hLc hLp hv hw
  have hdet : |vecDet (u w) (u v)| = lam e := by
    rw [vecDet_swap, abs_neg]
    exact hlen v w e hlab
  rw [← hfk, ← hrange, hfk, ← hdet]
  exact hx.hasSignedLength ha l hl h0 h1 fun h => (hlam e).ne' (by rw [← hdet, h, abs_zero])

end Teichmuller
