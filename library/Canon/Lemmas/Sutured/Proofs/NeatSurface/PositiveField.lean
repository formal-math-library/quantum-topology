/-
Vector fields on the positive side of an oriented surface in a sutured manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.PositiveSide
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OutwardFlow
import Canon.Lemmas.FurtherTheorems.FibredClass.TangentFlow
import Canon.Lemmas.Sutured.Decomposition.Outer.NormalPart
import Canon.Lemmas.Sutured.Proofs.NeatSurface.EdgeField

/-!
# The positive side of a neat surface

An oriented surface is properly embedded in a sutured manifold, transversally to the boundary and to
the edges of the annuli.  Then some vector field lies everywhere on the positive side of the surface
and has a flow that keeps the parts of the boundary.

## Main definitions

* `Sutured.IsNeatSurface γ f`: the map `f` is the embedding of such a surface.

## Main results

* `Sutured.IsNeatSurface.exists_isEdgeField`: the field.
-/

open Set Function Filter Topology Module
open ComplementaryLemmas.CircleMorse (turn)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `f` embeds the surface `S` *neatly* in the sutured manifold: properly, that is, its
boundary and nothing else lies in the boundary of `M`, and transversally to the boundary of `M` and
to the edges of the annuli. -/
structure IsNeatSurface (γ : SuturedManifold o) (f : S → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ f
  /-- It is injective. -/
  injective : Injective f
  /-- It is an immersion. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x)
  /-- Exactly the boundary of the surface lies in the boundary of `M`. -/
  mem_boundary_iff : ∀ x, f x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary S
  /-- The surface is transverse to the boundary of `M`. -/
  transverse_boundary : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ v,
    Manifold.IsOutwardPointing (𝓡∂ 3) (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x v)
  /-- The surface is transverse to the edges of the annuli. -/
  transverse_edges : ∀ x i z a, a = -1 ∨ a = 1 → f x = γ.collar i (z, a) → ∀ v,
    (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x v : EuclideanSpace ℝ (Fin 3)) ≠
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, a)) 0 (1 : ℝ)

namespace SuturedManifold.IsEdgeField

variable {V V' : ∀ x : M, TangentSpace (𝓡∂ 3) x} {u u' : M → ℝ}

theorem add (h : γ.IsEdgeField V u) (h' : γ.IsEdgeField V' u') :
    γ.IsEdgeField (fun x => V x + V' x) fun x => u x + u' x where
  contMDiff := h.contMDiff.add_section h'.contMDiff
  contMDiff_speed := h.contMDiff_speed.add h'.contMDiff_speed
  apply_zero x hx := by
    have h1 := h.apply_zero x hx
    have h2 := h'.apply_zero x hx
    show (@id E3 (V x) + @id E3 (V' x)) 0 = 0
    rw [PiLp.add_apply]
    exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
  eq_smul i z a ha := by
    rw [add_smul, ← h.eq_smul i z a ha, ← h'.eq_smul i z a ha]

theorem smul (h : γ.IsEdgeField V u) {χ : M → ℝ} (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) :
    γ.IsEdgeField (fun x => χ x • V x) fun x => χ x * u x where
  contMDiff := hχ.smul_section h.contMDiff
  contMDiff_speed := hχ.mul h.contMDiff_speed
  apply_zero x hx := by
    have h1 := h.apply_zero x hx
    show (χ x • @id E3 (V x)) 0 = 0
    rw [PiLp.smul_apply]
    exact (congrArg (χ x • ·) h1).trans (smul_zero _)
  eq_smul i z a ha := by
    rw [mul_smul, ← h.eq_smul i z a ha]

end SuturedManifold.IsEdgeField

/-- The edges of the annuli are closed. -/
theorem SuturedManifold.isClosed_edges (γ : SuturedManifold o) : IsClosed γ.edges := by
  have h : γ.edges = ⋃ i, γ.collar i '' (univ ×ˢ {-1, 1}) := by
    ext q
    simp only [SuturedManifold.edges, mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, mem_prod,
      mem_univ, true_and, mem_insert_iff, mem_singleton_iff, eq_comm (a := q)]
    refine exists_congr fun i => exists_congr fun z => ⟨?_, ?_⟩
    · rintro (h | h)
      exacts [⟨_, .inl rfl, h⟩, ⟨_, .inr rfl, h⟩]
    · rintro ⟨a, rfl | rfl, h⟩
      exacts [.inl h, .inr h]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod (toFinite _).isCompact).image
    (γ.collar i).contMDiff.continuous).isClosed

namespace IsNeatSurface

variable {f : S → M} (hf : IsNeatSurface γ f)
include hf

/-- At every point some field is not tangent to the surface. -/
theorem exists_isEdgeField_ne (x : S) {φ : E3 →L[ℝ] ℝ}
    (hφ : ∀ v : E2, φ (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x v) = 0)
    (hφ' : ∀ N, φ N = 0 → N ∈ range (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x)) :
    ∃ V u, γ.IsEdgeField V u ∧ φ (V (f x)) ≠ 0 := by
  by_cases hx : f x ∈ γ.edges
  · obtain ⟨i, z, a, ha, hx⟩ : ∃ i z a, (a = -1 ∨ a = 1) ∧ f x = γ.collar i (z, a) := by
      obtain ⟨i, z, h | h⟩ := hx
      exacts [⟨i, z, _, .inl rfl, h⟩, ⟨i, z, _, .inr rfl, h⟩]
    obtain ⟨τ, hτ⟩ := γ.exists_isEdgeField_one
    refine ⟨τ, _, hτ, fun h0 => ?_⟩
    let L : E2 →L[ℝ] E3 := mfderiv (𝓡∂ 2) (𝓡∂ 3) f x
    obtain ⟨v, hv⟩ : ∃ v : E2, L v = τ (f x) := hφ' _ h0
    obtain ⟨w, -, hw, -⟩ := γ.exists_velocity_eq_mfderiv_collar i z a
    obtain ⟨c, rfl⟩ := ComplementaryLemmas.CircleMorse.exists_smul_turn z w
    let D : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] E3 :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, a)
    let T : EuclideanSpace ℝ (Fin 1) := turn z
    have h1 : L v = D (T, 0) := hv.trans ((congrArg (fun y => (τ y : E3)) hx).trans
      ((hτ.eq_smul i z a ha).trans (one_smul ℝ _)))
    refine hf.transverse_edges x i z a ha hx (c • v) (Eq.trans ?_ hw.symm)
    show L (c • v) = D (c • T, 0)
    rw [map_smul, h1, ← map_smul, Prod.smul_mk, smul_zero]
  have hφ0 : φ ≠ 0 := fun h0 => by
    let L : E2 →L[ℝ] E3 := mfderiv (𝓡∂ 2) (𝓡∂ 3) f x
    have h1 : Surjective L := fun N => hφ' N (DFunLike.congr_fun h0 N)
    have h2 := LinearMap.finrank_range_le L.toLinearMap
    rw [LinearMap.range_eq_top.2 h1, finrank_top] at h2
    simp at h2
  obtain ⟨v₀, hv₀, hv₀'⟩ : ∃ v₀ : E3, ((𝓡∂ 3).IsBoundaryPoint (f x) → v₀ 0 = 0) ∧ φ v₀ ≠ 0 := by
    by_contra! h
    by_cases hb : (𝓡∂ 3).IsBoundaryPoint (f x)
    · have h1 (v : E3) : φ v = v 0 * φ (EuclideanSpace.single 0 1) := by
        have h2 := h (v - v 0 • EuclideanSpace.single 0 1) fun _ => by simp
        rwa [map_sub, map_smul, sub_eq_zero] at h2
      obtain ⟨v, hv⟩ := hf.transverse_boundary x ((hf.mem_boundary_iff x).1 hb)
      have hv := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hv).2
      have h2 := (h1 _).symm.trans (hφ v)
      exact hφ0 (ContinuousLinearMap.ext fun w => by
        rw [h1, (mul_eq_zero.1 h2).resolve_left hv.ne, mul_zero, zero_apply])
    · exact hφ0 (ContinuousLinearMap.ext fun w => h w fun h => absurd h hb)
  obtain ⟨V, hV, hVt⟩ := Manifold.exists_field_mem (n := 3) (t := fun y => {v |
    ((𝓡∂ 3).IsBoundaryPoint y → v 0 = 0) ∧ (y ∈ γ.edges → v = 0) ∧ (y = f x → v = v₀)})
    (fun y v hv w hw a b _ _ hab => ⟨fun h => by simp [hv.1 h, hw.1 h],
      fun h => by simp [hv.2.1 h, hw.2.1 h],
      fun h => by rw [hv.2.2 h, hw.2.2 h, ← add_smul, hab, one_smul]⟩) fun y => by
    by_cases hy : y = f x
    · subst hy
      refine ⟨v₀, ?_⟩
      filter_upwards [Manifold.eventually_tangentCoordChange_apply_zero hv₀,
        γ.isClosed_edges.isOpen_compl.mem_nhds hx] with y h1 h2
      refine ⟨h1, fun h => absurd h h2, fun h => ?_⟩
      subst h
      exact tangentCoordChange_self (mem_extChartAt_source _)
    · refine ⟨0, ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hy] with y hy
      exact ⟨fun _ => by simp, fun _ => map_zero _, fun h => absurd h hy⟩
  refine ⟨V, fun _ => 0, ⟨hV, contMDiff_const, fun y hy => (hVt y).1 hy, fun i z a ha => ?_⟩, ?_⟩
  · rw [zero_smul]
    refine (hVt _).2.1 ⟨i, z, ?_⟩
    rcases ha with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · rwa [show V (f x) = v₀ from (hVt _).2.2 rfl]

end IsNeatSurface

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The vector `N` at the point `x` of the oriented surface `S` in the oriented 3-manifold `M` lies
on the positive side of the surface: together with the orientation of `S` it gives that of `M`. -/
def IsOnPositiveSide (oS : Manifold.Orientation (𝓡∂ 2) S) (o : Manifold.Orientation (𝓡∂ 3) M)
    (f : S → M) (x : S) (N : EuclideanSpace ℝ (Fin 3)) : Prop :=
  Manifold.CarriesOrientation (E := EuclideanSpace ℝ (Fin 2) × ℝ) (E' := EuclideanSpace ℝ (Fin 3))
    (_root_.Orientation.prod (oS.toFun x) (Manifold.lineOrientation.toFun 0)) (o.toFun (f x))
    (Manifold.normalExtension (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 3))
      (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x) N)

namespace IsNeatSurface

variable {f : S → M} (hf : IsNeatSurface γ f) (oS : Manifold.Orientation (𝓡∂ 2) S)
include hf

/-- The positive side of the surface is given by a functional. -/
theorem exists_isOnPositiveSide_iff (x : S) : ∃ φ : E3 →L[ℝ] ℝ,
    (∀ v : E2, φ (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x v) = 0) ∧ ∀ N,
      (IsOnPositiveSide oS o f x N ↔ 0 < φ N) ∧
        (φ N = 0 → N ∈ range (mfderiv (𝓡∂ 2) (𝓡∂ 3) f x)) :=
  Manifold.exists_forall_carriesOrientation_iff (E := E2) (E' := E3)
    (ι := mfderiv (𝓡∂ 2) (𝓡∂ 3) f x) (hf.injective_mfderiv x) (by simp) _ _ _

omit [CompactSpace M] [T2Space M] hf in
/-- The map that follows the orbits of a flow through the surface preserves orientation at a point
of the surface exactly when the field lies on the positive side there. -/
theorem preservesAt_flow_iff (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ f) {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) {V : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hΘV : ∀ x, IsMIntegralCurve (fun t => Θ t x) V) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg0 : g 0 = 0) (x : S) :
    (oS.prod Manifold.lineOrientation).PreservesAt o (fun p : S × ℝ => Θ (g p.2) (f p.1)) (x, 0) ↔
      IsOnPositiveSide oS o f x (deriv g 0 • V (f x)) := by
  have h1 := Manifold.mfderiv_flow_eq_normalExtension hf hΘ hΘ0 hΘV hg hg0 x
  let O : M → _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) := fun q => o.toFun q
  have h2 : O (Θ (g 0) (f x)) = O (f x) := congrArg O (by rw [hg0, hΘ0])
  refine Manifold.Orientation.preservesAt_iff_carriesOrientation.trans ?_
  show _ ↔ Manifold.CarriesOrientation (E := E2 × ℝ) (E' := E3) _ (O (f x)) _
  rw [← h1, ← h2]
  rfl

/-- A field that lies on the positive side at a point does so near it. -/
theorem eventually_isOnPositiveSide {V : ∀ x : M, TangentSpace (𝓡∂ 3) x} {u : M → ℝ}
    (hV : γ.IsEdgeField V u) {x : S} (h : IsOnPositiveSide oS o f x (V (f x))) :
    ∀ᶠ y in 𝓝 x, IsOnPositiveSide oS o f y (V (f y)) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘV, -⟩ := FurtherTheorems.FibredClass.exists_contMDiff_flow_of_tangent
    hV.contMDiff hV.apply_zero
  have hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ fun p : S × ℝ => Θ p.2 (f p.1) :=
    hΘ.comp (contMDiff_snd.prodMk (hf.contMDiff.comp contMDiff_fst))
  have key (y : S) := preservesAt_flow_iff (o := o) oS hf.contMDiff hΘ hΘ0 hΘV (g := id)
    contDiff_id rfl y
  simp only [deriv_id, one_smul, id] at key
  have h1 := ((key x).2 h).eventually (hc.of_le (by simp) _)
  filter_upwards [(Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually h1] with y hy
  exact (key y).1 hy

/-- **A vector field on the positive side of the surface**, tangent to the boundary of the manifold
and along the edges of the annuli. -/
theorem exists_isEdgeField [CompactSpace S] :
    ∃ V u, γ.IsEdgeField V u ∧ ∀ x, IsOnPositiveSide oS o f x (V (f x)) := by
  choose φ hφ hφ' using hf.exists_isOnPositiveSide_iff oS
  have hsmul (x : S) (V : ∀ x : M, TangentSpace (𝓡∂ 3) x) (a : ℝ) :
      φ x (a • V (f x)) = a * φ x (V (f x)) := (φ x).map_smul a (V (f x))
  suffices h : ∃ V u, γ.IsEdgeField V u ∧ (∀ x, 0 ≤ φ x (V (f x))) ∧
      ∀ x ∈ univ, 0 < φ x (V (f x)) by
    obtain ⟨V, u, hV, -, h⟩ := h
    exact ⟨V, u, hV, fun x => (hφ' x _).1.2 (h x (mem_univ x))⟩
  refine (isCompact_univ (X := S)).induction_on (p := fun K => ∃ V u, γ.IsEdgeField V u ∧
    (∀ x, 0 ≤ φ x (V (f x))) ∧ ∀ x ∈ K, 0 < φ x (V (f x))) ?_ ?_ ?_ ?_
  · obtain ⟨τ, hτ⟩ := γ.exists_isEdgeField_one
    exact ⟨_, _, hτ.smul (χ := fun _ => 0) contMDiff_const, fun x => by rw [hsmul, zero_mul],
      fun x hx => absurd hx (notMem_empty x)⟩
  · exact fun K L hKL ⟨V, u, hV, h0, h⟩ => ⟨V, u, hV, h0, fun x hx => h x (hKL hx)⟩
  · rintro K L ⟨V, u, hV, h0, h⟩ ⟨V', u', hV', h0', h'⟩
    have hadd (x : S) : φ x (V (f x) + V' (f x)) = φ x (V (f x)) + φ x (V' (f x)) :=
      (φ x).map_add (V (f x)) (V' (f x))
    refine ⟨_, _, hV.add hV', fun x => ?_, fun x hx => ?_⟩
    · rw [hadd]
      exact add_nonneg (h0 x) (h0' x)
    · rw [hadd]
      rcases hx with hx | hx
      exacts [add_pos_of_pos_of_nonneg (h x hx) (h0' x), add_pos_of_nonneg_of_pos (h0 x) (h' x hx)]
  · intro x _
    obtain ⟨V, u, hV, h0⟩ : ∃ V u, γ.IsEdgeField V u ∧ 0 < φ x (V (f x)) := by
      obtain ⟨V, u, hV, h0⟩ := hf.exists_isEdgeField_ne x (hφ x) fun N => (hφ' x N).2
      rcases h0.lt_or_gt with h | h
      · refine ⟨_, _, hV.smul (χ := fun _ => -1) contMDiff_const, ?_⟩
        rw [hsmul]
        linarith
      · exact ⟨V, u, hV, h⟩
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
      (hf.eventually_isOnPositiveSide oS hV ((hφ' x _).1.2 h0))
    have hfe := hf.contMDiff.continuous.isClosedEmbedding hf.injective
    obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 3) (n := ⊤)
      (hfe.isClosedMap _ hOo.isClosed_compl) (isClosed_singleton (x := f x)) (by
        rw [disjoint_singleton_right]
        rintro ⟨y, hy, h⟩
        exact hy (hf.injective h ▸ hxO))
    have hχO (y : S) (hy : y ∉ O) : χ (f y) = 0 := hχ0 (mem_image_of_mem f hy)
    refine ⟨{y | 0 < χ (f y)}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (χ.contMDiff.continuous.comp hfe.continuous)).mem_nhds ?_), _, _, hV.smul χ.contMDiff,
      fun y => ?_, fun y hy => ?_⟩
    · show 0 < χ (f x)
      rw [hχ1 rfl]
      exact one_pos
    · rw [hsmul]
      by_cases hy : y ∈ O
      · exact mul_nonneg (hχ _).1 ((hφ' y _).1.1 (hO y hy)).le
      · rw [hχO y hy, zero_mul]
    · rw [hsmul]
      refine mul_pos hy ((hφ' y _).1.1 (hO y ?_))
      by_contra hyO
      exact (ne_of_gt hy) (hχO y hyO)

end IsNeatSurface

end Sutured
