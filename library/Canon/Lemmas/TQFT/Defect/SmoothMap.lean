/-
Isomorphisms are smooth maps.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Decorated
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Isomorphisms of stratified manifolds are smooth maps

* `HalfSpace.sign_minor_nonneg`: a change of coordinates of a half space that keeps the boundary
  has tangential Jacobian of the sign of the Jacobian.
* `IsIsoAt.isSmoothMapAt`: an isomorphism near a point is a smooth orientation-preserving map.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff

noncomputable section

universe u

namespace HalfSpace

/-- At a boundary point the Jacobian of a map keeping the boundary has no normal component on
tangent vectors. -/
theorem jacobian_last_eq_zero {k : ℕ} {G : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    {q : Fin (k + 1) → ℝ} (hG : DifferentiableAt ℝ G q) (hq : q (Fin.last k) = 0)
    (hbd : ∀ᶠ v in 𝓝[halfSpace (k + 1)] q, v (Fin.last k) = 0 → G v (Fin.last k) = 0) (i : Fin k) :
    LinearMap.toMatrix' (fderiv ℝ G q).toLinearMap (Fin.last k) i.castSucc = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q + t • Pi.single i.castSucc 1)
      (Pi.single i.castSucc (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i.castSucc (1 : ℝ))).const_add q
  have h3 := hasDerivAt_pi.1 (hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)) (Fin.last k)
  have hline : HasDerivAt (fun t : ℝ => G (q + t • Pi.single i.castSucc 1) (Fin.last k))
      (LinearMap.toMatrix' (fderiv ℝ G q).toLinearMap (Fin.last k) i.castSucc) 0 := by
    simpa [LinearMap.toMatrix'_apply] using h3
  refine hline.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  have hlast : ∀ t : ℝ,
      (q + t • (Pi.single i.castSucc (1 : ℝ) : Fin (k + 1) → ℝ)) (Fin.last k) = 0 := fun t => by
    simp [hq, (Fin.castSucc_lt_last i).ne']
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (by fun_prop) 0 q (by simp),
    Eventually.of_forall fun t => show (0 : ℝ) ≤ _ from (hlast t).ge⟩).eventually hbd] with t h
  exact h (hlast t)

/-- A map of the half space keeping boundary and half space has a tangential Jacobian of the sign
of its Jacobian at a boundary point. -/
theorem sign_minor_nonneg {k : ℕ} {G : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    {q : Fin (k + 1) → ℝ} (hG : DifferentiableAt ℝ G q) (hq : q (Fin.last k) = 0)
    (hbd : ∀ᶠ v in 𝓝[halfSpace (k + 1)] q, 0 ≤ G v (Fin.last k) ∧
      (v (Fin.last k) = 0 → G v (Fin.last k) = 0)) {s : ℝ}
    (hdet : 0 < s * (fderiv ℝ G q).det) :
    0 ≤ s * ((LinearMap.toMatrix' (fderiv ℝ G q).toLinearMap).submatrix
      (fun i : Fin k => i.castSucc) fun i => i.castSucc).det := by
  set A := LinearMap.toMatrix' (fderiv ℝ G q).toLinearMap with hA
  have hline : ∀ i, HasDerivAt (fun t : ℝ => G (q + t • Pi.single i 1) (Fin.last k))
      (A (Fin.last k) i) 0 := fun i => by
    have h1 : HasDerivAt (fun t : ℝ => q + t • Pi.single i 1) (Pi.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add q
    have h2 := hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 := hasDerivAt_pi.1 h2 (Fin.last k)
    simpa [hA, LinearMap.toMatrix'_apply] using h3
  have ht : ∀ i, Tendsto (fun t : ℝ => q + t • Pi.single i (1 : ℝ)) (𝓝 0) (𝓝 q) := fun i =>
    Continuous.tendsto' (by fun_prop) 0 q (by simp)
  have hzero : ∀ i : Fin k, A (Fin.last k) i.castSucc = 0 :=
    jacobian_last_eq_zero hG hq (hbd.mono fun v h => h.2)
  have hlastpos : 0 ≤ A (Fin.last k) (Fin.last k) := by
    have hlast : ∀ t : ℝ, (q + t • (Pi.single (Fin.last k) (1 : ℝ) : Fin (k + 1) → ℝ)) (Fin.last k) = t := fun t => by
      simp [hq]
    have h0 : G q (Fin.last k) = 0 :=
      (hbd.self_of_nhdsWithin (show (0 : ℝ) ≤ q (Fin.last k) from hq.ge)).2 hq
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hline (Fin.last k)) |>.mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht' => ne_of_gt ht'))) ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ G (q + t • Pi.single (Fin.last k) 1) (Fin.last k) :=
      ((tendsto_nhdsWithin_iff.2 ⟨(ht _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht' : (0 : ℝ) < t) =>
          show (0 : ℝ) ≤ _ from (hlast t).symm ▸ ht'.le⟩).eventually hbd).mono fun t h => h.1
    filter_upwards [hev, self_mem_nhdsWithin] with t ht1 ht2
    rw [slope_def_field]
    simp only [zero_smul, add_zero, h0, sub_zero]
    exact div_nonneg ht1 (le_of_lt ht2)
  have hdetA : A.det = A (Fin.last k) (Fin.last k) *
      (A.submatrix (fun i : Fin k => i.castSucc) fun i => i.castSucc).det := by
    rw [Matrix.det_succ_row A (Fin.last k), Fin.sum_univ_castSucc]
    simp [hzero, Fin.succAbove_last, ← two_mul, pow_mul]
  have hdet' : 0 < s * A.det := by
    rwa [hA, LinearMap.det_toMatrix', ← ContinuousLinearMap.det]
  rw [hdetA] at hdet'
  by_contra hcon
  nlinarith

end HalfSpace

namespace OrientedStratified.Stratification

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification halfSpace 3 X} {S' : Stratification halfSpace 3 Y}

theorem IsIsoAt.isSmoothMapAt {f : X → Y} {x : X} (h : S.IsIsoAt S' f x)
    (hneat : ∀ j (y : S.stratum j), y ∈ interiorPoints (S.strataAtlas j) ↔ (y : X) ∈ S.interior) :
    S.IsSmoothMapAt S' f x := by
  intro j hx
  obtain ⟨φ, hφ, c₁, hc₁, c₁', hc₁', hxc₁, hm, heq⟩ := h.2 j hx
  have hφx : (φ ⟨x, hx⟩ : Y) = f x := hφ.self_of_nhds
  refine ⟨hφx ▸ (φ ⟨x, hx⟩).2, fun c hc c' hc' hxc hxc' => ?_⟩
  have hφx' : φ ⟨x, hx⟩ ∈ c'.source := by
    convert hxc'
  let τ := (c.symm.trans c₁).trans (c₁'.symm.trans c')
  have hτ : τ ∈ smoothGroupoid (halfSpace j) :=
    (smoothGroupoid _).trans ((S.strataAtlas j).compatible c hc c₁ hc₁)
      ((S'.strataAtlas j).compatible c₁' hc₁' c' hc')
  have hback : ∀ z ∈ c₁.source, c₁'.symm (c₁ z) = φ z := fun z hz => by
    rw [← heq hz]
    exact c₁'.left_inv (hm hz)
  have hp : c ⟨x, hx⟩ ∈ τ.source := by
    refine ⟨⟨c.map_source hxc, ?_⟩, ?_, ?_⟩
    · show c.symm (c ⟨x, hx⟩) ∈ c₁.source
      rwa [c.left_inv hxc]
    · show c₁ (c.symm (c ⟨x, hx⟩)) ∈ c₁'.target
      rw [c.left_inv hxc, ← heq hxc₁]
      exact c₁'.map_source (hm hxc₁)
    · show c₁'.symm (c₁ (c.symm (c ⟨x, hx⟩))) ∈ c'.source
      rwa [c.left_inv hxc, hback _ hxc₁]
  have hval : ∀ z ∈ c.source, z ∈ c₁.source → τ (c z) = c' (φ z) := fun z hz hz₁ => by
    show c' (c₁'.symm (c₁ (c.symm (c z)))) = _
    rw [c.left_inv hz, hback z hz₁]
  obtain ⟨-, g, hg, hgs, hgd⟩ := hτ.1 _ hp
  have hfx : c' (φ ⟨x, hx⟩) = c' ⟨f x, hφx ▸ (φ ⟨x, hx⟩).2⟩ := congrArg c' (Subtype.ext hφx)
  have hsx : 0 < sign ((c ⟨x, hx⟩).1 * (c' ⟨f x, hφx ▸ (φ ⟨x, hx⟩).2⟩).1) *
      (fderiv ℝ g (c ⟨x, hx⟩).2).det := by
    rw [hval _ hxc hxc₁, hfx, one_mul] at hgd
    exact hgd
  refine ⟨g, hgs, ?_, hsx.le, fun k hk hbd => ?_⟩
  · filter_upwards [hφ, (c.continuousAt hxc).eventually hg, c.open_source.mem_nhds hxc,
      c₁.open_source.mem_nhds hxc₁] with y h1 h2 h3 h4 hy
    rw [show (⟨f y.1, hy⟩ : S'.stratum j) = φ y from Subtype.ext h1.symm, ← hval y h3 h4]
    exact h2.2.symm
  · subst hk
    have hq : ((c ⟨x, hx⟩).2 : Fin (k + 1) → ℝ) (Fin.last k) = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => hbd ?_) (c ⟨x, hx⟩).2.2
      exact (hneat _ ⟨x, hx⟩).1 ⟨c, hc, hxc, mem_interior_halfSpace.2 hlt⟩
    have hext : ∀ᶠ v in 𝓝[halfSpace (k + 1)] ((c ⟨x, hx⟩).2 : Fin (k + 1) → ℝ),
        0 ≤ g v (Fin.last k) ∧ (v (Fin.last k) = 0 → g v (Fin.last k) = 0) := by
      rw [← map_nhds_subtype_val, eventually_map]
      have ht : Tendsto (fun v : halfSpace (k + 1) => ((c ⟨x, hx⟩).1, v)) (𝓝 (c ⟨x, hx⟩).2)
          (𝓝 (c ⟨x, hx⟩)) :=
        (by fun_prop : Continuous fun v : halfSpace (k + 1) => ((c ⟨x, hx⟩).1, v)).tendsto' _ _ rfl
      filter_upwards [ht.eventually hg, ht.eventually (τ.open_source.mem_nhds hp)] with v hv hvs
      rw [← hv.2]
      refine ⟨(τ _).2.2, fun h0 => ?_⟩
      obtain ⟨hkeep, -⟩ := hτ.1 _ hvs
      refine le_antisymm (not_lt.1 fun hlt => ?_) (τ _).2.2
      have := hkeep.2 (mem_interior_halfSpace.2 hlt)
      rw [mem_interior_halfSpace] at this
      exact this.ne' h0
    exact HalfSpace.sign_minor_nonneg (hgs.differentiableAt (by simp)) hq hext hsx

/-- Stratum-wise smooth orientation-preserving maps compose when the first keeps the boundary. -/
theorem IsSmoothMapAt.comp {Z : Type u} [TopologicalSpace Z] {S'' : Stratification halfSpace 3 Z}
    {f : X → Y} {f' : Y → Z} {x : X} (hf : Continuous f) (hbd : MapsTo f S.interiorᶜ S'.interiorᶜ)
    (hneat : ∀ j (y : S.stratum j), y ∈ interiorPoints (S.strataAtlas j) ↔ (y : X) ∈ S.interior)
    (hneat' : ∀ j (y : S'.stratum j), y ∈ interiorPoints (S'.strataAtlas j) ↔ (y : Y) ∈ S'.interior)
    (h : ∀ y, S.IsSmoothMapAt S' f y) (h' : S'.IsSmoothMapAt S'' f' (f x)) :
    S.IsSmoothMapAt S'' (f' ∘ f) x := by
  intro j hx
  obtain ⟨hfx, H⟩ := h x j hx
  obtain ⟨hgx, H'⟩ := h' j hfx
  refine ⟨hgx, fun c hc c'' hc'' hxc hxc'' => ?_⟩
  obtain ⟨c', hc', hxc'⟩ := (S'.strataAtlas j).exists_mem_source ⟨f x, hfx⟩
  obtain ⟨g, hgs, hge, hgd, hgb⟩ := H c hc c' hc' hxc hxc'
  obtain ⟨g', hgs', hge', hgd', hgb'⟩ := H' c' hc' c'' hc'' hxc' hxc''
  have hval : g (c ⟨x, hx⟩).2 = (c' ⟨f x, hfx⟩).2 := hge.self_of_nhds hfx
  rw [← hval] at hgs' hgd' hgb'
  have hd : fderiv ℝ (g' ∘ g) ((c ⟨x, hx⟩).2 : Fin j → ℝ) =
      (fderiv ℝ g' (g (c ⟨x, hx⟩).2)).comp (fderiv ℝ g (c ⟨x, hx⟩).2) :=
    fderiv_comp _ (hgs'.differentiableAt (by simp)) (hgs.differentiableAt (by simp))
  have hsign : ∀ a b d : ℤˣ, sign (a * d) = sign (a * b) * sign (b * d) := fun a b d => by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or d with rfl | rfl <;> simp [SignedModel.sign]
  let φ : S.stratum j → S'.stratum j := fun y => ⟨f y, (h y j y.2).1⟩
  have hφ : Continuous φ := (hf.comp continuous_subtype_val).subtype_mk _
  refine ⟨g' ∘ g, hgs'.comp _ hgs, ?_, ?_, fun k hk hb => ?_⟩
  · filter_upwards [hge, hφ.continuousAt.eventually
      (show ∀ᶠ z in 𝓝 (φ ⟨x, hx⟩), ∀ hz : f' z.1 ∈ S''.stratum j,
        g' (c' z).2 = (c'' ⟨f' z, hz⟩).2 from hge')] with y hy hy' hy''
    rw [Function.comp_apply, hy (h y j y.2).1]
    exact hy' hy''
  · rw [hsign _ (c' ⟨f x, hfx⟩).1 _, hd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    calc (0 : ℝ) ≤ _ := mul_nonneg hgd hgd'
      _ = _ := by simp only [ContinuousLinearMap.det, Function.comp_apply]; ring
  · subst hk
    have hb' : f x ∉ S'.interior := hbd hb
    have h1 := hgb k rfl hb
    have h2 := hgb' k rfl hb'
    rw [hsign _ (c' ⟨f x, hfx⟩).1 _, hd]
    have hq : ((c ⟨x, hx⟩).2 : Fin (k + 1) → ℝ) (Fin.last k) = 0 :=
      le_antisymm (not_lt.1 fun hlt => hb ((hneat _ ⟨x, hx⟩).1
        ⟨c, hc, hxc, mem_interior_halfSpace.2 hlt⟩)) (c ⟨x, hx⟩).2.2
    have hz := HalfSpace.jacobian_last_eq_zero (hgs.differentiableAt (by simp)) hq (by
      rw [← map_nhds_subtype_val, eventually_map]
      have ht : Tendsto (fun v : halfSpace (k + 1) => ((c ⟨x, hx⟩).1, v)) (𝓝 (c ⟨x, hx⟩).2)
          (𝓝 (c ⟨x, hx⟩)) :=
        (by fun_prop : Continuous fun v : halfSpace (k + 1) => ((c ⟨x, hx⟩).1, v)).tendsto' _ _ rfl
      have hev : ∀ᶠ q in 𝓝 (c ⟨x, hx⟩), q ∈ c.target ∧ φ (c.symm q) ∈ c'.source ∧
          ∀ hy : f (c.symm q).1 ∈ S'.stratum (k + 1),
            g (c (c.symm q)).2 = (c' ⟨f (c.symm q).1, hy⟩).2 := by
        have hsymm : Tendsto c.symm (𝓝 (c ⟨x, hx⟩)) (𝓝 ⟨x, hx⟩) := by
          simpa [ContinuousAt, c.left_inv hxc] using c.continuousAt_symm (c.map_source hxc)
        exact (c.open_target.eventually_mem (c.map_source hxc)).and
          ((hsymm.eventually (hφ.continuousAt.preimage_mem_nhds
            (c'.open_source.mem_nhds hxc'))).and (hsymm.eventually hge))
      filter_upwards [ht.eventually hev] with v hv h0
      obtain ⟨hvt, hvs, hve⟩ := hv
      set y := c.symm ((c ⟨x, hx⟩).1, v) with hy
      have hcy : c y = ((c ⟨x, hx⟩).1, v) := c.right_inv hvt
      have hyb : y.1 ∉ S.interior := fun hi => by
        obtain ⟨d, hd', hyd, hint⟩ := (hneat _ y).2 hi
        obtain ⟨hkeep, -⟩ := ((S.strataAtlas _).compatible d hd' c hc).1 (d y)
          ⟨d.map_source hyd, by simpa [d.left_inv hyd] using c.map_target hvt⟩
        have := hkeep.1 hint
        simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, d.left_inv hyd, hcy] at this
        exact (mem_interior_halfSpace.1 this).ne' h0
      have := hve (φ y).2
      rw [hcy] at this
      show g v.1 (Fin.last k) = 0
      rw [this]
      exact le_antisymm (not_lt.1 fun hlt => hbd hyb ((hneat' _ (φ y)).1
        ⟨c', hc', hvs, mem_interior_halfSpace.2 hlt⟩)) (c' (φ y)).2.2)
    simp only [Fin.cast_refl, id_eq] at h1 h2 ⊢
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp,
      show ∀ P Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, (∀ i : Fin k, Q (Fin.last k) i.castSucc = 0)
          → (P * Q).submatrix (fun i : Fin k => i.castSucc) (fun i : Fin k => i.castSucc) =
            P.submatrix (fun i : Fin k => i.castSucc) (fun i : Fin k => i.castSucc) *
              Q.submatrix (fun i : Fin k => i.castSucc) (fun i : Fin k => i.castSucc) from fun P Q hQ => by
        ext i l
        simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hQ], Matrix.det_mul]
    · calc (0 : ℝ) ≤ _ := mul_nonneg h1 h2
        _ = _ := by simp only [Function.comp_apply]; ring
    · exact hz

end OrientedStratified.Stratification
