/-
Decomposing surfaces moved by isotopies that keep the parts of the boundary.
-/
import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.TangentExtension
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.Spinc.Equivalence
import Canon.Sutured.DecomposingSurface
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Moving a decomposing surface

An isotopy of a sutured manifold without tori that keeps `R₊`, `R₋` and the annuli carries a
decomposing surface to one with the same outer `Spin^c` structures, whenever the image is again a
decomposing surface: a field with the boundary condition is carried along by the isotopy switched
off towards the boundary, and a positive normal that points into `M` in the open annuli is
nowhere opposite to it.

## Main definitions

* `Sutured.SuturedManifold.IsPreservingIsotopy γ G`: such an isotopy.
* `Sutured.DecomposingSurface.withTube S T h`: the surface with another product neighbourhood.

## Main results

* `Sutured.DecomposingSurface.isDecomposition_congr`: equal cuts give equal decompositions.
* `Sutured.DecomposingSurface.isOuter_withTube_iff`: the moved surface has the same outer
  structures.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

attribute [local instance] boundaryCharts isManifold_boundaryCharts

namespace SuturedManifold

/-- The family `G` of diffeomorphisms is an isotopy of the identity that maps each of `R₊`, `R₋`
and the annuli to itself. -/
structure IsPreservingIsotopy (γ : SuturedManifold o) (G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) : Prop where
  /-- The isotopy is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => G a.1 a.2
  /-- The inverse isotopy is smooth. -/
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => (G a.1).symm a.2
  /-- It starts at the identity. -/
  zero : ∀ x, G 0 x = x
  /-- It preserves `R₊`. -/
  mem_rPlus_iff : ∀ u x, G u x ∈ γ.rPlus ↔ x ∈ γ.rPlus
  /-- It preserves `R₋`. -/
  mem_rMinus_iff : ∀ u x, G u x ∈ γ.rMinus ↔ x ∈ γ.rMinus
  /-- It preserves the annuli. -/
  mem_annuli_iff : ∀ u x, G u x ∈ γ.annuli ↔ x ∈ γ.annuli

variable {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}

/-- The inverse of a preserving isotopy is one. -/
theorem IsPreservingIsotopy.symm (hG : γ.IsPreservingIsotopy G) :
    γ.IsPreservingIsotopy fun u => (G u).symm where
  contMDiff := hG.contMDiff_symm
  contMDiff_symm := by
    show ContMDiff _ _ _ fun a : ℝ × M => (G a.1).symm.symm a.2
    simpa only [Diffeomorph.symm_refl, show ∀ u, (G u).symm.symm = G u from fun u =>
      Diffeomorph.ext fun _ => rfl] using hG.contMDiff
  zero x := by simpa using congrArg (G 0).symm (hG.zero x).symm
  mem_rPlus_iff u x := by simpa using (hG.mem_rPlus_iff u ((G u).symm x)).symm
  mem_rMinus_iff u x := by simpa using (hG.mem_rMinus_iff u ((G u).symm x)).symm
  mem_annuli_iff u x := by simpa using (hG.mem_annuli_iff u ((G u).symm x)).symm

/-- A point of a collar lies in the annuli exactly between the edges. -/
theorem collar_mem_annuli_iff (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    γ.collar i p ∈ γ.annuli ↔ p.2 ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, p, h, rfl⟩⟩
  obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := γ.eq_of_collarToBoundary_eq
    (show γ.collarToBoundary j q = γ.collarToBoundary i p from Subtype.ext he)
  exact hq

/-- Without tori the boundary consists of `R₊`, `R₋` and the annuli. -/
theorem mem_rPlus_or_rMinus_or_annuli (hT : γ.tori = ∅) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) : x ∈ γ.rPlus ∪ γ.rMinus ∪ γ.annuli := by
  rw [γ.boundary_eq, hT, union_empty] at hx
  refine hx.imp_right fun h => ?_
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
  exact (collar_mem_annuli_iff i p).2 (Ioo_subset_Icc_self hp)

/-- The velocities along and across an annulus are not proportional. -/
theorem mfderiv_collar_vertical_ne_smul (i : Fin γ.numAnnuli) (z : Circle) (t r : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)) ≠
      r • (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
    (γ.collar_subset i (mem_range_self (z, t)) : (𝓡∂ 3).IsBoundaryPoint (γ.collar i (z, t)))
  obtain ⟨b, hb, -⟩ := γ.positive i z t ν hν
  intro h
  set i₁ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (1 : Fin 3) with hi₁
  set i₂ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (2 : Fin 3) with hi₂
  have h' : b i₂ = r • b i₁ := by rw [hb, hb]; exact h
  have he := congrArg (fun w => b.repr w i₂) h'
  have hne : i₁ ≠ i₂ := by simp [hi₁, hi₂, Fin.ext_iff]
  simp [hne] at he

/-- The velocity along an edge is not zero. -/
theorem mfderiv_collar_horizontal_ne_zero (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ) ≠ 0 := by
  obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
    (γ.collar_subset i (mem_range_self (z, t)) : (𝓡∂ 3).IsBoundaryPoint (γ.collar i (z, t)))
  obtain ⟨b, hb, -⟩ := γ.positive i z t ν hν
  intro h
  refine b.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1) ?_
  rw [hb]
  exact h

/-- A smooth curve in the edges runs along them: its velocity is a multiple of that of the edge. -/
theorem exists_smul_of_curve_mem_edges {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c)
    (he : ∀ s, c s ∈ γ.annuli ∩ (γ.rPlus ∪ γ.rMinus)) {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (h0 : γ.collar i (z, t) = c 0) :
    ∃ r : ℝ, (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
      r • (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) := by
  have hb : ∀ s, c s ∈ (𝓡∂ 3).boundary M := fun s => by
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 (he s).1
    exact hq ▸ γ.collar_subset j (mem_range_self q)
  let cb : ℝ → (𝓡∂ 3).boundary M := fun s => ⟨c s, hb s⟩
  have hcb : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ cb := fun s =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2 (hc s)
  have hl := γ.isLocalDiffeomorph_collarToBoundary i (z, t)
  have h0' : cb 0 = γ.collarToBoundary i (z, t) := Subtype.ext h0.symm
  set L : ℝ → Circle × ℝ := fun s => hl.localInverse (cb s)
  have hL0 : L 0 = (z, t) := by
    show hl.localInverse (cb 0) = _
    rw [h0']
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hLd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L 0 :=
    ((h0' ▸ hl.localInverse_contMDiffAt : ContMDiffAt (𝓡 2) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      hl.localInverse (cb 0)).comp 0 (hcb 0)).mdifferentiableAt (by simp)
  have hsrc : ∀ᶠ s in 𝓝 (0 : ℝ), cb s ∈ hl.localInverse.source :=
    hcb.continuous.continuousAt.eventually_mem
      (hl.localInverse.open_source.mem_nhds (h0' ▸ hl.localInverse_mem_source))
  have hcL : c =ᶠ[𝓝 0] fun s => γ.collar i (L s) := by
    filter_upwards [hsrc] with s hs
    exact congrArg Subtype.val (hl.localInverse_right_inv hs).symm
  -- the height stays at the edge
  have hlev : (fun s => (L s).2) =ᶠ[𝓝 0] fun _ => t := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), (L s).2 = -1 ∨ (L s).2 = 1 := by
      filter_upwards [hcL] with s hs
      obtain ⟨ha, hr⟩ := he s
      rw [hs] at ha hr
      obtain ⟨h1, h2⟩ := (collar_mem_annuli_iff i (L s)).1 ha
      rcases hr with hr | hr
      · exact Or.inr (le_antisymm h2 ((γ.mem_rPlus_iff i _).1 hr))
      · exact Or.inl (le_antisymm ((γ.mem_rMinus_iff i _).1 hr) h1)
    have ht : t = -1 ∨ t = 1 := by simpa [hL0] using hmem.self_of_nhds
    have hclose : ∀ᶠ s in 𝓝 (0 : ℝ), |(L s).2 - t| < 1 :=
      (((continuous_snd.continuousAt.comp hLd.continuousAt).sub continuousAt_const).abs
        |>.eventually (gt_mem_nhds (by simp [hL0])))
    filter_upwards [hmem, hclose] with s hs hs'
    rw [abs_lt] at hs'
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> linarith
  set D : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t)
  have hγd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t) :=
    ((γ.collar i).contMDiff _).mdifferentiableAt (by simp)
  have hLfst : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s => (L s).1) 0 := hLd.fst
  have hLsnd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (L s).2) 0 := hLd.snd
  let u : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => (L s).1) 0 (1 : ℝ)
  have hvel : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) =
      D (u, 0) := by
    rw [hcL.mfderiv_eq]
    have h := mfderiv_comp_apply 0 (g := γ.collar i) (hL0 ▸ hγd) hLd (1 : ℝ)
    refine h.trans ?_
    rw [show mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) L 0 =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => (L s).1) 0).prod
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (L s).2) 0) from
      (hLfst.mfderiv_prod hLsnd), hlev.mfderiv_eq, mfderiv_const, hL0]
    rfl
  set e₁ : EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => z * Circle.exp s) 0 (1 : ℝ)
  have hhor : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      D (e₁, 0) := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => z * Circle.exp s) 0 :=
      ((contMDiff_const (c := z)).mul contMDiff_circleExp 0).mdifferentiableAt
        (n := ∞) (by simp)
    have hpt : ((fun s : ℝ => z * Circle.exp s) 0, t) = (z, t) := by simp
    have h := mfderiv_comp_apply (0 : ℝ) (g := γ.collar i) (hpt ▸ hγd)
      (hd.prodMk (mdifferentiableAt_const (c := t))) (1 : ℝ)
    refine h.trans ?_
    rw [hd.mfderiv_prod mdifferentiableAt_const, mfderiv_const, hpt]
    rfl
  have he₁ : e₁ ≠ 0 := fun h => γ.mfderiv_collar_horizontal_ne_zero i z t <| by
    change (show EuclideanSpace ℝ (Fin 3) from _) = 0
    rw [hhor, h]
    exact map_zero D
  refine ⟨u 0 / e₁ 0, ?_⟩
  have he₁' : e₁ 0 ≠ 0 := fun h => he₁ (by ext k; fin_cases k; exact h)
  rw [hvel, hhor, ← map_smul]
  congr 1
  refine Prod.ext ?_ (by simp)
  ext k
  fin_cases k
  simp [div_mul_cancel₀ _ he₁']

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A diffeomorphism scales the inward coordinate at a boundary point by a positive factor. -/
theorem exists_pos_apply_zero_mfderiv (Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) {y : M}
    (hy : y ∈ (𝓡∂ 3).boundary M) :
    ∃ c > 0, ∀ w : EuclideanSpace ℝ (Fin 3),
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ y w) 0 = c * w 0 := by
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ y
  have hΦy : Φ y ∈ (𝓡∂ 3).boundary M :=
    (Set.ext_iff.1 (Φ.preimage_boundary (n := ∞) (by simp)) y).2 hy
  have hneg : ∀ w : EuclideanSpace ℝ (Fin 3), w 0 < 0 → (D w) 0 < 0 := fun w hw =>
    ((Manifold.isOutwardPointing_iff_apply_zero_neg (Φ y) _).1
      (((Manifold.isOutwardPointing_iff_apply_zero_neg y w).2 ⟨hy, hw⟩).map_mfderiv
        (Φ.mdifferentiable (by simp) y)
        ((Φ.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).bijective hΦy)).2
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  have hc : 0 < (D e) 0 := by
    have := hneg (-e) (by simp [he])
    simpa using this
  have hzero : ∀ w : EuclideanSpace ℝ (Fin 3), w 0 = 0 → (D w) 0 ≤ 0 := by
    refine fun w hw => le_of_forall_pos_lt_add fun ε hε => ?_
    have := hneg (w - (ε / (D e) 0) • e) (by simp [hw, he]; positivity)
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [div_mul_cancel₀ _ hc.ne'] at this
    linarith
  refine ⟨(D e) 0, hc, fun w => ?_⟩
  have h1 := hzero (w - w 0 • e) (by simp [he])
  have h2 := hzero (-(w - w 0 • e)) (by simp [he])
  simp only [map_neg, map_sub, map_smul, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul] at h1 h2
  show (D w) 0 = _
  linarith [mul_comm (w 0) ((D e) 0)]

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A nonzero vector is not a negative multiple of another one exactly when the segment between
them misses zero. -/
theorem not_isPositiveMultiple_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : V}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬IsPositiveMultiple a (-b) ↔ ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • b + r • a ≠ 0 := by
  refine ⟨fun hn r hr h0 => ?_, fun hs ⟨c, hc, hab⟩ => ?_⟩
  · rcases hr.1.eq_or_lt with rfl | hr0
    · exact hb (by simpa using h0)
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact ha (by simpa using h0)
    refine hn ⟨(1 - r) / r, div_pos (by linarith) hr0, ?_⟩
    rw [eq_neg_of_add_eq_zero_right h0 |> fun h => (inv_smul_smul₀ hr0.ne' a).symm.trans
      (congrArg (r⁻¹ • ·) h)]
    rw [smul_neg, smul_smul, smul_neg, div_eq_inv_mul]
  · refine hs (1 / (1 + c)) ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩ ?_
    rw [hab, smul_smul, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    convert zero_smul ℝ b using 2
    field_simp
    ring

/-- A diffeomorphism preserving the parts of the boundary carries an edge along an edge. -/
theorem IsPreservingIsotopy.mfderiv_edge {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}
    (hG : γ.IsPreservingIsotopy G) (u : ℝ) {j i : Fin γ.numAnnuli} {z' z : Circle} {t' t : ℝ}
    (ht' : t' = 1 ∨ t' = -1) (hzt : γ.collar i (z, t) = G u (γ.collar j (z', t'))) :
    ∃ r : ℝ, (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) (γ.collar j (z', t'))
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar j (z' * Circle.exp s, t')) 0 (1 : ℝ))) =
      r • (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar j (z' * Circle.exp s, t') :=
    (γ.collar j).contMDiff.comp (((contMDiff_const (c := z')).mul contMDiff_circleExp).prodMk
      contMDiff_const)
  obtain ⟨r, hr⟩ := γ.exists_smul_of_curve_mem_edges (c := fun s =>
    G u (γ.collar j (z' * Circle.exp s, t'))) ((G u).contMDiff.comp hc) (fun s => by
      rw [mem_inter_iff, hG.mem_annuli_iff, mem_union, hG.mem_rPlus_iff, hG.mem_rMinus_iff,
        γ.collar_mem_annuli_iff, γ.mem_rPlus_iff, γ.mem_rMinus_iff]
      rcases ht' with rfl | rfl <;> simp) (i := i) (z := z) (t := t) (by simpa using hzt)
  refine ⟨r, Eq.trans ?_ hr⟩
  have h1 := mfderiv_comp_apply_of_eq (0 : ℝ) (g := G u)
    (f := fun s : ℝ => γ.collar j (z' * Circle.exp s, t'))
    (y := γ.collar j (z', t')) ((G u).mdifferentiable (by simp) _)
    ((hc 0).mdifferentiableAt (by simp)) (by simp) (1 : ℝ)
  exact h1.symm

end SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The surface with another product neighbourhood. -/
def withTube (T : S.Surface × ℝ → M) (h : IsDecomposingTube γ T) : DecomposingSurface γ :=
  { S with tube := T, isDecomposingTube := h }

/-- Surfaces with equal cuts and sides have equal decompositions. -/
theorem isDecomposition_congr {S' : DecomposingSurface γ} (hcut : S'.cut = S.cut)
    (hside : ∀ σ, S'.side σ = S.side σ) {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} :
    S'.IsDecomposition γ' ↔ S.IsDecomposition γ' := by
  have hside' : S'.side = S.side := funext hside
  unfold IsDecomposition
  rw [hcut, hside']

open SuturedManifold in
/-- A positive normal that is nowhere opposite to a field can be pushed into `M` in the open
annuli. -/
theorem exists_isPositiveNormal_inward (hT : γ.tori = ∅)
    {v : ∀ p : M, TangentSpace (𝓡∂ 3) p}
    (hv : Continuous fun p => (⟨p, v p⟩ : TangentBundle (𝓡∂ 3) M)) (hv0 : ∀ p, v p ≠ 0)
    {ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hν : S.IsPositiveNormal ν)
    (hνv : ∀ x, ¬IsPositiveMultiple (v (S.tube (x, 0))) (-ν x)) :
    ∃ μ : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0)), S.IsPositiveNormal μ ∧
      (∀ x, μ x ≠ 0) ∧
      (∀ x, ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • μ x + r • v (S.tube (x, 0)) ≠ 0) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S.Surface, S.tube (x, 0) ∉ γ.surfaceR →
        0 < (show EuclideanSpace ℝ (Fin 3) from μ x) 0 := by
  obtain ⟨hνc, hνs, hνb⟩ := hν
  have hSt : IsDecomposingTube γ S.tube := S.isDecomposingTube
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡∂ 3) M
  let := TopologicalSpace.metrizableSpaceMetric M
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (hSt.2.1.injective e))
      (hSt.1.continuous.comp (continuous_id.prodMk continuous_const))
  set p₀ : S.Surface → M := fun x => S.tube (x, 0)
  have hp₀ : Continuous p₀ := hSt.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hbd : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, p₀ x ∈ (𝓡∂ 3).boundary M := fun x hx =>
    (hSt.2.2.2.1 (x, 0)).2 hx
  -- a vector along the surface that points into it
  obtain ⟨Ψ, hΨ, hΨ0, hΨpos⟩ := Manifold.exists_inwardPush (n := 2) (F := S.Surface)
  let ξ : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x := fun x =>
    mfderiv ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) Ψ (Manifold.halfLineMk 0, x)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2)))
  let N : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (p₀ x) := fun x =>
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)
      ((ξ x, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hNc : Continuous fun x => (⟨p₀ x, N x⟩ : TangentBundle (𝓡∂ 3) M) := by
    have hin : Continuous fun x : S.Surface =>
        (⟨(Manifold.halfLineMk 0, x), ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin 2)))⟩ :
          TangentBundle ((𝓡∂ 1).prod (𝓡∂ 2)) (EuclideanHalfSpace 1 × S.Surface)) :=
      (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
        (f := fun x : S.Surface => ((⟨Manifold.halfLineMk 0, (EuclideanSpace.single 0 1 :
          EuclideanSpace ℝ (Fin 1))⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1)),
          (⟨x, 0⟩ : TangentBundle (𝓡∂ 2) S.Surface)))
        (continuous_const.prodMk (Manifold.continuous_tangent_zero continuous_id))
    have hξ : Continuous fun x : S.Surface => (⟨x, ξ x⟩ : TangentBundle (𝓡∂ 2) S.Surface) :=
      ((hΨ.continuous_tangentMap (by simp)).comp hin).congr fun x => by
        show (⟨Ψ (Manifold.halfLineMk 0, x), _⟩ : TangentBundle (𝓡∂ 2) S.Surface) = _
        rw [hΨ0]
        rfl
    have hin' : Continuous fun x : S.Surface =>
        (⟨(x, (0 : ℝ)), ((ξ x, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) :=
      (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
        (f := fun x : S.Surface => ((⟨x, ξ x⟩ : TangentBundle (𝓡∂ 2) S.Surface),
          (⟨(0 : ℝ), (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)))
        (hξ.prodMk continuous_const)
    exact (hSt.1.continuous_tangentMap (by simp)).comp hin'
  have hNpos : ∀ x ∈ (𝓡∂ 2).boundary S.Surface,
      0 < (show EuclideanSpace ℝ (Fin 3) from N x) 0 := by
    intro x hx
    set D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)
    set w : EuclideanSpace ℝ (Fin 2) := ξ x
    obtain ⟨-, ε, hε, h1⟩ :=
      (Manifold.isOutwardPointing_iff_apply_zero_neg x (-w)).2
        ⟨hx, by rw [PiLp.neg_apply, neg_lt_zero]; exact hΨpos x hx⟩
    have hout : Manifold.IsOutwardPointing ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ))
        ((-w, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      refine ⟨?_, ε, hε, fun t h0 h2 => ?_⟩
      · show (x, (0 : ℝ)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.Surface × ℝ)
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hx, mem_univ _⟩
      · rw [extChartAt_prod, modelWithCorners_prod_coe, range_prodMap, interior_prod_eq]
        exact ⟨h1 t h0 h2, by simp⟩
    have h2 := ((Manifold.isOutwardPointing_iff_apply_zero_neg (p₀ x) _).1
      (hout.map_mfderiv ((hSt.1 _).mdifferentiableAt (by simp)) (hSt.2.2.1 _) (hbd x hx))).2
    change (D (-w, 0)) 0 < 0 at h2
    rw [show ((-w, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = -(w, 0) by simp, map_neg, PiLp.neg_apply,
      neg_lt_zero] at h2
    exact h2
  let φ : S.Surface → ℝ := fun x => Metric.infDist (p₀ x) γ.surfaceR
  have hφc : Continuous φ := (Metric.continuous_infDist_pt _).comp hp₀
  let ν₁ : ℝ → ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (p₀ x) := fun ε x =>
    (1 : ℝ) • ν x + (ε * φ x) • N x
  have hν₁c : Continuous fun a : ℝ × S.Surface =>
      (⟨p₀ a.2, ν₁ a.1 a.2⟩ : TangentBundle (𝓡∂ 3) M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun a : ℝ × S.Surface => p₀ a.2)
      (hνc.comp continuous_snd) (hNc.comp continuous_snd) continuous_const
      (continuous_fst.mul (hφc.comp continuous_snd))
  have hne0 : ∀ x, ν x ≠ 0 := fun x hx => by
    obtain ⟨a, ha, hax⟩ := hνs x
    rw [hx] at hax
    have h0 : (show EuclideanSpace ℝ (Fin 2) × ℝ from a) = 0 :=
      (hSt.2.2.1 (x, 0)).1 (hax.trans (map_zero _).symm)
    exact lt_irrefl (0 : ℝ) (by simp [h0, positiveSide] at ha)
  obtain ⟨ε, hε, hεv⟩ : ∃ ε > 0, ∀ x, ∀ r ∈ Icc (0 : ℝ) 1,
      (1 - r) • ν₁ ε x + r • v (p₀ x) ≠ 0 := by
    have hQ : Continuous fun w : (ℝ × S.Surface) × ℝ =>
        (⟨p₀ w.1.2, (1 - w.2) • ν₁ w.1.1 w.1.2 + w.2 • v (p₀ w.1.2)⟩ :
          TangentBundle (𝓡∂ 3) M) :=
      Manifold.continuous_tangent_smul_add_smul (p := fun w : (ℝ × S.Surface) × ℝ => p₀ w.1.2)
        (hν₁c.comp continuous_fst) (hv.comp (hp₀.comp (continuous_snd.comp continuous_fst)))
        (by fun_prop) (by fun_prop)
    have hop := Manifold.isOpen_setOf_tangent_ne_zero
      (p := fun w : (ℝ × S.Surface) × ℝ => p₀ w.1.2) hQ
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w ∈ (univ : Set S.Surface) ×ˢ Icc (0 : ℝ) 1,
        (1 - w.2) • ν₁ ε w.1 + w.2 • v (p₀ w.1) ≠ 0 := by
      refine (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun w hw => ?_
      have hc : Continuous fun a : ℝ × (S.Surface × ℝ) => ((a.1, a.2.1), a.2.2) := by fun_prop
      refine (hc.tendsto (0, w)).eventually (hop.mem_nhds ?_)
      show (1 - w.2) • ν₁ 0 w.1 + w.2 • v (p₀ w.1) ≠ 0
      simp only [ν₁, zero_mul, zero_smul, add_zero, one_smul]
      exact (not_isPositiveMultiple_neg_iff (hv0 _) (hne0 _)).1 (hνv _) w.2 hw.2
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨δ / 2, half_pos hδ, fun x r hr => hδ' (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith) (x, r) ⟨mem_univ _, hr⟩⟩
  have hR : ∀ x, p₀ x ∈ γ.surfaceR → ν₁ ε x = ν x := fun x hx => by
    simp [ν₁, φ, Metric.infDist_zero_of_mem hx]
  have hν0 : ∀ x ∈ (𝓡∂ 2).boundary S.Surface,
      0 ≤ (show EuclideanSpace ℝ (Fin 3) from ν x) 0 := fun x hx => not_lt.1 fun h1 =>
    (hνb x hx).1 ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbd x hx, h1⟩)
  have hA : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, p₀ x ∉ γ.surfaceR →
      0 < (show EuclideanSpace ℝ (Fin 3) from ν₁ ε x) 0 := fun x hx hx' => by
    have hne : γ.surfaceR.Nonempty := by
      obtain ⟨i, q, -, -⟩ := mem_iUnion.1
        ((γ.mem_rPlus_or_rMinus_or_annuli hT (hbd x hx)).resolve_left hx')
      exact ⟨γ.collar i (1, 1), Or.inl ((γ.mem_rPlus_iff i _).2 le_rfl)⟩
    have hφ : 0 < φ x :=
      ((γ.isClosed_rPlus.union γ.isClosed_rMinus).notMem_iff_infDist_pos hne).1 hx'
    set n₁ : EuclideanSpace ℝ (Fin 3) := ν x with hn₁
    set n₂ : EuclideanSpace ℝ (Fin 3) := N x with hn₂
    show 0 < ((1 : ℝ) • n₁ + (ε * φ x) • n₂) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    exact add_pos_of_nonneg_of_pos (hν0 x hx) (mul_pos (mul_pos hε hφ) (hNpos x hx))
  refine ⟨ν₁ ε, ⟨hν₁c.comp (f := fun x => (ε, x)) (by fun_prop), fun x => ?_,
      fun x hx => ⟨fun ho => ?_, fun hx' => ?_, fun i z t ht he => ?_⟩⟩,
    fun x h0 => hεv x 0 ⟨le_rfl, zero_le_one⟩ (by simp [h0]), hεv, hA⟩
  · obtain ⟨a, ha, hax⟩ := hνs x
    refine ⟨(show EuclideanSpace ℝ (Fin 2) × ℝ from a) +
      (ε * φ x) • ((ξ x, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), ?_, ?_⟩
    · show 0 < (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 + (ε * φ x) * 0
      rw [mul_zero, add_zero]
      exact ha
    · show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)) _ = _
      erw [map_add, map_smul, hax]
      simp only [ν₁, one_smul]
      rfl
  · by_cases hx' : p₀ x ∈ γ.surfaceR
    · exact (hνb x hx).1 (hR x hx' ▸ ho)
    · exact lt_asymm (hA x hx hx') ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ho).2
  · rw [hR x hx'.1]
    exact (hνb x hx).2.1 hx'
  · rw [hR x]
    · exact (hνb x hx).2.2 i z t ht he
    · show S.tube (x, 0) ∈ γ.surfaceR
      rw [← he]
      rcases ht with rfl | rfl
      · exact Or.inl ((γ.mem_rPlus_iff i _).2 le_rfl)
      · exact Or.inr ((γ.mem_rMinus_iff i _).2 le_rfl)

open SuturedManifold in
/-- The moved surface has the outer structures of the given one. -/
theorem IsOuter.withTube {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hG : γ.IsPreservingIsotopy G)
    (hT : γ.tori = ∅) {T : S.Surface × ℝ → M} (h : IsDecomposingTube γ T)
    (he : ∀ p, T p = G 1 (S.tube p)) {s : γ.Spinc} (hs : S.IsOuter s) :
    (S.withTube T h).IsOuter s := by
  obtain rfl : T = fun p => G 1 (S.tube p) := funext he
  obtain ⟨v, hv, rfl, ν, hν, hνv⟩ := hs
  obtain ⟨μ, ⟨hμc, hμs, hμb⟩, hμ0, hμv, hμA⟩ :=
    S.exists_isPositiveNormal_inward hT hv.1 hv.2.1 hν hνv
  have hSt : IsDecomposingTube γ S.tube := S.isDecomposingTube
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (hSt.2.1.injective e))
      (hSt.1.continuous.comp (continuous_id.prodMk continuous_const))
  set bS := (𝓡∂ 2).boundary S.Surface
  set p₀ : S.Surface → M := fun x => S.tube (x, 0)
  set p₁ : S.Surface → M := fun x => G 1 (p₀ x)
  have hp₀ : Continuous p₀ := hSt.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hp₁ : Continuous p₁ := (G 1).continuous.comp hp₀
  have hGd : ∀ u y, MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (G u) y := fun u y =>
    (G u).mdifferentiable (by simp) y
  have hGbij : ∀ u y, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) y) := fun u y =>
    ((G u).isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp) |>.bijective
  have hGb : ∀ u y, G u y ∈ (𝓡∂ 3).boundary M ↔ y ∈ (𝓡∂ 3).boundary M := fun u y =>
    Set.ext_iff.1 ((G u).preimage_boundary (n := ∞) (by simp)) y
  have hxb : ∀ x ∈ bS, p₀ x ∈ (𝓡∂ 3).boundary M := fun x hx => (hSt.2.2.2.1 (x, 0)).2 hx
  let ν' : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (p₁ x) := fun x =>
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (G 1) (p₀ x) (μ x)
  have hν'c : Continuous fun x => (⟨p₁ x, ν' x⟩ : TangentBundle (𝓡∂ 3) M) :=
    ((G 1).contMDiff.continuous_tangentMap (by simp)).comp hμc
  have hν'ne : ∀ x, ν' x ≠ 0 := fun x h0 =>
    hμ0 x ((hGbij 1 (p₀ x)).1 (h0.trans (map_zero _).symm))
  have hν'pos : IsPositiveNormal (S.withTube _ h) ν' := by
    refine ⟨hν'c, fun x => ?_, fun x hx => ⟨fun ho => ?_, fun hx' ho => ?_, fun i z t ht he' => ?_⟩⟩
    · obtain ⟨a, ha, hax⟩ := hμs x
      refine ⟨a, ha, ?_⟩
      refine (mfderiv_comp_apply (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (M := S.Surface × ℝ) (x, (0 : ℝ))
        (g := G 1) (f := S.tube) (hGd 1 _) ((hSt.1 _).mdifferentiableAt (by simp)) a).trans ?_
      rw [hax]
    · obtain ⟨c, hc, hcw⟩ := exists_pos_apply_zero_mfderiv (G 1) (hxb x hx)
      have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg (p₁ x) _).1 ho).2
      rw [hcw (μ x)] at h1
      exact (hμb x hx).1 ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨hxb x hx, by nlinarith⟩)
    · obtain ⟨c, hc, hcw⟩ := exists_pos_apply_zero_mfderiv (G 1) (hxb x hx)
      have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg (p₁ x) _).1 ho).2
      change (-(show EuclideanSpace ℝ (Fin 3) from ν' x)) 0 < 0 at h1
      rw [PiLp.neg_apply, neg_lt_zero, hcw (μ x)] at h1
      refine (hμb x hx).2.1 ?_ ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨hxb x hx, ?_⟩)
      · exact ⟨hx'.1.imp (hG.mem_rPlus_iff 1 _).1 (hG.mem_rMinus_iff 1 _).1,
          fun h3 => hx'.2 ((hG.mem_annuli_iff 1 _).2 h3)⟩
      · show (-(show EuclideanSpace ℝ (Fin 3) from μ x)) 0 < 0
        rw [PiLp.neg_apply]
        nlinarith
    · change γ.collar i (z, t) = G 1 (p₀ x) at he'
      have hmem : p₀ x ∈ γ.annuli := (hG.mem_annuli_iff 1 _).1 (he' ▸
        (γ.collar_mem_annuli_iff i (z, t)).2 (by rcases ht with rfl | rfl <;> simp))
      obtain ⟨j, ⟨z', t'⟩, ht₀, hj⟩ := mem_iUnion.1 hmem
      have ht' : t' = 1 ∨ t' = -1 := by
        rcases ht with rfl | rfl
        · have h2 : p₀ x ∈ γ.rPlus :=
            (hG.mem_rPlus_iff 1 _).1 (he' ▸ (γ.mem_rPlus_iff i _).2 le_rfl)
          exact Or.inl (le_antisymm ht₀.2 ((γ.mem_rPlus_iff j _).1 (hj.symm ▸ h2)))
        · have h2 : p₀ x ∈ γ.rMinus :=
            (hG.mem_rMinus_iff 1 _).1 (he' ▸ (γ.mem_rMinus_iff i _).2 le_rfl)
          exact Or.inr (le_antisymm ((γ.mem_rMinus_iff j _).1 (hj.symm ▸ h2)) ht₀.1)
      obtain ⟨c, hc⟩ := (hμb x hx).2.2 j z' t' ht' hj
      obtain ⟨r, hr⟩ := hG.mfderiv_edge 1 ht' (i := i) (z := z) (t := t) (he'.trans (by rw [hj]))
      refine ⟨c * r, ?_⟩
      show (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (G 1) (p₀ x) (μ x)) = _
      rw [mul_smul, ← hr, hj]
      show (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 3) (𝓡∂ 3) (G 1) (p₀ x)
        (show EuclideanSpace ℝ (Fin 3) from μ x)) = _
      rw [hc]
      exact map_smul _ c _
  -- the field carried along by the isotopy
  let V : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y := fun u y =>
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) ((G u).symm y) (v ((G u).symm y))
  have hVc : Continuous fun a : ℝ × M => (⟨a.2, V a.1 a.2⟩ : TangentBundle (𝓡∂ 3) M) := by
    have hin : Continuous fun a : ℝ × M => (⟨(a.1, (G a.1).symm a.2),
        ((0, v ((G a.1).symm a.2)) : ℝ × EuclideanSpace ℝ (Fin 3))⟩ :
          TangentBundle (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (ℝ × M)) :=
      (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
        (f := fun a : ℝ × M => ((⟨a.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
          (⟨(G a.1).symm a.2, v ((G a.1).symm a.2)⟩ : TangentBundle (𝓡∂ 3) M)))
        ((Manifold.continuous_tangent_zero continuous_fst).prodMk
          (hv.1.comp hG.contMDiff_symm.continuous))
    refine ((hG.contMDiff.continuous_tangentMap (by simp)).comp hin).congr fun a => ?_
    show (⟨G a.1 ((G a.1).symm a.2), _⟩ : TangentBundle (𝓡∂ 3) M) = _
    have h1 := mfderiv_prod_eq_add_apply (p := (a.1, (G a.1).symm a.2))
      (v := ((0, v ((G a.1).symm a.2)) : ℝ × EuclideanSpace ℝ (Fin 3)))
      ((hG.contMDiff _).mdifferentiableAt (by simp))
    rw [(G a.1).apply_symm_apply]
    refine congrArg (Bundle.TotalSpace.mk a.2) (h1.trans ?_)
    erw [map_zero, zero_add]
  have hVne : ∀ u y, V u y ≠ 0 := fun u y h0 =>
    hv.2.1 _ ((hGbij u _).1 (h0.trans (map_zero _).symm))
  have hV0 : ∀ y, V 0 y = v y := by
    intro y
    have hid : (G 0 : M → M) = id := funext hG.zero
    have hy : (G 0).symm y = y := (G 0).injective ((G 0).apply_symm_apply y |>.trans (hG.zero y).symm)
    show (mfderiv (𝓡∂ 3) (𝓡∂ 3) (G 0) ((G 0).symm y)) (v ((G 0).symm y)) = v y
    rw [hid]
    erw [mfderiv_id]
    rw [hy]
    rfl
  -- over the boundary the moved normal is never opposite to a carried field
  have hbdry : ∀ u, ∀ x ∈ bS, ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) • ν' x + r • V u (p₁ x) ≠ 0 := by
    intro u x hx r hr
    set y := p₁ x with hy
    set y' := (G u).symm y
    have hyb : y ∈ (𝓡∂ 3).boundary M := (hGb 1 _).2 (hxb x hx)
    have hy'y : G u y' = y := (G u).apply_symm_apply y
    have hy'b : y' ∈ (𝓡∂ 3).boundary M := (hGb u y').1 (hy'y ▸ hyb)
    have hplus : p₀ x ∈ γ.rPlus ↔ y' ∈ γ.rPlus := by
      rw [← hG.mem_rPlus_iff u y', hy'y, hy, hG.mem_rPlus_iff]
    have hminus : p₀ x ∈ γ.rMinus ↔ y' ∈ γ.rMinus := by
      rw [← hG.mem_rMinus_iff u y', hy'y, hy, hG.mem_rMinus_iff]
    have hann : p₀ x ∈ γ.annuli ↔ y' ∈ γ.annuli := by
      rw [← hG.mem_annuli_iff u y', hy'y, hy, hG.mem_annuli_iff]
    obtain ⟨c₁, hc₁, hd₁⟩ := exists_pos_apply_zero_mfderiv (G 1) (hxb x hx)
    obtain ⟨c₂, hc₂, hd₂⟩ := exists_pos_apply_zero_mfderiv (G u) hy'b
    set D₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (G 1) (p₀ x)
    set D₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (G u) y'
    set b : EuclideanSpace ℝ (Fin 3) := μ x
    set a : EuclideanSpace ℝ (Fin 3) := v y'
    change (1 - r) • D₁ b + r • D₂ a ≠ 0
    rcases hr.1.eq_or_lt with rfl | hr0
    · rw [sub_zero, one_smul, zero_smul, add_zero]
      exact hν'ne x
    rcases hr.2.eq_or_lt with rfl | hr1
    · rw [sub_self, zero_smul, zero_add, one_smul]
      exact hVne u y
    intro h0
    have hcoord : (1 - r) * (c₁ * b 0) + r * (c₂ * a 0) = 0 := by
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
      rw [show (D₁ b) 0 = c₁ * b 0 from hd₁ b, show (D₂ a) 0 = c₂ * a 0 from hd₂ a] at h1
      exact h1
    by_cases hA : p₀ x ∈ γ.annuli
    · obtain ⟨i, ⟨z, t⟩, ht, hi⟩ := mem_iUnion.1 (hann.1 hA)
      obtain ⟨cc, hcc0, hcc⟩ := (hv.2.2.1 y').2.2 i z t ht hi
      by_cases hR : p₀ x ∈ γ.surfaceR
      · -- at an edge the normal runs along it and the field across it
        obtain ⟨j, ⟨z', t'⟩, ht₀, hj⟩ := mem_iUnion.1 hA
        have ht' : t' = 1 ∨ t' = -1 := by
          rcases hR with h2 | h2
          · exact Or.inl (le_antisymm ht₀.2 ((γ.mem_rPlus_iff j _).1 (hj.symm ▸ h2)))
          · exact Or.inr (le_antisymm ((γ.mem_rMinus_iff j _).1 (hj.symm ▸ h2)) ht₀.1)
        have htt : t = 1 ∨ t = -1 := by
          rcases hR with h2 | h2
          · exact Or.inl (le_antisymm ht.2 ((γ.mem_rPlus_iff i _).1 (hi.symm ▸ hplus.1 h2)))
          · exact Or.inr (le_antisymm ((γ.mem_rMinus_iff i _).1 (hi.symm ▸ hminus.1 h2)) ht.1)
        obtain ⟨c, hc⟩ := (hμb x hx).2.2 j z' t' ht' hj
        obtain ⟨k, ⟨w, τ⟩, -, hk⟩ := mem_iUnion.1 ((hG.mem_annuli_iff 1 _).2 hA)
        obtain ⟨r₁, hr₁⟩ := hG.mfderiv_edge 1 ht' (i := k) (z := w) (t := τ)
          (hk.trans (by rw [hj]))
        obtain ⟨r₂, hr₂⟩ := hG.mfderiv_edge u htt (i := k) (z := w) (t := τ)
          (hk.trans (by rw [hi, hy'y]))
        set hor : EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)
        set H : EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar k (w * Circle.exp s, τ)) 0 (1 : ℝ)
        rw [hj] at hr₁
        rw [hi] at hr₂
        have hb' : D₁ b = (c * r₁) • H := by
          rw [show b = _ from hc, map_smul, mul_smul]
          exact congrArg (c • ·) hr₁
        have hh : D₂ hor = r₂ • H := hr₂
        have hr₂0 : r₂ ≠ 0 := fun h3 => γ.mfderiv_collar_horizontal_ne_zero i z t <| by
          refine (hGbij u y').1 (Eq.trans ?_ (map_zero _).symm)
          show D₂ hor = 0
          rw [hh, h3, zero_smul]
        have ha : D₂ a = D₂ ((-(1 - r) * (c * r₁) / r / r₂) • hor) := by
          rw [map_smul, hh, smul_smul, div_mul_cancel₀ _ hr₂0]
          rw [hb', smul_smul] at h0
          have := congrArg (r⁻¹ • ·) (eq_neg_of_add_eq_zero_right h0)
          simp only [smul_neg, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at this
          rw [this, ← neg_smul]
          congr 1
          field_simp
        have ha' := (hGbij u y').1 ha
        set vert : EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ) with hvert
        have hcc' : a = cc • vert := hcc
        have h5 : vert = (cc⁻¹ * (-(1 - r) * (c * r₁) / r / r₂)) • hor := by
          rw [mul_smul, ← ha', hcc', smul_smul, inv_mul_cancel₀ hcc0.ne', one_smul]
        exact γ.mfderiv_collar_vertical_ne_smul i z t _ h5
      · have hb : 0 < b 0 := hμA x hx hR
        have ha : a 0 = 0 := by
          rw [show a = _ from hcc, PiLp.smul_apply, smul_eq_mul]
          refine mul_eq_zero_of_right _ ?_
          have hcv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
            (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
          exact Manifold.mfderiv_apply_zero_eq_zero ((hcv t).mdifferentiableAt (by simp))
            BoundarylessManifold.isInteriorPoint (γ.collar_subset i (mem_range_self _)) _
        rw [ha] at hcoord
        nlinarith [mul_pos hc₁ hb]
    · have hR : p₀ x ∈ γ.surfaceR :=
        (γ.mem_rPlus_or_rMinus_or_annuli hT (hxb x hx)).resolve_right hA
      have hb : b 0 = 0 := by
        refine le_antisymm (not_lt.1 fun h6 => (hμb x hx).2.1 ⟨hR, hA⟩
          ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hxb x hx, ?_⟩))
          (not_lt.1 fun h6 => (hμb x hx).1
            ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hxb x hx, h6⟩))
        show (-b) 0 < 0
        rw [PiLp.neg_apply]
        linarith
      rw [hb] at hcoord
      rcases hR with h2 | h2
      · have ha : a 0 < 0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1
          ((hv.2.2.1 y').1 ⟨hplus.1 h2, fun h3 => hA (hann.2 h3)⟩)).2
        nlinarith [mul_pos hc₂ (neg_pos.2 ha)]
      · have ha : (-a) 0 < 0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1
          ((hv.2.2.1 y').2.1 ⟨hminus.1 h2, fun h3 => hA (hann.2 h3)⟩)).2
        rw [PiLp.neg_apply] at ha
        nlinarith [mul_pos hc₂ (neg_lt_zero.1 ha)]
  -- switch the isotopy off towards the boundary
  have hQ : Continuous fun z : ℝ × ℝ × S.Surface =>
      (⟨p₁ z.2.2, (1 - z.2.1) • ν' z.2.2 + z.2.1 • V (1 - z.1) (p₁ z.2.2)⟩ :
        TangentBundle (𝓡∂ 3) M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × ℝ × S.Surface => p₁ z.2.2)
      (hν'c.comp (continuous_snd.comp continuous_snd))
      (hVc.comp (f := fun z : ℝ × ℝ × S.Surface => (1 - z.1, p₁ z.2.2)) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have hQ0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, (1 - r) • ν' x + r • V (1 - 0) (p₁ x) ≠ 0 := by
    intro r hr x h0
    rw [sub_zero] at h0
    refine hμv x r hr ((hGbij 1 (p₀ x)).1 ?_)
    erw [map_add, map_smul, map_smul, map_zero]
    let F : M → EuclideanSpace ℝ (Fin 3) := fun q => mfderiv (𝓡∂ 3) (𝓡∂ 3) (G 1) q (v q)
    have hF : F ((G 1).symm (p₁ x)) = F (p₀ x) := congrArg F ((G 1).symm_apply_apply _)
    change (1 - r) • (show EuclideanSpace ℝ (Fin 3) from ν' x) + r • F ((G 1).symm (p₁ x)) = 0 at h0
    rw [hF] at h0
    exact h0
  obtain ⟨ρ, hρ, hρI, hρ1, hρne⟩ := Manifold.exists_cutoff_tangent_ne_zero
    (A := bS) (Q := fun r' r x => (1 - r) • ν' x + r • V (1 - r') (p₁ x))
    ((𝓡∂ 2).isClosed_boundary (M := S.Surface) (n := ∞) (by simp)) hQ hQ0 fun r' _ r hr x hx => hbdry (1 - r') x hx r hr
  have hp₁c : IsClosedEmbedding p₁ :=
    hp₁.isClosedEmbedding fun a b e => congrArg Prod.fst (hSt.2.1.injective ((G 1).injective e))
  let f : M → ℝ := extend p₁ (fun x => 1 - ρ x) 0
  have hf : ∀ x, f (p₁ x) = 1 - ρ x := hp₁c.injective.extend_apply _ _
  have hfb : ∀ q ∈ (𝓡∂ 3).boundary M, f q = 0 := fun q hq => by
    by_cases hr : ∃ x, p₁ x = q
    · obtain ⟨x, rfl⟩ := hr
      rw [hf, hρ1 x ((hSt.2.2.2.1 (x, 0)).1 ((hGb 1 _).1 hq)), sub_self]
    · exact extend_apply' _ _ _ hr
  have hfc : ContinuousOn f (range p₁ ∪ (𝓡∂ 3).boundary M) := by
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hfb) hp₁c.isClosed_range
      ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (((continuous_const (y := (1 : ℝ))).sub hρ).comp hp₁c.isEmbedding.toHomeomorph.symm.continuous).congr ?_
    rintro ⟨_, x, rfl⟩
    have e : hp₁c.isEmbedding.toHomeomorph.symm ⟨p₁ x, mem_range_self x⟩ = x :=
      hp₁c.isEmbedding.toHomeomorph.symm_apply_apply x
    exact (congrArg (fun w => 1 - ρ w) e).trans (hf x).symm
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (hp₁c.isClosed_range.union ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp))) ⟨_, hfc.domRestrict⟩
  have hgf : ∀ q ∈ range p₁ ∪ (𝓡∂ 3).boundary M, g q = f q := fun q hq => by
    simpa using DFunLike.congr_fun hg ⟨q, hq⟩
  let v' : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => V (g q) q
  have hvb : ∀ t : ℝ, ∀ q, γ.IsBoundaryVector q (V (t * g q) q) := fun t q => by
    by_cases hq : q ∈ (𝓡∂ 3).boundary M
    · rw [hgf q (Or.inr hq), hfb q hq, mul_zero, hV0]
      exact hv.2.2.1 q
    · refine ⟨fun h1 => absurd ?_ hq, fun h1 => absurd ?_ hq, fun i z t' _ e =>
        absurd (e ▸ γ.collar_subset i (mem_range_self _)) hq⟩
      · exact γ.boundary_eq ▸ Or.inl (Or.inl (Or.inl h1.1))
      · exact γ.boundary_eq ▸ Or.inl (Or.inl (Or.inr h1.1))
  have hv' : γ.IsBoundaryCompatible v' :=
    ⟨hVc.comp (f := fun q => (g q, q)) (by fun_prop), fun q => hVne _ q,
      fun q => by simpa using hvb 1 q, hT⟩
  refine ⟨v', hv', (Spinc.mk_eq_mk_iff hv' hv).2 fun q _ =>
    ⟨fun t y => V ((1 - t) * g y) y,
      (hVc.comp (f := fun a : ℝ × M => ((1 - a.1) * g a.2, a.2)) (by fun_prop)).continuousOn,
      fun t _ y _ => ⟨hVne _ y, hvb _ y⟩, fun y _ => ⟨by simp [v'], by simp [hV0]⟩⟩,
    ν', hν'pos, fun x => ?_⟩
  refine (not_isPositiveMultiple_neg_iff (hVne _ _) (hν'ne x)).2 fun r hr => ?_
  show (1 - r) • ν' x + r • V (g (p₁ x)) (p₁ x) ≠ 0
  rw [hgf _ (Or.inl (mem_range_self x))]
  erw [hf x]
  exact hρne r hr x

/-- Moving a surface by a preserving isotopy does not change its outer structures. -/
theorem isOuter_withTube_iff {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hG : γ.IsPreservingIsotopy G)
    (hT : γ.tori = ∅) {T : S.Surface × ℝ → M} (h : IsDecomposingTube γ T)
    (he : ∀ p, T p = G 1 (S.tube p)) {s : γ.Spinc} :
    (S.withTube T h).IsOuter s ↔ S.IsOuter s :=
  ⟨fun hs => IsOuter.withTube (S.withTube T h) hG.symm hT S.isDecomposingTube
    (fun p => by
      show S.tube p = (G 1).symm (T p)
      exact ((congrArg (G 1).symm (he p)).trans ((G 1).symm_apply_apply _)).symm) hs,
    fun hs => IsOuter.withTube S hG hT h he hs⟩

end DecomposingSurface

end Sutured
