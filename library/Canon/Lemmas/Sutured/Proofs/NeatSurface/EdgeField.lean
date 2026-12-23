/-
Vector fields along the annuli of a sutured manifold, whose flows keep the parts of the boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.CircleMorse.Turn
import Canon.Lemmas.Manifold.BoundaryFieldExtension
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.FlowTube
import Canon.Lemmas.Sutured.BoundaryHeight

/-!
# Fields along the edges of the annuli

A smooth vector field on a sutured manifold turns the annuli.  The flow of a field that is tangent
to the boundary and, on the edges of the annuli, a multiple of this field keeps `R₊`, `R₋` and the
annuli.

## Main definitions

* `Sutured.SuturedManifold.IsEdgeField γ V u`: the field `V` turns the edges with speed `u`.

## Main results

* `Sutured.SuturedManifold.exists_isEdgeField_one`: a field that turns the edges with speed one.
* `Sutured.SuturedManifold.IsEdgeField.flow_mem_iff`: flows along the edges keep the parts of the
  boundary.
-/

open Set Function Filter Topology
open ComplementaryLemmas.CircleMorse (turn contMDiff_turn)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The field `V` is smooth, tangent to the boundary and turns the edges of the annuli with speed
`u`. -/
structure IsEdgeField (V : ∀ x : M, TangentSpace (𝓡∂ 3) x) (u : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 3) M)
  contMDiff_speed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u
  apply_zero : ∀ x ∈ (𝓡∂ 3).boundary M, @id (EuclideanSpace ℝ (Fin 3)) (V x) 0 = 0
  eq_smul : ∀ i z a, a = -1 ∨ a = 1 → V (γ.collar i (z, a)) = u (γ.collar i (z, a)) •
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, a)
      ((turn z, 0) : EuclideanSpace ℝ (Fin 1) × ℝ)

/-- **A vector field that turns the annuli.** -/
theorem exists_isEdgeField_one : ∃ τ, γ.IsEdgeField τ fun _ => 1 := by
  let V : ∀ q : Circle × ℝ, TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) q := fun q =>
    Profile.band q.2 • (show EuclideanSpace ℝ (Fin 1) × ℝ from (turn q.1, 0))
  have hV : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞
      fun q => (⟨q, V q⟩ : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) := by
    have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1).tangent ∞
        fun q : Circle × ℝ => (⟨q.1, turn q.1⟩ : TangentBundle (𝓡 1) Circle) :=
      contMDiff_turn.comp contMDiff_fst
    have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ).tangent ∞
        fun q : Circle × ℝ => (⟨q.2, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_snd
    exact (Profile.contDiff_band.contMDiff.comp contMDiff_snd).smul_section
      (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk h2))
  let K : Set (Circle × ℝ) := univ ×ˢ Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hV0 : ∀ q ∉ K, V q = 0 := by
    intro q hq
    have hb : Profile.band q.2 = 0 := Profile.band_of_le_abs (by
      by_contra h
      obtain ⟨h0, h1⟩ := abs_lt.1 (not_le.1 h)
      exact hq ⟨mem_univ _, by linarith, by linarith⟩)
    simp only [V, hb, zero_smul]
    rfl
  let τ : ∀ y : (𝓡∂ 3).boundary M, TangentSpace (𝓡 2) y := fun y =>
    ∑ i, Manifold.pushFieldZero (γ.collarToBoundary i) V y
  have hτi : ∀ i q, τ (γ.collarToBoundary i q) =
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) (γ.collarToBoundary i) q (V q) := fun i q => by
    show ∑ j, _ = _
    rw [Finset.sum_eq_single i (fun j _ hj => Manifold.pushFieldZero_of_notMem_range V
      (by rintro ⟨q', hq'⟩; exact hj (γ.eq_of_collarToBoundary_eq hq').1)) (by simp),
      Manifold.pushFieldZero_apply (γ.injective_collarToBoundary i)]
  have hτ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      fun y => (⟨y, τ y⟩ : TangentBundle (𝓡 2) ((𝓡∂ 3).boundary M)) :=
    ContMDiff.sum_section fun i _ => Manifold.contMDiff_pushFieldZero
      (γ.isLocalDiffeomorph_collarToBoundary i) (γ.injective_collarToBoundary i) hV hK hV0
  obtain ⟨W, hW, hWτ⟩ := Manifold.exists_field_boundary_extension (m := 2) (M := M) τ hτ
  refine ⟨W, hW, contMDiff_const, fun x hx => ?_, fun i z t ht => ?_⟩
  · rw [show W x = _ from hWτ ⟨x, hx⟩]
    exact Manifold.mfderiv_apply_zero_eq_zero
      ((contMDiff_boundary_subtypeVal (⟨x, hx⟩ : (𝓡∂ 3).boundary M)).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint hx _
  · replace ht : |t| ≤ 1 := by rcases ht with rfl | rfl <;> simp
    rw [← γ.mfderiv_collarToBoundary i (z, t), one_smul]
    refine (hWτ (γ.collarToBoundary i (z, t))).trans ?_
    rw [hτi]
    have hV1 : V (z, t) = ((turn z, 0) : EuclideanSpace ℝ (Fin 1) × ℝ) := by
      simp only [V, Profile.band_of_abs_le ht, one_smul]
      rfl
    rw [hV1]
    rfl

/-- Off the edges of the annuli the boundary is the disjoint union of `R₊`, `R₋`, the annuli and the
tori, so a path that avoids the edges stays in one of them. -/
theorem mem_iff_of_forall_notMem_edges {c : ℝ → M} (hc : Continuous c)
    (hb : ∀ t, c t ∈ (𝓡∂ 3).boundary M) (he : ∀ t, c t ∉ γ.edges) (t : ℝ) :
    (c t ∈ γ.rPlus ↔ c 0 ∈ γ.rPlus) ∧ (c t ∈ γ.rMinus ↔ c 0 ∈ γ.rMinus) ∧
      (c t ∈ γ.annuli ↔ c 0 ∈ γ.annuli) := by
  have key : ∀ X Y : Set M, IsClosed X → IsClosed Y → (∀ s, c s ∈ X ∪ Y) →
      (∀ s, c s ∈ X → c s ∉ Y) → (c t ∈ X ↔ c 0 ∈ X) := fun X Y hX hY h1 h2 => by
    have h3 : c ⁻¹' X = (c ⁻¹' Y)ᶜ := Set.ext fun s => ⟨h2 s, fun h => (h1 s).resolve_right h⟩
    rcases isClopen_iff.1 ⟨hX.preimage hc, h3 ▸ (hY.preimage hc).isOpen_compl⟩ with h | h
    · exact iff_of_false (fun hs => h.le hs) fun hs => h.le hs
    · exact iff_of_true (h.ge (mem_univ t)) (h.ge (mem_univ 0))
  have hA : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i => by
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
  have h4 : ∀ s, c s ∈ γ.rPlus ∪ γ.rMinus ∪ γ.tori ∪ γ.annuli := fun s =>
    (γ.boundary_eq.subset (hb s)).imp_right fun h => by
      obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, p, ⟨hp.1.le, hp.2.le⟩, h⟩
  have hpA : ∀ s, c s ∈ γ.rPlus → c s ∉ γ.annuli := fun s h h' => by
    obtain ⟨i, ⟨z, a⟩, hp, h'⟩ := mem_iUnion.1 h'
    obtain rfl : a = 1 := le_antisymm hp.2 ((γ.mem_rPlus_iff i _).1 (h' ▸ h))
    exact he s ⟨i, z, .inr h'.symm⟩
  have hmA : ∀ s, c s ∈ γ.rMinus → c s ∉ γ.annuli := fun s h h' => by
    obtain ⟨i, ⟨z, a⟩, hp, h'⟩ := mem_iUnion.1 h'
    obtain rfl : a = -1 := le_antisymm ((γ.mem_rMinus_iff i _).1 (h' ▸ h)) hp.1
    exact he s ⟨i, z, .inl h'.symm⟩
  have htA : ∀ s, c s ∈ γ.tori → c s ∉ γ.annuli := fun s h h' => by
    obtain ⟨i, p, -, h'⟩ := mem_iUnion.1 h'
    exact disjoint_left.1 (γ.disjoint_tori_collar i) h ⟨p, h'⟩
  have hpm : ∀ s, c s ∈ γ.rPlus → c s ∉ γ.rMinus := fun s h =>
    disjoint_left.1 γ.disjoint_rPlus_rMinus h
  have htR : ∀ s, c s ∈ γ.tori → c s ∉ γ.rPlus ∪ γ.rMinus := fun s h =>
    disjoint_left.1 γ.disjoint_tori h
  refine ⟨key _ (γ.rMinus ∪ γ.tori ∪ γ.annuli) γ.isClosed_rPlus
      ((γ.isClosed_rMinus.union γ.isClosed_tori).union hA) (fun s => ?_) fun s => ?_,
    key _ (γ.rPlus ∪ γ.tori ∪ γ.annuli) γ.isClosed_rMinus
      ((γ.isClosed_rPlus.union γ.isClosed_tori).union hA) (fun s => ?_) fun s => ?_,
    key _ (γ.rPlus ∪ γ.rMinus ∪ γ.tori) hA
      ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union γ.isClosed_tori) (fun s => ?_) fun s => ?_⟩
  all_goals
    have h1 := h4 s
    have h2 := hpA s
    have h3 := hmA s
    have h4 := htA s
    have h5 := hpm s
    have h6 := htR s
    simp only [mem_union] at h1 h6 ⊢
    tauto

variable {γ} {V : ∀ x : M, TangentSpace (𝓡∂ 3) x} {u : M → ℝ} (hV : γ.IsEdgeField V u)
  {Θ : ℝ → M → M} (hΘ0 : ∀ x, Θ 0 x = x) (hΘV : ∀ x, IsMIntegralCurve (fun t => Θ t x) V)

include hV hΘ0 hΘV

/-- The flow of a field that turns an edge of an annulus keeps the edge. -/
theorem IsEdgeField.exists_flow_collar_eq (i : Fin γ.numAnnuli) {a : ℝ} (ha : a = -1 ∨ a = 1)
    (t : ℝ) (z : Circle) : ∃ z', Θ t (γ.collar i (z, a)) = γ.collar i (z', a) := by
  let F : ∀ z : Circle, TangentSpace (𝓡 1) z := fun z => u (γ.collar i (z, a)) • turn z
  have hF : ContMDiff (𝓡 1) (𝓡 1).tangent ∞ fun z => (⟨z, F z⟩ : TangentBundle (𝓡 1) Circle) :=
    (hV.contMDiff_speed.comp ((γ.collar i).contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const))).smul_section contMDiff_turn
  obtain ⟨Φ, -, hΦ0, hΦ, -⟩ := Manifold.exists_contMDiff_flow hF isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have hσ : IsMIntegralCurve (fun s => γ.collar i (Φ s z, a)) V := fun s => by
    refine ((((γ.collar i).contMDiff (Φ s z, a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hΦ z s).prodMk (hasMFDerivAt_const a s))).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    let D : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (Φ s z, a)
    let T : EuclideanSpace ℝ (Fin 1) := turn (Φ s z)
    let v : EuclideanSpace ℝ (Fin 3) := V (γ.collar i (Φ s z, a))
    have hD : D (u (γ.collar i (Φ s z, a)) • (T, 0)) = v := (D.map_smul _ _).trans
      (hV.eq_smul i _ a ha).symm
    rw [Prod.smul_mk, smul_zero] at hD
    show D ((1 : ℝ) • u (γ.collar i (Φ s z, a)) • T, 0) = (1 : ℝ) • v
    rw [one_smul, one_smul, hD]
  have h1 := Manifold.eqOn_Ioo_of_isMIntegralCurveOn (hV.contMDiff.of_le (by simp))
    (t₀ := 0) (a := -|t| - 1) (b := |t| + 1) ⟨by linarith [abs_nonneg t], by positivity⟩
    ((hΘV (γ.collar i (z, a))).isMIntegralCurveOn _) (hσ.isMIntegralCurveOn _)
    (by simp only [hΘ0, hΦ0])
  exact ⟨Φ t z, h1 ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩⟩

/-- **Flows along the edges keep the parts of the boundary.** -/
theorem IsEdgeField.flow_mem_iff
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) (t : ℝ) :
    (Θ t x ∈ γ.rPlus ↔ x ∈ γ.rPlus) ∧ (Θ t x ∈ γ.rMinus ↔ x ∈ γ.rMinus) ∧
      (Θ t x ∈ γ.annuli ↔ x ∈ γ.annuli) := by
  have he : ∀ {y}, y ∈ γ.edges → ∀ s, ∃ i z z' a, (a = -1 ∨ a = 1) ∧ y = γ.collar i (z, a) ∧
      Θ s y = γ.collar i (z', a) := by
    rintro y ⟨i, z, rfl | rfl⟩ s
    · obtain ⟨z', h'⟩ := hV.exists_flow_collar_eq hΘ0 hΘV i (.inl rfl) s z
      exact ⟨i, z, z', _, .inl rfl, rfl, h'⟩
    · obtain ⟨z', h'⟩ := hV.exists_flow_collar_eq hΘ0 hΘV i (.inr rfl) s z
      exact ⟨i, z, z', _, .inr rfl, rfl, h'⟩
  by_cases hxe : x ∈ γ.edges
  · obtain ⟨i, z, z', a, ha, rfl, h'⟩ := he hxe t
    have hA : ∀ w, γ.collar i (w, a) ∈ γ.annuli := fun w =>
      mem_iUnion.2 ⟨i, (w, a), by rcases ha with rfl | rfl <;> norm_num, rfl⟩
    simp only [h', γ.mem_rPlus_iff, γ.mem_rMinus_iff, hA, and_self]
  · have h1 := γ.mem_iff_of_forall_notMem_edges (c := fun s => Θ s x)
      (hΘ.continuous.comp (continuous_id.prodMk continuous_const)) (fun s => ?_) (fun s hs => ?_) t
    · simpa only [hΘ0] using h1
    · exact (IsLocalDiffeomorph.preimage_boundary (by simp)
        (Manifold.isLocalDiffeomorph_flow hΘ hΘ0 hΘa s)).superset hx
    · obtain ⟨i, z, z', a, ha, -, h'⟩ := he hs (-s)
      rw [← hΘa, neg_add_cancel, hΘ0] at h'
      rcases ha with rfl | rfl
      exacts [hxe ⟨i, z', .inl h'⟩, hxe ⟨i, z', .inr h'⟩]

end Sutured.SuturedManifold
