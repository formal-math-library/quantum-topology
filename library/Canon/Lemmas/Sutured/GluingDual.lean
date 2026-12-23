/-
The functions to the circle that belong to a closure of a sutured manifold.
-/
import Canon.Lemmas.Links5.SuturedClosure.DualMap
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Sutured.Gluing
import Mathlib.Topology.TietzeExtension

/-!
# The dual functions of a closure

The surface of a closure has two sides: what is near `R₊` and what is near `R₋`.  So it is a regular
fibre of a function to the circle that increases in the direction that leaves `M` through `R₊`, and
if there are sutures then two such functions differ by an angle that vanishes on the surface.

## Main results

* `Sutured.SuturedManifold.Gluing.exists_isFibre`: the function exists.
* `Sutured.SuturedManifold.Gluing.IsFibre.exists_angle`: two of them differ by an angle.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Links5.SuturedClosure InstantonFloer.Admissible

noncomputable section

namespace Links5.SuturedClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] [BoundarylessManifold I Y] {R V W : Set Y} {f : Y → ℝ} {y : Y}

/-- A function with non-zero differential that vanishes exactly on a two-sided hypersurface has
different signs on its two sides. -/
theorem IsTwoSided.eventually_sign (h : IsTwoSided I R V W) (hy : y ∈ R)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y) (h0 : mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0)
    (hR : ∀ᶠ z in 𝓝 y, f z = 0 ↔ z ∈ R) :
    (∀ᶠ z in 𝓝 y, (z ∈ V → f z < 0) ∧ (z ∈ W → 0 < f z)) ∨
      ∀ᶠ z in 𝓝 y, (z ∈ V → 0 < f z) ∧ (z ∈ W → f z < 0) := by
  have hfy := hR.self_of_nhds.2 hy
  have hcol : ∀ᶠ z in 𝓝 y, f z ≠ 0 → z ∈ V ∪ W := by
    filter_upwards [hR, h.eventually_mem y hy] with z h1 h2 h3
    exact h2.resolve_left fun h4 => h3 (h1.2 h4)
  have h0' : mfderiv I 𝓘(ℝ, ℝ) (fun z => -f z) y ≠ 0 := fun h1 => h0 <|
    neg_eq_zero.1 ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv.symm.trans h1)
  have hclosure : ∀ {A B : Set Y}, Disjoint A B → y ∈ closure B → (∀ z ∈ R, z ∉ B) →
      (∀ᶠ z in 𝓝 y, 0 < f z → z ∈ A) → ¬ ∀ᶠ z in 𝓝 y, 0 < -f z → z ∈ A :=
    fun {A B} hAB hyB hRB h1 h2 => by
      obtain ⟨z, hzB, h3, h4, h5⟩ :=
        ((mem_closure_iff_frequently.1 hyB).and_eventually (h1.and (h2.and hR))).exists
      rcases lt_trichotomy (f z) 0 with h6 | h6 | h6
      · exact hAB.le_bot ⟨h4 (neg_pos.2 h6), hzB⟩
      · exact hRB z (h5.1 h6) hzB
      · exact hAB.le_bot ⟨h3 h6, hzB⟩
  have hsign : ∀ {A B : Set Y}, Disjoint A B → (∀ z ∈ R, z ∉ A ∧ z ∉ B) →
      (∀ᶠ z in 𝓝 y, 0 < f z → z ∈ A) → (∀ᶠ z in 𝓝 y, 0 < -f z → z ∈ B) →
      ∀ᶠ z in 𝓝 y, (z ∈ A → 0 < f z) ∧ (z ∈ B → f z < 0) := fun {A B} hAB hRA h1 h2 => by
    filter_upwards [h1, h2, hR] with z h3 h4 h5
    refine ⟨fun hz => (lt_trichotomy (f z) 0).elim (fun h6 => ?_) fun h6 => h6.resolve_left
      fun h7 => (hRA z (h5.1 h7)).1 hz, fun hz => (lt_trichotomy (f z) 0).resolve_right ?_⟩
    · exact absurd ⟨hz, h4 (neg_pos.2 h6)⟩ (hAB.le_bot ·)
    · rintro (h6 | h6)
      exacts [(hRA z (h5.1 h6)).2 hz, hAB.le_bot ⟨h3 h6, hz⟩]
  rcases eventually_mem_or_eventually_mem h.isOpen_left h.isOpen_right h.disjoint hf h0 hfy
    (hcol.mono fun z hz h1 => hz h1.ne') with h1 | h1 <;>
  rcases eventually_mem_or_eventually_mem (f := fun z => -f z) h.isOpen_left h.isOpen_right
    h.disjoint hf.neg h0' (neg_eq_zero.2 hfy) (hcol.mono fun z hz h1 => hz (neg_pos.1 h1).ne)
    with h2 | h2
  · exact absurd h2
      (hclosure h.disjoint (h.subset_closure hy).2 (fun z => h.notMem_right) h1)
  · exact .inr (hsign h.disjoint (fun z hz => ⟨h.notMem_left hz, h.notMem_right hz⟩) h1 h2)
  · exact .inl ((hsign h.disjoint.symm (fun z hz => ⟨h.notMem_right hz, h.notMem_left hz⟩) h1 h2)
      |>.mono fun z hz => hz.symm)
  · exact absurd h2
      (hclosure h.disjoint.symm (h.subset_closure hy).1 (fun z => h.notMem_left) h1)

end Links5.SuturedClosure

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Points of two collars that agree have one height. -/
theorem snd_eq_of_collar_eq (γ : SuturedManifold o) {i j : Fin γ.numAnnuli} {p q : Circle × ℝ}
    (h : γ.collar i p = γ.collar j q) : p.2 = q.2 := by
  obtain rfl : i = j := by
    by_contra hne
    exact (γ.collar_disjoint hne).ne_of_mem (mem_range_self p) (mem_range_self q) h
  exact congrArg Prod.snd ((γ.collar_isEmbedding i).injective h)

/-- A function on the manifold that is the coordinate across the annuli there and `±1` on `R±`. -/
theorem exists_height (γ : SuturedManifold o) : ∃ τ : C(M, ℝ), (∀ x ∈ γ.rPlus, τ x = 1) ∧
    (∀ x ∈ γ.rMinus, τ x = -1) ∧ ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, τ (γ.collar i (z, t)) = t := by
  classical
  set K : Fin γ.numAnnuli → Set M := fun i => γ.collar i '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have hK : ∀ i, IsClosed (K i) := fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed
  let h : M → ℝ := fun x => if x ∈ γ.rPlus then 1 else if x ∈ γ.rMinus then -1 else
    if hx : ∃ i p, γ.collar i p = x then hx.choose_spec.choose.2 else 0
  have hP : ∀ x ∈ γ.rPlus, h x = 1 := fun x hx => if_pos hx
  have hM : ∀ x ∈ γ.rMinus, h x = -1 := fun x hx =>
    (if_neg fun hx' => disjoint_left.1 γ.disjoint_rPlus_rMinus hx' hx).trans (if_pos hx)
  have hc : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, h (γ.collar i (z, t)) = t := by
    intro i z t ht
    by_cases h1 : γ.collar i (z, t) ∈ γ.rPlus
    · rw [hP _ h1]
      exact le_antisymm ((γ.mem_rPlus_iff i (z, t)).1 h1) ht.2
    by_cases h2 : γ.collar i (z, t) ∈ γ.rMinus
    · rw [hM _ h2]
      exact le_antisymm ht.1 ((γ.mem_rMinus_iff i (z, t)).1 h2)
    have hx : ∃ j p, γ.collar j p = γ.collar i (z, t) := ⟨i, _, rfl⟩
    have h3 : h (γ.collar i (z, t)) = hx.choose_spec.choose.2 :=
      (if_neg h1).trans ((if_neg h2).trans (dif_pos hx))
    rw [h3, γ.snd_eq_of_collar_eq hx.choose_spec.choose_spec]
  have hcont : ContinuousOn h (γ.rPlus ∪ γ.rMinus ∪ ⋃ i, K i) := by
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed
      (continuousOn_const.congr hP) (continuousOn_const.congr hM) γ.isClosed_rPlus
        γ.isClosed_rMinus) ((locallyFinite_of_finite K).continuousOn_iUnion hK fun i => ?_)
      (γ.isClosed_rPlus.union γ.isClosed_rMinus) (isClosed_iUnion_of_finite hK)
    exact (γ.collar_isEmbedding i).isInducing.continuousOn_image_iff.2
      (continuous_snd.continuousOn.congr fun p hp => hc i p.1 p.2 hp.2)
  obtain ⟨τ, hτ⟩ := ContinuousMap.exists_restrict_eq
    ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union (isClosed_iUnion_of_finite hK))
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hcont⟩
  have hτ' : ∀ x ∈ γ.rPlus ∪ γ.rMinus ∪ ⋃ i, K i, τ x = h x := fun x hx =>
    DFunLike.congr_fun hτ ⟨x, hx⟩
  exact ⟨τ, fun x hx => (hτ' x (.inl (.inl hx))).trans (hP x hx),
    fun x hx => (hτ' x (.inl (.inr hx))).trans (hM x hx), fun i z t ht =>
      (hτ' _ (.inr (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, ht⟩, rfl⟩))).trans (hc i z t ht)⟩

/-- The corners are closed. -/
theorem isClosed_corners (γ : SuturedManifold o) : IsClosed γ.corners :=
  isClosed_iUnion_of_finite fun i => by
    have h : {p : Circle × ℝ | p.2 = 1 ∨ p.2 = -1} = univ ×ˢ {1, -1} := by
      ext p
      simp
    rw [h]
    exact ((isCompact_univ.prod (toFinite _).isCompact).image
      (γ.collar i).contMDiff.continuous).isClosed

namespace Gluing

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [T2Space Y]
  [CompactSpace Y] [BoundarylessManifold I Y] {γ : SuturedManifold o}
  {oY : Manifold.Orientation I Y} (C : γ.Gluing oY)

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- Off the two surfaces the pieces meet only in the annuli. -/
theorem meet {x : M} {t : Icc (-1 : ℝ) 1} {y : C.T}
    (h : x ∉ γ.rPlus ∧ x ∉ γ.rMinus ∨ (t : ℝ) ≠ 1 ∧ (t : ℝ) ≠ -1)
    (hxy : C.inclM x = C.inclT (t, y)) :
    ∃ i z, y = C.edge i z ∧ x = γ.collar i (z, (t : ℝ)) := by
  rcases h with h | h
  · by_cases ht : (t : ℝ) = -1
    · exact C.meet_minus x h.1 t (by rw [ht]; norm_num) y hxy
    · exact C.meet_plus x h.2 t ht y hxy
  · by_cases hx : x ∈ γ.rMinus
    · exact C.meet_minus x (fun h' => disjoint_left.1 γ.disjoint_rPlus_rMinus h' hx) t h.1 y hxy
    · exact C.meet_plus x hx t h.2 y hxy

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- Sets in the two pieces, away from the two surfaces, that agree on the annuli are the preimages
of their common image. -/
theorem preimage_union {A : Set M} {B : Set (Icc (-1 : ℝ) 1 × C.T)}
    (hA : ∀ x ∈ A, x ∉ γ.rPlus ∧ x ∉ γ.rMinus) (hB : ∀ p ∈ B, (p.1 : ℝ) ≠ 1 ∧ (p.1 : ℝ) ≠ -1)
    (hAB : ∀ i z (t : Icc (-1 : ℝ) 1), γ.collar i (z, (t : ℝ)) ∈ A ↔ (t, C.edge i z) ∈ B) :
    C.inclM ⁻¹' (C.inclM '' A ∪ C.inclT '' B) = A ∧
      C.inclT ⁻¹' (C.inclM '' A ∪ C.inclT '' B) = B := by
  refine ⟨subset_antisymm ?_ fun x hx => .inl (mem_image_of_mem _ hx),
    subset_antisymm ?_ fun p hp => .inr (mem_image_of_mem _ hp)⟩
  · rintro x (⟨x', hx', h⟩ | ⟨⟨t, y⟩, hp, h⟩)
    · have h' := hA x' hx'
      by_cases hx : x ∈ γ.rMinus
      · have hxP : x ∉ γ.rPlus := fun h2 => disjoint_left.1 γ.disjoint_rPlus_rMinus h2 hx
        exact C.injOn_inclM_minus h'.1 hxP h ▸ hx'
      · exact C.injOn_inclM_plus h'.2 hx h ▸ hx'
    · obtain ⟨i, z, rfl, rfl⟩ := C.meet (.inr (hB _ hp)) h.symm
      exact (hAB i z t).2 hp
  · rintro ⟨t, y⟩ (⟨x, hx, h⟩ | ⟨p, hp, h⟩)
    · obtain ⟨i, z, rfl, rfl⟩ := C.meet (.inl (hA x hx)) h
      exact (hAB i z t).1 hx
    · have h' := hB p hp
      by_cases ht : (t : ℝ) = -1
      · exact C.injOn_inclT_minus h'.1 (show (t : ℝ) ≠ 1 by rw [ht]; norm_num) h ▸ hp
      · exact C.injOn_inclT_plus h'.2 (show (t : ℝ) ≠ -1 from ht) h ▸ hp

omit [BoundarylessManifold I Y] [CompactSpace Y] in
/-- The common image is closed if the sets are. -/
theorem isClosed_union {A : Set M} {B : Set (Icc (-1 : ℝ) 1 × C.T)} (hA : IsClosed A)
    (hB : IsClosed B) : IsClosed (C.inclM '' A ∪ C.inclT '' B) := by
  have : CompactSpace C.T := C.isOfType.compactSpace
  exact (hA.isCompact.image C.inclM.continuous).isClosed.union
    (hB.isCompact.image C.inclT.continuous).isClosed

omit [BoundarylessManifold I Y] [CompactSpace Y] in
/-- The common image is open if the sets are. -/
theorem isOpen_union {A : Set M} {B : Set (Icc (-1 : ℝ) 1 × C.T)}
    (hA : ∀ x ∈ A, x ∉ γ.rPlus ∧ x ∉ γ.rMinus) (hB : ∀ p ∈ B, (p.1 : ℝ) ≠ 1 ∧ (p.1 : ℝ) ≠ -1)
    (hAB : ∀ i z (t : Icc (-1 : ℝ) 1), γ.collar i (z, (t : ℝ)) ∈ A ↔ (t, C.edge i z) ∈ B)
    (hA' : IsOpen A) (hB' : IsOpen B) : IsOpen (C.inclM '' A ∪ C.inclT '' B) := by
  obtain ⟨h1, h2⟩ := C.preimage_union hA hB hAB
  rw [← isClosed_compl_iff]
  convert C.isClosed_union hA'.isClosed_compl hB'.isClosed_compl using 1
  ext y
  constructor
  · intro hy
    rcases C.cover.superset (mem_univ y) with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact .inl ⟨x, fun hx => hy (h1.superset hx), rfl⟩
    · exact .inr ⟨p, fun hp => hy (h2.superset hp), rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩) hy
    exacts [hx (h1.subset hy), hp (h2.subset hy)]

omit [CompactSpace Y] [BoundarylessManifold I Y] in
/-- **The surface has two sides.**  Near `R₊` the rest of `M` lies on the first of them. -/
theorem exists_isTwoSided : ∃ V W : Set Y, IsTwoSided I C.surface V W ∧
    ∀ x ∈ γ.rPlus, ∀ᶠ x' in 𝓝 x, x' ∉ γ.rPlus → C.inclM x' ∈ V := by
  obtain ⟨τ, hP, hM, hτ⟩ := γ.exists_height
  have hτ' : ∀ i z (t : Icc (-1 : ℝ) 1), τ (γ.collar i (z, (t : ℝ))) = t :=
    fun i z t => hτ i z t t.2
  set A : Set M := {x | 0 < τ x} \ γ.rPlus
  set A' : Set M := {x | τ x < 0} \ γ.rMinus
  set B : Set (Icc (-1 : ℝ) 1 × C.T) := {p | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1}
  set B' : Set (Icc (-1 : ℝ) 1 × C.T) := {p | -1 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 0}
  have hA : ∀ x ∈ A, x ∉ γ.rPlus ∧ x ∉ γ.rMinus := fun x hx => ⟨hx.2, fun h => by
    have : 0 < τ x := hx.1
    rw [hM x h] at this
    norm_num at this⟩
  have hA' : ∀ x ∈ A', x ∉ γ.rPlus ∧ x ∉ γ.rMinus := fun x hx => ⟨fun h => by
    have : τ x < 0 := hx.1
    rw [hP x h] at this
    norm_num at this, hx.2⟩
  have hB : ∀ p ∈ B, (p.1 : ℝ) ≠ 1 ∧ (p.1 : ℝ) ≠ -1 := fun p hp =>
    ⟨hp.2.ne, fun h => by linarith [hp.1]⟩
  have hB' : ∀ p ∈ B', (p.1 : ℝ) ≠ 1 ∧ (p.1 : ℝ) ≠ -1 := fun p hp =>
    ⟨fun h => by linarith [hp.2], hp.1.ne'⟩
  have hAB : ∀ i z (t : Icc (-1 : ℝ) 1), γ.collar i (z, (t : ℝ)) ∈ A ↔ (t, C.edge i z) ∈ B :=
    fun i z t => by
      simp only [A, B, Set.mem_sdiff, mem_ofPred_eq, hτ', γ.mem_rPlus_iff, not_le]
  have hAB' : ∀ i z (t : Icc (-1 : ℝ) 1), γ.collar i (z, (t : ℝ)) ∈ A' ↔ (t, C.edge i z) ∈ B' :=
    fun i z t => by
      simp only [A', B', Set.mem_sdiff, mem_ofPred_eq, hτ', γ.mem_rMinus_iff, not_le, and_comm]
  have hoA : IsOpen A := (isOpen_lt continuous_const τ.continuous).sdiff γ.isClosed_rPlus
  have hoA' : IsOpen A' := (isOpen_lt τ.continuous continuous_const).sdiff γ.isClosed_rMinus
  have hfst : Continuous fun p : Icc (-1 : ℝ) 1 × C.T => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hoB : IsOpen B := (isOpen_lt continuous_const hfst).inter (isOpen_lt hfst continuous_const)
  have hoB' : IsOpen B' := (isOpen_lt continuous_const hfst).inter (isOpen_lt hfst continuous_const)
  obtain ⟨hVM, hVT⟩ := C.preimage_union hA hB hAB
  obtain ⟨hWM, hWT⟩ := C.preimage_union hA' hB' hAB'
  set V := C.inclM '' A ∪ C.inclT '' B
  set W := C.inclM '' A' ∪ C.inclT '' B'
  refine ⟨V, W, ⟨?_, ?_, C.isOpen_union hA hB hAB hoA hoB, C.isOpen_union hA' hB' hAB' hoA' hoB',
    ?_, ?_, ?_⟩, ?_⟩
  · exact C.isClosed_union γ.isClosed_rPlus (isClosed_eq hfst continuous_const)
  · intro y hy
    obtain ⟨f, hf, h0, hR⟩ := C.isSmoothSurface y hy
    exact ⟨f, .of_forall hf, h0, hR⟩
  · refine disjoint_left.2 ?_
    rintro _ (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩) h
    · exact lt_asymm (show 0 < τ x from hx.1) (hWM.subset h).1
    · exact lt_asymm hp.1 (hWT.subset h).2
  · intro y hy
    obtain ⟨hZM, hZT⟩ := C.preimage_union (A := {x | τ x = 0}) (B := {p | (p.1 : ℝ) = 0})
      (fun x (hx : τ x = 0) => ⟨fun h => by simp [hP x h] at hx, fun h => by simp [hM x h] at hx⟩)
      (fun p (hp : (p.1 : ℝ) = 0) => by norm_num [hp]) fun i z t => by
        simp only [mem_ofPred_eq, hτ']
    have hyZ : y ∉ C.inclM '' {x | τ x = 0} ∪ C.inclT '' {p | (p.1 : ℝ) = 0} := by
      rcases hy with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩ <;> intro h
      · have h1 : τ x = 0 := hZM.subset h
        simp [hP x hx] at h1
      · have h1 : (p.1 : ℝ) = 0 := hZT.subset h
        simp [show (p.1 : ℝ) = 1 from hp] at h1
    filter_upwards [(C.isClosed_union (isClosed_eq τ.continuous continuous_const)
      (isClosed_eq hfst continuous_const)).isOpen_compl.mem_nhds hyZ] with z hz
    rcases C.cover.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · by_cases h1 : x ∈ γ.rPlus
      · exact .inl (.inl (mem_image_of_mem _ h1))
      by_cases h2 : x ∈ γ.rMinus
      · exact .inl (C.top_eq_bottom.superset (.inl (mem_image_of_mem _ h2)))
      rcases lt_trichotomy (τ x) 0 with h3 | h3 | h3
      · exact .inr (.inr (.inl (mem_image_of_mem _ ⟨h3, h2⟩)))
      · exact absurd (.inl (mem_image_of_mem _ h3)) hz
      · exact .inr (.inl (.inl (mem_image_of_mem _ ⟨h3, h1⟩)))
    · by_cases h1 : (p.1 : ℝ) = 1
      · exact .inl (.inr (mem_image_of_mem _ h1))
      by_cases h2 : (p.1 : ℝ) = -1
      · exact .inl (C.top_eq_bottom.superset (.inr (mem_image_of_mem _ h2)))
      rcases lt_trichotomy (p.1 : ℝ) 0 with h3 | h3 | h3
      · exact .inr (.inr (.inr (mem_image_of_mem _ ⟨lt_of_le_of_ne p.1.2.1 (Ne.symm h2), h3⟩)))
      · exact absurd (.inr (mem_image_of_mem _ h3)) hz
      · exact .inr (.inl (.inr (mem_image_of_mem _ ⟨h3, lt_of_le_of_ne p.1.2.2 h1⟩)))
  · have hint : ∀ {S : Set M}, IsOpen S → S ⊆ closure (S ∩ (𝓡∂ 3).interior M) := fun hS =>
      ((𝓡∂ 3).dense_interior (M := M)).open_subset_closure_inter hS
    have hbd : ∀ {x}, x ∈ (𝓡∂ 3).interior M → x ∉ γ.rPlus ∧ x ∉ γ.rMinus := fun {x} hx => by
      have h1 := ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      exact ⟨fun h => h1 (γ.boundary_eq.superset (.inl (.inl (.inl h)))),
        fun h => h1 (γ.boundary_eq.superset (.inl (.inl (.inr h))))⟩
    have hcl : ∀ {S : Set M} {D : Set (Icc (-1 : ℝ) 1 × C.T)},
        C.inclM '' closure S ∪ C.inclT '' closure D ⊆ closure (C.inclM '' S ∪ C.inclT '' D) := by
      intro S D
      rw [closure_union]
      exact union_subset_union (image_closure_subset_closure_image C.inclM.continuous)
        (image_closure_subset_closure_image C.inclT.continuous)
    have hslab : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 → a < b → ∀ p : Icc (-1 : ℝ) 1 × C.T,
        (p.1 : ℝ) ∈ Icc a b → p ∈ closure {p | a < (p.1 : ℝ) ∧ (p.1 : ℝ) < b} := by
      intro a b ha hb hab p hp
      have h1 := isOpenMap_fst.preimage_closure_eq_closure_preimage
        (continuous_fst (X := Icc (-1 : ℝ) 1) (Y := C.T)) (Subtype.val ⁻¹' Ioo a b)
      refine h1.subset (show p.1 ∈ closure (Subtype.val ⁻¹' Ioo a b) from closure_subtype.2 ?_)
      rw [image_preimage_eq_of_subset (by
        rw [Subtype.range_coe]
        exact fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩), closure_Ioo hab.ne]
      exact hp
    refine subset_inter ?_ ?_
    · refine subset_trans (union_subset_union (image_mono fun x hx => ?_)
        (image_mono fun p hp => ?_)) hcl
      · exact closure_mono (show _ ⊆ A from fun x hx => ⟨hx.1, (hbd hx.2).1⟩)
          (hint (isOpen_lt continuous_const τ.continuous)
            (show 0 < τ x by rw [hP x hx]; exact one_pos))
      · exact hslab (by norm_num) le_rfl one_pos p (by rw [show (p.1 : ℝ) = 1 from hp]; norm_num)
    · rw [surface, C.top_eq_bottom]
      refine subset_trans (union_subset_union (image_mono fun x hx => ?_)
        (image_mono fun p hp => ?_)) hcl
      · exact closure_mono (show _ ⊆ A' from fun x hx => ⟨hx.1, (hbd hx.2).2⟩)
          (hint (isOpen_lt τ.continuous continuous_const) (show τ x < 0 by rw [hM x hx]; norm_num))
      · exact hslab le_rfl (by norm_num) (by norm_num) p
          (by rw [show (p.1 : ℝ) = -1 from hp]; norm_num)
  · intro x hx
    filter_upwards [τ.continuous.continuousAt.eventually (lt_mem_nhds
      (show 0 < τ x by rw [hP x hx]; exact one_pos))] with x' h1 h2
    exact .inl (mem_image_of_mem _ ⟨h1, h2⟩)

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- Off the corners the differential of the map of `M` is onto. -/
theorem surjective_mfderiv_inclM {x : M} (hx : x ∉ γ.corners) :
    Surjective (mfderiv (𝓡∂ 3) I C.inclM x) := by
  obtain ⟨b, b', -, -, h⟩ := C.positive x hx
  refine fun w => ⟨∑ j, b'.repr w j • b j, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, ← h]
  exact b'.sum_repr w

omit [T2Space Y] [CompactSpace Y] [BoundarylessManifold I Y] in
/-- If the imaginary part of a function to the circle has one sign near a point of the fibre over
one, seen from `M`, then the angle turns away from that sign in the outward directions. -/
theorem mul_angularForm_neg {θ : Y → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {x : M} (hx : x ∉ γ.corners)
    (h1 : θ (C.inclM x) = 1) (hr : Manifold.angularForm I θ (C.inclM x) ≠ 0) {s : ℝ} (hs : s ≠ 0)
    (hnn : ∀ᶠ x' in 𝓝 x, 0 ≤ s * (θ (C.inclM x')).im) {ν : TangentSpace (𝓡∂ 3) x}
    (hν : Manifold.IsOutwardPointing (𝓡∂ 3) x ν) :
    s * Manifold.angularForm I θ (C.inclM x) (fun _ => mfderiv (𝓡∂ 3) I C.inclM x ν) < 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let L : ℂ →L[ℝ] ℝ := s • Complex.imCLM
  let D : E →L[ℝ] E := mfderiv (𝓡∂ 3) I C.inclM x
  let Θ : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) θ (C.inclM x)
  have hang : ∀ w : E, Manifold.angularForm I θ (C.inclM x) (fun _ => w) =
      (2 * Real.pi)⁻¹ * (Θ w).im := fun w => by
    show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (θ (C.inclM x)) * Θ w).im = _
    rw [h1, map_one, one_mul]
  have hf : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x' => s * (θ (C.inclM x')).im) x (L ∘L Θ ∘L D) := by
    have hd := (C.contMDiffOn_inclM.contMDiffAt (γ.isClosed_corners.isOpen_compl.mem_nhds hx))
      |>.mdifferentiableAt (by simp)
    exact L.hasMFDerivAt.comp x (((hθ _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      hd.hasMFDerivAt)
  have hfg : (fun x' => |s * (θ (C.inclM x')).im|) =ᶠ[𝓝 x] fun x' => s * (θ (C.inclM x')).im :=
    hnn.mono fun x' h => abs_of_nonneg h
  have hg := hf.congr_of_eventuallyEq hfg
  have h2 : s * (Θ (D ν)).im < 0 := by
    have h3 := hν.mfderiv_neg hg.mdifferentiableAt (fun x' => by
        simp only [h1, Complex.one_im, mul_zero, abs_zero]
        exact abs_nonneg _) (fun h0 => ?_)
    · rw [hg.mfderiv] at h3
      exact h3
    · refine hr (DFunLike.ext _ _ fun v => ?_)
      obtain ⟨u, hu⟩ := C.surjective_mfderiv_inclM hx (v 0)
      have h4 : s * (Θ (D u)).im = 0 := DFunLike.congr_fun (hg.mfderiv.symm.trans h0) u
      rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
      refine (hang (v 0)).trans ?_
      rw [← show D u = v 0 from hu, (mul_eq_zero.1 h4).resolve_left hs, mul_zero]
      rfl
  rw [show Manifold.angularForm I θ (C.inclM x) (fun _ => mfderiv (𝓡∂ 3) I C.inclM x ν) = _ from
    hang (D ν)]
  have := Real.pi_pos
  nlinarith [inv_pos.2 (by positivity : 0 < 2 * Real.pi)]

/-- **The surface of a closure is a regular fibre** of a function to the circle that increases
where one leaves `M` through `R₊`. -/
theorem exists_isFibre : ∃ R : FibreSurface I Y, C.IsFibre R := by
  obtain ⟨V, W, h, hV⟩ := C.exists_isTwoSided
  obtain ⟨θ, hθ⟩ := exists_isDualMap h
  refine ⟨.ofMap hθ.contMDiff hθ.norm_eq_one hθ.regular, ext hθ.eq_one_iff, fun x hx ν hν => ?_⟩
  have hy : C.inclM x ∈ C.surface := .inl (mem_image_of_mem _ hx.1)
  have hcorner : x ∉ γ.corners := fun h' => hx.2 (by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
    refine mem_iUnion.2 ⟨i, p, ?_, rfl⟩
    rcases hp with hp | hp <;> simp [hp])
  have h1 := (hθ.eq_one_iff _).2 hy
  have := C.mul_angularForm_neg hθ.contMDiff hcorner h1 (hθ.regular _ h1) (s := -1) (by norm_num)
    (by
      filter_upwards [hV x hx.1, C.inclM.continuous.continuousAt.eventually (hθ.im_neg _ hy)]
        with x' h2 h3
      by_cases h4 : x' ∈ γ.rPlus
      · rw [(hθ.eq_one_iff _).2 (.inl (mem_image_of_mem _ h4))]
        simp
      · linarith [h3 (h2 h4)]) hν
  show 0 < Manifold.angularForm I θ (C.inclM x) _
  linarith

variable {C}

omit [T2Space Y] [CompactSpace Y] in
/-- If there are sutures, a function to the circle that belongs to the closure increases from the
side of `R₊` to the other one along the whole surface. -/
theorem IsFibre.isDualMap {R : FibreSurface I Y} (hR : C.IsFibre R) (hn : 0 < γ.numAnnuli)
    {V W : Set Y} (h : IsTwoSided I C.surface V W)
    (hV : ∀ x ∈ γ.rPlus, ∀ᶠ x' in 𝓝 x, x' ∉ γ.rPlus → C.inclM x' ∈ V) :
    IsDualMap I C.surface V W R.map := by
  obtain ⟨⟨F, θ⟩, hF, hθ, hθ1, hreg⟩ := R
  have hone : ∀ y, θ y = 1 ↔ y ∈ C.surface := fun y => by
    rw [← hR.1]
    exact (Set.ext_iff.1 hF y).symm
  set S : Y → Prop := fun y =>
    ∀ᶠ z in 𝓝 y, (z ∈ V → (θ z).im < 0) ∧ (z ∈ W → 0 < (θ z).im)
  set B : Y → Prop := fun y =>
    ∀ᶠ z in 𝓝 y, (z ∈ V → 0 < (θ z).im) ∧ (z ∈ W → (θ z).im < 0)
  have hSB : ∀ y ∈ C.surface, S y ∨ B y := fun y hy => by
    have hy1 := (hone y).2 hy
    exact h.eventually_sign hy (Complex.imCLM.contMDiff.comp hθ y)
      (Manifold.mfderiv_im_ne_zero ((hθ y).mdifferentiableAt (by simp)) hy1 (hreg y hy1))
      ((Manifold.eventually_im_eq_zero_iff hθ.continuous.continuousAt hθ1 hy1).mono
        fun z hz => hz.trans (hone z))
  have hS : ∀ y ∈ C.surface, S y → ¬ B y := fun y hy h1 h2 => by
    obtain ⟨z, hz, h3, h4⟩ := ((mem_closure_iff_frequently.1 (h.subset_closure hy).1).and_eventually
      (h1.and h2)).exists
    exact lt_asymm (h3.1 hz) (h4.1 hz)
  have h1 : ∀ x ∈ γ.rPlus \ γ.annuli, ¬ B (C.inclM x) := fun x hx hB => by
    have hy : C.inclM x ∈ C.surface := .inl (mem_image_of_mem _ hx.1)
    have hcorner : x ∉ γ.corners := fun h' => hx.2 (by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h'
      refine mem_iUnion.2 ⟨i, p, ?_, rfl⟩
      rcases hp with hp | hp <;> simp [hp])
    obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 3) (p := x)
      (γ.boundary_eq.superset (.inl (.inl (.inl hx.1))))
    have h2 := C.mul_angularForm_neg hθ hcorner ((hone _).2 hy) (hreg _ ((hone _).2 hy)) (s := 1)
      one_ne_zero (by
        filter_upwards [hV x hx.1, C.inclM.continuous.continuousAt.eventually hB] with x' h2 h3
        by_cases h4 : x' ∈ γ.rPlus
        · rw [(hone _).2 (.inl (mem_image_of_mem _ h4))]
          simp
        · linarith [h3.1 (h2 h4)]) hν
    rw [one_mul] at h2
    exact lt_asymm h2 (hR.2 x hx ν hν)
  have h2 : ∀ x ∈ γ.rPlus, ¬ B (C.inclM x) := fun x hx hB => by
    by_cases hxA : x ∈ γ.annuli
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hxA
      obtain rfl : t = 1 := le_antisymm ht.2 ((γ.mem_rPlus_iff i (z, t)).1 hx)
      have hc : Continuous fun t : ℝ => C.inclM (γ.collar i (z, t)) :=
        C.inclM.continuous.comp ((γ.collar i).contMDiff.continuous.comp
          (continuous_const.prodMk continuous_id))
      obtain ⟨t, h3, ht⟩ := (((hc.continuousAt.eventually (eventually_eventually_nhds.2 hB))
        |>.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 1))).exists
      refine h1 _ ⟨(γ.mem_rPlus_iff i (z, t)).2 (le_of_lt ht), fun h4 => ?_⟩ h3
      obtain ⟨j, p, hp, hpt⟩ := mem_iUnion.1 h4
      exact (hp.2.trans_lt ht).ne (γ.snd_eq_of_collar_eq hpt)
    · exact h1 x ⟨hx, hxA⟩ hB
  have h3 : ∀ p : Icc (-1 : ℝ) 1 × C.T, (p.1 : ℝ) = 1 → ¬ B (C.inclT p) := fun p hp hB => by
    have : ConnectedSpace C.T := C.isOfType.connectedSpace
    have hg : Continuous fun w => C.inclT (p.1, w) := C.inclT.continuous.comp (by fun_prop)
    have hgR : ∀ w, C.inclT (p.1, w) ∈ C.surface := fun w => .inr ⟨(p.1, w), hp, rfl⟩
    have h4 : C.inclT (p.1, C.edge ⟨0, hn⟩ 1) = C.inclM (γ.collar ⟨0, hn⟩ (1, (p.1 : ℝ))) :=
      C.glue _ _ _
    obtain ⟨w, hwS, hwB⟩ := nonempty_inter (s := {w | S (C.inclT (p.1, w))})
      (t := {w | B (C.inclT (p.1, w))}) (isOpen_setOfPred_eventually_nhds.preimage hg)
      (isOpen_setOfPred_eventually_nhds.preimage hg) (eq_univ_of_forall fun w => hSB _ (hgR w))
      ⟨C.edge ⟨0, hn⟩ 1, (hSB _ (hgR _)).resolve_right (h4 ▸ h2 _
        ((γ.mem_rPlus_iff _ _).2 hp.ge))⟩ ⟨p.2, hB⟩
    exact hS _ (hgR w) hwS hwB
  have h4 : ∀ y ∈ C.surface, S y := fun y hy => (hSB y hy).resolve_right (by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩
    exacts [h2 x hx, h3 p hp])
  exact ⟨hθ, hθ1, hone, hreg, fun y hy => (h4 y hy).mono fun z hz => hz.1,
    fun y hy => (h4 y hy).mono fun z hz => hz.2⟩

omit [CompactSpace Y] in
/-- **The function is unique** up to a change of its angle that rests on the surface, if there are
sutures. -/
theorem IsFibre.exists_angle {R R' : FibreSurface I Y} (hR : C.IsFibre R) (hR' : C.IsFibre R')
    (hn : 0 < γ.numAnnuli) : ∃ f : Y → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y ∈ C.surface, f y = 0) ∧
      ∀ y, R'.map y = R.map y * Complex.exp (f y * Complex.I) := by
  obtain ⟨V, W, h, hV⟩ := C.exists_isTwoSided
  exact (hR.isDualMap hn h hV).exists_angle h (hR'.isDualMap hn h hV)

end Gluing

end Sutured.SuturedManifold

end
