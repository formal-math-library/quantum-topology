/-
Families of embeddings of a surface that agree with a given one near the boundary.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Families
import Canon.Lemmas.StableMappingClass.Classifying.Padding
import Canon.Lemmas.StableMappingClass.Classifying.SmoothFamilies
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parametrised surfaces in a slab of infinite-dimensional space

Fix an embedding of a compact surface with boundary in a slab `ℝ^r × [lower, upper]`.  The families
over extended simplices of embeddings of the surface in `ℝ^∞ × [lower, upper]`, in some `ℝ^n`, that
agree with it near the boundary extend from the boundary hyperplanes: a smooth extension of a
family given on the boundary hyperplanes is cut off near the boundary and pushed back between the
levels, and is made an embedding in fresh coordinates by multiples of the fixed embedding.

## Main definitions

* `StableMappingClass.Classifying.ReferenceEmbedding S`: the fixed embedding.

## Main results

* `StableMappingClass.Classifying.ReferenceEmbedding.exists_extension`
-/

open CategoryTheory Set Filter Topology Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- An embedding of a surface in a slab, with the interior between the two levels. -/
structure ReferenceEmbedding where
  /-- The dimension of the ambient space. -/
  dim : ℕ
  /-- The embedding. -/
  toFun : S → (Fin dim → ℝ) × ℝ
  /-- The lower level. -/
  lower : ℝ
  /-- The upper level. -/
  upper : ℝ
  /-- The embedding is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin dim → ℝ) × ℝ) ∞ toFun
  /-- The embedding is injective. -/
  injective : Injective toFun
  /-- The differentials are injective. -/
  immersion : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin dim → ℝ) × ℝ) toFun p)
  /-- The interior is between the levels. -/
  mem_Ioo : ∀ p ∉ (𝓡∂ 2).boundary S, (toFun p).2 ∈ Ioo lower upper

variable {S} {l m : ℕ}

/-- Disjoint closed sets of points with parameters are separated by a smooth family of numbers. -/
theorem exists_isSmoothFamily_zero_one [T2Space S] [CompactSpace S]
    {A B : Set (S × ExtSimplex l)} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : S → ExtSimplex l → ℝ, IsSmoothFamily (𝓡∂ 2) f ∧ (∀ w ∈ A, f w.1 w.2 = 0) ∧
      (∀ w ∈ B, f w.1 w.2 = 1) ∧ ∀ p s, f p s ∈ Icc (0 : ℝ) 1 := by
  have hemb : Topology.IsClosedEmbedding
      (fun w : S × ExtSimplex l => ((w.1, w.2.1) : S × (Fin (l + 1) → ℝ))) :=
    Topology.IsClosedEmbedding.id.prodMap (IsClosed.isClosedEmbedding_subtypeVal
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const))
  obtain ⟨c, hc0, hc1, hc01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    ((𝓡∂ 2).prod 𝓘(ℝ, Fin (l + 1) → ℝ)) (n := (⊤ : ℕ∞)) (hemb.isClosedMap _ hA)
    (hemb.isClosedMap _ hB) (disjoint_image_of_injective hemb.injective hAB)
  exact ⟨fun p s => c (p, s.1), ⟨fun w => c w, c.contMDiff, fun _ _ => rfl⟩,
    fun w hw => hc0 ⟨w, hw, rfl⟩, fun w hw => hc1 ⟨w, hw, rfl⟩, fun _ _ => hc01 _⟩

/-- Coordinates for a point of `ℝ^n × ℝ`, a second one and a number in some `ℝ^m × ℝ`: they keep
the last coordinate of the first point, and the first point alone is padded. -/
theorem exists_freshCoordinates (n : ℕ) :
    ∃ (m : ℕ) (J : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) × ℝ →L[ℝ] (Fin m → ℝ) × ℝ)
      (L : (Fin m → ℝ) × ℝ →L[ℝ] ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) × ℝ),
      n ≤ m ∧ (∀ x, L (J x) = x) ∧ (∀ x, (J x).2 = x.1.2) ∧
        ∀ x, J (x, 0, 0) = padTo n m x := by
  let J : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) × ℝ →ₗ[ℝ] (Fin (n + (n + 2)) → ℝ) × ℝ :=
    { toFun := fun x => (Fin.append x.1.1 (Fin.append x.2.1.1 ![x.2.1.2, x.2.2]), x.1.2)
      map_add' := fun x y => Prod.ext (funext fun i => by
        refine Fin.addCases (fun a => ?_) (Fin.addCases (fun a => ?_) (fun a => ?_)) i
        · simp
        · simp
        · fin_cases a <;> simp) rfl
      map_smul' := fun r x => Prod.ext (funext fun i => by
        refine Fin.addCases (fun a => ?_) (Fin.addCases (fun a => ?_) (fun a => ?_)) i
        · simp
        · simp
        · fin_cases a <;> simp) rfl }
  let L : (Fin (n + (n + 2)) → ℝ) × ℝ →ₗ[ℝ] ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) × ℝ :=
    { toFun := fun y => ((fun i => y.1 (Fin.castAdd _ i), y.2),
        (fun i => y.1 (Fin.natAdd n (Fin.castAdd 2 i)), y.1 (Fin.natAdd n (Fin.natAdd n 0))),
        y.1 (Fin.natAdd n (Fin.natAdd n 1)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨_, LinearMap.toContinuousLinearMap J, LinearMap.toContinuousLinearMap L,
    Nat.le_add_right _ _, fun x => by simp [J, L], fun _ => rfl,
    fun x => Prod.ext (funext fun i => ?_) rfl⟩
  refine Fin.addCases (fun a => ?_) (Fin.addCases (fun a => ?_) (fun a => ?_)) i
  · simp [J, padTo_apply, extendZero]
  · simp [J, padTo_apply, extendZero]
  · fin_cases a <;> simp [J, padTo_apply, extendZero]

namespace ReferenceEmbedding

variable (e : ReferenceEmbedding S)

/-- A smooth family over an extended simplex of embeddings in some `ℝ^n` times the slab that agree
with the fixed one near the boundary, uniformly in the parameter. -/
structure IsEmbeddingFamily (l : ℕ) (φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ) : Prop where
  /-- It is smooth and immersive in a finite dimension. -/
  exists_model : ∃ (n : ℕ) (g : S → ExtSimplex l → (Fin n → ℝ) × ℝ),
    IsSmoothFamily (𝓡∂ 2) g ∧ (∀ p s, φ p s = toInfinity (g p s)) ∧
      ∀ s p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q s) p)
  /-- Its members are injective. -/
  injective : ∀ s, Injective fun p => φ p s
  /-- It agrees with the fixed embedding near the boundary. -/
  near : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, ∀ᶠ w in 𝓝 (b, s), φ w.1 w.2 = toInfinity (e.toFun w.1)
  /-- The interior stays between the levels. -/
  mem_Ioo : ∀ p ∉ (𝓡∂ 2).boundary S, ∀ s, (φ p s).2 ∈ Ioo e.lower e.upper

variable {e} in
omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Pullback keeps families of embeddings. -/
theorem IsEmbeddingFamily.comp_map {φ : S → ExtSimplex l → (ℕ → ℝ) × ℝ}
    (h : e.IsEmbeddingFamily l φ) (f : Fin (m + 1) → Fin (l + 1)) :
    e.IsEmbeddingFamily m fun p s => φ p (ExtSimplex.map f s) := by
  obtain ⟨n, g, hg, hφg, hi⟩ := h.exists_model
  refine ⟨⟨n, _, hg.comp_map f, fun p s => hφg _ _, fun s => hi _⟩, fun s => h.injective _,
    fun b hb s => ?_, fun p hp s => h.mem_Ioo p hp _⟩
  have hc : Continuous fun w : S × ExtSimplex m => (w.1, ExtSimplex.map f w.2) :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  exact (hc.continuousAt (x := (b, s))).eventually (h.near b hb _)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The fixed embedding is a family. -/
theorem isEmbeddingFamily_const :
    e.IsEmbeddingFamily l fun p _ => toInfinity (e.toFun p) :=
  ⟨⟨e.dim, fun p _ => e.toFun p, IsSmoothFamily.of_map e.contMDiff, fun _ _ => rfl,
    fun _ => e.immersion⟩, fun _ => toInfinity_injective.comp e.injective,
    fun _ _ _ => Eventually.of_forall fun _ => rfl, fun p hp _ => e.mem_Ioo p hp⟩

variable [T2Space S] [CompactSpace S]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] in
variable {e} in
/-- Near the boundary a family given on the boundary hyperplanes is the fixed embedding. -/
theorem eventually_eq_of_mem_boundary {φ : S → ExtSimplex (l + 1) → (ℕ → ℝ) × ℝ}
    (hφ : ∀ j : Fin (l + 2), e.IsEmbeddingFamily l fun p s =>
      φ p (ExtSimplex.map j.succAbove s)) {b : S} (hb : b ∈ (𝓡∂ 2).boundary S)
    (s : ExtSimplex (l + 1)) :
    ∀ᶠ w : S × ExtSimplex (l + 1) in 𝓝 (b, s), ∀ j : Fin (l + 2),
      w.2.1 j = 0 → φ w.1 w.2 = toInfinity (e.toFun w.1) := by
  refine eventually_all.2 fun j => ?_
  by_cases hj : s.1 j = 0
  · have hc : Continuous fun w : S × ExtSimplex (l + 1) => (w.1, ExtSimplex.faceProj j w.2) :=
      continuous_fst.prodMk ((ExtSimplex.continuous_faceProj j).comp continuous_snd)
    filter_upwards [(hc.continuousAt (x := (b, s))).eventually ((hφ j).near b hb _)] with w hw h0
    simpa [ExtSimplex.map_faceProj j w.2 h0] using hw
  · have hc : Continuous fun w : S × ExtSimplex (l + 1) => w.2.1 j :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    filter_upwards [(hc.continuousAt (x := (b, s))).eventually (isOpen_ne.mem_nhds hj)]
      with w hw h0
    exact absurd h0 hw

/-- A family given on the boundary hyperplanes extends to a smooth family between the levels that
is the fixed embedding where a cut-off, zero on the boundary, is at most one half. -/
theorem exists_cutOff_extension (φ : S → ExtSimplex (l + 1) → (ℕ → ℝ) × ℝ)
    (hφ : ∀ j : Fin (l + 2), e.IsEmbeddingFamily l fun p s =>
      φ p (ExtSimplex.map j.succAbove s)) :
    ∃ (N : ℕ) (u : S → ExtSimplex (l + 1) → (Fin N → ℝ) × ℝ)
      (f : S → ExtSimplex (l + 1) → ℝ),
      e.dim ≤ N ∧ IsSmoothFamily (𝓡∂ 2) u ∧ IsSmoothFamily (𝓡∂ 2) f ∧
      (∀ b ∈ (𝓡∂ 2).boundary S, ∀ s, f b s = 0) ∧
      (∀ p s, f p s ≤ 1 / 2 → u p s = padTo e.dim N (e.toFun p)) ∧
      (∀ j p (s : ExtSimplex (l + 1)), s.1 j = 0 → toInfinity (u p s) = φ p s) ∧
      ∀ p ∉ (𝓡∂ 2).boundary S, ∀ s, (u p s).2 ∈ Ioo e.lower e.upper := by
  classical
  choose n g hg hφg _ using fun j => (hφ j).exists_model
  -- a common dimension
  set N := e.dim + ∑ j, n j
  have hnN : ∀ j, n j ≤ N := fun j =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ j)).trans
      (Nat.le_add_left _ _)
  have heN : e.dim ≤ N := Nat.le_add_right _ _
  set h : S → ExtSimplex (l + 1) → (Fin N → ℝ) × ℝ :=
    fun p s => (fun i => (φ p s).1 i, (φ p s).2) with hh
  have hface : ∀ j p s, h p (ExtSimplex.map j.succAbove s) = padTo (n j) N (g j p s) :=
    fun j p s => by
      simp only [hh, hφg]
      rfl
  have hhφ : ∀ j p (s : ExtSimplex (l + 1)), s.1 j = 0 → toInfinity (h p s) = φ p s :=
    fun j p s hs => by
      rw [← ExtSimplex.map_faceProj j s hs, hface, toInfinity_padTo (hnN j), ← hφg]
  obtain ⟨G, hG, hGh⟩ := IsSmoothFamily.exists_eq_on_boundary (I := 𝓡∂ 2) h fun j => by
    rw [funext fun p => funext fun s => hface j p s]
    exact (hg j).comp (padTo (n j) N).contDiff
  set base : S → (Fin N → ℝ) × ℝ := fun p => padTo e.dim N (e.toFun p) with hbase
  have hbasefam : IsSmoothFamily (𝓡∂ 2) fun p (_ : ExtSimplex (l + 1)) => base p :=
    IsSmoothFamily.of_map ((padTo e.dim N).contDiff.contMDiff.comp e.contMDiff)
  -- the cut-off
  set A : Set (S × ExtSimplex (l + 1)) :=
    {w | ∀ j, w.2.1 j = 0 → φ w.1 w.2 = toInfinity (e.toFun w.1)}
  have hbd : IsClosed ((𝓡∂ 2).boundary S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)
  obtain ⟨f, hf, hf0, hf1, -⟩ := exists_isSmoothFamily_zero_one
    (A := (𝓡∂ 2).boundary S ×ˢ (univ : Set (ExtSimplex (l + 1)))) (B := (interior A)ᶜ)
    (hbd.prod isClosed_univ) isOpen_interior.isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun w hw =>
      mem_interior_iff_mem_nhds.2 (eventually_eq_of_mem_boundary hφ hw.1 w.2))
  set χ : S → ExtSimplex (l + 1) → ℝ := fun p s => Real.smoothTransition (4 * f p s - 2) with hχ
  have hχs : IsSmoothFamily (𝓡∂ 2) χ := hf.comp (φ := fun t : ℝ => Real.smoothTransition
    (4 * t - 2)) (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  set v : S → ExtSimplex (l + 1) → (Fin N → ℝ) × ℝ :=
    fun p s => base p + χ p s • (G p s - base p)
  have hv : IsSmoothFamily (𝓡∂ 2) v := hbasefam.add (hχs.smul (hG.sub hbasefam))
  have hvbase : ∀ p s, f p s ≤ 1 / 2 → v p s = base p := fun p s hp => by
    simp [v, hχ, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * f p s - 2 ≤ 0)]
  have hvh : ∀ j p (s : ExtSimplex (l + 1)), s.1 j = 0 → v p s = h p s := fun j p s hs => by
    by_cases h1 : f p s = 1
    · simp only [v, hχ, h1]
      rw [Real.smoothTransition.one_of_one_le (by norm_num), one_smul, add_sub_cancel,
        hGh j p s hs]
    · have hp : φ p s = toInfinity (e.toFun p) :=
        interior_subset (by_contra fun hcon => h1 (hf1 (p, s) hcon)) j hs
      have hb : G p s = base p := (hGh j p s hs).trans
        (toInfinity_injective (by rw [hhφ j p s hs, hp, hbase, toInfinity_padTo heN]))
      simp only [v, hb, sub_self, smul_zero, add_zero]
      rw [← hGh j p s hs, hb]
  -- the height back in the slab
  obtain ⟨k, hk, hk0, hk1, hk01⟩ := exists_isSmoothFamily_zero_one
    (A := {w : S × ExtSimplex (l + 1) | 1 / 4 ≤ f w.1 w.2 ∧
      (v w.1 w.2).2 ∉ Ioo e.lower e.upper})
    (B := ⋃ j : Fin (l + 2), {w : S × ExtSimplex (l + 1) | w.2.1 j = 0})
    ((isClosed_le continuous_const hf.continuous).inter
      (isOpen_Ioo.preimage (continuous_snd.comp hv.continuous)).isClosed_compl)
    (isClosed_iUnion_of_finite fun j => isClosed_eq
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
    (Set.disjoint_left.2 fun w ⟨h4, hout⟩ hw => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hw
      refine hout ?_
      rw [hvh j w.1 w.2 hj]
      have hne : w.1 ∉ (𝓡∂ 2).boundary S := fun hb => by
        rw [hf0 w ⟨hb, trivial⟩] at h4
        norm_num at h4
      simpa [hh, ExtSimplex.map_faceProj j w.2 hj] using
        (hφ j).mem_Ioo w.1 hne (ExtSimplex.faceProj j w.2))
  refine ⟨N, fun p s => ((v p s).1, (base p).2 + k p s * ((v p s).2 - (base p).2)), f, heN,
    (hv.comp contDiff_fst).prodMk ((hbasefam.comp contDiff_snd).add
      (hk.smul ((hv.comp contDiff_snd).sub (hbasefam.comp contDiff_snd)))),
    hf, fun b hb s => hf0 (b, s) ⟨hb, trivial⟩, fun p s hp => by simp [hvbase p s hp, hbase],
    fun j p s hs => ?_, fun p hp s => ?_⟩
  · simp [hk1 (p, s) (mem_iUnion.2 ⟨j, hs⟩), hvh j p s hs, hhφ j p s hs]
  · have hb : (base p).2 ∈ Ioo e.lower e.upper := e.mem_Ioo p hp
    by_cases hin : (v p s).2 ∈ Ioo e.lower e.upper
    · simpa [smul_eq_mul] using (convex_Ioo e.lower e.upper).add_smul_sub_mem hb hin (hk01 p s)
    · have h4 : 1 / 4 ≤ f p s := by
        by_contra hcon
        exact hin (hvbase p s (by linarith) ▸ hb)
      simpa [hk0 (p, s) ⟨h4, hin⟩] using hb

/-- **Families of embeddings extend from the boundary hyperplanes.** -/
theorem exists_extension (φ : S → ExtSimplex (l + 1) → (ℕ → ℝ) × ℝ)
    (hφ : ∀ j : Fin (l + 2), e.IsEmbeddingFamily l fun p s =>
      φ p (ExtSimplex.map j.succAbove s)) :
    ∃ Φ, e.IsEmbeddingFamily (l + 1) Φ ∧
      ∀ (j : Fin (l + 2)) p s, s.1 j = 0 → Φ p s = φ p s := by
  classical
  choose n g hg hφg hgi using fun j => (hφ j).exists_model
  obtain ⟨N, u, f, heN, hu, hf, hf0, hubase, huφ, humem⟩ := e.exists_cutOff_extension φ hφ
  obtain ⟨M, J, L, hNM, hLJ, hJ₂, hJ₀⟩ := exists_freshCoordinates N
  set base : S → (Fin N → ℝ) × ℝ := fun p => padTo e.dim N (e.toFun p)
  have hbasem : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ base :=
    (padTo e.dim N).contDiff.contMDiff.comp e.contMDiff
  have hbasei : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) base p) := fun p =>
    injective_mfderiv_of_eventuallyEq_comp ((hbasem.mdifferentiable (by simp)) p)
      (padTo N e.dim).differentiableAt (Eventually.of_forall fun q => padTo_padTo_self heN _)
      (e.immersion p)
  -- the weight of the fixed embedding
  set w : S → ExtSimplex (l + 1) → ℝ :=
    fun p s => (∏ j, s.1 j) * Real.smoothTransition (4 * f p s - 1) with hwdef
  have hw : IsSmoothFamily (𝓡∂ 2) w :=
    (IsSmoothFamily.of_param (c := fun s : ExtSimplex (l + 1) => ∏ j, s.1 j)
      ⟨fun v => ∏ j, v j, contDiff_prod fun j _ => contDiff_apply ℝ ℝ j, fun _ => rfl⟩).smul
      (hf.comp (φ := fun t : ℝ => Real.smoothTransition (4 * t - 1))
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hw_face : ∀ p (s : ExtSimplex (l + 1)) j, s.1 j = 0 → w p s = 0 := fun p s j hs => by
    simp [hwdef, Finset.prod_eq_zero (Finset.mem_univ j) hs]
  have hw_low : ∀ p s, f p s ≤ 1 / 4 → w p s = 0 := fun p s hp => by
    simp [hwdef, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * f p s - 1 ≤ 0)]
  have hlow_w : ∀ p (s : ExtSimplex (l + 1)), (∀ j, s.1 j ≠ 0) → w p s = 0 → f p s ≤ 1 / 4 :=
    fun p s hs h0 => by
      by_contra hcon
      exact (Real.smoothTransition.pos_of_pos (show (0 : ℝ) < 4 * f p s - 1 by linarith)).ne'
        ((mul_eq_zero.1 h0).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => hs j))
  set Φ : S → ExtSimplex (l + 1) → (Fin M → ℝ) × ℝ :=
    fun p s => J (u p s, w p s • base p, w p s) with hΦdef
  have hΦfam : IsSmoothFamily (𝓡∂ 2) Φ :=
    (hu.prodMk ((hw.smul (IsSmoothFamily.of_map hbasem)).prodMk hw)).comp J.contDiff
  have hΦu : ∀ p s, w p s = 0 → toInfinity (Φ p s) = toInfinity (u p s) := fun p s h0 => by
    simp only [hΦdef, h0, zero_smul]
    rw [hJ₀, toInfinity_padTo hNM]
  have hext : ∀ j p (s : ExtSimplex (l + 1)), s.1 j = 0 → toInfinity (Φ p s) = φ p s :=
    fun j p s hs => (hΦu p s (hw_face p s j hs)).trans (huφ j p s hs)
  have hL : ∀ p s, L (Φ p s) = (u p s, w p s • base p, w p s) := fun p s => hLJ _
  refine ⟨fun p s => toInfinity (Φ p s), ⟨⟨M, Φ, hΦfam, fun _ _ => rfl, fun s p => ?_⟩,
    fun s => ?_, fun b hb s => ?_, fun p hp s => (hJ₂ _).symm ▸ humem p hp s⟩, hext⟩
  · -- immersion
    have hd := (hΦfam.contMDiff_member s).mdifferentiable (by simp) p
    by_cases hs : ∃ j, s.1 j = 0
    · obtain ⟨j, hj⟩ := hs
      refine injective_mfderiv_of_eventuallyEq_comp hd (padTo M (n j)).differentiableAt
        (Eventually.of_forall fun q => padTo_eq_of_toInfinity_eq ?_)
        (hgi j (ExtSimplex.faceProj j s) p)
      rw [hext j q s hj, ← hφg, ExtSimplex.map_faceProj j s hj]
    · push Not at hs
      by_cases hwp : w p s = 0
      · have hev : ∀ᶠ q in 𝓝 p, f q s ≤ 1 / 2 :=
          (hf.contMDiff_member s).continuous.continuousAt.eventually (Iic_mem_nhds
            (show f p s < 1 / 2 by linarith [hlow_w p s hs hwp]))
        refine injective_mfderiv_of_eventuallyEq_comp hd
          (Ψ := fun x => (L x).1) L.differentiableAt.fst (hev.mono fun q hq => ?_) (hbasei p)
        simp [hL, hubase q s hq, base]
      · refine injective_mfderiv_of_eventuallyEq_comp hd
          (Ψ := fun x => (L x).2.2⁻¹ • (L x).2.1)
          ((L.differentiableAt.snd.snd.inv (by rwa [hL])).smul L.differentiableAt.snd.fst)
          (((hw.contMDiff_member s).continuous.continuousAt.eventually
            (isOpen_ne.mem_nhds hwp)).mono fun q hq => ?_) (hbasei p)
        simp [hL, inv_smul_smul₀ hq]
  · -- injectivity
    intro p q hpq
    replace hpq : Φ p s = Φ q s := toInfinity_injective hpq
    by_cases hs : ∃ j, s.1 j = 0
    · obtain ⟨j, hj⟩ := hs
      refine (hφ j).injective (ExtSimplex.faceProj j s) ?_
      simp only [ExtSimplex.map_faceProj j s hj, ← hext j _ s hj, hpq]
    · push Not at hs
      refine e.injective (padTo_injective heN (?_ : base p = base q))
      obtain ⟨h₁, h₂, h₃⟩ : u p s = u q s ∧ w p s • base p = w q s • base q ∧ w p s = w q s := by
        simpa [hL] using congrArg L hpq
      by_cases hwp : w p s = 0
      · have hp := hlow_w p s hs hwp
        have hq := hlow_w q s hs (h₃ ▸ hwp)
        rwa [hubase p s (by linarith), hubase q s (by linarith)] at h₁
      · exact smul_right_injective _ hwp (h₂.trans (by rw [h₃]))
  · -- near the boundary
    have hev : ∀ᶠ z in 𝓝 (b, s), f z.1 z.2 ≤ 1 / 4 :=
      (hf.continuous.continuousAt (x := (b, s))).eventually
        (Iic_mem_nhds (show f b s < 1 / 4 by rw [hf0 b hb s]; norm_num))
    filter_upwards [hev] with z hz
    rw [hΦu _ _ (hw_low _ _ hz), hubase z.1 z.2 (by linarith), toInfinity_padTo heN]

end ReferenceEmbedding

end StableMappingClass.Classifying
