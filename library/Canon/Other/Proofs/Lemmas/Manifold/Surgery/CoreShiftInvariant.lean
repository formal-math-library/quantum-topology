import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantShift
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EulerAbove
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagBarycentres
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFieldIndices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSweep
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldIndices

/-!
# The invariant of a shifted singular field as sweeps of flags

Let space without a link be read onto a triangulated manifold without a subcomplex and one point.
The invariant of the collar shift of the singular field of the triangulation less that of its
turned opposite is, on spanning chains on which the shifted fields of the subdivision along flags
have equal degrees, minus the signed sweeps of the segments to the flags from their last faces,
plus those from their first faces, less twice the sweep of the chain of the indices.

## Main results

* `Canon.SmoothTriangulation.exists_path_to_barycentre`
* `Canon.SmoothTriangulation.IsShiftRegions.fieldInvariant_coreShift_sub_eq_flagSweep`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A section whose reading in space vanishes at a point vanishes at its image. -/
theorem eq_zero_of_pullVector_eq_zero {f : (EuclideanSpace ℝ (Fin 3)) → M}
    {X : ∀ q : M, TangentSpace (𝓡 3) q} {x : (EuclideanSpace ℝ (Fin 3))}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (h0 : pullVector f X x = 0) : X (f x) = 0 := by
  have h := differential_pullVector (s := X) hf
  rw [h0, map_zero] at h
  exact h.symm

namespace SmoothTriangulation

variable [Nonempty M]

section Barycentres

variable (T : SmoothTriangulation 3 M) {s : Finset (Fin T.numVertices)}

/-- The coordinates of a barycentre. -/
theorem homeo_symm_extend_simplexBarycentre
    (hs : s ∈ T.complex.faces) :
    (T.homeo.symm (T.extend (simplexBarycentre s))).1 = simplexBarycentre s := by
  have hmem : simplexBarycentre s ∈ geometricRealization T.complex := mem_iUnion₂.2
    ⟨s, hs, simplexBarycentre_mem_closedSimplex (T.complex.isRelLowerSet_faces hs).1⟩
  rw [show T.extend (simplexBarycentre s) = T.homeo ⟨_, hmem⟩ from T.extend_apply ⟨_, hmem⟩,
    T.homeo.symm_apply_apply]

/-- The image of a barycentre is a barycentre. -/
theorem extend_simplexBarycentre_mem_barycentres
    (hs : s ∈ T.complex.faces) : T.extend (simplexBarycentre s) ∈ T.barycentres :=
  ⟨⟨_, mem_iUnion₂.2 ⟨_, hs, simplexBarycentre_mem_closedSimplex
    (T.complex.isRelLowerSet_faces hs).1⟩⟩, ⟨s, hs, rfl⟩, (T.extend_apply _).symm⟩

/-- The zeros of the singular field are the images of the barycentres of the simplices. -/
theorem exists_eq_extend_of_stiefelField_eq_zero {q : M} (h0 : T.stiefelField q = 0) :
    ∃ s ∈ T.complex.faces, q = T.extend (simplexBarycentre s) := by
  obtain ⟨z, ⟨s, hs, hz⟩, rfl⟩ :=
    by_contra fun hb => T.stiefelField_ne_zero_of_notMem_barycentres hb h0
  exact ⟨s, hs, by rw [← hz, T.extend_apply]⟩

end Barycentres

section Path

variable (T : SmoothTriangulation 3 M) {f : (EuclideanSpace ℝ (Fin 3)) → M}
    {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of a set that is star-shaped about a barycentre, in its star, is joined in space to
the preimage of the barycentre by a path over that set and over one simplex. -/
theorem exists_path_to_barycentre (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hZ : IsOpen Z) (hinj : InjOn f Z) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) {A : Set M}
    (hstar : ∀ x y : geometricRealization T.complex, T.homeo x ∈ A → ∀ t ∈ Icc (0 : ℝ) 1,
      (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 → T.homeo y ∈ A)
    (hA : A ⊆ T.barycentreStar s) (hAZ : A ⊆ f '' Z) {b x : (EuclideanSpace ℝ (Fin 3))} (hb : b ∈ Z)
    (hfb : f b = T.extend (simplexBarycentre s)) (hx : x ∈ Z) (hxA : f x ∈ A) :
    ∃ γ : C(unitInterval, (EuclideanSpace ℝ (Fin 3))), γ 0 = b ∧ γ 1 = x ∧
        (∀ t, γ t ∈ Z ∧ f (γ t) ∈ A) ∧
      ∃ r ∈ T.complex.faces, ∀ t, f (γ t) ∈ T.simplex r := by
  obtain ⟨e, he⟩ := exists_homeomorph_image_of_isLocalDiffeomorphAt hf hZ hinj
  have hne : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  obtain ⟨y, hy, hyx⟩ := hA hxA
  obtain ⟨t₀, ht₀, hyt⟩ := mem_iUnion₂.1 y.2
  have hst : s ⊆ t₀ := fun i hi => by
    by_contra h
    exact (hy i hi).1.ne' (hyt.2 i h)
  have hbs : simplexBarycentre s ∈ closedSimplex t₀ :=
    ⟨(simplexBarycentre_mem_closedSimplex hne).1, fun i hi =>
      (simplexBarycentre_mem_closedSimplex hne).2 i fun h => hi (hst h)⟩
  have hmem : ∀ t : unitInterval,
      (1 - (t : ℝ)) • simplexBarycentre s + (t : ℝ) • y.1 ∈ geometricRealization T.complex :=
    fun t => mem_iUnion₂.2 ⟨t₀, ht₀, convex_stdSimplex ℝ _ hbs.1 hyt.1 (sub_nonneg.2 t.2.2)
      t.2.1 (sub_add_cancel 1 _), fun i hi => by simp [hbs.2 i hi, hyt.2 i hi]⟩
  let ρ : C(unitInterval, geometricRealization T.complex) :=
    ⟨fun t => ⟨_, hmem t⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hρA : ∀ t, T.homeo (ρ t) ∈ A := fun t => by
    refine hstar y _ (hyx ▸ hxA) (1 - (t : ℝ)) ⟨sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩ ?_
    simp [ρ]
  have hfe : ∀ z, f (e.symm z : (EuclideanSpace ℝ (Fin 3))) = (z : M) := fun z =>
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply z))
  refine ⟨⟨fun t => (e.symm ⟨T.homeo (ρ t), hAZ (hρA t)⟩ : (EuclideanSpace ℝ (Fin 3))),
      continuous_subtype_val.comp
    (e.symm.continuous.comp ((T.homeo.continuous.comp ρ.continuous).subtype_mk _))⟩, ?_, ?_,
    fun t => ⟨(e.symm ⟨T.homeo (ρ t), hAZ (hρA t)⟩).2, (hfe _).symm ▸ hρA t⟩,
    t₀, ht₀, fun t => ⟨ρ t, ⟨convex_stdSimplex ℝ _ hbs.1 hyt.1 (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel 1 _), fun i hi => by simp [ρ, hbs.2 i hi, hyt.2 i hi]⟩,
      (hfe ⟨T.homeo (ρ t), hAZ (hρA t)⟩).symm⟩⟩
  · refine hinj (e.symm _).2 hb ((hfe _).trans ?_)
    change T.homeo (ρ 0) = _
    rw [hfb, ← T.extend_apply (ρ 0)]
    simp [ρ]
  · refine hinj (e.symm _).2 hx ((hfe _).trans ?_)
    change T.homeo (ρ 1) = _
    rw [← hyx]
    exact congrArg T.homeo (Subtype.ext (by simp [ρ]))

end Path

section Field

variable {T' : SmoothTriangulation 3 M} {D : Finset (Fin T'.numVertices)} {e : ℝ}
  {b R X : ∀ q : M, TangentSpace (𝓡 3) q} {f : (EuclideanSpace ℝ (Fin 3)) → M}
      {Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- A shifted field read in space is continuous off the subcomplex. -/
theorem continuousOn_pullVector_coreShift
    (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hoff : ∀ x ∈ Z, 0 < T'.offWeight D (f x))
    (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) {q | 0 < T'.offWeight D q})
    (hR : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M)) {q | 0 < T'.offWeight D q})
    (hX : Continuous fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) M)) :
    ContinuousOn (pullVector f (T'.coreShift D e b R X)) Z := by
  refine ((continuousOn_pullVector_uncurry (J := univ) hf
    (F := fun _ : ℝ => T'.coreShift D e b R X) ?_).comp
      (f := fun x : (EuclideanSpace ℝ (Fin 3)) => ((0 : ℝ), x)) (by fun_prop)
      fun x hx => ⟨trivial, hx⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  have hmaps : ∀ z : ↥((univ : Set ℝ) ×ˢ (f '' Z)), z.1.2 ∈ {q | 0 < T'.offWeight D q} := by
    intro z
    obtain ⟨-, x, hx, hq⟩ := z.2
    exact hq ▸ hoff x hx
  have hp : Continuous fun z : ↥((univ : Set ℝ) ×ˢ (f '' Z)) => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact continuous_coreShift_family hp (X := fun _ => X) (hb.comp_continuous hp hmaps)
    (hR.comp_continuous hp hmaps) (hX.comp hp)

/-- Where the segments of neighbouring fields avoid zero in the collar, a zero of the shifted
field is a zero of the field beyond the collar. -/
theorem eq_zero_of_coreShift_eq_zero (he : 0 < e) {q : M}
    (hbR : T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • b q + s • R q ≠ 0 ∧
      (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hSX : T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • T'.pushField (scaleOff D) q + s • X q ≠ 0)
    (h0 : T'.coreShift D e b R X q = 0) : 4 * e ≤ T'.offWeight D q ∧ X q = 0 := by
  have h4 : 4 * e ≤ T'.offWeight D q := le_of_not_gt fun hlt =>
    coreShift_ne_zero he (fun s hs => (hbR hlt s hs).1) (fun s hs => (hbR hlt s hs).2) (hSX hlt) h0
  exact ⟨h4, by rwa [coreShift_of_ge he h4] at h0⟩

/-- Beyond the collar the shifted field is the field. -/
theorem eventually_coreShift_eq (he : 0 < e) {q : M}
    (h : 4 * e < T'.offWeight D q) {Y : ∀ q : M, TangentSpace (𝓡 3) q}
    (hY : ∀ᶠ p in 𝓝 q, X p = Y p) : ∀ᶠ p in 𝓝 q, T'.coreShift D e b R X p = Y p := by
  filter_upwards [hY, (continuous_offWeight D).continuousAt.eventually_const_lt h] with p hp hlt
  rw [coreShift_of_ge he hlt.le, hp]

end Field

namespace IsShiftRegions

open FieldDegree Link

variable [T2Space M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}
  {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}
  (hR : T.IsShiftRegions T' C F A B θ χ ε)
  {ι : Type*} {face : ι → Finset (Fin T.numVertices)}
  (hF : range F = T.complex.faces) (hrange : ∀ A, (∃ r, face r = A) ↔ A ∈ T.complex.faces)
include hR hF hrange

omit [T2Space M] in
/-- The barycentres of the faces off the subcomplex and of the flags that end off it lie in the
parts of these faces and of their last faces, and of their first faces for the hybrid. -/
theorem flag_mem_parts :
    (∀ r, ¬face r ⊆ C → T.extend (simplexBarycentre (face r)) ∈ A (face r) ∩ B (face r)) ∧
      ∀ φ : EndingFlag (fun r s => face r ⊂ face s) (fun r => ¬face r ⊆ C) 3,
        EndingFlag.simplexOf F φ ∈ T'.complex.faces →
        T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ)) ∈ A (face φ.last) ∧
        (¬face φ.first ⊆ C →
          T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ)) ∈ B (face φ.first) ∧
          ∃ j ∉ C, ∀ i, (T.homeo.symm (T'.extend (simplexBarycentre
              (EndingFlag.simplexOf F φ)))).1 i ≤
            (T.homeo.symm (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ)))).1 j) := by
  classical
  have h := hR.linear
  obtain ⟨-, hm0, hm1, -⟩ := T.mixField_spec T' _ h.exists_linear 1
  obtain ⟨-, hm0', hm1', -⟩ := T.mixField_spec T' _ h.exists_linear (-1)
  have hvert : ∀ r, ∃ v, F v = face r := fun r => hF.ge ((hrange _).1 ⟨r, rfl⟩)
  refine ⟨fun r hr => ?_, fun φ hσ => ?_⟩
  · have hfr := (hrange _).1 ⟨r, rfl⟩
    have hne := (T.complex.isRelLowerSet_faces hfr).1
    have hpos : 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
        (T.extend (simplexBarycentre (face r))) := by
      obtain ⟨i, hi, hiC⟩ := Finset.not_subset.1 hr
      exact (h.offWeight_pos_iff C _).2 ⟨i, hiC, by
        rw [T.homeo_symm_extend_simplexBarycentre hfr]; simpa [simplexBarycentre, hne.ne_empty]⟩
    have hz := T.stiefelField_eq_zero_of_mem_barycentres
      (T.extend_simplexBarycentre_mem_barycentres hfr)
    obtain ⟨s, -, -, hsupp, hA⟩ := hR.zero_mem _ hpos 0 (left_mem_Icc.2 zero_le_one)
      (by rw [hm0, one_smul, hz])
    obtain ⟨s', -, -, hmax, hB⟩ := hR.hybrid_zero_mem _ hpos 0 (left_mem_Icc.2 zero_le_one)
      (by rw [zero_mul, hm0', hz, smul_zero])
    refine ⟨?_, ?_⟩
    · rwa [show s = face r from Finset.ext fun i => by
        rw [hsupp, T.homeo_symm_extend_simplexBarycentre hfr]
        simp [simplexBarycentre, hne.ne_empty]] at hA
    · rwa [show s' = face r from Finset.ext fun i => ?_] at hB
      rw [hmax, T.homeo_symm_extend_simplexBarycentre hfr]
      constructor
      rotate_left
      · intro hi j
        simp only [simplexBarycentre, if_pos hi]
        split_ifs <;> first | exact le_rfl | positivity
      · intro hi
        obtain ⟨j, hj⟩ := hne
        by_contra hir
        have := hi j
        simp only [simplexBarycentre, if_pos hj, if_neg hir] at this
        exact this.not_gt (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, hj⟩)))
  · have hY := h.homeo_symm_extend_simplexOf hσ
    have hpos : 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
        (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ))) := by
      obtain ⟨i, hi, hiC⟩ := Finset.not_subset.1 φ.mem_last
      exact (h.offWeight_pos_iff C _).2 ⟨i, hiC, by
        rw [hY]; exact (EndingFlag.sum_smul_ne_zero_iff hvert h.nonempty i).2 hi⟩
    have hz := T'.stiefelField_eq_zero_of_mem_barycentres
      (T'.extend_simplexBarycentre_mem_barycentres hσ)
    obtain ⟨s, -, -, hsupp, hA⟩ :=
      hR.zero_mem _ hpos 1 (right_mem_Icc.2 zero_le_one) (by rw [hm1, hz])
    refine ⟨by rwa [show face φ.last = s from Finset.ext fun i => by
      rw [hsupp, hY, EndingFlag.sum_smul_ne_zero_iff hvert h.nonempty i]], fun hφ => ?_⟩
    obtain ⟨j, hj, hjC⟩ := Finset.not_subset.1 hφ
    have hle : ∀ i, (T.homeo.symm (T'.extend (simplexBarycentre
          (EndingFlag.simplexOf F φ)))).1 i ≤
        (T.homeo.symm (T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ)))).1 j := fun i => by
      rw [hY]; exact (EndingFlag.forall_le_iff_mem_first hvert h.nonempty j).2 hj i
    obtain ⟨s', -, -, hmax, hB⟩ := hR.hybrid_zero_mem _ hpos 1 (right_mem_Icc.2 zero_le_one)
      (by rw [one_mul, hR.cutOff_eq_one _ ⟨j, hjC, fun i => (hle i).trans
        (by linarith [hR.margin_pos])⟩, hm1', hz])
    exact ⟨by rwa [show face φ.first = s' from Finset.ext fun i => by
      rw [hmax, hY, EndingFlag.forall_le_iff_mem_first hvert h.nonempty i]], j, hjC, hle⟩

variable (hface : Injective face)
  {L : Link} {f : (EuclideanSpace ℝ (Fin 3)) → M} (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt
      (𝓡 3) (𝓡 3) ∞ f x)
  (hinj : InjOn f L.complement) {D : Finset (Fin T'.numVertices)}
  (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
  (hoff : ∀ x ∈ L.complement, 0 < T'.offWeight D (f x))
  {e : ℝ} (he : 0 < e) (he4 : 4 * e < ε) {b R : ∀ q : M, TangentSpace (𝓡 3) q}
  (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M)) {q | 0 < T'.offWeight D q})
  (hR' : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M)) {q | 0 < T'.offWeight D q})
  (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
    (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
include hface hf hinj hD hoff he he4 hb hR' hbR

omit [T2Space M] in
/-- The zeros and indices of the shifted singular field read in space. -/
theorem isSingularField_coreShift [Fintype ι] {dim : ι → ℕ}
    (hcard : ∀ r, (face r).card = dim r + 1) {pt : {r // ¬face r ⊆ C} → (EuclideanSpace ℝ (Fin 3))}
    (hpt : ∀ r, pt r ∈ L.complement ∧ f (pt r) = T.extend (simplexBarycentre (face r.1))) :
    ∃ hu : Injective pt,
      IsSingularField L.complement (pullVector f (T'.coreShift D e b R T.stiefelField))
        (Finset.univ.map ⟨pt, hu⟩) ∧
      ∑ x ∈ Finset.univ.map ⟨pt, hu⟩,
          fieldIndex (pullVector f (T'.coreShift D e b R T.stiefelField)) x • pointChain x =
        ∑ r, (-1 : ℤ) ^ dim r.1 • pointChain (pt r) := by
  subst hD
  have hfr : ∀ r, face r ∈ T.complex.faces := fun r => (hrange _).1 ⟨r, rfl⟩
  obtain ⟨hmc, hm0, -, -⟩ := T.mixField_spec T' _ hR.linear.exists_linear 1
  have hu : Injective pt := fun r r' e' => Subtype.ext (hface
    (T.eq_of_extend_simplexBarycentre_eq (hfr r.1) (hfr r'.1)
      (by rw [← (hpt r).2, ← (hpt r').2, e'])))
  have hTc : Continuous fun x => (⟨x, T.stiefelField x⟩ : TangentBundle (𝓡 3) M) :=
    (hmc.comp (by fun_prop : Continuous fun x : M => ((0 : ℝ), x))).congr fun x => by simp [hm0]
  refine ⟨hu, isSingularField_image_and_sum_fieldIndex L.isCompact_image.isClosed.isOpen_compl
    (continuousOn_pullVector_coreShift hf hoff hb hR' hTc) hu (fun r => (hpt r).1)
    (fun x hx h0 => ?_) fun r => ?_⟩
  · obtain ⟨-, hz⟩ := eq_zero_of_coreShift_eq_zero he (fun h4 => hbR _ (hoff x hx) h4)
      (fun h4 s hs' => by
        simpa [hm0] using hR.segment_ne_zero _ (hoff x hx) (h4.trans he4) 0
          (left_mem_Icc.2 zero_le_one) s hs')
      (eq_zero_of_pullVector_eq_zero (hf x hx) h0)
    obtain ⟨s, hs, hxs⟩ := T.exists_eq_extend_of_stiefelField_eq_zero hz
    obtain ⟨r, rfl⟩ := (hrange s).2 hs
    have hr : ¬face r ⊆ C := fun hC => by
      obtain ⟨i, hiC, hi⟩ := (hR.linear.offWeight_pos_iff C _).1 (hoff x hx)
      rw [hxs, T.homeo_symm_extend_simplexBarycentre hs] at hi
      exact hiC (hC (by_contra fun hn => hi (by simp [simplexBarycentre, hn])))
    exact ⟨⟨r, hr⟩, hinj (hpt _).1 hx ((hpt _).2.trans hxs.symm)⟩
  · rw [show dim r.1 = (face r.1).card - 1 by rw [hcard]; rfl]
    refine T.fieldIndex_pullVector_of_eventuallyEq (hf _ (hpt r).1) (hfr r.1) (hpt r).2
      (eventually_coreShift_eq he ?_ (Eventually.of_forall fun _ => rfl))
    rw [(hpt r).2]
    exact he4.trans_le (hR.parts.le_offWeight _ (hfr r.1) r.2 _
      ((hR.flag_mem_parts hF hrange).1 r.1 r.2).1)

variable [Fintype ι] {u : EndingFlag (fun r s => face r ⊂ face s) (fun r => ¬face r ⊆ C) 3 →
    (EuclideanSpace ℝ (Fin 3))}
  (hm : ∀ r, (face r).card ≤ 3 + 1)
  (hu : ∀ φ, u φ ∈ L.complement ∧ EndingFlag.simplexOf F φ ∈ T'.complex.faces ∧
    f (u φ) = T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ)))
include hm hu

omit [T2Space M] in
open scoped Classical in
/-- The zeros and indices of the shifted singular field of the subdivision read in space. -/
theorem isSingularField_coreShift_subdivision :
    ∃ hi : Injective u,
      IsSingularField L.complement (pullVector f (T'.coreShift D e b R T'.stiefelField))
        (Finset.univ.map ⟨u, hi⟩) ∧
      ∑ x ∈ Finset.univ.map ⟨u, hi⟩,
          fieldIndex (pullVector f (T'.coreShift D e b R T'.stiefelField)) x • pointChain x =
        ∑ φ, (-1 : ℤ) ^ φ.deg • pointChain (u φ) := by
  subst hD
  have h := hR.linear
  obtain ⟨hmc, -, hm1, -⟩ := T.mixField_spec T' _ h.exists_linear 1
  have hvert : ∀ r, ∃ v, F v = face r := fun r => hF.ge ((hrange _).1 ⟨r, rfl⟩)
  have hi : Injective u := fun φ ψ e' => EndingFlag.simplexOf_injective hvert h.injective hface
    (T'.eq_of_extend_simplexBarycentre_eq (hu φ).2.1 (hu ψ).2.1
      (by rw [← (hu φ).2.2, ← (hu ψ).2.2, e']))
  have hTc : Continuous fun x => (⟨x, T'.stiefelField x⟩ : TangentBundle (𝓡 3) M) :=
    (hmc.comp (by fun_prop : Continuous fun x : M => ((1 : ℝ), x))).congr fun x => by simp [hm1]
  refine ⟨hi, isSingularField_image_and_sum_fieldIndex L.isCompact_image.isClosed.isOpen_compl
    (continuousOn_pullVector_coreShift hf hoff hb hR' hTc) hi (fun φ => (hu φ).1)
    (fun x hx h0 => ?_) fun φ => ?_⟩
  · obtain ⟨-, hz⟩ := eq_zero_of_coreShift_eq_zero he (fun h4 => hbR _ (hoff x hx) h4)
      (fun h4 s hs' => by
        simpa [hm1] using hR.segment_ne_zero _ (hoff x hx) (h4.trans he4) 1
          (right_mem_Icc.2 zero_le_one) s hs')
      (eq_zero_of_pullVector_eq_zero (hf x hx) h0)
    obtain ⟨φ, -, hφ, -⟩ := exists_flag_of_stiefelField_eq_zero h.exists_linear h.nonempty
      h.injective h.chain hface hm hvert (fun v => (hrange _).2 (hF.le ⟨v, rfl⟩))
      (q := fun r => ¬face r ⊆ C) (fun _ => Iff.rfl) (T.homeo.symm (f x))
      (by rwa [T.homeo.apply_symm_apply]) ((h.offWeight_pos_iff C _).1 (hoff x hx))
    rw [T.homeo.apply_symm_apply] at hφ
    exact ⟨φ, hinj (hu φ).1 hx ((hu φ).2.2.trans hφ.symm)⟩
  · rw [show φ.deg = (EndingFlag.simplexOf F φ).card - 1 by
      rw [EndingFlag.card_simplexOf hvert h.injective]; rfl]
    refine T'.fieldIndex_pullVector_of_eventuallyEq (hf _ (hu φ).1) (hu φ).2.1 (hu φ).2.2
      (eventually_coreShift_eq he ?_ (Eventually.of_forall fun _ => rfl))
    rw [(hu φ).2.2]
    exact he4.trans_le (hR.parts.le_offWeight _ ((hrange _).1 ⟨φ.last, rfl⟩) φ.mem_last _
      ((hR.flag_mem_parts hF hrange).2 φ (hu φ).2.1).1)

omit [T2Space M] in
open scoped Classical in
/-- The zeros and indices of the shifted opposite hybrid read in space. -/
theorem isSingularField_coreShift_hybrid :
    ∃ hi : Injective fun φ : {φ : EndingFlag (fun r s => face r ⊂ face s)
        (fun r => ¬face r ⊆ C) 3 // ¬face φ.first ⊆ C} => u φ.1,
      IsSingularField L.complement (pullVector f (T'.coreShift D e b R
          fun q => -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
        (Finset.univ.map ⟨_, hi⟩) ∧
      ∑ x ∈ Finset.univ.map ⟨_, hi⟩, fieldIndex (pullVector f (T'.coreShift D e b R
          fun q => -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q)) x •
            pointChain x =
        ∑ φ : {φ : EndingFlag (fun r s => face r ⊂ face s)
          (fun r => ¬face r ⊆ C) 3 // ¬face φ.first ⊆ C},
            (-(-1 : ℤ) ^ φ.1.deg) • pointChain (u φ.1) := by
  obtain ⟨hi, -⟩ := hR.isSingularField_coreShift_subdivision hF hrange hface hf hinj hD hoff he
    he4 hb hR' hbR hm hu
  subst hD
  have h := hR.linear
  obtain ⟨-, hm0, -, -⟩ := T.mixField_spec T' _ h.exists_linear 1
  obtain ⟨hmc, hm0', hm1', -⟩ := T.mixField_spec T' _ h.exists_linear (-1)
  have hvert : ∀ r, ∃ v, F v = face r := fun r => hF.ge ((hrange _).1 ⟨r, rfl⟩)
  have hYc : Continuous fun x => (⟨x, -T.mixField T' (fun v => simplexBarycentre (F v)) (-1)
      (χ x) x⟩ : TangentBundle (𝓡 3) M) :=
    (NonsingularVectorField.continuous_smul_family (c := fun _ => (-1 : ℝ))
      (hmc.comp (by fun_prop : Continuous fun x : M => (χ x, x))) continuous_const).congr
      fun x => by simp
  refine ⟨hi.comp Subtype.val_injective,
    isSingularField_image_and_sum_fieldIndex L.isCompact_image.isClosed.isOpen_compl
      (continuousOn_pullVector_coreShift hf hoff hb hR' hYc) (hi.comp Subtype.val_injective)
      (fun φ => (hu φ.1).1) (fun x hx h0 => ?_) fun φ => ?_⟩
  · obtain ⟨-, hz⟩ := eq_zero_of_coreShift_eq_zero he (fun h4 => hbR _ (hoff x hx) h4)
      (fun h4 s hs' => by
        simpa [hm0, hm0', hR.cutOff_eq_zero _ (h4.trans he4)] using
          hR.segment_ne_zero _ (hoff x hx) (h4.trans he4) 0 (left_mem_Icc.2 zero_le_one) s hs')
      (eq_zero_of_pullVector_eq_zero (hf x hx) h0)
    rw [neg_eq_zero] at hz
    obtain ⟨s, -, hsC, hmax, -⟩ :=
      hR.hybrid_zero_mem _ (hoff x hx) 1 (right_mem_Icc.2 zero_le_one) (by rwa [one_mul])
    obtain ⟨i, hi₀, hiC⟩ := Finset.not_subset.1 hsC
    have hi' := (hmax i).1 hi₀
    rw [hR.cutOff_eq_one _ ⟨i, hiC, fun j => (hi' j).trans (by linarith [hR.margin_pos])⟩,
      hm1'] at hz
    obtain ⟨φ, -, hφ, hφq⟩ := exists_flag_of_stiefelField_eq_zero h.exists_linear h.nonempty
      h.injective h.chain hface hm hvert (fun v => (hrange _).2 (hF.le ⟨v, rfl⟩))
      (q := fun r => ¬face r ⊆ C) (fun _ => Iff.rfl) (T.homeo.symm (f x))
      (by rwa [T.homeo.apply_symm_apply]) ((h.offWeight_pos_iff C _).1 (hoff x hx))
    rw [T.homeo.apply_symm_apply] at hφ
    exact ⟨⟨φ, hφq ⟨i, hiC, hi'⟩⟩, hinj (hu φ).1 hx ((hu φ).2.2.trans hφ.symm)⟩
  · obtain ⟨hA, hB⟩ := (hR.flag_mem_parts hF hrange).2 φ.1 (hu φ.1).2.1
    obtain ⟨-, j, hjC, hj⟩ := hB φ.2
    rw [← (hu φ.1).2.2] at hA hj
    rw [show φ.1.deg = (EndingFlag.simplexOf F φ.1).card - 1 by
      rw [EndingFlag.card_simplexOf hvert h.injective]; rfl]
    refine T'.fieldIndex_pullVector_of_eventuallyEq_neg (hf _ (hu φ.1).1) (hu φ.1).2.1
      (hu φ.1).2.2 (eventually_coreShift_eq he (he4.trans_le (hR.parts.le_offWeight _
        ((hrange _).1 ⟨φ.1.last, rfl⟩) φ.1.mem_last _ hA)) ?_)
    have hc : ∀ i, Continuous fun x => (T.homeo.symm x).1 i := fun i =>
      ((continuous_apply i).comp continuous_subtype_val).comp T.homeo.symm.continuous
    have hev : ∀ᶠ x in 𝓝 (f (u φ.1)), ∀ i,
        (T.homeo.symm x).1 i < (T.homeo.symm x).1 j + θ :=
      Filter.eventually_all.2 fun i => (hc i).continuousAt.eventually_lt
        ((hc j).add continuous_const).continuousAt
        ((hj i).trans_lt (lt_add_of_pos_right _ hR.margin_pos))
    filter_upwards [hev] with x hx
    rw [hR.cutOff_eq_one x ⟨j, hjC, fun i => (hx i).le⟩, hm1']

end IsShiftRegions

namespace IsShiftRegions

open FieldDegree Link

variable [T2Space M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}
  {A B : Finset (Fin T.numVertices) → Set M} {θ : ℝ} {χ : C(M, ℝ)} {ε : ℝ}

open scoped Classical in
/-- The invariant of the shifted singular field with a chain of its indices less that of its
turned opposite is the signed sum of the sweeps of the segments to the flags from their last and
first faces, less twice the sweep of the chain, on spanning chains on which the shifted fields of
the subdivision have equal degrees. -/
theorem fieldInvariant_coreShift_sub_eq_flagSweep (hR : T.IsShiftRegions T' C F A B θ χ ε)
    (hF : range F = T.complex.faces)
    (hchains : ∀ σ : Finset (Fin T'.numVertices), σ.Nonempty →
      (∀ v ∈ σ, ∀ w ∈ σ, F v ⊆ F w ∨ F w ⊆ F v) → σ ∈ T'.complex.faces)
    {ι : Type*} [Fintype ι] {face : ι → Finset (Fin T.numVertices)} (hface : Injective face)
    (hrange : ∀ A, (∃ r, face r = A) ↔ A ∈ T.complex.faces) {dim : ι → ℕ}
    (hcard : ∀ r, (face r).card = dim r + 1) {d : ι → ι → ℤ} {o : ι → ℤ}
    (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
        (hτ : L.IsOpenTubeFamily τ)
    (hs : ∀ i, tubeSign (τ i) ≠ 0) {f : (EuclideanSpace ℝ (Fin 3)) → M}
        {D : Finset (Fin T'.numVertices)}
    (hD : D = Finset.univ.filter fun v => ¬F v ⊆ C)
    (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinj : InjOn f L.complement) {q₀ : M}
    (hq₀ : ∀ s ∈ T.complex.faces, ¬s ⊆ C → q₀ ∉ A s ∪ B s)
    (hcore : f '' L.complement = {q | 0 < T'.offWeight D q} \ {q₀})
    {e : ℝ} (he : 0 < e) (he4 : 4 * e < ε) {b R : ∀ q : M, TangentSpace (𝓡 3) q}
    (hb : ContinuousOn (fun q => (⟨q, b q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hR' : ContinuousOn (fun q => (⟨q, R q⟩ : TangentBundle (𝓡 3) M))
      {q | 0 < T'.offWeight D q})
    (hbR : ∀ q, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hcollar : ∀ x ∈ thinCollar τ (3 / 4), T'.offWeight D (f x) ≤ e)
    (hcol : EqOn (pullVector f b) (collarField τ) (thinCollar τ (3 / 4)))
    {pt : ι → (EuclideanSpace ℝ (Fin 3))}
    (hpt : ∀ r, ¬face r ⊆ C → pt r ∈ L.complement ∧
      f (pt r) = T.extend (simplexBarycentre (face r)))
    {ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hξ : ξ ∈ chainsOf fun σ : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => ∀ t, σ t ∉
        thinCollar τ (1 / 4))
    (hξb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 ξ = ∑ r ∈ Finset.univ.filter
        (fun r => ¬face r ⊆ C),
      (-1 : ℤ) ^ dim r • pointChain (pt r))
    {S cb : Fin L.numComponents → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : ∀ i, S i ∈ chainsWithin
      {x | x ∈ L.complement ∧ f x ∉ T.barycentres ∧ f x ∉ T'.barycentres} 2)
    (hSK : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i) ∈ chainsWithin
        (thinCollar τ (1 / 4)) 1)
    (hcb : ∀ i, cb i ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hcbS : ∀ i, singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (cb i) =
      fieldPush (collarField τ) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 (S i)))
    (hdeg : ∀ i,
      sphereDegree (fieldPush (pullVector f (T'.coreShift D e b R T'.stiefelField)) 2 (S i) -
          cb i) =
        sphereDegree (fieldPush (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R
          fun q => -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
          (collarRadial τ) (turnWeight τ)) 2 (S i) - cb i))
    {W : M → M → Fin L.numComponents → ℤ}
    (hW : ∀ i, ∀ s ∈ T.complex.faces, ¬s ⊆ C → ∀ γ : C(unitInterval, (EuclideanSpace ℝ (Fin 3))),
      ((∀ t, γ t ∈ L.complement ∧ f (γ t) ∈ A s) ∨ ∀ t, γ t ∈ L.complement ∧ f (γ t) ∈ B s) →
      (∃ r ∈ T.complex.faces, ∀ t, f (γ t) ∈ T.simplex r) →
      f (γ 0) = T.extend (simplexBarycentre s) → f (γ 1) ∈ T'.barycentres →
      sweepDegree (S i) (pathSimplex γ).toChain = W (f (γ 0)) (f (γ 1)) i) :
    let g₁ := pullVector f (T'.coreShift D e b R T.stiefelField)
    let bary : ι → M := fun r => T.extend (simplexBarycentre (face r))
    let bp : EndingFlag (fun r s => face r ⊂ face s) (fun r => ¬face r ⊆ C) 3 → M := fun φ =>
      T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ))
    (fun i => fieldInvariant g₁ (S i) (cb i) ξ -
        fieldInvariant (FieldDegree.turnedField g₁ (collarRadial τ) (turnWeight τ)) (S i) (cb i)
          (-ξ)) =
      (-(∑ φ : EndingFlag (fun r s => face r ⊂ face s) (fun r => ¬face r ⊆ C) 3,
          (-1 : ℤ) ^ φ.deg • W (bary φ.last) (bp φ)) +
        ∑ φ : {φ : EndingFlag (fun r s => face r ⊂ face s) (fun r => ¬face r ⊆ C) 3 //
            ¬face φ.first ⊆ C},
          (-1 : ℤ) ^ φ.1.deg • W (bary φ.1.first) (bp φ.1)) +
        (-2 : ℤ) • fun i => sweepDegree (S i) ξ := by
  intro g₁ bary bp
  let q : ι → Prop := fun r => ¬face r ⊆ C
  let lt : ι → ι → Prop := fun r s => face r ⊂ face s
  have hvert : ∀ r, ∃ v, F v = face r := fun r => hF.ge ((hrange _).1 ⟨r, rfl⟩)
  have hfr : ∀ r, face r ∈ T.complex.faces := fun r => (hrange _).1 ⟨r, rfl⟩
  have hup : ∀ {r s}, ¬face r ⊆ C → face r ⊂ face s → ¬face s ⊆ C :=
    fun hr hrs hs => hr (hrs.subset.trans hs)
  have hm : ∀ r, (face r).card ≤ 3 + 1 := fun r => by
    rw [hcard]; exact Nat.succ_le_succ (hE.deg_le r)
  obtain ⟨hbary, hflag⟩ := hR.flag_mem_parts hF hrange
  have hσ : ∀ φ : EndingFlag lt q 3, EndingFlag.simplexOf F φ ∈ T'.complex.faces := fun φ =>
    hchains _ (EndingFlag.simplexOf_nonempty hvert)
      fun v hv w hw => EndingFlag.subset_or_subset_of_mem hv hw
  have hoff : ∀ x ∈ L.complement, 0 < T'.offWeight D (f x) := fun x hx =>
    (hcore.subset (mem_image_of_mem f hx)).1
  have hεD : ∀ s ∈ T.complex.faces, ¬s ⊆ C → ∀ x ∈ A s ∪ B s, ε ≤ T'.offWeight D x :=
    fun s hs hsC x hx => hD ▸ hx.elim (hR.parts.le_offWeight s hs hsC x)
      (hR.hybridParts.le_offWeight s hs hsC x)
  have him : ∀ r, ¬face r ⊆ C → A (face r) ∪ B (face r) ⊆ f '' L.complement := fun r hr x hx =>
    hcore ▸ ⟨hR.pos.trans_le (hεD _ (hfr r) hr x hx), fun e' => hq₀ _ (hfr r) hr (e' ▸ hx)⟩
  choose u huZ hfu using fun φ : EndingFlag lt q 3 =>
    him φ.last φ.mem_last (Or.inl (hflag φ (hσ φ)).1)
  have hu : ∀ φ : EndingFlag lt q 3, u φ ∈ L.complement ∧
      EndingFlag.simplexOf F φ ∈ T'.complex.faces ∧
        f (u φ) = T'.extend (simplexBarycentre (EndingFlag.simplexOf F φ)) :=
    fun φ => ⟨huZ φ, hσ φ, hfu φ⟩
  obtain ⟨hpt_inj, hP₀, hsum₀⟩ := hR.isSingularField_coreShift hF hrange hface hf hinj hD hoff
    he he4 hb hR' hbR hcard (pt := fun r => pt r.1) fun r => hpt r.1 r.2
  obtain ⟨hu_inj, hP₁, hsum₁⟩ := hR.isSingularField_coreShift_subdivision hF hrange hface hf hinj
    hD hoff he he4 hb hR' hbR hm hu
  obtain ⟨hu₂_inj, hP₂, hsum₂⟩ := hR.isSingularField_coreShift_hybrid hF hrange hface hf hinj
    hD hoff he he4 hb hR' hbR hm hu
  -- the paths to the flags from their last and first faces
  have hZo : IsOpen L.complement := L.isCompact_image.isClosed.isOpen_compl
  choose γ hγ₀ hγ₁ hγ hγs using fun φ : EndingFlag lt q 3 =>
    T.exists_path_to_barycentre hf hZo hinj (hfr φ.last)
      (hR.parts.starShaped _ (hfr _) φ.mem_last) (hR.parts.subset_star _ (hfr _) φ.mem_last)
      (subset_union_left.trans (him _ φ.mem_last))
      (hpt _ φ.mem_last).1 (hpt _ φ.mem_last).2 (huZ φ) ((hfu φ).symm ▸ (hflag φ (hσ φ)).1)
  have hex : ∀ φ : EndingFlag lt q 3, ∃ γ : C(unitInterval, (EuclideanSpace ℝ (Fin 3))), q φ.first →
      γ 0 = pt φ.first ∧ γ 1 = u φ ∧ (∀ t, γ t ∈ L.complement ∧ f (γ t) ∈ B (face φ.first)) ∧
        ∃ r ∈ T.complex.faces, ∀ t, f (γ t) ∈ T.simplex r :=
    fun φ => by
      by_cases hφ : q φ.first
      · obtain ⟨γ', h'⟩ := T.exists_path_to_barycentre hf hZo hinj (hfr φ.first)
          (hR.hybridParts.starShaped _ (hfr _) hφ) (hR.hybridParts.subset_star _ (hfr _) hφ)
          (subset_union_right.trans (him _ hφ)) (hpt _ hφ).1 (hpt _ hφ).2 (huZ φ)
          ((hfu φ).symm ▸ ((hflag φ (hσ φ)).2 hφ).1)
        exact ⟨γ', fun _ => h'⟩
      · exact ⟨ContinuousMap.const _ 0, fun h' => absurd h' hφ⟩
  choose δ hδ using hex
  have hbd : ∀ γ : C(unitInterval, (EuclideanSpace ℝ (Fin 3))), singularBoundary
      (EuclideanSpace ℝ (Fin 3)) 0 (pathSimplex γ).toChain =
      pointChain (γ 1) - pointChain (γ 0) := fun γ => singularBoundary_pathSimplex γ
  have hξb' : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 ξ =
      ∑ r ∈ Finset.univ.filter q, (-1 : ℤ) ^ dim r • pointChain (pt r) := hξb
  have hζ₁ := (EndingFlag.singularBoundary_add_sum_last (lt := lt) (q := q) (m := 3)
    (c := fun r => (-1 : ℤ) ^ dim r) pt u hξb'
    (fun r hr => EndingFlag.sum_last_eq_neg_one_pow hface hcard
      (fun s A hA hne => (hrange A).2 ((T.complex.isRelLowerSet_faces (hfr s)).2 hA hne))
      hE.deg_le hr)
    (fun φ => (pathSimplex (γ φ)).toChain) fun φ => by rw [hbd, hγ₀, hγ₁]).trans hsum₁.symm
  have hζ₂ := EndingFlag.singularBoundary_add_sum_first (lt := lt) (q := q) (m := 3)
    (c := fun r => (-1 : ℤ) ^ dim r) pt u hξb'
    (fun r hr => hE.sum_first_eq_neg_one_pow (by decide) hup hr)
    (fun φ => (pathSimplex (δ φ)).toChain) fun φ hφ => by
      rw [hbd, (hδ φ hφ).1, (hδ φ hφ).2.1]
  have hv : ∀ γ : C(unitInterval, (EuclideanSpace ℝ (Fin 3))), pathSimplex γ (stdSimplex.vertex 0)
      = γ 0 ∧
      pathSimplex γ (stdSimplex.vertex 1) = γ 1 := fun γ => by
    constructor <;> refine congrArg γ (Subtype.ext ?_) <;> simp [stdSimplex.vertex]
  set P₀ := Finset.univ.map ⟨fun r : {r // q r} => pt r.1, hpt_inj⟩
  set P₁ := Finset.univ.map ⟨u, hu_inj⟩
  set P₂ := Finset.univ.map ⟨fun φ : {φ : EndingFlag lt q 3 // q φ.first} => u φ.1, hu₂_inj⟩
  have hξ₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 ξ = ∑ x ∈ P₀,
      fieldIndex (pullVector f (T'.coreShift D e b R T.stiefelField)) x • pointChain x := by
    rw [hξb', hsum₀]
    exact Finset.sum_subtype _ (by simp [q]) fun r => (-1 : ℤ) ^ dim r • pointChain (pt r)
  have hpm : ∀ r, q r → pt r ∈ P₀ := fun r hr =>
    Finset.mem_map.2 ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
  have hSoff : ∀ i, ∀ Q : Finset (EuclideanSpace ℝ (Fin 3)), Q ⊆ P₀ ∪ P₁ →
      S i ∈ chainsWithin (L.complement \ ↑Q) 2 := fun i Q hQ => by
    suffices hsub : {x | x ∈ L.complement ∧ f x ∉ T.barycentres ∧ f x ∉ T'.barycentres} ⊆
        L.complement \ ↑Q from chainsWithin_mono hsub (hS i)
    refine fun x hx => ⟨hx.1, fun hxQ => ?_⟩
    rcases Finset.mem_union.1 (hQ hxQ) with hm' | hm'
    · obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hm'
      exact hx.2.1 ((hpt _ r.2).2.symm ▸ T.extend_simplexBarycentre_mem_barycentres (hfr r.1))
    · obtain ⟨φ, -, rfl⟩ := Finset.mem_map.1 hm'
      exact hx.2.2 ((hfu φ).symm ▸ T'.extend_simplexBarycentre_mem_barycentres (hσ φ))
  have hP₂₁ : P₂ ⊆ P₁ := fun x hx => by
    obtain ⟨φ, -, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_map.2 ⟨φ.1, Finset.mem_univ _, rfl⟩
  have hI : ∀ i, fieldInvariant (pullVector f (T'.coreShift D e b R T'.stiefelField)) (S i) (cb i)
        (ξ + ∑ φ : EndingFlag lt q 3, (-1 : ℤ) ^ φ.deg • (pathSimplex (γ φ)).toChain) =
      fieldInvariant g₁ (S i) (cb i) ξ := fun i =>
    hR.fieldInvariant_coreShift_eq hτ hs hD hf hinj hq₀ hcore he he4.le hb hR' hbR hcollar hcol
      (Q := P₀ ∪ P₁) hP₀ Finset.subset_union_left Finset.subset_union_right
      (hSoff i _ subset_rfl) (hSK i) (hcb i) (hcbS i) hξ hξ₀
      (fun x hx => by
        rcases Finset.mem_union.1 hx with hm' | hm'
        · obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hm'
          exact ⟨face r.1, hfr _, r.2, (hpt _ r.2).2.symm ▸ (hbary r.1 r.2).1⟩
        · obtain ⟨φ, -, rfl⟩ := Finset.mem_map.1 hm'
          exact ⟨face φ.last, hfr _, φ.mem_last, (hfu φ).symm ▸ (hflag φ (hσ φ)).1⟩)
      hP₁
      (sum_mem fun φ _ => zsmul_mem (toChain_mem_chainsOf
        ⟨Finset.mem_union_left _ (by rw [(hv _).1, hγ₀]; exact hpm _ φ.mem_last),
          Finset.mem_union_right _ (by
            rw [(hv _).2, hγ₁]; exact Finset.mem_map.2 ⟨φ, Finset.mem_univ _, rfl⟩),
          fun t => ⟨face φ.last, hfr _, φ.mem_last, hγ φ _⟩⟩) _)
      hζ₁
  have hI' : ∀ i, fieldInvariant (FieldDegree.turnedField (pullVector f (T'.coreShift D e b R
          fun q => -T.mixField T' (fun v => simplexBarycentre (F v)) (-1) (χ q) q))
          (collarRadial τ) (turnWeight τ)) (S i) (cb i)
        (-ξ + ∑ φ : {φ : EndingFlag lt q 3 // q φ.first},
          (-1 : ℤ) ^ φ.1.deg • (pathSimplex (δ φ.1)).toChain) =
      fieldInvariant (FieldDegree.turnedField g₁ (collarRadial τ) (turnWeight τ)) (S i) (cb i)
        (-ξ) := fun i =>
    hR.fieldInvariant_turned_coreShift_eq hτ hs hD hf hinj hq₀ hcore he he4.le hb hR' hbR hcollar
      hcol (Q := P₀ ∪ P₂) hP₀ Finset.subset_union_left Finset.subset_union_right
      (hSoff i _ (Finset.union_subset_union_right hP₂₁)) (hSK i) (hcb i) (hcbS i) hξ hξ₀
      (fun x hx => by
        rcases Finset.mem_union.1 hx with hm' | hm'
        · obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hm'
          exact ⟨face r.1, hfr _, r.2, (hpt _ r.2).2.symm ▸ (hbary r.1 r.2).2⟩
        · obtain ⟨φ, -, rfl⟩ := Finset.mem_map.1 hm'
          exact ⟨face φ.1.first, hfr _, φ.2, (hfu φ.1).symm ▸ ((hflag φ.1 (hσ φ.1)).2 φ.2).1⟩)
      hP₂
      (sum_mem fun φ _ => zsmul_mem (toChain_mem_chainsOf
        ⟨Finset.mem_union_left _ (by rw [(hv _).1, (hδ φ.1 φ.2).1]; exact hpm _ φ.2),
          Finset.mem_union_right _ (by
            rw [(hv _).2, (hδ φ.1 φ.2).2.1]; exact Finset.mem_map.2 ⟨φ, Finset.mem_univ _, rfl⟩),
          fun t => ⟨face φ.1.first, hfr _, φ.2, (hδ φ.1 φ.2).2.2.1 _⟩⟩) _)
      (by
        rw [hsum₂, ← neg_inj, ← map_neg, neg_sub', sub_neg_eq_add, hζ₂, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun φ _ => by
          rw [← neg_zsmul (pointChain (u φ.1)), neg_neg])
  exact EndingFlag.fieldInvariant_sub_eq_flagSweep W bary bp
    (fun φ => pathSimplex (γ φ)) (fun φ => pathSimplex (δ φ)) hI hI' hdeg
    (fun i φ => by
      have e₀ : f (γ φ 0) = bary φ.last := by rw [hγ₀, (hpt _ φ.mem_last).2]
      have e₁ : f (γ φ 1) = bp φ := by rw [hγ₁, hfu]
      rw [← e₀, ← e₁]
      refine hW i _ (hfr φ.last) φ.mem_last (γ φ) (Or.inl (hγ φ)) (hγs φ) e₀ ?_
      rw [e₁]
      exact T'.extend_simplexBarycentre_mem_barycentres (hσ φ))
    fun i φ hφ => by
      obtain ⟨h0', h1', ht, hts⟩ := hδ φ hφ
      have e₀ : f (δ φ 0) = bary φ.first := by rw [h0', (hpt _ hφ).2]
      have e₁ : f (δ φ 1) = bp φ := by rw [h1', hfu]
      rw [← e₀, ← e₁]
      refine hW i _ (hfr φ.first) hφ (δ φ) (Or.inr ht) hts e₀ ?_
      rw [e₁]
      exact T'.extend_simplexBarycentre_mem_barycentres (hσ φ)

end IsShiftRegions

end SmoothTriangulation

end Canon

end
