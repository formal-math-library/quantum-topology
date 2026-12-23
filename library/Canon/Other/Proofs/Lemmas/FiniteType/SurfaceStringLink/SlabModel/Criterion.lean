import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Profile
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A criterion for slab maps

The slab without finitely many vertical lines is connected, so a smooth injective map of it with
injective differentials into the interior of an oriented thickened surface preserves orientations
everywhere or nowhere. The reflection in the plane of the lines and of the end points fixes the
straight ends, so one of the two maps is a slab map.

## Main results

* `Canon.slabDomain_isPreconnected`
* `Canon.exists_slabMap_of_injOn`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module Topology

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The open slab without the fixed lines. -/
def slabDomain (n h : ℕ) : Set V := {p | p 2 ∈ Ioo (0 : ℝ) 1} \ fixedLines n h

/-- The slab without the lines is open. -/
theorem isOpen_slabDomain (n h : ℕ) : IsOpen (slabDomain n h) := by
  refine (isOpen_Ioo.preimage (by fun_prop)).sdiff ?_
  rw [show fixedLines n h = ⋃ j : Fin h, {p : V | p 0 = (n + j : ℕ) + 1 ∧ p 1 = 0} by
    ext p; simp [fixedLines]]
  exact isClosed_iUnion_of_finite fun j =>
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)

/-- A tangle runs in the slab without the fixed lines between its ends. -/
theorem SlabTangle.mem_slabDomain {n h : ℕ} (γ : SlabTangle n h) (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : γ.toFun i t ∈ slabDomain n h :=
  ⟨γ.mem_slab i t ht, γ.avoids i t (Ioo_subset_Icc_self ht)⟩

/-- The slab without the lines is connected. -/
theorem slabDomain_isPreconnected (n h : ℕ) : IsPreconnected (slabDomain n h) := by
  let P : Set (EuclideanSpace ℝ (Fin 2)) := range fun j : Fin h => !₂[((n + j : ℕ) : ℝ) + 1, 0]
  have hP : IsPreconnected Pᶜ := ((finite_range _).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)).isConnected.2
  let e : EuclideanSpace ℝ (Fin 2) × ℝ → V := fun q => !₂[q.1 0, q.1 1, q.2]
  have hc : Continuous e := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  convert (hP.prod (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))).image e hc.continuousOn using 1
  ext p
  constructor
  · rintro ⟨hp, hl⟩
    refine ⟨(!₂[p 0, p 1], p 2), ⟨?_, hp⟩, by ext i; fin_cases i <;> simp [e]⟩
    rintro ⟨j, hj⟩
    refine hl ⟨j, ?_, ?_⟩
    · simpa using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hj).symm
    · simpa using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hj).symm
  · rintro ⟨⟨q, z⟩, ⟨hq, hz⟩, rfl⟩
    refine ⟨by simpa [e] using hz, ?_⟩
    rintro ⟨j, hj, hj'⟩
    refine hq ⟨j, ?_⟩
    ext i
    fin_cases i <;> simp_all [e]

/-- A map that preserves orientations takes the unit vectors of space to a positive frame. -/
theorem PreservesOrientationAt.isPositiveFrame_single {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J 1 M] {o : ManifoldOrientation J M} {f : V → M} {p : V}
    (h : PreservesOrientationAt (standardOrientation 3) o f p) (hE : finrank ℝ E = 3) :
    IsPositiveFrame (o.orient (f p))
      fun i => differential (𝓡 3) J f p (EuclideanSpace.single (Fin.cast hE i) 1) := by
  obtain ⟨_, h⟩ := h
  refine (h fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_
  show IsPositiveFrame (euclideanOrientation 3) _
  convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
  all_goals first | rfl | (funext i; simp)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n h : ℕ}

/-- A smooth map of the slab without the lines that is injective, has injective differentials,
lands in the interior and is straight near the ends gives a slab map: itself or its composite
with the reflection in the plane of the lines. -/
theorem exists_slabMap_of_injOn
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) {x : Fin n → S}
    {f : V → S × unitInterval}
    (hf : ContMDiffOn (𝓡 3) (surfaceCylinderModel I) ∞ f (slabDomain n h))
    (hinj : InjOn f (slabDomain n h))
    (hint : ∀ p ∈ slabDomain n h, (surfaceCylinderModel I).IsInteriorPoint (f p))
    (hd : ∀ p ∈ slabDomain n h,
      Function.Injective (differential (𝓡 3) (surfaceCylinderModel I) f p))
    (hs : ∃ δ > (0 : ℝ), ∀ i : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t →
      f !₂[(i : ℝ) + 1, 0, t] = (x i, projIcc 0 1 zero_le_one t)) :
    ∃ F : SlabMap o x h, F.toFun = f ∨ F.toFun = f ∘ fun p => !₂[p 0, -p 1, p 2] := by
  set U := slabDomain n h
  have hU : IsOpen U := isOpen_slabDomain n h
  let m : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0, -p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }
  have hm : ∀ p : V, m p = !₂[p 0, -p 1, p 2] := fun p => rfl
  have hmm : ∀ p, m (m p) = p := fun p => by ext i; fin_cases i <;> simp [hm]
  have hmU : ∀ p ∈ U, m p ∈ U := fun p ⟨hp, hl⟩ =>
    ⟨by simpa [hm] using hp, fun ⟨j, hj, hj'⟩ =>
      hl ⟨j, by simpa [hm] using hj, by simpa [hm] using hj'⟩⟩
  have hbij : ∀ p ∈ U, Function.Bijective (differential (𝓡 3) (surfaceCylinderModel I) f p) :=
    fun p hp => ⟨hd p hp, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 3) (surfaceCylinderModel I) f p).toLinearMap)).1 (hd p hp)⟩
  have hopen : IsOpenMap (U.domRestrict f) := by
    refine IsOpenMap.of_nhds_le fun p => ?_
    obtain ⟨Φ, hpΦ, heq⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      (J := surfaceCylinderModel I) (BoundarylessManifold.isInteriorPoint (I := 𝓡 3) (x := (p : V)))
      (hint p p.2) (hU.mem_nhds p.2) hf (hbij p p.2)
    have h1 : map f (𝓝 (p : V)) = 𝓝 (f p) := by
      rw [heq hpΦ, map_congr (heq.eventuallyEq_of_mem (Φ.open_source.mem_nhds hpΦ))]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hpΦ
    show 𝓝 (f p) ≤ map (f ∘ Subtype.val) (𝓝 p)
    rw [← map_map, map_nhds_subtype_val, hU.nhdsWithin_eq p.2, h1]
  have hemb : ∀ g : V → S × unitInterval, g = f ∨ g = f ∘ m →
      (∀ p ∈ U, PreservesOrientationAt (standardOrientation 3) o g p) →
      ∃ F : SlabMap o x h, F.toFun = g := by
    rintro g hg hpos
    have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    refine ⟨⟨g, ⟨?_, ?_, hE, fun p hp => (hpos p hp).isPositiveFrame_single hE⟩, ?_⟩, rfl⟩
    · have hfe : IsOpenEmbedding (U.domRestrict f) := .of_continuous_injective_isOpenMap
        hf.continuousOn.domRestrict (fun p q e => Subtype.ext (hinj p.2 q.2 e)) hopen
      rcases hg with rfl | rfl
      · exact hfe
      · let me : U ≃ₜ U :=
          { toFun := fun p => ⟨m p, hmU p p.2⟩
            invFun := fun p => ⟨m p, hmU p p.2⟩
            left_inv := fun p => Subtype.ext (hmm p)
            right_inv := fun p => Subtype.ext (hmm p)
            continuous_toFun := (m.continuous.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (m.continuous.comp continuous_subtype_val).subtype_mk _ }
        exact hfe.comp me.isOpenEmbedding
    · rcases hg with rfl | rfl
      · exact hf
      · exact hf.comp m.contDiff.contMDiff.contMDiffOn hmU
    · obtain ⟨δ, hδ, hst⟩ := hs
      refine ⟨δ, hδ, fun i t ht hnear => ?_⟩
      rcases hg with rfl | rfl
      · exact hst i t ht hnear
      · have : m !₂[(i : ℝ) + 1, 0, t] = !₂[(i : ℝ) + 1, 0, t] := by
          ext j; fin_cases j <;> simp [hm]
        rw [Function.comp_apply, this, hst i t ht hnear]
  have hp₀ : (!₂[0, 1, 1 / 2] : V) ∈ U :=
    ⟨by norm_num [mem_Ioo, Matrix.cons_val_two], fun ⟨j, _, hj⟩ => by simp at hj⟩
  have hat : ∀ p ∈ U, ContMDiffAt (𝓡 3) (surfaceCylinderModel I) 1 f p := fun p hp =>
    (hf.contMDiffAt (hU.mem_nhds hp)).of_le (by simp)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
    (hbij _ hp₀) with hpos | hneg
  · obtain ⟨F, hF⟩ := hemb f (Or.inl rfl) fun p hp =>
      hpos.of_isPreconnected (slabDomain_isPreconnected n h) hat hbij hp₀ hp
    exact ⟨F, Or.inl hF⟩
  · obtain ⟨F, hF⟩ := hemb (f ∘ m) (Or.inr rfl) fun p hp => by
      refine PreservesOrientationAt.comp (o' := -standardOrientation 3) ?_ ?_
        ((hat _ (hmU p hp)).mdifferentiableAt one_ne_zero)
        m.differentiableAt.mdifferentiableAt
      · rw [preservesOrientationAt_neg_left_iff]
        exact hneg.of_isPreconnected (slabDomain_isPreconnected n h) hat hbij hp₀ (hmU p hp)
      · have hb : Function.Bijective (differential (𝓡 3) (𝓡 3) m p) := by
          rw [show differential (𝓡 3) (𝓡 3) m p = m from m.hasFDerivAt.hasMFDerivAt.mfderiv]
          exact Function.Involutive.bijective hmm
        refine (preservesOrientationAt_or_neg hb).resolve_left fun hh => ?_
        have h1 : PreservesOrientation m.toLinearMap (euclideanOrientation 3)
            (euclideanOrientation 3) := by
          have := hh
          unfold PreservesOrientationAt at this
          rwa [show differential (𝓡 3) (𝓡 3) m p = m from m.hasFDerivAt.hasMFDerivAt.mfderiv]
            at this
        rw [preservesOrientation_self_iff_det_pos, ← LinearMap.det_toMatrix
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three] at h1
        simp [LinearMap.toMatrix_apply, hm] at h1
        norm_num at h1
    exact ⟨F, Or.inr hF⟩

end Canon
