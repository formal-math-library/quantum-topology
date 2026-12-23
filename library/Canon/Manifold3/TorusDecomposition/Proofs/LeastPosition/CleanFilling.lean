import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# What a filled pinch with a clean part holds of the second set

* `NormalSurfaces.TorusUniqueness.image_inter_subset_of_clean`: when the part meets the second set
  in the rim alone and no component of that set lies in the filled region, the region meets it in
  pairs of points of the part only.
-/

noncomputable section

open Set Filter Topology Function
open Canon (Crossing halfClamp)

namespace NormalSurfaces.TorusUniqueness

variable {X : Type*} [TopologicalSpace X] [T2Space X] {S T O : Set X} {C : Crossing S T O}

/-- A common point of a clean filled region off the pairs of the part is an inner one. -/
private theorem mem_interior_of_notMem_pair {P : C.Pinch} {f : ↥(S ∩ O) × ℝ → X}
    (hf : P.IsFilling f) (hS : Canon.HasPlaneCharts ↥(S ∩ O)) (hX : Canon.HasSpaceChartsOn O)
    (hclean : ∀ y ∈ P.part, (y : X) ∈ T →
      y ∈ C.crossLeft '' (P.rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1)))) {x : X}
    (hx : x ∈ (f '' P.region ∩ T) \ (fun y => (P.pair y : X)) '' P.part) :
    x ∈ interior (f '' P.region) := by
  obtain ⟨⟨⟨⟨y, t⟩, hq, rfl⟩, hxT⟩, hxV⟩ := hx
  have hy := P.mem_part_of_mem_region hq
  refine hf.mem_interior hS hX (hq.1.lt_of_ne fun e => ?_) (hq.2.lt_of_ne fun e => ?_)
  · obtain rfl : (0 : ℝ) = t := e
    rw [hf.apply_zero y hy] at hxT hxV
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hclean y hy hxT
    obtain rfl : b = ⟨0, by simp⟩ := hb
    refine hxV ⟨_, hy, ?_⟩
    show (P.pair (C.crossLeft (p, _)) : X) = _
    rw [P.pair_crossLeft p hp _ (by simpa using P.width_pos)]
    rfl
  · obtain rfl : t = P.depth y := e
    exact hxV ⟨y, hy, (hf.apply_depth y hy).symm⟩

/-- A filled region whose part is clean meets the second set in the upper graph alone, unless it
holds a whole component of that set. -/
theorem image_inter_subset_of_clean {P : C.Pinch} {f : ↥(S ∩ O) × ℝ → X} (hf : P.IsFilling f)
    (hS : Canon.HasPlaneCharts ↥(S ∩ O)) (hT : Canon.HasPlaneCharts ↥(T ∩ O)) (hO : IsOpen O)
    (hX : Canon.HasSpaceChartsOn O) (hTO : T ⊆ O)
    (hclean : ∀ y ∈ P.part, (y : X) ∈ T →
      y ∈ C.crossLeft '' (P.rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1))))
    (hno : ∀ x ∈ T, ¬ connectedComponentIn T x ⊆ f '' P.region) :
    f '' P.region ∩ T ⊆ (fun y => (P.pair y : X)) '' P.part := by
  have hw := P.width_pos
  have hw' := P.width_le
  set W := f '' P.region
  set V := (fun y => (P.pair y : X)) '' P.part
  have hVc : IsClosed V := (P.isCompact_part.image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn
      (P.continuousOn_pair.mono subset_union_left))).isClosed
  -- off the pairs of the part the common points are inner ones
  have hint : ∀ x ∈ (W ∩ T) \ V, x ∈ interior W :=
    fun x hx => mem_interior_of_notMem_pair hf hS hX hclean hx
  -- near a pair of a point of the part the region holds only such pairs
  have hnear : ∀ y ∈ P.part, ∃ Uo : Set X, IsOpen Uo ∧ (P.pair y : X) ∈ Uo ∧
      Uo ∩ T ∩ W ⊆ V := by
    intro y hy
    rcases ((P.depth_nonneg_iff y).2 hy).lt_or_eq with hpos | h0
    · have hyi : y ∈ interior P.part := by
        by_contra h
        obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := P.frontier_part ⟨subset_closure hy, h⟩
        obtain rfl : b = ⟨0, by simp⟩ := hb
        rw [P.depth_crossLeft hp (by simpa using hw)] at hpos
        simp at hpos
        linarith
      obtain ⟨Uo, hUo, he⟩ := isOpen_induced_iff.1 (Canon.isOpen_image_of_planeCharts hS hT
        isOpen_interior (P.continuousOn_pair.mono (interior_subset.trans subset_union_left))
        (P.injOn_pair.mono (interior_subset.trans subset_union_left)))
      refine ⟨Uo, hUo, show P.pair y ∈ Subtype.val ⁻¹' Uo by rw [he]; exact ⟨y, hyi, rfl⟩, ?_⟩
      rintro x ⟨⟨hxU, hxT⟩, -⟩
      obtain ⟨z, hz, e⟩ : (⟨x, hxT, hTO hxT⟩ : ↥(T ∩ O)) ∈ P.pair '' interior P.part := by
        rw [← he]
        exact hxU
      exact ⟨z, interior_subset hz, congrArg Subtype.val e⟩
    · obtain ⟨p, hp, rfl⟩ := P.eq_of_depth_eq_zero h0.symm
      obtain ⟨U, hU, hUd, -, -, hUg, hUW⟩ := hf.exists_sides hS hO hX
      let G : Set (↥(S ∩ T ∩ O) × Ioo (-1 : ℝ) 1) :=
        {z | z.1 ∈ P.rim ∧ |(z.2 : ℝ)| < P.width / 32 ∧ (C.crossLeft z, (z.2 : ℝ)) ∈ U}
      have hG : IsOpen G := (P.isClopen_rim.isOpen.preimage continuous_fst).inter
        ((isOpen_lt (f := fun z : ↥(S ∩ T ∩ O) × Ioo (-1 : ℝ) 1 => |(z.2 : ℝ)|) (by fun_prop)
          continuous_const).inter (hU.preimage
          (C.continuous_crossLeft.prodMk (continuous_subtype_val.comp continuous_snd))))
      let G' : Set (↥(S ∩ T ∩ O) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1) := {z | (z.1, z.2.1) ∈ G}
      refine ⟨C.tube '' G', C.isOpenEmbedding_tube.isOpenMap _ (hG.preimage (by fun_prop)), ?_, ?_⟩
      · refine ⟨(p, ⟨0, by simp⟩, ⟨0, by simp⟩),
          ⟨hp, by simpa using hw, (hUg _ hy).1⟩, ?_⟩
        rw [P.pair_crossLeft p hp _ (by simpa using hw)]
        rfl
      · rintro _ ⟨⟨⟨⟨p', a, b⟩, ⟨hp', ha, haU⟩, rfl⟩, hxT⟩, hxW⟩
        obtain rfl : b = ⟨0, by simp⟩ := Subtype.ext ((C.tube_mem_right p' a b).1 hxT)
        have ha' : |(a : ℝ)| < P.width := by linarith
        have hd : P.depth (C.crossLeft (p', a)) = (a : ℝ) := by
          obtain ⟨h1, h2⟩ := abs_lt.1 ha
          rw [P.depth_crossLeft hp' ha', min_eq_right (by linarith), max_eq_right (by linarith)]
        have hb0 : |((⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) : ℝ)| < P.width := by simpa using hw
        by_cases ha0 : 0 ≤ (a : ℝ)
        · refine ⟨_, (P.mem_part_iff p' hp' a ha').2 ha0, ?_⟩
          show (P.pair (C.crossLeft (p', a)) : X) = _
          rw [P.pair_crossLeft p' hp' a ha']
          rfl
        obtain ⟨p'', -, hq, hm⟩ := P.model_of_abs_depth_le (q := (C.crossLeft (p', a), (a : ℝ)))
          (by rw [hd]; linarith) (.inl ha.le) (.inl (by simp [hd]; positivity))
        rw [hd, show halfClamp (a : ℝ) = a from
          Subtype.ext (Canon.halfClamp_of_abs_le (by linarith))] at hq hm
        obtain rfl : p' = p'' := congrArg Prod.fst (C.injective_crossLeft hq)
        rw [sub_self, Canon.halfClamp_zero] at hm
        have hreg := (hUW _ haU).1 (hm.symm ▸ hxW)
        exact absurd hreg.1 ha0
  by_contra hcon
  obtain ⟨x₀, hx₀, hx₀V⟩ := not_subset.1 hcon
  let A : Set T := Subtype.val ⁻¹' ((W ∩ T) \ V)
  have hA : IsClopen A := by
    constructor
    · refine isClosed_of_closure_subset fun x hx => ?_
      have hxW : (x : X) ∈ W :=
        closure_minimal (fun z (hz : z ∈ (W ∩ T) \ V) => hz.1.1) hf.isClosed_image
          (closure_mono (image_preimage_subset _ _)
            (image_closure_subset_closure_image continuous_subtype_val ⟨x, hx, rfl⟩))
      refine ⟨⟨hxW, x.2⟩, fun hxV => ?_⟩
      obtain ⟨y, hy, e⟩ := hxV
      obtain ⟨Uo, hUo, hyU, hsub⟩ := hnear y hy
      obtain ⟨z, hzU, hzA⟩ := mem_closure_iff.1 hx _ (hUo.preimage continuous_subtype_val)
        (show (x : X) ∈ Uo from e ▸ hyU)
      exact hzA.2 (hsub ⟨⟨hzU, z.2⟩, hzA.1.1⟩)
    · have : A = Subtype.val ⁻¹' (interior W \ V) := Set.ext fun z =>
        ⟨fun hz => ⟨hint z hz, hz.2⟩, fun hz => ⟨⟨interior_subset hz.1, z.2⟩, hz.2⟩⟩
      rw [this]
      exact (isOpen_interior.sdiff hVc).preimage continuous_subtype_val
  refine hno x₀ hx₀.2 ?_
  rw [connectedComponentIn_eq_image hx₀.2]
  rintro _ ⟨z, hz, rfl⟩
  exact (hA.connectedComponent_subset (show (⟨x₀, hx₀.2⟩ : T) ∈ A from ⟨hx₀, hx₀V⟩) hz).1.1

end NormalSurfaces.TorusUniqueness
