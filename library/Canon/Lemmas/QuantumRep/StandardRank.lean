/-
Three independent operators on the standard closed surface of genus at least two with a marked
point of colour `0`, at a twelfth root of unity.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.HandleMeridian
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningOrientation
import Canon.Lemmas.QuantumRep.PuncturedClosedFinite
import Canon.Lemmas.QuantumRep.TorusRank
import Canon.Lemmas.Skein.Bracket.LinkingValue
import Canon.Lemmas.Skein.CylinderLinking
import Canon.Lemmas.Surface.PointPush.ClosedSurface

/-!
# Three independent operators on the standard surface of genus at least two

Let `g ≥ 2`, let `A` be a primitive twelfth root of unity, the parameter of the level `r = 3`,
and mark the point of the upper sheet over the middle between the first two holes of the
standard surface of genus `g` with the colour `0`.  Three skeins of the thickened punctured
surface have linearly independent classes in the operator space: the empty link, the flat band
round the second hole and the flat band round the first two holes.  So the space is neither zero
nor a line, as the endomorphisms of a space of dimension at least two are not.

They are told apart by three linear functionals.  Each puts the thickened surface into `ℝ³` by
the gradient push, adds a framed link outside it and takes the linking functional of `ℝ³`.  The
functional vanishes on the relations: on the radical by its definition, and on a relation of the
marked point because the band over the boundary of the disc lies on the side of the thickened
disc, so that it adds one component and no linking.  The framed links outside are the empty
link, the clasp round the bridge between the two holes and the meridian of the first handle.
With `δ = -A² - A⁻² = -1` and `λ = -A⁴ - A⁻⁴ = 1` the matrix of values is

|                | empty | round hole `1` | round both holes |
|----------------|-------|----------------|------------------|
| nothing added  | `1`   | `δ`            | `δ`              |
| with the clasp | `δ`   | `δ λ`          | `δ²`             |
| with meridian  | `δ`   | `δ²`           | `δ λ`            |

and its determinant is `4`.

## Main results

* `QuantumRep.relations_le_ker_linkingFunctional`: on a surface without boundary with marked
  points of colour `0`, the linking functional after an embedding of the thickened surface in
  `ℝ³`, with a framed link added outside, vanishes on the relations.
* `QuantumRep.linearIndependent_standard_pointed`: the three classes are linearly independent.
* `QuantumRep.three_le_finrank_standard_pointed`: the operator space has dimension at least `3`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [IsEmpty (I.boundary S)] {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ}

/-- **The linking functional on the relations of the colour `0`.**  Let `A ^ 12 = 1`, let `S` be
a surface without boundary with marked points `P` of colour `0`, let `j` be a smooth injective
orientation-preserving map of `S × ℝ` into `ℝ³` and `L'` a framed link outside its range.  Then
the linear map which sends the class of a framed link `K` of the thickened punctured surface to
the linking value of `j(K) ∪ L'` vanishes on the relations of the operator space. -/
theorem relations_le_ker_linkingFunctional (hA : A ^ 12 = 1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) (hd : ∀ p ∈ P, d p = 0)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    {L₀ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hL₀ : Disjoint (range j) (L₀ : Set (EuclideanSpace ℝ (Fin 3)))) :
    relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d ≤
      LinearMap.ker ((Skein.linkingFunctional ℂ A hA).comp
        (Skein.SkeinModule.unionRight (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
          (Manifold.Orientation.euclidean 3) ℂ A
          (j ∘ Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) L₀)) := by
  obtain ⟨hj', hinj', ho'⟩ := embedding_comp_punctured P hj hinj ho
  set ι := Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ) with hι
  have hdisj : Disjoint (range (j ∘ ι)) (L₀ : Set (EuclideanSpace ℝ (Fin 3))) :=
    hL₀.mono_left (range_comp_subset_range _ _)
  unfold relations
  refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker, LinearMap.comp_apply,
      mem_radical_iff.mp hx (j ∘ ι) L₀ hj' hinj' ho' hdisj, map_zero]
  rintro x (⟨L, L', e, he0, hec, hei, -, hL, hL', rfl⟩ |
    ⟨-, -, -, b, -, -, -, -, -, -, -⟩)
  swap
  · obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe b
    exact IsEmpty.elim ‹IsEmpty (I.boundary S)› y
  -- the thickened disc, a solid cylinder of `ℝ³` away from `j(L) ∪ L₀`
  set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => j (e p.1, p.2) with hΨ
  have hΨc : ContinuousOn Ψ Skein.solidCylinder :=
    hj.continuous.comp_continuousOn
      ((hec.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  have hΨi : InjOn Ψ Skein.solidCylinder := by
    rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
    have h' := hinj h
    rw [Prod.mk.injEq] at h'
    exact Prod.ext (hei hz hz' h'.1) h'.2
  have himg : ∀ (U : Set ℂ) (T : Set ℝ), Ψ '' (U ×ˢ T) = j '' ((e '' U) ×ˢ T) := by
    intro U T
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      exact ⟨(e z, t), ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
      exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  have hcoe : ∀ K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      (((K.map (j ∘ ι)).union L₀ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow K ∪ L₀ := by
    intro K
    rw [Skein.FramedLink.coe_map_union hj' hinj' ho' K hdisj, image_comp]
    rfl
  have hΨdisj : Disjoint (Ψ '' Skein.solidCylinder)
      (((L.map (j ∘ ι)).union L₀ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hcoe, Skein.solidCylinder, himg]
    refine Disjoint.union_right ?_ (hL₀.mono_left (image_subset_range _ _))
    exact (disjoint_image_iff hinj).2
      (hL.mono_right (prod_mono subset_rfl (subset_univ _))).symm
  have hunion : (((L'.map (j ∘ ι)).union L₀ :
        Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      (((L.map (j ∘ ι)).union L₀ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) ∪
        Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) := by
    rw [hcoe, hcoe, hL', image_union, himg, union_right_comm]
  obtain ⟨hn, hs⟩ :=
    Skein.FramedLink.numComponents_selfLinking_cylinderUnion hΨc hΨi hΨdisj hunion
  rw [SetLike.mem_coe, LinearMap.mem_ker, hd _ he0, LinearMap.comp_apply, map_sub, map_smul,
    Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj,
    Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj, map_sub, map_smul,
    Skein.linkingFunctional_mk, Skein.linkingFunctional_mk,
    Skein.linkingValue_trivialUnion 1 hn hs, peripheralValue, Units.val_inv_eq_inv_val,
    smul_eq_mul]
  ring

end Functional

end QuantumRep

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli

variable {g n : ℕ}

/-- **Flat links away from a point.**  Let the point `x₀` of the standard surface lie over the
point `w₀` of the plane.  For a family of bands of the region of the sheets that avoid `w₀`,
some framed link of the thickened surface punctured at `x₀` has as its shadow the lifts of the
bands to the upper sheet at height `0`. -/
theorem exists_framedLink_shadow_sheet_singleton {x₀ : Surface.standard g} {w₀ : ℂ}
    (hw₀ : planeProj (x₀ : EuclideanSpace ℝ (Fin 3)) = w₀) {b : Fin n → ℝ × ℝ → ℂ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ) b) (hΩ : ∀ i p, b i p ∈ sheetRegion g)
    (hne : ∀ i p, b i p ≠ w₀) :
    ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured {x₀} × ℝ),
      QuantumRep.shadow K =
        {q | (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ sheet g 1 '' bandSet b ∧ q.2 = 0} := by
  let Ω : TopologicalSpace.Opens ℂ :=
    ⟨(sheetRegion g : Set ℂ) ∩ {w₀}ᶜ, (sheetRegion g).isOpen.inter isOpen_compl_singleton⟩
  have hsub : Ω ≤ sheetRegion g := fun w hw => hw.1
  have hmem : ∀ w : Ω,
      upperSheet g (TopologicalSpace.Opens.inclusion hsub w) ∈ QuantumRep.punctured {x₀} := by
    intro w
    rw [QuantumRep.mem_punctured, closure_singleton, mem_singleton_iff]
    intro h
    refine w.2.2 ?_
    rw [mem_singleton_iff, ← hw₀, ← h, coe_upperSheet, planeProj_sheet]
  let f : Ω → QuantumRep.punctured {x₀} × ℝ := fun w => (⟨_, hmem w⟩, 0)
  have hinc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (TopologicalSpace.Opens.inclusion hsub : Ω → sheetRegion g) :=
    contMDiff_inclusion hsub
  have hf : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f :=
    ((ContMDiff.subtypeVal_comp_iff (QuantumRep.punctured {x₀}) _).1
      ((contMDiff_upperSheet g).comp hinc)).prodMk contMDiff_const
  have hproj : ∀ w : Ω, planeProj ((f w).1.1 : EuclideanSpace ℝ (Fin 3)) = w := fun w =>
    planeProj_sheet g 1 _
  have hfinj : Injective f := fun w w' h => Subtype.ext (by rw [← hproj w, ← hproj w', h])
  have hfd : ∀ w : Ω, Injective (mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f w) := fun w => by
    have hP : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        fun q : QuantumRep.punctured {x₀} × ℝ =>
          planeProj ((q.1 : Surface.standard g) : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_planeProj.contMDiff.comp
        ((Surface.contMDiff_standard_val g).comp (contMDiff_subtype_val.comp contMDiff_fst))
    exact injective_mfderiv_of_comp_eq_subtype_val (hf.mdifferentiableAt (by simp))
      (hP.mdifferentiableAt (by simp)) hproj
  have hΩ' : ∀ i p, b i p ∈ Ω := fun i p => ⟨hΩ i p, hne i p⟩
  have hβ := hb.comp_opens hΩ' hf hfinj hfd fun _ => BoundarylessManifold.isInteriorPoint
  refine ⟨⟨_, n, _, hβ, rfl⟩, ?_⟩
  have hset := bandSet_comp_opens b hΩ' f
  refine (congrArg (fun T => Prod.map Subtype.val id '' T) hset).trans ?_
  ext q
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨⟨w, ⟨i, s, t, ht, rfl⟩, hw⟩, hq⟩
    exact ⟨f ⟨b i (s, t), hΩ' i (s, t)⟩, ⟨⟨b i (s, t), hΩ' i (s, t)⟩,
      ⟨i, s, t, ht, rfl⟩, rfl⟩, Prod.ext (Subtype.ext hw) hq.symm⟩

/-- The base point of the loops of the standard surface lies over the middle between the
centres of the first two holes. -/
theorem planeProj_standardBase (hg : 2 ≤ g) :
    planeProj (Surface.PointPush.standardBase g hg : EuclideanSpace ℝ (Fin 3)) =
      (neckCentre g : ℂ) := by
  show planeProj (sheet g 1 _) = _
  rw [planeProj_sheet]
  apply Complex.ext
  · show _ = (neckCentre g : ℂ).re
    rw [Complex.ofReal_re, neckCentre, Surface.PointPush.holeCentre_zero g hg]
    simp
    ring
  · simp

/-- **A flat knot away from a point over the neck.** Let the point `x₀` of the standard surface lie
over the centre of the neck. An annulus of the region of the sheets whose double avoids that centre
gives a framed knot of the thickened surface punctured at `x₀` whose image in `ℝ³`, under a map
which is the inclusion at height `0`, is the lift of the annulus to the upper sheet. -/
theorem exists_framedLink_punctured_annulus {x₀ : Surface.standard g}
    (hx₀ : planeProj (x₀ : EuclideanSpace ℝ (Fin 3)) = (neckCentre g : ℂ)) {c : ℂ} {ρ₁ ρ₂ : ℝ}
    (h : AnnuliInRegion g (fun _ : Fin 1 => c) (fun _ => ρ₁) (fun _ => ρ₂))
    (hc : ‖(neckCentre g : ℂ) - c‖ < (3 * ρ₁ - ρ₂) / 2 ∨
      (3 * ρ₂ - ρ₁) / 2 < ‖(neckCentre g : ℂ) - c‖)
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ∀ p : Surface.standard g, j (p, 0) = p) :
    ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured {x₀} × ℝ),
      j '' QuantumRep.shadow K = sheet g 1 '' {w | ρ₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ ρ₂} := by
  have hne : ∀ (i : Fin 1) (p : ℝ × ℝ),
      clampBand (annulusBand c ρ₁ ρ₂) p ≠ (neckCentre g : ℂ) := by
    intro i p
    refine Skein.clampBand_mem (T := {(neckCentre g : ℂ)}ᶜ) (fun s t ht hmem => ?_) p
    rw [mem_singleton_iff] at hmem
    have hw := annulusBand_mem_wide (c := c) (h.pos i) (h.lt i) s ht
    rw [hmem] at hw
    rcases hc with hc | hc <;> linarith [hw.1, hw.2]
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_sheet_singleton hx₀
    h.isBandFamily_clampBand h.clampBand_mem hne
  refine ⟨K, ?_⟩
  rw [hK, h.bandSet_clampBand, image_flat_eq hj]
  · simp only [exists_const]
  · refine image_sheet_subset_standard ?_
    rintro w ⟨i, h1, h2⟩
    refine (h.profile_pos i w ?_ ?_).le <;> linarith [h.lt i]

end Surface.StandardModel

namespace QuantumRep

open Surface.StandardModel Skein

/-- **Three independent operators.** Let `g ≥ 2` and `A` a primitive twelfth root of unity. On the
standard surface of genus `g`, with a point `x₀` over the centre of the neck between the first two
holes, such as the base point of its loops, marked with the colour `0`, the classes of the empty
link and of two flat framed knots are linearly independent in the operator space. -/
theorem linearIndependent_standard_pointed {g : ℕ} (hg : 2 ≤ g) {x₀ : Surface.standard g}
    (hx₀ : planeProj (x₀ : EuclideanSpace ℝ (Fin 3)) = (neckCentre g : ℂ)) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (4 * 3))
    (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard g)) → ℕ) :
    ∃ K₁ K₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (punctured {x₀} × ℝ),
      LinearIndependent ℂ
        ![OperatorSpace.mk (Surface.standardOrientation g) {x₀}
            A c (fun _ => 0) ∅,
          OperatorSpace.mk (Surface.standardOrientation g) {x₀}
            A c (fun _ => 0) K₁,
          OperatorSpace.mk (Surface.standardOrientation g) {x₀}
            A c (fun _ => 0) K₂] := by
  have hg0 : 0 < g := by omega
  have hρ := Surface.StandardModel.holeRadius_pos hg0
  -- the parameter
  have hA12 : A ^ 12 = 1 := hA.pow_eq_one
  have hA' : IsPrimitiveRoot (A : ℂ) 12 := IsPrimitiveRoot.coe_units_iff.mpr hA
  have h6 : (A : ℂ) ^ 6 = -1 :=
    (hA'.pow (by norm_num) (show 12 = 6 * 2 from rfl)).eq_neg_one_of_two_right
  have h2 : (A : ℂ) ^ 2 + 1 ≠ 0 := by
    intro h
    refine hA'.pow_ne_one_of_pos_of_lt (show 4 ≠ 0 by norm_num) (show 4 < 12 by norm_num) ?_
    linear_combination ((A : ℂ) ^ 2 - 1) * h
  have h4 : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination h6
  have hinv : (A : ℂ)⁻¹ = -(A : ℂ) ^ 5 := by
    apply mul_left_cancel₀ A.ne_zero
    rw [mul_inv_cancel₀ A.ne_zero]
    linear_combination h6
  have hδ : -(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 = -1 := by
    rw [hinv]
    linear_combination -(A : ℂ) ^ 4 * h6 + h4
  have hlam : -(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4 = 1 := by
    rw [hinv]
    linear_combination -((A : ℂ) ^ 14 - (A : ℂ) ^ 8 + (A : ℂ) ^ 2) * h6 - h4
  -- the thickening
  obtain ⟨ε₀, hε₀, hmer⟩ := exists_forall_disjoint_handleSet_handleMeridian hg
  obtain ⟨ε, hε, hε', hε''⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / (3 * g) ∧ ε ≤ ε₀ :=
    ⟨min (1 / (3 * g)) ε₀, lt_min (by positivity) hε₀, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, -, hinj, ho, hrange⟩ := exists_standardThickening_preserves g
    (isOpen_handleSet hg ε) (standard_subset_handleSet hg hε)
  have hjsm := contMDiff_standardThickening g δ
  set j := standardThickening g δ with hjdef
  have hj0 : ∀ p : Surface.standard g, j (p, 0) = p := standardThickening_apply_zero g δ
  -- the two knots
  obtain ⟨K₁, hK₁⟩ := exists_framedLink_punctured_annulus hx₀ (annuliInRegion_blockTwo hg)
    (Or.inr (by
      rw [Surface.StandardModel.holeCentre_one hg0, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith)) hj0
  obtain ⟨K₂, hK₂⟩ := exists_framedLink_punctured_annulus hx₀ (annuliInRegion_neckAnnulus hg)
    (Or.inl (by rw [sub_self, norm_zero]; linarith)) hj0
  refine ⟨K₁, K₂, ?_⟩
  -- the links outside
  set L₀ : Fin 3 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ![∅, outerLink g ε, handleMeridian g] with hL₀def
  have hL₀ : ∀ k, Disjoint (range j) (L₀ k : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro k
    refine Disjoint.mono_left hrange ?_
    fin_cases k
    · simp [hL₀def, FramedLink.coe_empty]
    · exact disjoint_handleSet_outerLink hg hε hε'
    · exact hmer ε hε''
  -- the functionals
  let G : Fin 3 →
      OperatorSpace (Surface.standardOrientation g) {x₀} A c (fun _ => 0) →ₗ[ℂ] ℂ := fun k =>
    (relations (Skein.thickenedOrientation
      ((Surface.standardOrientation g).restrictOpens (punctured {x₀}))) A c (fun _ => 0)).liftQ _
      (relations_le_ker_linkingFunctional hA12 c (fun _ => 0) (fun _ _ => rfl) hjsm hinj ho
        (hL₀ k))
  obtain ⟨hj', hinj', ho'⟩ := embedding_comp_punctured {x₀} hjsm hinj ho
  have hG : ∀ (k : Fin 3) (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured {x₀} × ℝ)),
      ∃ N : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        (N : Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow K ∪ L₀ k ∧
        G k (OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) K) =
          N.bracket A := by
    intro k K
    have hd : Disjoint (range (j ∘ Prod.map (Subtype.val : punctured {x₀} → _) id))
        (L₀ k : Set (EuclideanSpace ℝ (Fin 3))) :=
      (hL₀ k).mono_left (range_comp_subset_range _ _)
    refine ⟨(K.map (j ∘ Prod.map (Subtype.val : punctured {x₀} → _) id)).union (L₀ k),
      ?_, ?_⟩
    · rw [FramedLink.coe_map_union hj' hinj' ho' K hd, image_comp]
      rfl
    · rw [FramedLink.bracket_eq_linkingValue hA12]
      change linkingFunctional ℂ A hA12 (SkeinModule.unionRight _ _ ℂ A _ (L₀ k)
        (SkeinModule.mk _ ℂ A K)) = _
      rw [SkeinModule.unionRight_mk hj' hinj' ho' hd, linkingFunctional_mk]
  -- the brackets
  refine LinearIndependent.of_det_apply_ne_zero G _ ?_
  have hempty : ∀ k,
      G k (OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) ∅) =
      (![1, -1, -1] : Fin 3 → ℂ) k := by
    intro k
    obtain ⟨N, hN, hv⟩ := hG k ∅
    have hN' : (N : Set (EuclideanSpace ℝ (Fin 3))) = L₀ k := by
      rw [hN, shadow, FramedLink.coe_empty, image_empty, image_empty, empty_union]
    rw [hv, FramedLink.ext hN']
    fin_cases k
    · exact FramedLink.bracket_empty A
    · show (outerLink g ε).bracket A = (-1 : ℂ)
      have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (n := 0) (k := 0)
        (a := Fin.elim0) (ρ₁ := Fin.elim0) (ρ₂ := Fin.elim0)
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        (isSheetClasp_bridgeClasp hg hε hε') (η := 1) (st := Fin.elim0) (σ := Fin.elim0)
        one_pos (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) (by norm_num) (K := outerLink g ε)
        (by simp [coe_outerLink hg hε hε'])
      rw [h, Units.val_inv_eq_inv_val, hδ]
      norm_num
    · show (handleMeridian g).bracket A = (-1 : ℂ)
      have h := bracket_eq_of_annuliInRegion_of_isSheetClasp A (n := 0) (k := 0)
        (a := Fin.elim0) (ρ₁ := Fin.elim0) (ρ₂ := Fin.elim0)
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        (isSheetClasp_meridianBand hg0) (η := 1) (st := Fin.elim0) (σ := Fin.elim0)
        one_pos (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) (by norm_num) (K := handleMeridian g)
        (by simp [coe_handleMeridian hg0])
      rw [h, Units.val_inv_eq_inv_val, hδ]
      norm_num
  have hfirst : ∀ k,
      G k (OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) K₁) =
      (![-1, -1, 1] : Fin 3 → ℂ) k := by
    intro k
    obtain ⟨N, hN, hv⟩ := hG k K₁
    rw [hK₁] at hN
    rw [hv]
    fin_cases k
    · show N.bracket A = (-1 : ℂ)
      rw [bracket_blockTwo hg A (hN.trans ((congrArg (_ ∪ ·) FramedLink.coe_empty).trans
        (union_empty _))), hδ]
    · show N.bracket A = (-1 : ℂ)
      rw [bracket_blockTwo_union_outerLink hg hε hε' A hN, hδ, hlam]
      norm_num
    · show N.bracket A = (1 : ℂ)
      rw [bracket_blockTwo_union_handleMeridian hg A hN, hδ]
      norm_num
  have hsecond : ∀ k,
      G k (OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) K₂) =
      (![-1, 1, -1] : Fin 3 → ℂ) k := by
    intro k
    obtain ⟨N, hN, hv⟩ := hG k K₂
    rw [hK₂] at hN
    rw [hv]
    fin_cases k
    · show N.bracket A = (-1 : ℂ)
      rw [bracket_neckAnnulus hg A (hN.trans ((congrArg (_ ∪ ·) FramedLink.coe_empty).trans
        (union_empty _))), hδ]
    · show N.bracket A = (1 : ℂ)
      rw [bracket_neckAnnulus_union_outerLink hg hε hε' A hN, hδ]
      norm_num
    · show N.bracket A = (-1 : ℂ)
      have hc₀ := neckCentre_eq hg0
      have key := bracket_eq_of_annuliInRegion_of_isSheetClasp A (k := 1)
        (a := fun _ : Fin 1 => neckCentre g) (annuliInRegion_neckAnnulus hg)
        (isSheetClasp_meridianBand hg0) (η := Surface.StandardModel.holeRadius g / 10)
        (st := ![0]) (σ := ![-1]) (by positivity) (fun _ => by linarith)
        (fun j j' _ => Subsingleton.elim j j') (fun j => Or.inr (by fin_cases j; rfl))
        (fun j => by
          fin_cases j
          show _ ≤ neckCentre g + -1 * _ ∧ neckCentre g + -1 * _ + _ ≤ _
          constructor <;> linarith)
        (fun i s hs _ hhi => by
          rcases hs with rfl | rfl
          · exfalso; linarith
          · exact ⟨0, Subsingleton.elim _ _, rfl⟩)
        (fun j j' hjj' => absurd (Subsingleton.elim j j') hjj'.ne) (by norm_num) (K := N)
        (by rw [← neckAnnulus_eq, ← coe_handleMeridian hg0]; exact hN)
      rw [key, Units.val_inv_eq_inv_val, hδ, hlam]
      norm_num
  have hmat : (Matrix.of fun k i => G k
      (![OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) ∅,
        OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) K₁,
        OperatorSpace.mk (Surface.standardOrientation g) {x₀} A c (fun _ => 0) K₂] i)) =
      !![1, -1, -1; -1, -1, 1; -1, 1, -1] := by
    ext k i
    rw [Matrix.of_apply]
    fin_cases i
    · exact (hempty k).trans (by fin_cases k <;> rfl)
    · exact (hfirst k).trans (by fin_cases k <;> rfl)
    · exact (hsecond k).trans (by fin_cases k <;> rfl)
  rw [hmat, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-- **The dimension is at least three.**  At the level `r = 3` the operator space of the
standard closed surface of genus `g ≥ 2`, with the base point of its loops marked with the
colour `0`, is finite-dimensional of dimension at least `3`. -/
theorem three_le_finrank_standard_pointed {g : ℕ} (hg : 2 ≤ g) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (4 * 3))
    (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard g)) → ℕ) :
    3 ≤ Module.finrank ℂ (OperatorSpace (Surface.standardOrientation g)
      {Surface.PointPush.standardBase g hg} A c (fun _ => 0)) := by
  obtain ⟨K₁, K₂, h⟩ := linearIndependent_standard_pointed hg (planeProj_standardBase hg) hA c
  have := OperatorSpace.finite_standard_of_isPrimitiveRoot g (Surface.standardOrientation g)
    (Surface.PointPush.standardBase g hg) (show 0 < 3 by norm_num) hA c fun _ => 0
  simpa using h.fintype_card_le_finrank

end QuantumRep
