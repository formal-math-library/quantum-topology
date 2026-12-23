/-
Small webs and the absence of relators away from dimension two.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.SLnSkein.Union
import Canon.Lemmas.SLnSkein.IntervalCurve
import Canon.Lemmas.SLnSkein.RelatorExamples
import Canon.Manifold3.MappingTorusQuotient

/-!
# Small webs

* Segments across the thickened interval and segments in the thickened line, at any height, and
  unions of webs at heights of opposite signs.
* Over a manifold whose dimension is not `2` there is no relator: it has no coordinate ball and
  no coordinate half-disc.
* For `n = 2` and `p² + p⁻² = 0` no interior relator involves the empty web.

## Main definitions

* `Skein.WebPicture.acrossAt`, `Skein.WebPicture.segmentAt`: the segments as webs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

namespace FramedWeb

variable [FiniteDimensional ℝ E] {R : Type*} [CommRing R]

/-- Only a manifold of dimension two has interior relators. -/
theorem interiorRelators_eq_empty (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E ≠ 2)
    (p : Rˣ) : interiorRelators n o p = (∅ : Set (FramedWeb I S n →₀ R)) := by
  have hd : ∀ {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ},
      ¬ IsOrientedBall (thickenedOrientation o) φ := fun {φ} ⟨_, h, _⟩ => by
    obtain ⟨A, -, -⟩ := h 0
    have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (E × ℝ) :=
      A.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self] at h3
    exact hE (by omega)
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x (((⟨W, ⟨φ, hφ, -⟩, -⟩ | ⟨W, ⟨φ, hφ, -⟩, -⟩) | ⟨W, ⟨φ, hφ, -⟩, -⟩) |
    ⟨W₀, W, ⟨φ, hφ, -⟩, -⟩) <;> exact hd hφ

omit [FiniteDimensional ℝ E] in
/-- Only a manifold of dimension two has relators at a wall. -/
theorem wallRelators_eq_empty (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E ≠ 2)
    (v : Rˣ) : wallRelators n o v = (∅ : Set (FramedWeb I S n →₀ R)) := by
  have hd : ∀ {ψ : EuclideanHalfSpace 2 → S}, ¬ IsOrientedHalfDisc o ψ :=
    fun {ψ} ⟨_, h, _⟩ => by
    obtain ⟨A, -, -⟩ := h (WebPicture.halfPoint 0 0)
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ E := A.finrank_eq
    rw [finrank_euclideanSpace_fin] at h2
    exact hE h2.symm
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x (((⟨b, W₀, W, ⟨ψ, f, hψ, -⟩, -⟩ | ⟨b, i, j, W, ⟨ψ, f, hψ, -⟩, -⟩) |
    ⟨b, W₀, W, ⟨ψ, f, hψ, -⟩, -⟩) | ⟨b, i, j, W, ⟨ψ, f, hψ, -⟩, -⟩) <;> exact hd hψ

omit [FiniteDimensional ℝ E] in
omit [FiniteDimensional ℝ E] in
/-- A web that contains a point of a picture inside the region is not empty. -/
theorem HasPicture.ne_empty {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H' P] {W : FramedWeb I S n} {φ : P → S × ℝ} {B : Set P}
    {A : Set (TangentPair J P)} {V : Set P} {T : Fin n → Set P} (h : W.HasPicture φ B A V T)
    (hA : (A ∩ pairsOver B).Nonempty) : W ≠ ∅ := by
  rintro rfl
  obtain ⟨x, hx⟩ := hA
  have h' : tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ)) φ x ∈
      tangentPairMap φ '' (A ∩ pairsOver B) := mem_image_of_mem _ hx
  rw [← h.1] at h'
  exact h'.1

end FramedWeb

namespace WebPicture

/-- A strand has a point inside the standard ball. -/
theorem strand_inter_nonempty {a b h : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hh : |h| ≤ 1) :
    (strand a b h ∩ pairsOver standardBall).Nonempty := by
  refine ⟨_, ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => ?_⟩
  show |(!₂[0, a + (b - a) * Real.smoothTransition ((0 + 1) / 2), h * hill 0] :
    EuclideanSpace ℝ (Fin 3)) k| ≤ 3
  have h₁ := Real.smoothTransition.nonneg ((0 + 1) / 2 : ℝ)
  have h₂ := Real.smoothTransition.le_one ((0 + 1) / 2 : ℝ)
  have h₃ : 0 ≤ hill 0 ∧ hill 0 ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [abs_le] at ha hb hh
  fin_cases k
  · simp
  · simp only [abs_le]
    simp
    constructor <;> nlinarith
  · simp only [abs_le]
    simp
    constructor <;> nlinarith

end WebPicture

namespace WebPicture

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The segment across the thickened interval at the height `h`, with vertical framing. -/
def acrossCurveAt (h : ℝ) :
    ℝ → TangentBundle (ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  liftHeight (fun x => x + h) acrossCurve

/-- The point of the segment across at a time. -/
theorem acrossCurveAt_proj (h t : ℝ) :
    (acrossCurveAt h t).proj = (projIcc 0 1 zero_le_one t, h) := by
  show ((acrossCurve t).proj.1, (acrossCurve t).proj.2 + h) = _
  simp [acrossCurve]

/-- The ends of segments across lie on the walls. -/
theorem endFrame_acrossCurveAt {k : ℕ} (hs : Fin k → ℝ) (x : Fin k × Bool) :
    (endFrame (fun i => acrossCurveAt (hs i)) x).proj =
      ((bif x.2 then ⊤ else ⊥ : Icc (0 : ℝ) 1), hs x.1) := by
  obtain ⟨j, b⟩ := x
  cases b <;> simp [endFrame, endTime, acrossCurveAt_proj] <;> rfl

/-- Segments across at different heights form a web. -/
theorem isWebParam_acrossAt (n : ℕ) {k : ℕ} {hs : Fin k → ℝ} (hi : Function.Injective hs) :
    IsWebParam n (Fin.elim0 : Fin 0 → _) fun i => acrossCurveAt (hs i) := by
  have h₀ : IsWebParam n (Fin.elim0 : Fin 0 →
      ℝ → TangentBundle (ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      fun _ : Fin 1 => acrossCurve := by
    have hbd : ∀ x : Fin 1 × Bool, (endFrame (fun _ : Fin 1 => acrossCurve) x).proj.1 ∈
        (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun ⟨j, b⟩ => by
      cases b <;> simp [endFrame, endTime, acrossCurve_ends, boundary_Icc]
    refine ⟨fun i => i.elim0, fun j => ⟨⟨contMDiffOn_acrossCurve, continuousOn_acrossCurve,
      fun t ht => independent_acrossCurve ht⟩, fun t ht => acrossCurve_mem_interior ht⟩,
      fun i => i.elim0, fun i => i.elim0,
      fun j j' t ht t' ht' h => Or.inl ⟨Subsingleton.elim _ _, acrossCurve_injective ht ht' h⟩,
      fun x _ => ⟨1, one_pos, rfl⟩, fun x y _ _ hcc _ => ?_, fun x hx => absurd (hbd x)
        (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])⟩
    obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    obtain rfl := Subsingleton.elim i i'
    cases b <;> cases b' <;> simp only [endFrame, endTime, acrossCurve_ends] at hcc
    · rfl
    · exact absurd hcc connectedComponentIn_boundary_Icc_ne
    · exact absurd hcc connectedComponentIn_boundary_Icc_ne.symm
    · rfl
  have h₁ := fun h : ℝ => h₀.liftHeight (g := fun x => x + h) (contDiff_id.add contDiff_const)
    fun x => by simp
  have hbd : ∀ x : Fin k × Bool, (endFrame (fun i => acrossCurveAt (hs i)) x).proj.1 ∈
      (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun ⟨j, b⟩ => by
    rw [endFrame_acrossCurveAt]
    cases b <;> simp [boundary_Icc]
  refine ⟨fun i => i.elim0, fun j => (h₁ (hs j)).2.1 0, fun i => i.elim0, fun i => i.elim0,
    fun j j' t ht t' ht' h => Or.inl ?_, fun ⟨j, b⟩ hx => (h₁ (hs j)).2.2.2.2.2.1 (0, b) hx,
    fun x y _ _ hcc hh => ?_, fun x hx => absurd (hbd x)
      (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])⟩
  · rw [acrossCurveAt_proj, acrossCurveAt_proj, Prod.mk.injEq] at h
    refine ⟨hi h.2, ?_⟩
    simpa [projIcc_of_mem _ ht, projIcc_of_mem _ ht'] using congrArg Subtype.val h.1
  · obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    simp only [endFrame_acrossCurveAt] at hcc hh
    obtain rfl := hi hh
    cases b <;> cases b'
    · rfl
    · exact absurd hcc connectedComponentIn_boundary_Icc_ne
    · exact absurd hcc connectedComponentIn_boundary_Icc_ne.symm
    · rfl

/-- Segments across at the different heights `hs`, with the states `s`. -/
def acrossFamily (n : ℕ) {k : ℕ} {hs : Fin k → ℝ} (hi : Function.Injective hs)
    (s : Fin k → Fin n) : FramedWeb (𝓡∂ 1) (Icc (0 : ℝ) 1) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun i => acrossCurveAt (hs i)
  vertices := webVertices fun i => acrossCurveAt (hs i)
  states := webStates (fun i => acrossCurveAt (hs i)) fun i _ => s i
  exists_param := ⟨_, _, _, _, _, isWebParam_acrossAt n hi, rfl, rfl, rfl⟩

/-- The segment across at the height `h`, with the state `s` at both ends. -/
def acrossAt (n : ℕ) (h : ℝ) (s : Fin n) : FramedWeb (𝓡∂ 1) (Icc (0 : ℝ) 1) n :=
  acrossFamily n (Function.injective_of_subsingleton fun _ : Fin 1 => h) fun _ => s

/-- The points of the segment across have its height. -/
theorem snd_of_mem_acrossAt {n : ℕ} {h : ℝ} {s : Fin n} {z : Icc (0 : ℝ) 1 × ℝ}
    (hz : z ∈ (acrossAt n h s).carrier) : z.2 = h := by
  obtain ⟨x, hx | hx, rfl⟩ := hz
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨i, t, -, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
    exact congrArg Prod.snd (acrossCurveAt_proj h t)

/-- The end points of the segment across. -/
theorem mem_states_acrossAt {n : ℕ} {h : ℝ} {s k : Fin n} {p : Icc (0 : ℝ) 1 × ℝ} :
    p ∈ (acrossAt n h s).states k ↔ k = s ∧ (p = (⊥, h) ∨ p = (⊤, h)) := by
  constructor
  · rintro ⟨-, ⟨j, b⟩, rfl, hk⟩
    rw [endFrame_acrossCurveAt]
    cases b <;> simp [hk.symm]
  · rintro ⟨rfl, rfl | rfl⟩
    · exact ⟨by simp [boundary_Icc], (0, false),
        endFrame_acrossCurveAt (fun _ : Fin 1 => h) _, rfl⟩
    · exact ⟨by simp [boundary_Icc], (0, true),
        endFrame_acrossCurveAt (fun _ : Fin 1 => h) _, rfl⟩

/-- The segment of the thickened line at the height `h`, with vertical framing. -/
def segmentCurveAt (h : ℝ) :
    ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  fun t => ⟨(t, h), ((0 : ℝ), (1 : ℝ))⟩

/-- The velocity of the segment. -/
theorem curveVelocity_segmentCurveAt (h : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    @Eq (ℝ × ℝ) (curveVelocity (segmentCurveAt h) (Icc 0 1) t) ((1 : ℝ), (0 : ℝ)) := by
  have hd := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) h t)).hasMFDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  exact congrArg (fun L => L (1 : ℝ))
    (hd.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt)

/-- The segment is a `1`-web, with a source and a sink of valency one. -/
theorem isWebParam_segmentAt (h : ℝ) :
    IsWebParam 1 (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 => segmentCurveAt h := by
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun t ht => ?_⟩,
      fun t _ => BoundarylessManifold.isInteriorPoint⟩, fun i => i.elim0, fun i => i.elim0,
    fun j j' t _ t' _ ht => Or.inl ⟨Subsingleton.elim _ _, congrArg Prod.fst ht⟩,
    fun x _ => ⟨1, one_pos, rfl⟩, fun x y hx => ?_, fun x _ => ?_⟩
  · exact (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  · have hz : Continuous fun t : ℝ => Bundle.zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) t :=
      (Bundle.contMDiff_zeroSection (n := ∞) (IB := 𝓘(ℝ, ℝ)) ℝ
        (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))).continuous
    have he : Continuous (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) ℝ).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous
    exact ((he.comp
      (hz.prodMk (continuous_const (y := (⟨h, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))).congr
        fun t => rfl).continuousOn
  · have hl : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] :=
      LinearIndependent.pair_iff.2 fun a b hab => by simpa [Prod.ext_iff] using hab
    show LinearIndependent ℝ
      ![(curveVelocity (segmentCurveAt h) (Icc 0 1) t : ℝ × ℝ), ((0 : ℝ), (1 : ℝ))]
    rw [curveVelocity_segmentCurveAt h ht]
    exact hl
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  · have hset : {y : Fin 1 × Bool | (endFrame (fun _ : Fin 1 => segmentCurveAt h) y).proj =
        (endFrame (fun _ : Fin 1 => segmentCurveAt h) x).proj} = {x} := by
      ext ⟨j, b⟩
      obtain ⟨i, b'⟩ := x
      obtain rfl := Subsingleton.elim i j
      cases b <;> cases b' <;> simp [endFrame, endTime, segmentCurveAt]
    refine ⟨by rw [hset, ncard_singleton], fun y hy => ?_⟩
    obtain rfl : y = x := (Set.ext_iff.1 hset y).1 hy
    exact ⟨rfl, rfl, Or.inl rfl⟩

/-- The segment at the height `h` as a web. -/
def segmentAt (h : ℝ) : FramedWeb 𝓘(ℝ, ℝ) ℝ 1 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 => segmentCurveAt h
  vertices := webVertices fun _ : Fin 1 => segmentCurveAt h
  states := webStates (fun _ : Fin 1 => segmentCurveAt h) fun _ _ => 0
  exists_param := ⟨_, _, _, _, _, isWebParam_segmentAt h, rfl, rfl, rfl⟩

/-- The points of the segment have its height, and it is closed and not empty. -/
theorem segmentAt_spec (h : ℝ) :
    (∀ z ∈ (segmentAt h).carrier, z.2 = h) ∧ (segmentAt h).IsClosed ∧ segmentAt h ≠ ∅ := by
  refine ⟨?_, fun k => eq_empty_iff_forall_notMem.2 fun p ⟨hp, _⟩ => ?_, fun he => ?_⟩
  · rintro z ⟨x, hx | hx, rfl⟩
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact i.elim0
    · obtain ⟨i, t, -, a, b, c, -, -, rfl⟩ := mem_iUnion.1 hx
      rfl
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
  · have hm : ((0 : ℝ), h) ∈ (segmentAt h).vertices :=
      ⟨BoundarylessManifold.isInteriorPoint, (0, false), rfl⟩
    rw [he] at hm
    exact hm

end WebPicture

namespace FramedWeb

open WebPicture

variable [FiniteDimensional ℝ E] {R : Type*} [CommRing R]

/-- For `n = 2` and `p² + p⁻² = 0` no interior relator involves the empty web. -/
theorem interiorRelators_apply_empty (o : Manifold.Orientation I S) {p : Rˣ}
    (hp : (p : R) ^ 2 + ((p⁻¹ : Rˣ) : R) ^ 2 = 0) {x : FramedWeb I S 2 →₀ R}
    (hx : x ∈ interiorRelators 2 o p) : x ∅ = 0 := by
  classical
  rcases hx with ((⟨W, ⟨φ, -, hP, -⟩, rfl⟩ | ⟨W, ⟨φ, -, hP, -⟩, rfl⟩) |
    ⟨W, ⟨φ, -, hP, -⟩, rfl⟩) | ⟨W₀, W, ⟨φ, -, hP, -⟩, rfl⟩
  · have hne : ∀ i, W i ≠ ∅ := fun i => (hP i).ne_empty <| by
      fin_cases i
      · exact (strand_inter_nonempty (a := 1 / 2) (b := -1 / 2) (h := 1) (by norm_num [abs_le])
          (by norm_num [abs_le]) (by norm_num)).mono fun x hx => ⟨Or.inl hx.1, hx.2⟩
      · exact (strand_inter_nonempty (a := 1 / 2) (b := -1 / 2) (h := -1) (by norm_num [abs_le])
          (by norm_num [abs_le]) (by norm_num)).mono fun x hx => ⟨Or.inl hx.1, hx.2⟩
      · exact (strand_inter_nonempty (a := 1 / 2) (b := 1 / 2) (h := 0) (by norm_num [abs_le])
          (by norm_num [abs_le]) (by norm_num)).mono fun x hx => ⟨Or.inl hx.1, hx.2⟩
    simp [(hne 0).symm, (hne 1).symm, (hne 2).symm]
  · have h₀ : W 0 ≠ ∅ := (hP 0).ne_empty
      ⟨_, show _ ∈ twist from ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => by
        fin_cases k <;> simp⟩
    have h₁ : W 1 ≠ ∅ := (hP 1).ne_empty
      (strand_inter_nonempty (a := 0) (b := 0) (h := 0) (by simp) (by simp) (by simp))
    simp [h₀.symm, h₁.symm]
  · have h₀ : W 0 ≠ ∅ := (hP 0).ne_empty
      ⟨_, show _ ∈ unknot from ⟨0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩, fun k => by
        fin_cases k <;> simp [spaceCurve]⟩
    by_cases h₁ : W 1 = ∅
    · simp [h₁, Finsupp.single_eq_of_ne h₀.symm, Finset.sum_range_succ]
      linear_combination hp
    · simp [h₀.symm, Ne.symm h₁]
  · have h₀ : W₀ ≠ ∅ := (hP none).ne_empty
      ⟨_, show _ ∈ sinkSource 2 from Or.inl (mem_iUnion.2 ⟨0, -1 / 2, self_mem_Iic, 1, 1, 0,
        one_pos, one_pos, rfl⟩), fun k => by
        fin_cases k <;> norm_num [fan, spaceCurve, Real.smoothTransition.one]⟩
    have habs : ∀ i : Fin 2, |strandPos 2 i| ≤ 1 := fun i => by
      fin_cases i <;> norm_num [strandPos, abs_le]
    have hne : ∀ σ, W σ ≠ ∅ := fun σ => (hP (some σ)).ne_empty
      ((strand_inter_nonempty (h := ((0 : ℕ) + 1 : ℝ) / (2 : ℕ)) (habs 0) (habs (σ 0))
        (by norm_num)).mono fun x hx => ⟨mem_iUnion.2 ⟨0, hx.1⟩, hx.2⟩)
    simp [h₀.symm, fun σ => (hne σ).symm]

end FramedWeb

end Skein

end
