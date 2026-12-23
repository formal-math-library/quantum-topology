/-
The segment across the thickened strip and its two halves, as stated webs.
-/
import Canon.Skein.SLn.Web
import Canon.Lemmas.SLnSkein.IntervalCurve
import Canon.Lemmas.Skein.BigonHalvesCut
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.SLnCut.ModelCurve

/-!
# The segment across the strip and the segments across its two halves

The strip `[0, 1] × ℝ` is covered by two copies of itself, its left and its right half.  The
segment across the strip at the height `0`, with vertical framing, is a stated web with two
ends; over it lie the segments across the two copies, a stated web with four ends.  The oriented
framed points of the second are the preimage of those of the first.

The file does not use the lifts of webs; it gives an example for them.

## Main definitions and results

* `Skein.StripPieces.lineWeb`, `Skein.StripPieces.piecesWeb`: the two webs.
* `Skein.StripPieces.preimage_frames`: the second is over the first.
* `Skein.StripPieces.mem_states_piecesWeb`: the four ends and their states.
-/

open scoped Manifold ContDiff
open Set Bundle

noncomputable section

namespace Skein.StripPieces

open WebPicture

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The model of the strip. -/
abbrev stripModel : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
    (ModelProd (EuclideanHalfSpace 1) ℝ) :=
  (𝓡∂ 1).prod 𝓘(ℝ, ℝ)

/-- The strip. -/
abbrev Strip : Type :=
  Icc (0 : ℝ) 1 × ℝ

/-- The two copies of the strip onto the two halves of the strip. -/
abbrev halves : Strip ⊕ Strip → Strip :=
  Sum.elim stripLeft stripRight

/-- The point of the strip over the point `x` of the interval, on the middle level. -/
def base (x : Icc (0 : ℝ) 1) : Strip :=
  (x, 0)

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The image of the segment across the thickened interval under a map `g`, heights kept. -/
def seg (g : Icc (0 : ℝ) 1 → S) : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun t =>
  tangentMap ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id) (acrossCurve t)

/-- The segment under `g` lies over the image of the interval at height zero. -/
theorem seg_proj (g : Icc (0 : ℝ) 1 → S) (t : ℝ) :
    (seg (I := I) g t).proj = (g (projIcc 0 1 zero_le_one t), 0) :=
  rfl

/-- The framing of the segment is vertical. -/
theorem seg_snd {g : Icc (0 : ℝ) 1 → S} (hg : ContMDiff (𝓡∂ 1) I ∞ g) (t : ℝ) :
    @Eq (E × ℝ) (seg (I := I) g t).2 ((0 : E), (1 : ℝ)) := by
  show mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map g id) (acrossCurve t).proj
    ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) = _
  rw [mfderiv_prodMap (hg.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
  exact Prod.ext (map_zero (mfderiv (𝓡∂ 1) I g (acrossCurve t).proj.1)) rfl

variable [IsManifold I ∞ S]

/-- The image under an immersion of the segment across is a framed curve. -/
theorem isFramedCurve_seg {g : Icc (0 : ℝ) 1 → S} (hg : ContMDiff (𝓡∂ 1) I ∞ g)
    {r : S → Icc (0 : ℝ) 1} (hr : ContMDiff I (𝓡∂ 1) ∞ r) (hrg : ∀ x, r (g x) = x) :
    IsFramedCurve (seg (I := I) g) (Icc 0 1) := by
  have hG : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map g (id : ℝ → ℝ)) := hg.prodMap contMDiff_id
  have hR : ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map r (id : ℝ → ℝ)) := hr.prodMap contMDiff_id
  refine IsFramedCurve.mapCurve hG (fun t _ v w hvw => ?_)
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
    ⟨contMDiffOn_acrossCurve, continuousOn_acrossCurve, fun t ht => independent_acrossCurve ht⟩
  have hcomp : Prod.map r (id : ℝ → ℝ) ∘ Prod.map g id = id :=
    funext fun p => Prod.ext (hrg p.1) rfl
  have hd := mfderiv_comp (acrossCurve t).proj (hR.mdifferentiableAt (by simp))
    (hG.mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_id] at hd
  exact (DFunLike.congr_fun hd v).trans
    ((congrArg _ hvw).trans (DFunLike.congr_fun hd w).symm)

end Segment

/-- The segment across the strip is smooth. -/
theorem contMDiff_base : ContMDiff (𝓡∂ 1) stripModel ∞ base :=
  contMDiff_id.prodMk contMDiff_const

/-- The covering by the two halves is smooth. -/
theorem contMDiff_halves : ContMDiff stripModel stripModel ∞ halves := by
  rw [halves, ← Bigon.half_zero_eq_stripLeft, ← Bigon.half_one_eq_stripRight]
  exact Bigon.contMDiff_sumElim_half

/-- The covering by the two halves is an immersion. -/
theorem injective_mfderiv_halves (p : Strip ⊕ Strip) :
    Function.Injective (mfderiv stripModel stripModel halves p) := by
  rw [halves, ← Bigon.half_zero_eq_stripLeft, ← Bigon.half_one_eq_stripRight]
  exact Bigon.injective_mfderiv_sumElim_half p

/-- The thickened covering is an immersion. -/
theorem injective_mfderiv_prodMap_halves (p : (Strip ⊕ Strip) × ℝ) :
    Function.Injective (mfderiv (stripModel.prod 𝓘(ℝ, ℝ)) (stripModel.prod 𝓘(ℝ, ℝ))
      (Prod.map halves (id : ℝ → ℝ)) p) := by
  rw [mfderiv_prodMap (contMDiff_halves.mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id]
  exact (injective_mfderiv_halves p.1).prodMap Function.injective_id

/-- The segment across the strip. -/
def line : ℝ → TangentBundle (stripModel.prod 𝓘(ℝ, ℝ)) (Strip × ℝ) :=
  seg base

/-- The segment across one of the two copies of the strip, the left one for `0`. -/
def piece (j : Fin 2) : ℝ → TangentBundle (stripModel.prod 𝓘(ℝ, ℝ)) ((Strip ⊕ Strip) × ℝ) :=
  seg ((![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j ∘ base)

/-- The segments across the two copies are smooth. -/
theorem contMDiff_pieceBase (j : Fin 2) : ContMDiff (𝓡∂ 1) stripModel ∞
    ((![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j ∘ base) := by
  fin_cases j
  · exact ContMDiff.inl.comp contMDiff_base
  · exact ContMDiff.inr.comp contMDiff_base

/-- The segment across the strip is smooth on the interval. -/
theorem contMDiffOn_line :
    ContMDiffOn 𝓘(ℝ, ℝ) (stripModel.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (line t).proj) (Icc 0 1) :=
  (isFramedCurve_seg contMDiff_base contMDiff_fst fun _ => rfl).1

/-- The time on the segment across the strip of the time `t` on a piece. -/
def pieceTime (j : Fin 2) : ℝ → ℝ :=
  affineTime ((j : ℝ) / 2) (((j : ℝ) + 1) / 2)

/-- A piece lies over a half of the segment across the strip. -/
theorem tangentMap_piece (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tangentMap (stripModel.prod 𝓘(ℝ, ℝ)) (stripModel.prod 𝓘(ℝ, ℝ))
      (Prod.map halves (id : ℝ → ℝ)) (piece j t) = line (pieceTime j t) := by
  refine tangentBundle_ext (Prod.ext ?_ rfl) ?_
  · show halves ((![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j
      (base (projIcc 0 1 zero_le_one t))) = base (projIcc 0 1 zero_le_one (pieceTime j t))
    have hl : affineTime (0 : ℝ) (1 / 2) t ∈ Icc (0 : ℝ) 1 := by
      simp only [affineTime, mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
    have hr : affineTime (1 / 2 : ℝ) 1 t ∈ Icc (0 : ℝ) 1 := by
      simp only [affineTime, mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
    fin_cases j <;> refine Prod.ext (Subtype.ext ?_) rfl
    · simp [halves, base, stripLeft, pieceTime, projIcc_of_mem _ ht]
      rw [projIcc_of_mem _ (by simpa using hl)]
      simp [affineTime]
      ring
    · simp [halves, base, stripRight, pieceTime, projIcc_of_mem _ ht]
      rw [projIcc_of_mem _ (by simpa [one_add_one_eq_two] using hr)]
      simp [affineTime]
      ring
  · show mfderiv (stripModel.prod 𝓘(ℝ, ℝ)) (stripModel.prod 𝓘(ℝ, ℝ))
      (Prod.map halves (id : ℝ → ℝ)) (piece j t).proj (piece j t).2 = (line (pieceTime j t)).2
    have h1 : @Eq ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) (piece j t).2 (0, 1) :=
      seg_snd (contMDiff_pieceBase j) t
    have h2 : @Eq ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) (line (pieceTime j t)).2 (0, 1) :=
      seg_snd contMDiff_base _
    rw [mfderiv_prodMap (contMDiff_halves.mdifferentiableAt (by simp)) mdifferentiableAt_id,
      mfderiv_id]
    refine (congrArg ((mfderiv stripModel stripModel halves (piece j t).proj.1).prodMap
      (ContinuousLinearMap.id ℝ ℝ)) h1).trans (Eq.trans ?_ h2.symm)
    exact Prod.ext (map_zero (mfderiv stripModel stripModel halves (piece j t).proj.1)) rfl

/-- The two time intervals are proper and lie in the unit interval. -/
theorem pieceTime_bounds (j : Fin 2) :
    (j : ℝ) / 2 < ((j : ℝ) + 1) / 2 ∧ Icc ((j : ℝ) / 2) (((j : ℝ) + 1) / 2) ⊆ Icc 0 1 := by
  fin_cases j <;> exact ⟨by norm_num, Icc_subset_Icc (by norm_num) (by norm_num)⟩

/-- The images of the oriented framed points of a piece. -/
theorem image_framedPoints_piece (j : Fin 2) :
    tangentPairMap (J' := stripModel.prod 𝓘(ℝ, ℝ)) (Prod.map halves (id : ℝ → ℝ)) ''
        framedPoints (piece j) (Icc 0 1) =
      {x | ∃ t ∈ Icc ((j : ℝ) / 2) (((j : ℝ) + 1) / 2), ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        x = ⟨(line t).proj, a • curveVelocity line (Icc 0 1) t,
          b • (line t).2 + c • curveVelocity line (Icc 0 1) t⟩} := by
  have hP : ContMDiff (stripModel.prod 𝓘(ℝ, ℝ)) (stripModel.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map halves (id : ℝ → ℝ)) := contMDiff_halves.prodMap contMDiff_id
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (stripModel.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (piece j t).proj)
      (Icc 0 1) := ((contMDiff_pieceBase j).prodMap contMDiff_id).comp_contMDiffOn
        contMDiffOn_acrossCurve
  rw [← framedPoints_mapCurve (fun t _ => hP.mdifferentiableAt (by simp))
    (fun t ht => (hp t ht).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn]
  rw [← framedPoints_comp_affine (pieceTime_bounds j).1 (pieceTime_bounds j).2
    fun t ht => (contMDiffOn_line t ((pieceTime_bounds j).2 ht)).mdifferentiableWithinAt (by simp)]
  refine framedPoints_eq_of_framing (a := fun _ => 0) (b := fun _ => 1) (fun _ _ => one_pos)
    (fun t ht => congrArg TotalSpace.proj (tangentMap_piece j ht)) fun t ht => ?_
  rw [tangentMap_piece j ht]
  simp [pieceTime]
  rfl

/-- **The oriented framed points over the segment across the strip.**  They are those of the two
segments across the copies. -/
theorem preimage_frames :
    tangentPairMap (J' := stripModel.prod 𝓘(ℝ, ℝ)) (Prod.map halves (id : ℝ → ℝ)) ⁻¹'
        framedPoints line (Icc 0 1) = ⋃ j, framedPoints (piece j) (Icc 0 1) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨t, ht, a, b, c, ha, hb, hxe⟩ := hx
    have hbase : halves x.1.1 = base (projIcc 0 1 zero_le_one t) ∧ x.1.2 = 0 :=
      ⟨congrArg (fun y => y.1.1) hxe, congrArg (fun y => y.1.2) hxe⟩
    obtain ⟨⟨z | z, h⟩, v, w⟩ := x
    all_goals
      obtain ⟨h1, rfl : h = 0⟩ := hbase
      have h1' := congrArg (fun q : Strip => (q.1 : ℝ)) h1
      simp [halves, stripLeft, stripRight, base, projIcc_of_mem _ ht] at h1'
    · obtain ⟨y, hy, hye⟩ : tangentPairMap (J' := stripModel.prod 𝓘(ℝ, ℝ))
          (Prod.map halves (id : ℝ → ℝ)) ⟨(Sum.inl z, 0), v, w⟩ ∈
          tangentPairMap (Prod.map halves (id : ℝ → ℝ)) '' framedPoints (piece 0) (Icc 0 1) := by
        rw [image_framedPoints_piece]
        exact ⟨t, by simp; constructor <;> linarith [z.1.2.1, z.1.2.2], a, b, c, ha, hb, hxe⟩
      obtain ⟨t', -, a', b', c', -, -, rfl⟩ := id hy
      have hz : base (projIcc 0 1 zero_le_one t') = z :=
        isClosedEmbedding_stripLeft.injective (congrArg (fun y => y.1.1) hye)
      have hp : (piece 0 t').proj = (Sum.inl z, 0) := Prod.ext (congrArg Sum.inl hz) rfl
      refine mem_iUnion.2 ⟨0, ?_⟩
      revert hy hye
      generalize a' • curveVelocity (piece 0) (Icc 0 1) t' = v',
        b' • (piece 0 t').2 + c' • curveVelocity (piece 0) (Icc 0 1) t' = w'
      revert v' w'
      rw [hp]
      intro v' w' hy hye
      rwa [← tangentPairMap_injective (injective_mfderiv_prodMap_halves _) hye]
    · obtain ⟨y, hy, hye⟩ : tangentPairMap (J' := stripModel.prod 𝓘(ℝ, ℝ))
          (Prod.map halves (id : ℝ → ℝ)) ⟨(Sum.inr z, 0), v, w⟩ ∈
          tangentPairMap (Prod.map halves (id : ℝ → ℝ)) '' framedPoints (piece 1) (Icc 0 1) := by
        rw [image_framedPoints_piece]
        exact ⟨t, by simp; constructor <;> linarith [z.1.2.1, z.1.2.2], a, b, c, ha, hb, hxe⟩
      obtain ⟨t', -, a', b', c', -, -, rfl⟩ := id hy
      have hz : base (projIcc 0 1 zero_le_one t') = z :=
        isClosedEmbedding_stripRight.injective (congrArg (fun y => y.1.1) hye)
      have hp : (piece 1 t').proj = (Sum.inr z, 0) := Prod.ext (congrArg Sum.inr hz) rfl
      refine mem_iUnion.2 ⟨1, ?_⟩
      revert hy hye
      generalize a' • curveVelocity (piece 1) (Icc 0 1) t' = v',
        b' • (piece 1 t').2 + c' • curveVelocity (piece 1) (Icc 0 1) t' = w'
      revert v' w'
      rw [hp]
      intro v' w' hy hye
      rwa [← tangentPairMap_injective (injective_mfderiv_prodMap_halves _) hye]
  · refine iUnion_subset fun j x hx => ?_
    obtain ⟨t, ht, h⟩ := (image_framedPoints_piece j).le ⟨x, hx, rfl⟩
    exact ⟨t, (pieceTime_bounds j).2 ht, h⟩

/-! ### The two webs -/

/-- The end times of the interval. -/
theorem coe_endPoint (b : Bool) :
    ((bif b then ⊤ else ⊥ : Icc (0 : ℝ) 1) : ℝ) = bif b then 1 else 0 := by
  cases b <;> rfl

/-- The ends of the segment lie on the ends of the strip at height zero. -/
theorem endPoint_line (x : Fin 1 × Bool) :
    (endFrame (fun _ : Fin 1 => line) x).proj = (base (bif x.2 then ⊤ else ⊥), 0) := by
  obtain ⟨j, b⟩ := x
  cases b <;> refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl <;>
    simp [endFrame, line, seg_proj, base, endTime]

/-- The ends of the two segments lie on the ends of their copies at height zero. -/
theorem endPoint_piece (x : Fin 2 × Bool) :
    (endFrame piece x).proj =
      ((![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) x.1
        (base (bif x.2 then ⊤ else ⊥)), 0) := by
  obtain ⟨j, b⟩ := x
  refine Prod.ext (congrArg ((![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j)
    (Prod.ext (Subtype.ext ?_) rfl)) rfl
  cases b <;> simp [base, endTime]

/-- The ends of the segment are on the boundary of the strip. -/
theorem base_mem_boundary (b : Bool) :
    base (bif b then ⊤ else ⊥) ∈ stripModel.boundary Strip := by
  rw [mem_boundary_strip_iff]
  cases b <;> simp [base]

/-- The ends of the segments in the copies are on their boundary. -/
theorem pieceBase_mem_boundary (j : Fin 2) (b : Bool) :
    (![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j (base (bif b then ⊤ else ⊥)) ∈
      stripModel.boundary (Strip ⊕ Strip) := by
  rw [ModelWithCorners.boundary_disjointUnion]
  fin_cases j
  · exact Or.inl ⟨_, base_mem_boundary b, rfl⟩
  · exact Or.inr ⟨_, base_mem_boundary b, rfl⟩

/-- Between its ends the segment across is in the interior. -/
theorem base_notMem_boundary {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    base (projIcc 0 1 zero_le_one t) ∉ stripModel.boundary Strip := by
  rw [mem_boundary_strip_iff]
  simp [base, projIcc_of_mem _ (Ioo_subset_Icc_self ht), ht.1.ne', ht.2.ne]

/-- The segment is a parametrised web. -/
theorem isWebParam_line (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle (stripModel.prod 𝓘(ℝ, ℝ)) (Strip × ℝ))
      fun _ : Fin 1 => line := by
  have hbd : ∀ x : Fin 1 × Bool,
      (endFrame (fun _ : Fin 1 => line) x).proj.1 ∈ stripModel.boundary Strip := fun x => by
    rw [endPoint_line]
    exact base_mem_boundary x.2
  refine ⟨fun i => i.elim0, fun j => ⟨isFramedCurve_seg contMDiff_base contMDiff_fst fun _ => rfl,
    fun t ht => ?_⟩, fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => ?_,
    fun x _ => ⟨1, one_pos, seg_snd contMDiff_base _⟩, fun x y _ _ hcc _ => ?_,
    fun x hx => absurd (hbd x)
      (Set.disjoint_left.1 stripModel.disjoint_interior_boundary hx)⟩
  · exact (stripModel.isInteriorPoint_or_isBoundaryPoint _).resolve_right (base_notMem_boundary ht)
  · refine Or.inl ⟨Subsingleton.elim _ _, ?_⟩
    simpa [line, seg_proj, base, projIcc_of_mem _ ht, projIcc_of_mem _ ht'] using h
  · rw [endPoint_line, endPoint_line] at hcc
    rw [connectedComponentIn_boundary_strip (base_mem_boundary x.2),
      connectedComponentIn_boundary_strip (base_mem_boundary y.2)] at hcc
    have h' : base (bif x.2 then ⊤ else ⊥) ∈
        {z : Strip | (z.1 : ℝ) = ((base (bif y.2 then ⊤ else ⊥)).1 : ℝ)} := hcc ▸ rfl
    obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    obtain rfl := Subsingleton.elim i i'
    simp only [base, mem_ofPred_eq, coe_endPoint] at h'
    cases b <;> cases b' <;> simp at h' ⊢

/-- The two segments are a parametrised web. -/
theorem isWebParam_pieces (n : ℕ) :
    IsWebParam n
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (stripModel.prod 𝓘(ℝ, ℝ)) ((Strip ⊕ Strip) × ℝ))
      piece := by
  have hbd : ∀ x : Fin 2 × Bool,
      (endFrame piece x).proj.1 ∈ stripModel.boundary (Strip ⊕ Strip) := fun x => by
    rw [endPoint_piece]
    exact pieceBase_mem_boundary x.1 x.2
  have hr : ∀ (j : Fin 2) x, Prod.fst (Sum.elim id id
      ((![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j (base x))) = x := by
    intro j x
    fin_cases j <;> rfl
  refine ⟨fun i => i.elim0, fun j => ⟨isFramedCurve_seg (contMDiff_pieceBase j)
      (contMDiff_fst.comp (contMDiff_id.sumElim contMDiff_id)) (hr j),
    fun t ht => ?_⟩, fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => ?_,
    fun x _ => ⟨1, one_pos, seg_snd (contMDiff_pieceBase x.1) _⟩, fun x y _ _ hcc _ => ?_,
    fun x hx => absurd (hbd x)
      (Set.disjoint_left.1 stripModel.disjoint_interior_boundary hx)⟩
  · refine (stripModel.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
    have h' : (![Sum.inl, Sum.inr] : Fin 2 → Strip → Strip ⊕ Strip) j
        (base (projIcc 0 1 zero_le_one t)) ∈ stripModel.boundary (Strip ⊕ Strip) := h
    rw [ModelWithCorners.boundary_disjointUnion] at h'
    fin_cases j <;> rcases h' with ⟨q, hq, hqe⟩ | ⟨q, hq, hqe⟩ <;> simp at hqe <;>
      exact base_notMem_boundary ht (hqe ▸ hq)
  · have h1 := congrArg Prod.fst h
    simp only [piece, seg_proj, Function.comp_apply] at h1
    have h2 := congrArg (fun q : Strip ⊕ Strip => q.isLeft) h1
    fin_cases j <;> fin_cases j' <;> simp at h1 h2 ⊢ <;>
      exact Or.inl (by simpa [base, projIcc_of_mem _ ht, projIcc_of_mem _ ht'] using h1)
  · have hm := mem_connectedComponentIn (hbd x)
    rw [hcc, endPoint_piece, endPoint_piece, ModelWithCorners.boundary_disjointUnion] at hm
    obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hm
    · rw [connectedComponentIn_inl (base_mem_boundary b'),
        connectedComponentIn_boundary_strip (base_mem_boundary b')] at hm
      obtain ⟨q, hq, hqe⟩ := hm
      fin_cases i <;> simp at hqe
      subst hqe
      simp only [base, mem_ofPred_eq, coe_endPoint] at hq
      cases b <;> cases b' <;> simp at hq ⊢
    · rw [connectedComponentIn_inr (base_mem_boundary b'),
        connectedComponentIn_boundary_strip (base_mem_boundary b')] at hm
      obtain ⟨q, hq, hqe⟩ := hm
      fin_cases i <;> simp at hqe
      subst hqe
      simp only [base, mem_ofPred_eq, coe_endPoint] at hq
      cases b <;> cases b' <;> simp at hq ⊢

variable (n : ℕ)

/-- The segment across the strip with the states `s` at the tail and `s'` at the head. -/
def lineWeb (s s' : Fin n) : FramedWeb stripModel Strip n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 => line
  vertices := webVertices fun _ : Fin 1 => line
  states := webStates (fun _ : Fin 1 => line) fun _ b => bif b then s' else s
  exists_param := ⟨_, _, _, _, _, isWebParam_line n, rfl, rfl, rfl⟩

/-- The segments across the two copies of the strip with the states `s`, `k` at the ends of the
left one and `k'`, `s'` at those of the right one. -/
def piecesWeb (s k k' s' : Fin n) : FramedWeb stripModel (Strip ⊕ Strip) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) piece
  vertices := webVertices piece
  states := webStates piece fun j b => ![bif b then k else s, bif b then s' else k'] j
  exists_param := ⟨_, _, _, _, _, isWebParam_pieces n, rfl, rfl, rfl⟩

variable {n}

/-- The segment web has no vertices. -/
theorem vertices_lineWeb (s s' : Fin n) : (lineWeb n s s').vertices = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, x, hx⟩ => ?_
  refine Set.disjoint_left.1 stripModel.disjoint_interior_boundary hp ?_
  rw [← hx, endPoint_line]
  exact base_mem_boundary x.2

/-- The web of the two segments has no vertices. -/
theorem vertices_piecesWeb (s k k' s' : Fin n) : (piecesWeb n s k k' s').vertices = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, x, hx⟩ => ?_
  refine Set.disjoint_left.1 stripModel.disjoint_interior_boundary hp ?_
  rw [← hx, endPoint_piece]
  exact pieceBase_mem_boundary x.1 x.2

/-- The four end points of the segments across the copies. -/
def endPoint (i : Fin 4) : (Strip ⊕ Strip) × ℝ :=
  (![Sum.inl (base ⊥), Sum.inl (base ⊤), Sum.inr (base ⊥), Sum.inr (base ⊤)] i, 0)

/-- The states of the segment web sit at its two ends. -/
theorem mem_states_lineWeb {s s' l : Fin n} {p : Strip × ℝ} :
    p ∈ (lineWeb n s s').states l ↔ p = (base ⊥, 0) ∧ l = s ∨ p = (base ⊤, 0) ∧ l = s' := by
  constructor
  · rintro ⟨-, ⟨j, b⟩, hx, hl⟩
    rw [endPoint_line] at hx
    cases b <;> simp at hl <;> simp [← hx, hl]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨base_mem_boundary false, (0, false), by rw [endPoint_line]; rfl, rfl⟩
    · exact ⟨base_mem_boundary true, (0, true), by rw [endPoint_line]; rfl, rfl⟩

/-- The states at the four ends. -/
theorem mem_states_piecesWeb {s k k' s' l : Fin n} {p : (Strip ⊕ Strip) × ℝ} :
    p ∈ (piecesWeb n s k k' s').states l ↔ ∃ i, p = endPoint i ∧ l = ![s, k, k', s'] i := by
  constructor
  · rintro ⟨-, ⟨j, b⟩, hx, hl⟩
    rw [endPoint_piece] at hx
    subst hx hl
    fin_cases j <;> cases b
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    fin_cases i
    · exact ⟨pieceBase_mem_boundary 0 false, (0, false), by rw [endPoint_piece]; rfl, rfl⟩
    · exact ⟨pieceBase_mem_boundary 0 true, (0, true), by rw [endPoint_piece]; rfl, rfl⟩
    · exact ⟨pieceBase_mem_boundary 1 false, (1, false), by rw [endPoint_piece]; rfl, rfl⟩
    · exact ⟨pieceBase_mem_boundary 1 true, (1, true), by rw [endPoint_piece]; rfl, rfl⟩

/-- The segments across the copies are over the segment across the strip. -/
theorem frames_piecesWeb (s k k' s' t t' : Fin n) :
    (piecesWeb n s k k' s').frames =
      tangentPairMap (Prod.map halves (id : ℝ → ℝ)) ⁻¹' (lineWeb n t t').frames := by
  show webFrames _ piece = _ ⁻¹' webFrames _ fun _ : Fin 1 => line
  simp only [webFrames, iUnion_of_empty, empty_union, iUnion_const]
  exact preimage_frames.symm

/-- The four ends of the two segments are distinct. -/
theorem injective_endPoint : Function.Injective endPoint := by
  intro i j h
  have h1 := congrArg (fun p : (Strip ⊕ Strip) × ℝ => p.1) h
  have hne : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun e => zero_ne_one (congrArg Subtype.val e)
  fin_cases i <;> fin_cases j <;> simp [endPoint, base, hne, hne.symm] at h1 ⊢

/-- The first end of the left half is that of the strip. -/
theorem halves_inl_bot : halves (Sum.inl (base ⊥)) = base ⊥ :=
  Prod.ext (Subtype.ext (by simp [halves, stripLeft, base])) rfl

/-- The last end of the right half is that of the strip. -/
theorem halves_inr_top : halves (Sum.inr (base ⊤)) = base ⊤ :=
  Prod.ext (Subtype.ext (by simp [halves, stripRight, base])) rfl

/-- The two halves meet in the middle. -/
theorem halves_inl_top : halves (Sum.inl (base ⊤)) = halves (Sum.inr (base ⊥)) :=
  (stripLeft_eq_stripRight_iff _ _).2 ⟨rfl, rfl, rfl⟩

/-- The middle of the segment is an interior point of the strip. -/
theorem halves_inl_top_notMem_boundary :
    halves (Sum.inl (base ⊤)) ∉ stripModel.boundary Strip := by
  rw [mem_boundary_strip_iff]
  simp [halves, stripLeft, base]

/-- Over the boundary of the strip the ends of the segments across the copies have the states of
the ends of the segment across the strip. -/
theorem mem_states_piecesWeb_iff {s k k' s' l : Fin n} {p : (Strip ⊕ Strip) × ℝ}
    (hp : halves p.1 ∈ stripModel.boundary Strip) :
    p ∈ (piecesWeb n s k k' s').states l ↔
      Prod.map halves id p ∈ (lineWeb n s s').states l := by
  rw [mem_states_piecesWeb, mem_states_lineWeb]
  constructor
  · rintro ⟨m, rfl, rfl⟩
    fin_cases m
    · exact Or.inl ⟨Prod.ext halves_inl_bot rfl, rfl⟩
    · exact absurd hp halves_inl_top_notMem_boundary
    · exact absurd (show halves (Sum.inr (base ⊥)) ∈ stripModel.boundary Strip from hp)
        (halves_inl_top ▸ halves_inl_top_notMem_boundary)
    · exact Or.inr ⟨Prod.ext halves_inr_top rfl, rfl⟩
  · obtain ⟨z | z, t⟩ := p <;> rintro (⟨e, rfl⟩ | ⟨e, rfl⟩) <;>
      obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e <;>
      have e2 := congrArg (fun q : Strip => (q.1 : ℝ)) e1 <;>
      have e3 := congrArg Prod.snd e1 <;>
      simp [halves, stripLeft, stripRight, base] at e2 e3
    · exact ⟨0, Prod.ext (congrArg Sum.inl (Prod.ext e2 e3)) rfl, rfl⟩
    · linarith [z.1.2.2]
    · linarith [z.1.2.1]
    · exact ⟨3, Prod.ext (congrArg Sum.inr (Prod.ext (Subtype.ext (by
        show (z.1 : ℝ) = 1; linarith)) e3)) rfl, rfl⟩

/-- Two different points of the copies over one point are partners on the two glued lines. -/
theorem eq_or_swap_of_halves_eq {x y : Strip ⊕ Strip} (h : halves x = halves y) :
    x = y ∨ ∃ z w : Strip, (z.1 : ℝ) = 1 ∧ (w.1 : ℝ) = 0 ∧ z.2 = w.2 ∧
      (x = Sum.inl z ∧ y = Sum.inr w ∨ y = Sum.inl z ∧ x = Sum.inr w) := by
  rcases x with x | x <;> rcases y with y | y
  · exact Or.inl (congrArg Sum.inl (isClosedEmbedding_stripLeft.injective h))
  · obtain ⟨h1, h2, h3⟩ := (stripLeft_eq_stripRight_iff _ _).1 h
    exact Or.inr ⟨x, y, h1, h2, h3, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨h1, h2, h3⟩ := (stripLeft_eq_stripRight_iff _ _).1 h.symm
    exact Or.inr ⟨y, x, h1, h2, h3, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl (congrArg Sum.inr (isClosedEmbedding_stripRight.injective h))

/-- At glued points the segments across the copies have the states `k` and `k'`. -/
theorem mem_states_piecesWeb_glued {s k k' s' l : Fin n} {z w : Strip} (hz : (z.1 : ℝ) = 1)
    (hw : (w.1 : ℝ) = 0) (hzw : z.2 = w.2) (h : ℝ) :
    ((Sum.inl z, h) ∈ (piecesWeb n s k k' s').states l ↔ z = base ⊤ ∧ h = 0 ∧ l = k) ∧
      ((Sum.inr w, h) ∈ (piecesWeb n s k k' s').states l ↔ z = base ⊤ ∧ h = 0 ∧ l = k') := by
  have hw' : w = base ⊥ ↔ z = base ⊤ := by
    constructor <;> rintro rfl
    · exact Prod.ext (Subtype.ext hz) hzw
    · exact Prod.ext (Subtype.ext hw) hzw.symm
  constructor <;> rw [mem_states_piecesWeb]
  · constructor
    · rintro ⟨m, hm, rfl⟩
      fin_cases m <;> simp [endPoint] at hm
      · exact absurd hz (by simp [hm.1, base])
      · exact ⟨hm.1, hm.2, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨1, rfl, rfl⟩
  · constructor
    · rintro ⟨m, hm, rfl⟩
      fin_cases m <;> simp [endPoint] at hm
      · exact ⟨hw'.1 hm.1, hm.2, rfl⟩
      · exact absurd hw (by simp [hm.1, base])
    · rintro ⟨e, rfl, rfl⟩
      exact ⟨2, by rw [hw'.2 e]; rfl, rfl⟩

end Skein.StripPieces
