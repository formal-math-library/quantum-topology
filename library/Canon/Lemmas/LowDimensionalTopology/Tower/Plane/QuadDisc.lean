/-
Discs of the plane bounded by four arcs as images of the square.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.LoopPolygon
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.PolygonDisc
import Canon.Lemmas.LowDimensionalTopology.Tower.RingChart
import Canon.Lemmas.Jordan.ConvexCell
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Discs bounded by four arcs

Four arcs with pieces that follow each other round a Jordan curve give a simple polygon, so its
cell is straightened.  The map of the sides of the square onto the arcs then extends to the square
with boundedly many pieces in both directions.

## Main definitions

* `LowDimensionalTopology.Tower.Plane.IsQuad`, `quadRim`, `squareSide`.

## Main results

* `LowDimensionalTopology.Tower.Plane.IsQuad.exists_map`: **the square onto the disc of four arcs**.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

/-- The four arcs follow each other round a Jordan curve, with `K` pieces each: the arc `i` ends
where the arc `i + 1` starts and they meet nowhere else. -/
structure IsQuad (K : ℕ) (Q : Fin 4 → ℝ → ℂ) : Prop where
  pieces : ∀ i, HasPiecesOn K (Q i) (Icc 0 1)
  continuousOn : ∀ i, ContinuousOn (Q i) (Icc 0 1)
  injOn : ∀ i, InjOn (Q i) (Icc 0 1)
  next : ∀ i, Q i 1 = Q (i + 1) 0
  meet : ∀ i j, i ≠ j → ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Q i x = Q j y →
    (j = i + 1 ∧ x = 1 ∧ y = 0) ∨ (i = j + 1 ∧ y = 1 ∧ x = 0)

/-- The union of four arcs. -/
def quadRim (Q : Fin 4 → ℝ → ℂ) : Set ℂ :=
  ⋃ i, Q i '' Icc 0 1

/-- The sides of the square in their cyclic order. -/
def squareSide : Fin 4 → ℝ → ℂ :=
  ![fun s => ⟨s, 0⟩, fun s => ⟨1, s⟩, fun s => ⟨1 - s, 1⟩, fun s => ⟨0, 1 - s⟩]

/-- The coordinate along a side of the square. -/
def sideCoord : Fin 4 → ℂ →ᵃ[ℝ] ℝ :=
  ![Complex.reLm.toAffineMap, Complex.imLm.toAffineMap,
    AffineMap.const ℝ ℂ 1 - Complex.reLm.toAffineMap,
    AffineMap.const ℝ ℂ 1 - Complex.imLm.toAffineMap]

/-- The sides of the square are affine. -/
theorem exists_affine_squareSide (i : Fin 4) : ∃ A : ℝ →ᵃ[ℝ] ℂ, ∀ s, squareSide i s = A s := by
  refine ⟨AffineMap.lineMap (squareSide i 0) (squareSide i 1), fun s => ?_⟩
  fin_cases i <;> apply Complex.ext <;>
    simp only [squareSide, AffineMap.lineMap_apply_module, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The coordinate along a side recovers the parameter. -/
theorem sideCoord_squareSide (i : Fin 4) (s : ℝ) : sideCoord i (squareSide i s) = s := by
  fin_cases i <;> simp [squareSide, sideCoord]

/-- The sides of the square bound it. -/
theorem isQuad_squareSide : IsQuad 1 squareSide where
  pieces i := by
    obtain ⟨A, hA⟩ := exists_affine_squareSide i
    exact ⟨fun _ => A, fun s _ => ⟨0, hA s⟩⟩
  continuousOn i := by
    obtain ⟨A, hA⟩ := exists_affine_squareSide i
    exact A.continuous_of_finiteDimensional.continuousOn.congr fun s _ => hA s
  injOn i x _ y _ h := by rw [← sideCoord_squareSide i x, h, sideCoord_squareSide]
  next i := by fin_cases i <;> simp [squareSide]
  meet i j hij x hx y hy h := by
    obtain ⟨h₁, h₂⟩ := hx
    obtain ⟨h₃, h₄⟩ := hy
    fin_cases i <;> fin_cases j <;> simp [squareSide, Complex.ext_iff] at h hij ⊢ <;>
      refine ⟨?_, ?_⟩ <;> linarith [h.1, h.2]

/-- The rim of the square. -/
theorem quadRim_squareSide : quadRim squareSide = frontier ringBox := by
  rw [ringBox, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
  ext z
  simp only [quadRim, mem_iUnion, mem_union, Complex.mem_reProdIm]
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    obtain ⟨h₁, h₂⟩ := hs
    fin_cases i <;> simp [squareSide, h₁, h₂]
  · rintro (⟨⟨h₁, h₂⟩, h | h⟩ | ⟨h | h, h₁, h₂⟩)
    · exact ⟨0, z.re, ⟨h₁, h₂⟩, Complex.ext rfl h.symm⟩
    · exact ⟨2, 1 - z.re, ⟨by linarith, by linarith⟩, Complex.ext (by simp [squareSide]) h.symm⟩
    · exact ⟨3, 1 - z.im, ⟨by linarith, by linarith⟩, Complex.ext h.symm (by simp [squareSide])⟩
    · exact ⟨1, z.im, ⟨h₁, h₂⟩, Complex.ext h.symm rfl⟩

/-- The square is the cell of its rim. -/
theorem cell_quadRim_squareSide : cell (quadRim squareSide) = ringBox := by
  rw [quadRim_squareSide]
  refine cell_frontier_of_convex ?_ isCompact_ringBox ⟨⟨1 / 2, 1 / 2⟩, ?_⟩
  · rw [ringBox, ← Complex.preimage_equivRealProd_prod]
    exact ((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_preimage
      Complex.equivRealProdLm.toLinearMap
  · rw [ringBox, Complex.interior_reProdIm, interior_Icc]
    simp [Complex.mem_reProdIm]
    norm_num

namespace IsQuad

variable {K : ℕ} {Q : Fin 4 → ℝ → ℂ}

/-- Four arcs round a Jordan curve give one loop with pieces. -/
theorem exists_loop (hQ : IsQuad K Q) :
    ∃ θ : ℝ → ℂ, HasPiecesOn (K + K + (K + K)) θ (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧
      θ 0 = θ 1 ∧ InjOn θ (Ico 0 1) ∧ θ '' Icc 0 1 = quadRim Q := by
  let θ : ℝ → ℂ := fun s => if s ≤ 1 / 4 then Q 0 (4 * s) else if s ≤ 1 / 2 then Q 1 (4 * s - 1)
    else if s ≤ 3 / 4 then Q 2 (4 * s - 2) else Q 3 (4 * s - 3)
  have hθ : ∀ (i : Fin 4) (s : ℝ), 4 * s - (i : ℕ) ∈ Icc (0 : ℝ) 1 →
      θ s = Q i (4 * s - (i : ℕ)) := by
    intro i s hs
    obtain ⟨h₁, h₂⟩ := hs
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero] at h₁ h₂ ⊢ <;> simp only [θ]
    · rw [if_pos (by linarith)]
    · rcases (show 1 / 4 ≤ s by linarith).eq_or_lt with h | h
      · rw [← h, if_pos le_rfl]; norm_num; simpa using hQ.next 0
      · rw [if_neg (not_le.2 h), if_pos (by linarith)]
    · rcases (show 1 / 2 ≤ s by linarith).eq_or_lt with h | h
      · rw [← h, if_neg (by norm_num), if_pos le_rfl]; norm_num; simpa using hQ.next 1
      · rw [if_neg (show ¬ s ≤ 1 / 4 by linarith), if_neg (not_le.2 h), if_pos (by linarith)]
    · rcases (show 3 / 4 ≤ s by linarith).eq_or_lt with h | h
      · rw [← h, if_neg (by norm_num), if_neg (by norm_num), if_pos le_rfl]; norm_num
        simpa using hQ.next 2
      · rw [if_neg (show ¬ s ≤ 1 / 4 by linarith), if_neg (show ¬ s ≤ 1 / 2 by linarith),
          if_neg (not_le.2 h)]
  set P : Fin 4 → Set ℝ := fun i => Icc ((i : ℕ) / 4 : ℝ) (((i : ℕ) + 1) / 4)
  have hP : ∀ i, ∀ s ∈ P i, 4 * s - (i : ℕ) ∈ Icc (0 : ℝ) 1 := fun i s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcov : Icc (0 : ℝ) 1 = P 0 ∪ P 1 ∪ (P 2 ∪ P 3) := by
    simp only [P, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    norm_num [Icc_union_Icc_eq_Icc]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i, s ∈ P i := fun s hs => by
    rw [hcov] at hs
    rcases hs with (h | h) | (h | h) <;> exact ⟨_, h⟩
  let σ : Fin 4 → ℝ →ᵃ[ℝ] ℝ := fun i =>
    (4 : ℝ) • AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ ((i : ℕ) : ℝ)
  have hσ : ∀ i s, σ i s = 4 * s - (i : ℕ) := fun i s => by simp [σ]
  have hone : ∀ i, HasPiecesOn K θ (P i) ∧ ContinuousOn θ (P i) := fun i => by
    have hm : MapsTo (σ i) (P i) (Icc 0 1) := fun s hs => hσ i s ▸ hP i s hs
    have he : EqOn (Q i ∘ σ i) θ (P i) := fun s hs => by
      simp only [Function.comp_apply, hσ, hθ i s (hP i s hs)]
    exact ⟨(((hQ.pieces i).comp (hasPiecesOn_affine (σ i) _) hm).mono (by simp)).congr he,
      ((hQ.continuousOn i).comp (σ i).continuous_of_finiteDimensional.continuousOn hm).congr
        he.symm⟩
  refine ⟨θ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcov]
    exact ((hone 0).1.union (hone 1).1).union ((hone 2).1.union (hone 3).1)
  · rw [hcov]
    exact ((hone 0).2.union_of_isClosed (hone 1).2 isClosed_Icc isClosed_Icc).union_of_isClosed
      ((hone 2).2.union_of_isClosed (hone 3).2 isClosed_Icc isClosed_Icc)
      (isClosed_Icc.union isClosed_Icc) (isClosed_Icc.union isClosed_Icc)
  · rw [hθ 0 0 (by norm_num), hθ 3 1 (by norm_num)]
    norm_num
    exact (hQ.next 3).symm
  · intro s hs r hr e
    obtain ⟨i, hi⟩ := hmem s (Ico_subset_Icc_self hs)
    obtain ⟨j, hj⟩ := hmem r (Ico_subset_Icc_self hr)
    rw [hθ i s (hP i s hi), hθ j r (hP j r hj)] at e
    rcases eq_or_ne i j with rfl | hij
    · linarith [hQ.injOn i (hP i s hi) (hP i r hj) e]
    · obtain ⟨h₁, h₂⟩ := hs
      obtain ⟨h₃, h₄⟩ := hr
      rcases hQ.meet i j hij _ (hP i s hi) _ (hP j r hj) e with ⟨rfl, hx, hy⟩ | ⟨rfl, hy, hx⟩
      · fin_cases i <;> simp at hx hy <;> linarith
      · fin_cases j <;> simp at hx hy <;> linarith
  · refine subset_antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨i, hi⟩ := hmem s hs
      exact mem_iUnion.2 ⟨i, _, hP i s hi, (hθ i s (hP i s hi)).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hi : 4 * ((x + (i : ℕ)) / 4) - (i : ℕ) = x := by ring
      refine ⟨(x + (i : ℕ)) / 4, ⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) zero_le_four,
        ?_⟩, ?_⟩
      · have : ((i : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast i.isLt
        linarith [hx.2]
      · rw [hθ i _ (hi.symm ▸ hx), hi]

/-- The cell of four arcs is straightened, and its rim is a Jordan curve. -/
theorem isStraightened (hQ : IsQuad K Q) {S : ℕ} (hS : (2 * (4 * K) ^ 2 + 4) ^ 2 ≤ S)
    (B : AffineBasis (Fin 3) ℝ ℂ) :
    IsStraightened S B (cell (quadRim Q)) (quadRim Q) ∧ IsJordanCurve (quadRim Q) := by
  obtain ⟨θ, hθ, hc, h01, hinj, himg⟩ := hQ.exists_loop
  obtain ⟨m, v, hv, hm, hchain⟩ := exists_isSimple_of_loop hθ hc h01 hinj
  rw [← himg, ← hchain]
  refine ⟨(hv.isStraightened B).mono (le_trans ?_ hS), hv.isJordanCurve⟩
  refine Nat.pow_le_pow_left ?_ 2
  rw [show K + K + (K + K) = 4 * K by ring] at hm
  omega

/-- **The square onto the disc of four arcs**, side onto arc, with pieces both ways. -/
theorem exists_map (hQ : IsQuad K Q) {S : ℕ} (hS : (2 * (4 * (K + 1)) ^ 2 + 4) ^ 2 ≤ S) :
    ∃ (f fi : ℂ → ℂ), ContinuousOn f ringBox ∧ BijOn f ringBox (cell (quadRim Q)) ∧
      InvOn fi f ringBox (cell (quadRim Q)) ∧ MapsTo fi (cell (quadRim Q)) ringBox ∧
      HasPiecesOn (3 * S ^ 4 * (4 * K)) f ringBox ∧
      HasPiecesOn (3 ^ (2 * (3 * S ^ 4 * (4 * K)) ^ 2)) fi (cell (quadRim Q)) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, f (squareSide i s) = Q i s) ∧ IsJordanCurve (quadRim Q) := by
  classical
  obtain ⟨B⟩ : Nonempty (AffineBasis (Fin 3) ℝ ℂ) :=
    ⟨(AffineBasis.exists_affineBasis_of_finiteDimensional
      (show Fintype.card (Fin 3) = Module.finrank ℝ ℂ + 1 by simp)).some⟩
  have hle : ∀ {L : ℕ}, L ≤ K + 1 → (2 * (4 * L) ^ 2 + 4) ^ 2 ≤ S := fun hL =>
    le_trans (by gcongr) hS
  obtain ⟨hsq, -⟩ := isQuad_squareSide.isStraightened (hle (by omega)) B
  obtain ⟨hcell, hJ⟩ := hQ.isStraightened (hle (by omega)) B
  rw [cell_quadRim_squareSide] at hsq
  let g : ℂ → ℂ := fun z => if z.im = 0 then Q 0 (sideCoord 0 z) else
    if z.re = 1 then Q 1 (sideCoord 1 z) else if z.im = 1 then Q 2 (sideCoord 2 z) else
      Q 3 (sideCoord 3 z)
  have hg : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, g (squareSide i s) = Q i s := by
    intro i s hs
    fin_cases i
    · simp [g, squareSide, sideCoord]
    · simp only [g, squareSide, sideCoord]
      by_cases h : s = 0
      · subst h; simpa using hQ.next 0
      · simp [h]
    · simp only [g, squareSide, sideCoord]
      by_cases h : s = 0
      · subst h; simpa using hQ.next 1
      · simp [show ¬ (1 - s = 1) from fun e => h (by linarith)]
    · simp only [g, squareSide, sideCoord]
      by_cases h : s = 1
      · subst h; simpa using (hQ.next 3).symm
      by_cases h' : s = 0
      · subst h'; simpa using hQ.next 2
      · simp [show ¬ (1 - s = 0) from fun e => h (by linarith),
          show ¬ (1 - s = 1) from fun e => h' (by linarith)]
  have hgi : ∀ i, EqOn (Q i ∘ sideCoord i) g (squareSide i '' Icc 0 1) := by
    rintro i _ ⟨s, hs, rfl⟩
    simp only [Function.comp_apply, sideCoord_squareSide, hg i s hs]
  have hgp : ∀ i, HasPiecesOn K g (squareSide i '' Icc 0 1) ∧
      ContinuousOn g (squareSide i '' Icc 0 1) := fun i => by
    have hm : MapsTo (sideCoord i) (squareSide i '' Icc 0 1) (Icc 0 1) := by
      rintro _ ⟨s, hs, rfl⟩
      rwa [sideCoord_squareSide]
    exact ⟨(((hQ.pieces i).comp (hasPiecesOn_affine (sideCoord i) _) hm).mono (by simp)).congr
      (hgi i), ((hQ.continuousOn i).comp
        (sideCoord i).continuous_of_finiteDimensional.continuousOn hm).congr (hgi i).symm⟩
  have hclosed : ∀ i, IsClosed (squareSide i '' Icc 0 1) := fun i =>
    (isCompact_Icc.image_of_continuousOn (isQuad_squareSide.continuousOn i)).isClosed
  have hsplit : quadRim squareSide = squareSide 0 '' Icc 0 1 ∪ squareSide 1 '' Icc 0 1 ∪
      (squareSide 2 '' Icc 0 1 ∪ squareSide 3 '' Icc 0 1) := by
    refine subset_antisymm (iUnion_subset fun i => ?_) ?_
    · fin_cases i <;> intro z hz <;> simp only [mem_union] <;> tauto
    · exact union_subset (union_subset (subset_iUnion (fun i => squareSide i '' Icc 0 1) 0)
        (subset_iUnion (fun i => squareSide i '' Icc 0 1) 1))
        (union_subset (subset_iUnion (fun i => squareSide i '' Icc 0 1) 2)
          (subset_iUnion (fun i => squareSide i '' Icc 0 1) 3))
  have hgP : HasPiecesOn (4 * K) g (quadRim squareSide) := by
    rw [hsplit]
    exact (((hgp 0).1.union (hgp 1).1).union ((hgp 2).1.union (hgp 3).1)).mono (by omega)
  have hgC : ContinuousOn g (quadRim squareSide) := by
    rw [hsplit]
    exact ((hgp 0).2.union_of_isClosed (hgp 1).2 (hclosed 0) (hclosed 1)).union_of_isClosed
      ((hgp 2).2.union_of_isClosed (hgp 3).2 (hclosed 2) (hclosed 3))
      ((hclosed 0).union (hclosed 1)) ((hclosed 2).union (hclosed 3))
  have hgB : BijOn g (quadRim squareSide) (quadRim Q) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro z hz
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨i, s, hs, (hg i s hs).symm⟩
    · intro z hz w hw e
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hw
      rw [hg i s hs, hg j r hr] at e
      rcases eq_or_ne i j with rfl | hij
      · rw [hQ.injOn i hs hr e]
      rcases hQ.meet i j hij s hs r hr e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact isQuad_squareSide.next i
      · exact (isQuad_squareSide.next j).symm
    · intro w hw
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hw
      exact ⟨_, mem_iUnion.2 ⟨i, s, hs, rfl⟩, hg i s hs⟩
  obtain ⟨f, hf, hfc, hfb, hfg⟩ := hsq.exists_extension hcell hgP hgC hgB
  rw [Fintype.card_fin] at hf
  have hU : (⋃ _ : Fin 1, ringBox) = ringBox := iUnion_const _
  have hconv : Convex ℝ ringBox := by
    rw [ringBox, ← Complex.preimage_equivRealProd_prod]
    exact ((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_preimage
      Complex.equivRealProdLm.toLinearMap
  have hinv := HasPiecesOn.invFunOn (P := fun _ : Fin 1 => ringBox) (fun _ => hconv)
    (hU.symm ▸ hf) (fun _ => hfc) (hU.symm ▸ hfb.injOn)
  rw [hU, hfb.image_eq, Complex.finrank_real_complex, one_mul] at hinv
  refine ⟨f, Function.invFunOn f ringBox, hfc, hfb, hfb.invOn_invFunOn,
    hfb.surjOn.mapsTo_invFunOn, hf, hinv, fun i s hs => ?_, hJ⟩
  rw [hfg (mem_iUnion.2 ⟨i, s, hs, rfl⟩), hg i s hs]

end IsQuad

end LowDimensionalTopology.Tower.Plane
