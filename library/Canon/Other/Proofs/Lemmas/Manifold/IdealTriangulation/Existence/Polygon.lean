import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Star
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.TopFaces

/-!
# Cutting a polygon into a fan of triangles

Edges, topological faces and one topological polygon that together cut a marked surface as an
ideal triangulation does give an ideal triangulation with those edges and, new, the chords from the
first corner of the polygon to the corners that are not next to it.

## Main results

* `Canon.exists_idealTriangulation_of_polygon`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

/-- The end on the far side of the spoke between the triangles `i` and `i + 1` of the fan. -/
def spokeEnd (k i : ℕ) : EuclideanPlane :=
  planePoint (1 - ((i : ℝ) + 1) / k) (((i : ℝ) + 1) / k)

lemma smul_spokeEnd_mem_interior {k i : ℕ} (hi : i + 1 < k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t • spokeEnd k i ∈ stdTriangleInterior := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hu0 : 0 < ((i : ℝ) + 1) / k := by positivity
  have hu1 : ((i : ℝ) + 1) / k < 1 := (div_lt_one hk).2 (by exact_mod_cast hi)
  refine ⟨?_, ?_, ?_⟩ <;> simp [spokeEnd]
  · exact mul_pos ht.1 (sub_pos.2 hu1)
  · exact mul_pos ht.1 hu0
  · rw [← mul_add, sub_add_cancel, mul_one]
    exact ht.2

lemma smul_spokeEnd_spoke {k : ℕ} (hk : 0 < k) (i : ℕ) (t : ℝ) :
    (t • spokeEnd k i) 0 + (t • spokeEnd k i) 1 = t ∧
      (k : ℝ) * (t • spokeEnd k i) 1 = ((i : ℝ) + 1) * t := by
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  constructor <;> simp [spokeEnd]
  · ring
  · field_simp

lemma eq_smul_spokeEnd {k i : ℕ} (hk : 0 < k) {z : EuclideanPlane}
    (h : (k : ℝ) * z 1 = ((i : ℝ) + 1) * (z 0 + z 1)) : z = (z 0 + z 1) • spokeEnd k i := by
  obtain ⟨h1, h2⟩ := smul_spokeEnd_spoke hk i (z 0 + z 1)
  have e : z 1 = ((z 0 + z 1) • spokeEnd k i) 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hk.ne' : (k : ℝ) ≠ 0) (h.trans h2.symm)
  exact euclideanPlane_ext (by linarith) e

lemma spokeEnd_eq_polygonRim {k i : ℕ} (hi : i + 1 < k) :
    spokeEnd k i = polygonRim ((k : ℝ) + 2) ((i + 2 : ℕ) : ℝ) := by
  have hk : ((i : ℝ) + 1) ≤ k := by exact_mod_cast hi.le
  rw [polygonRim_of_mem_middle ⟨by push_cast; linarith, by push_cast; linarith⟩,
    add_sub_cancel_right]
  refine euclideanPlane_ext ?_ ?_ <;> simp [spokeEnd] <;> ring

/-- The sides of a triangle of the fan. -/
lemma fanPoint_sidePath {k : ℕ} (hk : 0 < k) (j : ℕ) (t : ℝ) :
    (fanPoint k j (sidePath 0 t) = t • planePoint (1 - (j : ℝ) / k) ((j : ℝ) / k)) ∧
      fanPoint k j (sidePath 1 t) = planePoint (1 - (t + j) / k) ((t + j) / k) ∧
      fanPoint k j (sidePath 2 t) = (1 - t) • spokeEnd k j := by
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine ⟨?_, ?_, ?_⟩ <;> refine euclideanPlane_ext ?_ ?_ <;>
    simp [fanPoint, spokeEnd, sidePath, stdTriangleVertex] <;> field_simp <;> ring

/-- A map is a bijection from a side when it is one in the parameter along the side. -/
lemma bijOn_stdTriangleSide {α : Type*} {h : EuclideanPlane → α} {n : Fin 3} {u : Set α}
    (hb : BijOn (fun t => h (sidePath n t)) (Ioo 0 1) u) : BijOn h (stdTriangleSide n) u := by
  rw [← sidePath_image n]
  exact ⟨mapsTo_image_iff.2 hb.mapsTo, hb.injOn.image_of_comp, fun y hy => by
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hy
    exact mem_image_of_mem h (mem_image_of_mem _ ht)⟩

variable {S : MarkedSurface}

/-- Edges, topological faces and one topological polygon that cut the surface as an ideal
triangulation does give one with these edges and the chords from the first corner of the
polygon. -/
theorem exists_idealTriangulation_of_polygon {ι φ : Type*} [Fintype ι] [Fintype φ]
    (edge : ι → IdealArc S) (side : φ → Fin 3 → ι) (face : φ → EuclideanPlane → S.carrier)
    (hc : ∀ f, ContinuousOn (face f) stdTriangle)
    (hi : ∀ f, InjOn (face f) stdTriangleInterior)
    (hint : ∀ f, MapsTo (face f) stdTriangleInterior (S.interior \ S.marked))
    (hside : ∀ f n, BijOn (face f) (stdTriangleSide n) (edge (side f n)).inner)
    (hee : Pairwise fun i j => Disjoint (edge i).inner (edge j).inner)
    (hff : Pairwise fun f g =>
      Disjoint (face f '' stdTriangleInterior) (face g '' stdTriangleInterior))
    (hef : ∀ i f, Disjoint (edge i).inner (face f '' stdTriangleInterior))
    {k : ℕ} (hk : 0 < k) {G : EuclideanPlane → S.carrier} (rim : Fin (k + 2) → ι)
    (hGc : ContinuousOn G stdTriangle) (hGi : InjOn G stdTriangleInterior)
    (hGint : MapsTo G stdTriangleInterior (S.interior \ S.marked))
    (hmark : ∀ j ≤ k + 2, G (polygonRim ((k : ℝ) + 2) (j : ℕ)) ∈ S.marked)
    (hrim : ∀ j : Fin (k + 2), BijOn (fun t => G (polygonRim ((k : ℝ) + 2) t))
      (Ioo ((j : ℕ) : ℝ) (((j : ℕ) : ℝ) + 1)) (edge (rim j)).inner)
    (hGe : ∀ i, Disjoint (edge i).inner (G '' stdTriangleInterior))
    (hGf : ∀ f, Disjoint (face f '' stdTriangleInterior) (G '' stdTriangleInterior))
    (hcov : ∀ x, x ∈ S.marked ∨ (∃ i, x ∈ (edge i).inner) ∨
      (∃ f, x ∈ face f '' stdTriangleInterior) ∨ x ∈ G '' stdTriangleInterior)
    (h1 : ∀ i, (edge i).IsBoundary →
      {p : φ × Fin 3 | side p.1 p.2 = i}.ncard + {j | rim j = i}.ncard = 1)
    (h2 : ∀ i, (edge i).IsInterior →
      {p : φ × Fin 3 | side p.1 p.2 = i}.ncard + {j | rim j = i}.ncard = 2) :
    ∃ T : IdealTriangulation S, ∃ e : ι ⊕ Fin (k - 1) ≃ Fin T.numEdges,
      (∀ i, T.edge (e (.inl i)) = edge i) ∧
        ∀ q : Fin (k - 1), T.edge (e (.inr q)) 0 = G (polygonRim ((k : ℝ) + 2) 0) ∧
          T.edge (e (.inr q)) 1 = G (polygonRim ((k : ℝ) + 2) ((((q : ℕ) + 2 : ℕ)) : ℝ)) := by
  classical
  have hN : (2 : ℝ) < (k : ℝ) + 2 := by
    have : (0 : ℝ) < k := Nat.cast_pos.2 hk
    linarith
  obtain ⟨g, hgc, hgb, hgi, hgim, hgd⟩ :=
    exists_smooth_triangle hGc hGi fun z hz => (hGint hz).1
  have hgint : MapsTo g stdTriangleInterior (S.interior \ S.marked) := fun z hz => by
    obtain ⟨w, hw, he⟩ := hgim.subset (mem_image_of_mem g hz)
    exact he ▸ hGint hw
  have hgrim : ∀ t ∈ Icc (0 : ℝ) (k + 2),
      g (polygonRim ((k : ℝ) + 2) t) = G (polygonRim ((k : ℝ) + 2) t) := fun t ht =>
    hgb (polygonRim_mem hN ht)
  have hq : ∀ q : Fin (k - 1), (q : ℕ) + 1 < k := fun q => by omega
  -- the chords
  have hend : ∀ q : Fin (k - 1), g (spokeEnd k q) =
      G (polygonRim ((k : ℝ) + 2) ((((q : ℕ) + 2 : ℕ)) : ℝ)) := fun q => by
    rw [spokeEnd_eq_polygonRim (hq q)]
    refine hgrim _ ⟨Nat.cast_nonneg _, ?_⟩
    have : ((q : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (hq q).le
    push_cast
    linarith
  have hzero : g (0 : EuclideanPlane) = G (polygonRim ((k : ℝ) + 2) 0) := by
    rw [← hgrim 0 (left_mem_Icc.2 (by linarith)), polygonRim_zero]
  have hline : ∀ q : Fin (k - 1), MapsTo (fun t : ℝ => t • spokeEnd k q) (Icc 0 1) stdTriangle :=
    fun q t ht => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      · simp [stdTriangle]
      · simp only [one_smul]
        rw [spokeEnd_eq_polygonRim (hq q)]
        have : ((q : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (hq q).le
        exact (polygonRim_mem hN ⟨Nat.cast_nonneg _, by push_cast; linarith⟩).1
      · exact stdTriangleInterior_subset (smul_spokeEnd_mem_interior (hq q) h)
  let chord : Fin (k - 1) → IdealArc S := fun q =>
    { toFun := fun t => g (t • spokeEnd k q)
      continuousOn := hgc.comp (by fun_prop) (hline q)
      zero_mem := by
        rw [zero_smul, hzero]
        simpa using hmark 0 (Nat.zero_le _)
      one_mem := by
        rw [one_smul, hend q]
        exact hmark _ (by have := hq q; omega)
      injOn := fun s hs t ht h => by
        have e := hgi (smul_spokeEnd_mem_interior (hq q) hs)
          (smul_spokeEnd_mem_interior (hq q) ht) h
        rw [← (smul_spokeEnd_spoke hk q s).1, e, (smul_spokeEnd_spoke hk q t).1]
      notMem_marked := fun t ht => (hgint (smul_spokeEnd_mem_interior (hq q) ht)).2
      contMDiffOn := fun t ht =>
        ((hgd _ (smul_spokeEnd_mem_interior (hq q) ht)).contMDiffAt.comp t
          (contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.smul contDiffAt_const))).contMDiffWithinAt
      immersion := fun t ht h => by
        have hd := hgd _ (smul_spokeEnd_mem_interior (hq q) ht)
        have hl := (hasMFDerivAt_iff_hasFDerivAt.2
          ((hasDerivAt_id t).smul_const (spokeEnd k q)).hasFDerivAt)
        rw [show (fun t : ℝ => g (t • spokeEnd k q)) = g ∘ fun t : ℝ => id t • spokeEnd k q from rfl,
          ((hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hl).mfderiv] at h
        have h' : mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) g (t • spokeEnd k q) (spokeEnd k q) = 0 := by
          have h₁ : mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) g (t • spokeEnd k q)
              ((1 : ℝ) • (1 : ℝ) • spokeEnd k q) = 0 := h
          rwa [one_smul, one_smul] at h₁
        have h0 : spokeEnd k q = (0 : EuclideanPlane) :=
          (hd.mfderivToContinuousLinearEquiv (by simp)).injective (h'.trans (map_zero _).symm)
        have := (smul_spokeEnd_spoke hk q 1).1
        rw [h0] at this
        simp at this
      interior_or_boundary := .inl fun t ht => (hgint (smul_spokeEnd_mem_interior (hq q) ht)).1 }
  have hchord : ∀ q, (chord q).inner ⊆ g '' stdTriangleInterior := fun q x hx => by
    obtain ⟨t, ht, rfl⟩ := hx
    exact mem_image_of_mem g (smul_spokeEnd_mem_interior (hq q) ht)
  -- the triangles of the fan
  let piece : Fin k → EuclideanPlane → S.carrier := fun j w => g (fanPoint k j w)
  have hpm : ∀ j : Fin k, MapsTo (fanPoint k j) stdTriangle stdTriangle := fun j w hw =>
    (fanPoint_mem j.2 hw).1
  let side' : φ ⊕ Fin k → Fin 3 → ι ⊕ Fin (k - 1) := Sum.elim (fun f n => .inl (side f n)) fun j =>
    ![if h : (j : ℕ) = 0 then .inl (rim 0) else .inr ⟨j - 1, by omega⟩,
      .inl (rim ⟨j + 1, by omega⟩),
      if h : (j : ℕ) + 1 = k then .inl (rim ⟨k + 1, by omega⟩) else .inr ⟨j, by omega⟩]
  let edge' : ι ⊕ Fin (k - 1) → IdealArc S := Sum.elim edge chord
  let face' : φ ⊕ Fin k → EuclideanPlane → S.carrier := Sum.elim face piece
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  -- the chord in its parameter
  have hbij : ∀ q : Fin (k - 1),
      BijOn (fun t : ℝ => g (t • spokeEnd k q)) (Ioo 0 1) (chord q).inner := fun q =>
    InjOn.bijOn_image (f := fun t : ℝ => g (t • spokeEnd k q)) (chord q).injOn
  have hrev : BijOn (fun t : ℝ => 1 - t) (Ioo 0 1) (Ioo 0 1) :=
    BijOn.mk (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun a _ b _ h => by simpa using h)
      fun t ht => ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  have hside' : ∀ f n, BijOn (face' f) (stdTriangleSide n) (edge' (side' f n)).inner := by
    rintro (f | j) n
    · exact hside f n
    have hj1 : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
    refine bijOn_stdTriangleSide ?_
    have e : ∀ t, piece j (sidePath n t) = g (fanPoint k j (sidePath n t)) := fun _ => rfl
    fin_cases n
    · show BijOn (fun t => g (fanPoint k j (sidePath 0 t))) _
        (edge' (if h : (j : ℕ) = 0 then .inl (rim 0) else .inr ⟨j - 1, by omega⟩)).inner
      simp only [(fanPoint_sidePath hk j _).1]
      split_ifs with h
      · have hb := hrim 0
        simp only [Fin.val_zero, Nat.cast_zero, zero_add] at hb
        refine hb.congr fun t ht => ?_
        show G (polygonRim ((k : ℝ) + 2) t) = _
        rw [← hgrim t ⟨ht.1.le, by linarith [ht.2]⟩, polygonRim_of_le_one ht.2.le]
        simp only [h, Nat.cast_zero, zero_div, sub_zero]
        congr 1
        exact euclideanPlane_ext (by simp) (by simp)
      · show BijOn _ _ (chord ⟨j - 1, by omega⟩).inner
        refine (hbij _).congr fun t _ => ?_
        simp only [spokeEnd]
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h), Nat.cast_one, sub_add_cancel]
    · show BijOn (fun t => g (fanPoint k j (sidePath 1 t))) _ (edge (rim ⟨j + 1, by omega⟩)).inner
      have hb : BijOn (fun t : ℝ => t + (j + 1)) (Ioo 0 1)
          (Ioo ((((j : ℕ) + 1 : ℕ)) : ℝ) ((((j : ℕ) + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        exact BijOn.mk (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (fun a _ b _ h => by simpa using h)
          fun t ht => ⟨t - (j + 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
      refine ((hrim ⟨j + 1, by omega⟩).comp hb).congr fun t ht => ?_
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      rw [comp_apply, ← hgrim _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        (fanPoint_sidePath hk j t).2.1,
        polygonRim_of_mem_middle ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_right]
      congr 1
      exact euclideanPlane_ext (by simp; ring) (by simp; ring)
    · show BijOn (fun t => g (fanPoint k j (sidePath 2 t))) _
        (edge' (if h : (j : ℕ) + 1 = k then .inl (rim ⟨k + 1, by omega⟩)
          else .inr ⟨j, by omega⟩)).inner
      simp only [(fanPoint_sidePath hk j _).2.2]
      split_ifs with h
      · have hb : BijOn (fun t : ℝ => t + (k + 1)) (Ioo 0 1)
            (Ioo (((k + 1 : ℕ)) : ℝ) (((k + 1 : ℕ) : ℝ) + 1)) := by
          push_cast
          exact BijOn.mk (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            (fun a _ b _ h => by simpa using h)
            fun t ht => ⟨t - (k + 1), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
        refine ((hrim ⟨k + 1, by omega⟩).comp hb).congr fun t ht => ?_
        rw [comp_apply, ← hgrim _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          polygonRim_of_le hN (by linarith [ht.1])]
        congr 1
        have : ((j : ℕ) : ℝ) + 1 = k := by exact_mod_cast h
        refine euclideanPlane_ext ?_ ?_ <;> simp [spokeEnd, this, hk0]
        ring
      · show BijOn ((fun t : ℝ => g (t • spokeEnd k j)) ∘ fun t : ℝ => 1 - t) _
          (chord ⟨j, by omega⟩).inner
        exact (hbij ⟨j, by omega⟩).comp hrev
  -- which triangles meet
  have hfanInj : ∀ i j : Fin k, ∀ w ∈ stdTriangleInterior, ∀ w' ∈ stdTriangleInterior,
      fanPoint k i w = fanPoint k j w' → i = j := by
    have key : ∀ i j : Fin k, i < j → ∀ w ∈ stdTriangleInterior, ∀ w' ∈ stdTriangleInterior,
        fanPoint k i w ≠ fanPoint k j w' := fun i j hij w hw w' hw' e => by
      rcases fanPiece_overlap (fanPoint_mem i.2 (stdTriangleInterior_subset hw))
        (e ▸ fanPoint_mem j.2 (stdTriangleInterior_subset hw')) hij with h | ⟨-, h⟩
      · have := fanPoint_mem_interior i.2 hw
        rw [h] at this
        simpa using this.1
      · have h' := (pieceCoord_spoke h).1
        rw [pieceCoord_fanPoint hk] at h'
        have := hw.1
        rw [h'] at this
        simp [sidePath, stdTriangleVertex] at this
    intro i j w hw w' hw' e
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (key i j h w hw w' hw'), h, absurd e.symm (key j i h w' hw' w hw)]
  have hspokeNot : ∀ (q : Fin (k - 1)) (j : Fin k), ∀ w ∈ stdTriangleInterior, ∀ t : ℝ,
      fanPoint k j w ≠ t • spokeEnd k q := fun q j w hw t e => by
    obtain ⟨h1, h2⟩ := smul_spokeEnd_spoke hk q t
    rw [← e] at h1 h2
    have hw1 : pieceCoord k j (fanPoint k j w) 1 = (((q : ℕ) : ℝ) + 1 - (j : ℕ)) * t := by
      simp only [pieceCoord, planePoint_one, h2, h1]
      ring
    have hw0 : pieceCoord k j (fanPoint k j w) 0 = (((j : ℕ) : ℝ) - (q : ℕ)) * t := by
      simp only [pieceCoord, planePoint_zero, h2, h1]
      ring
    rw [pieceCoord_fanPoint hk] at hw0 hw1
    have ht : 0 < t := by
      have := add_pos hw.1 hw.2.1
      rw [hw0, hw1] at this
      linarith
    rcases le_or_gt ((q : ℕ) + 1) j with h | h
    · have : ((q : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith [hw.2.1]
    · have : ((j : ℕ) : ℝ) ≤ (q : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 h
      nlinarith [hw.1]
  have hee' : Pairwise fun i j => Disjoint (edge' i).inner (edge' j).inner := by
    rintro (i | q) (j | q') hne
    · exact hee fun e => hne (congrArg Sum.inl e)
    · exact (hgim ▸ hGe i).mono_right (hchord q')
    · exact ((hgim ▸ hGe j).mono_right (hchord q)).symm
    · rw [disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
      have e := hgi (smul_spokeEnd_mem_interior (hq q') ht') (smul_spokeEnd_mem_interior (hq q) ht)
        he
      obtain ⟨a1, a2⟩ := smul_spokeEnd_spoke hk q t
      obtain ⟨b1, b2⟩ := smul_spokeEnd_spoke hk q' t'
      rw [e] at b1 b2
      have htt : t = t' := a1.symm.trans b1
      subst htt
      have := mul_right_cancel₀ ht.1.ne' (a2.symm.trans b2)
      exact hne (congrArg Sum.inr (Fin.ext (by exact_mod_cast add_right_cancel this)))
  have hpiece : ∀ j : Fin k, piece j '' stdTriangleInterior ⊆ g '' stdTriangleInterior := by
    rintro j _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem g (fanPoint_mem_interior j.2 hw)
  have hff' : Pairwise fun f f' =>
      Disjoint (face' f '' stdTriangleInterior) (face' f' '' stdTriangleInterior) := by
    rintro (f | j) (f' | j') hne
    · exact hff fun e => hne (congrArg Sum.inl e)
    · exact (hgim ▸ hGf f).mono_right (hpiece j')
    · exact ((hgim ▸ hGf f').mono_right (hpiece j)).symm
    · rw [disjoint_left]
      rintro x ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
      exact hne (congrArg Sum.inr (hfanInj j j' w hw w' hw' (hgi
        (fanPoint_mem_interior j.2 hw) (fanPoint_mem_interior j'.2 hw') he.symm)))
  have hef' : ∀ i f, Disjoint (edge' i).inner (face' f '' stdTriangleInterior) := by
    rintro (i | q) (f | j)
    · exact hef i f
    · exact (hgim ▸ hGe i).mono_right (hpiece j)
    · exact ((hgim ▸ hGf f).mono_right (hchord q)).symm
    · rw [disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨w, hw, he⟩
      exact hspokeNot q j w hw t (hgi (fanPoint_mem_interior j.2 hw)
        (smul_spokeEnd_mem_interior (hq q) ht) he)
  -- the sides on each edge
  let r : Fin (k + 2) → (φ ⊕ Fin k) × Fin 3 := fun j =>
    if (j : ℕ) = 0 then (.inr ⟨0, hk⟩, 0)
    else if h : (j : ℕ) = k + 1 then (.inr ⟨k - 1, by omega⟩, 2)
    else (.inr ⟨j - 1, by omega⟩, 1)
  have hcount : ∀ i, {p : (φ ⊕ Fin k) × Fin 3 | side' p.1 p.2 = .inl i}.ncard =
      {p : φ × Fin 3 | side p.1 p.2 = i}.ncard + {j | rim j = i}.ncard := fun i => by
    have hr : Injective r := fun a b h => by
      simp only [r] at h
      split_ifs at h with a0 b0 b1 b0 b1 <;> simp [Fin.ext_iff] at h ⊢ <;> omega
    have hl : Injective (Prod.map (Sum.inl : φ → φ ⊕ Fin k) (id : Fin 3 → Fin 3)) :=
      Sum.inl_injective.prodMap injective_id
    have hrs : ∀ j, side' (r j).1 (r j).2 = .inl (rim j) := fun j => by
      simp only [r]
      split_ifs with a b
      · simp only [side', Sum.elim_inr, Matrix.cons_val_zero, dif_pos]
        rw [show j = 0 from Fin.ext a]
      · simp [side', show k - 1 + 1 = k by omega, ← b]
      · simp [side', show (j : ℕ) - 1 + 1 = j by omega]
    have key : {p : (φ ⊕ Fin k) × Fin 3 | side' p.1 p.2 = .inl i} =
        Prod.map Sum.inl id '' {p : φ × Fin 3 | side p.1 p.2 = i} ∪ r '' {j | rim j = i} := by
      refine subset_antisymm ?_ (union_subset ?_ ?_)
      · rintro ⟨f | j, n⟩ h
        · exact .inl ⟨(f, n), Sum.inl.inj h, rfl⟩
        · refine .inr ?_
          fin_cases n
          · simp only [side', mem_ofPred_eq, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero] at h
            split_ifs at h with a
            refine ⟨0, Sum.inl.inj h, ?_⟩
            simp only [r, Fin.val_zero, if_pos]
            exact Prod.ext (congrArg Sum.inr (Fin.ext a.symm)) rfl
          · simp only [side', mem_ofPred_eq, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one,
              Matrix.cons_val_zero] at h
            refine ⟨⟨j + 1, by omega⟩, Sum.inl.inj h, ?_⟩
            simp only [r]
            rw [if_neg (Nat.succ_ne_zero _), dif_neg (by omega)]
            exact Prod.ext (congrArg Sum.inr (Fin.ext (by simp))) rfl
          · simp only [side', mem_ofPred_eq, Sum.elim_inr, Fin.reduceFinMk, Matrix.cons_val] at h
            split_ifs at h with a
            refine ⟨⟨k + 1, by omega⟩, Sum.inl.inj h, ?_⟩
            simp only [r]
            rw [if_neg (Nat.succ_ne_zero _), dif_pos trivial]
            exact Prod.ext (congrArg Sum.inr (Fin.ext (by simp; omega))) rfl
      · rintro _ ⟨p, hp, rfl⟩
        exact congrArg Sum.inl hp
      · rintro _ ⟨j, hj, rfl⟩
        exact (hrs j).trans (congrArg Sum.inl hj)
    rw [key, ncard_union_eq ?_, ncard_image_of_injective _ hl, ncard_image_of_injective _ hr]
    rw [disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨j, -, hj⟩
    simp only [r] at hj
    split_ifs at hj <;> simp [Prod.ext_iff] at hj
  have hchordI : ∀ q, (chord q).IsInterior := fun q x hx => by
    obtain ⟨z, hz, rfl⟩ := hchord q hx
    exact (hgint hz).1
  have hchordB : ∀ q, ¬(chord q).IsBoundary := fun q h => by
    have hm : (chord q).toFun (1 / 2) ∈ (chord q).inner := ⟨1 / 2, by norm_num, rfl⟩
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary (hchordI q hm) (h hm)
  have h2c : ∀ q : Fin (k - 1),
      {p : (φ ⊕ Fin k) × Fin 3 | side' p.1 p.2 = .inr q}.ncard = 2 := fun q => by
    have key : {p : (φ ⊕ Fin k) × Fin 3 | side' p.1 p.2 = .inr q} =
        {(.inr ⟨q, by omega⟩, 2), (.inr ⟨q + 1, by omega⟩, 0)} := by
      refine subset_antisymm ?_ ?_
      · rintro ⟨f | j, n⟩ h
        · simp [side'] at h
        · fin_cases n
          · simp only [side', mem_ofPred_eq, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero] at h
            split_ifs at h with a
            have : (j : ℕ) - 1 = q := congrArg Fin.val (Sum.inr.inj h)
            refine .inr (Prod.ext (congrArg Sum.inr (Fin.ext ?_)) rfl)
            simp only
            omega
          · simp [side'] at h
          · simp only [side', mem_ofPred_eq, Sum.elim_inr, Fin.reduceFinMk, Matrix.cons_val] at h
            split_ifs at h with a
            simp only [Sum.inr.injEq, Fin.ext_iff] at h
            exact .inl (Prod.ext (congrArg Sum.inr (Fin.ext h)) rfl)
      · rintro _ (rfl | rfl)
        · simp [side', show (q : ℕ) + 1 ≠ k by omega]
        · simp [side']
    rw [key, ncard_pair]
    simp
  let eι := Fintype.equivFin (ι ⊕ Fin (k - 1))
  let eφ := Fintype.equivFin (φ ⊕ Fin k)
  refine Exists.elim (exists_idealTriangulation_of_topFaces (fun x => edge' (eι.symm x))
    (fun f n => eι (side' (eφ.symm f) n)) (fun f => face' (eφ.symm f))
    (fun f => match eφ.symm f with
      | .inl f => hc f
      | .inr j => hgc.comp (by
          refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun z => ?_)
          exact (contDiffAt_planePoint (n := 0) (by fun_prop) (by fun_prop)).continuousAt) (hpm j))
    (fun f => match eφ.symm f with
      | .inl f => hi f
      | .inr j => fun w hw w' hw' he => by
          have := hgi (fanPoint_mem_interior j.2 hw) (fanPoint_mem_interior j.2 hw') he
          simpa [pieceCoord_fanPoint hk] using congrArg (pieceCoord k j) this)
    (fun f => match eφ.symm f with
      | .inl f => hint f
      | .inr j => fun w hw => hgint (fanPoint_mem_interior j.2 hw))
    (fun f n => by simpa using hside' (eφ.symm f) n)
    (fun i j hne => hee' (eι.symm.injective.ne hne))
    (fun f f' hne => hff' (eφ.symm.injective.ne hne))
    (fun i f => hef' _ _)
    (fun x => ?_) (fun i hb => ?_) (fun i hI => ?_)) fun T hT' => ?_
  rotate_right
  · obtain ⟨h, hT⟩ := hT'
    refine ⟨T, eι.trans (finCongr h.symm), fun i => ?_, fun q => ?_⟩
    · rw [hT]; simp [edge']
    · rw [hT]
      simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
        Equiv.symm_apply_apply, edge', Sum.elim_inr]
      exact ⟨(congrArg g (zero_smul ℝ _)).trans hzero, (congrArg g (one_smul ℝ _)).trans (hend q)⟩
  · rcases hcov x with h | ⟨i, h⟩ | ⟨f, h⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨eι (.inl i), by simpa [edge'] using h⟩)
    · exact .inr (.inr ⟨eφ (.inl f), by simpa [face'] using h⟩)
    · rw [← hgim] at h
      obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨j, hj, hp⟩ := exists_mem_fanPiece hk (stdTriangleInterior_subset hz)
      rcases fanPiece_cases hj hz hp with h | ⟨i, hi, h⟩
      · refine .inr (.inr ⟨eφ (.inr ⟨j, hj⟩), pieceCoord k j z, h, ?_⟩)
        simp [face', piece, fanPoint_pieceCoord hk]
      · refine .inr (.inl ⟨eι (.inr ⟨i, by omega⟩), ?_⟩)
        rw [Equiv.symm_apply_apply]
        exact ⟨z 0 + z 1, ⟨add_pos hz.1 hz.2.1, hz.2.2⟩, (congrArg g (eq_smul_spokeEnd hk h)).symm⟩
  all_goals
    have e : {p : Fin (Fintype.card (φ ⊕ Fin k)) × Fin 3 | eι (side' (eφ.symm p.1) p.2) = i} =
        Prod.map eφ id '' {p : (φ ⊕ Fin k) × Fin 3 | side' p.1 p.2 = eι.symm i} := by
      refine Set.ext fun p => ⟨fun h => ⟨(eφ.symm p.1, p.2), eι.eq_symm_apply.2 h,
        Prod.ext (eφ.apply_symm_apply _) rfl⟩, ?_⟩
      rintro ⟨q, hq, rfl⟩
      exact (congrArg (fun x => eι (side' x q.2)) (eφ.symm_apply_apply q.1)).trans
        (eι.eq_symm_apply.1 hq)
    rw [e, ncard_image_of_injective _ (eφ.injective.prodMap injective_id)]
  · rcases hx : eι.symm i with i' | q <;> simp only [hx, edge', Sum.elim_inl, Sum.elim_inr] at hb
    · rw [hcount]; exact h1 i' hb
    · exact absurd hb (hchordB q)
  · rcases hx : eι.symm i with i' | q <;> simp only [hx, edge', Sum.elim_inl, Sum.elim_inr] at hI
    · rw [hcount]; exact h2 i' hI
    · exact h2c q

end Canon

end
