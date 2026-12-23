/-
The natural isotopy of the edges that carries the points of one set onto those of another.
-/
import Canon.Lemmas.NormalSurface.PermPoint
import Canon.Lemmas.NormalSurface.Skeleton.Arrangement

/-!
# The natural isotopy of the edges

Two sets that miss the corners and meet an edge equally often give an isotopy of the edge, from
the identity to a map carrying the points of the first set onto those of the second.  It is linear
in the time, keeps the vertices, and is read off the positions of the points alone, so it
commutes with the relabellings of the corners.

## Main definitions

* `NormalSurface.skeletonMap`: the isotopy on all edges at once.
-/

open Set

namespace NormalSurface

/-- A relabelled edge. -/
theorem permPoint_mem_edgeOf_iff (σ : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4))
    (b c : Fin 4) : permPoint σ x ∈ edgeOf (σ b) (σ c) ↔ x ∈ edgeOf b c := by
  refine ⟨fun h i hib hic => ?_, fun h j hjb hjc => ?_⟩
  · rw [← permPoint_apply σ]
    exact h _ (σ.injective.ne hib) (σ.injective.ne hic)
  · obtain ⟨i, rfl⟩ := σ.surjective j
    rw [permPoint_apply]
    exact h i (fun e => hjb (e ▸ rfl)) fun e => hjc (e ▸ rfl)

/-- The positions on a relabelled edge. -/
theorem edgePositions_permPoint (σ : Equiv.Perm (Fin 4)) {Z Z' : Set (stdSimplex ℝ (Fin 4))}
    {b c : Fin 4} (h : ∀ x ∈ edgeOf b c, permPoint σ x ∈ Z' ↔ x ∈ Z) :
    edgePositions Z' (σ b) (σ c) = edgePositions Z b c := by
  ext u
  constructor
  · rintro ⟨y, ⟨hy, hye⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (permPoint σ).surjective y
    rw [permPoint_mem_edgeOf_iff] at hye
    exact ⟨x, ⟨(h x hye).1 hy, hye⟩, (permPoint_apply σ x c).symm⟩
  · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
    exact ⟨permPoint σ x, ⟨(h x hxe).2 hx, (permPoint_mem_edgeOf_iff σ x b c).2 hxe⟩,
      permPoint_apply σ x c⟩

variable (Z Z' : Set (stdSimplex ℝ (Fin 4))) {b c : Fin 4} {s : ℝ}

/-- The displacement at the time `1` of the point at the position `u` of the edge `b c`. -/
noncomputable def edgeShift (b c : Fin 4) (u : ℝ) : ℝ :=
  edgeMap (edgePositions Z b c) (edgePositions Z' b c) u - u

/-- The position at the time `s` of the point at the position `u`. -/
noncomputable def edgeFlow (b c : Fin 4) (s u : ℝ) : ℝ := u + s * edgeShift Z Z' b c u

/-- The moved coordinates. -/
noncomputable def skeletonCoord (s : ℝ) (x : stdSimplex ℝ (Fin 4)) (c : Fin 4) : ℝ :=
  (x : Fin 4 → ℝ) c + s * ∑ b, if b ≠ c ∧ (x : Fin 4 → ℝ) b ≠ 0
    then edgeShift Z Z' b c ((x : Fin 4 → ℝ) c) else 0

open Classical in
/-- The isotopy of the edges; its values off the edges are not used. -/
noncomputable def skeletonMap (s : ℝ) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  if h : skeletonCoord Z Z' s x ∈ stdSimplex ℝ (Fin 4) then ⟨_, h⟩ else x

/-- The flow keeps the first end. -/
theorem edgeFlow_zero (b c : Fin 4) (s : ℝ) : edgeFlow Z Z' b c s 0 = 0 := by
  simp [edgeFlow, edgeShift, edgeMap_zero]

/-- The flow keeps the second end. -/
theorem edgeFlow_one (b c : Fin 4) (s : ℝ) : edgeFlow Z Z' b c s 1 = 1 := by
  simp [edgeFlow, edgeShift, edgeMap_one]

/-- The flow increases. -/
theorem strictMono_edgeFlow (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono (edgeFlow Z Z' b c s) := by
  intro u v huv
  have h := strictMono_edgeMap (edgePositions Z b c) (edgePositions Z' b c) huv
  simp only [edgeFlow, edgeShift]
  rcases hs.2.eq_or_lt with rfl | hlt
  · linarith
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h.le), mul_lt_mul_of_pos_left huv (sub_pos.2 hlt)]

/-- The flow keeps the interval. -/
theorem edgeFlow_mem (hs : s ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    edgeFlow Z Z' b c s u ∈ Icc (0 : ℝ) 1 :=
  ⟨(edgeFlow_zero Z Z' b c s).symm.trans_le ((strictMono_edgeFlow Z Z' hs).monotone hu.1),
    ((strictMono_edgeFlow Z Z' hs).monotone hu.2).trans_eq (edgeFlow_one Z Z' b c s)⟩

/-- The flow of the edge read from the other end. -/
theorem edgeFlow_reverse (hbc : b ≠ c) (s u : ℝ) :
    edgeFlow Z Z' c b s u = 1 - edgeFlow Z Z' b c s (1 - u) := by
  simp only [edgeFlow, edgeShift, edgePositions_reverse _ hbc, edgeMap_reverse]
  ring

/-- **The isotopy on an edge.** -/
theorem skeletonMap_of_mem_edgeOf (hbc : b ≠ c) (hs : s ∈ Icc (0 : ℝ) 1)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ edgeOf b c) :
    skeletonMap Z Z' s x ∈ edgeOf b c ∧
      (skeletonMap Z Z' s x : Fin 4 → ℝ) c = edgeFlow Z Z' b c s ((x : Fin 4 → ℝ) c) := by
  have hsum := add_eq_one_of_mem_edgeOf hbc hx
  have hoff : ∀ i, i ≠ b → i ≠ c → skeletonCoord Z Z' s x i = 0 := fun i hib hic => by
    simp [skeletonCoord, hx i hib hic, edgeShift, edgeMap_zero]
  have hkey : ∀ p q, p ≠ q → x ∈ edgeOf p q →
      skeletonCoord Z Z' s x q = edgeFlow Z Z' p q s ((x : Fin 4 → ℝ) q) := fun p q hpq hpx => by
    rw [skeletonCoord, Finset.sum_eq_single p, edgeFlow]
    · by_cases hp : (x : Fin 4 → ℝ) p = 0
      · have h1 : (x : Fin 4 → ℝ) q = 1 := by linarith [add_eq_one_of_mem_edgeOf hpq hpx]
        simp [hp, h1, edgeShift, edgeMap_one]
      · rw [if_pos ⟨hpq, hp⟩]
    · intro i _ hip
      by_cases hiq : i = q
      · simp [hiq]
      · simp [hpx i hip hiq]
    · simp
  have hb : skeletonCoord Z Z' s x b = 1 - edgeFlow Z Z' b c s ((x : Fin 4 → ℝ) c) := by
    rw [hkey c b hbc.symm (edgeOf_comm b c ▸ hx), edgeFlow_reverse Z Z' hbc,
      show 1 - (x : Fin 4 → ℝ) b = (x : Fin 4 → ℝ) c by linarith]
  have hc := hkey b c hbc hx
  have hu := edgeFlow_mem Z Z' (b := b) (c := c) hs ⟨coord_nonneg x c, coord_le_one x c⟩
  have hmem : skeletonCoord Z Z' s x ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hib : i = b
      · rw [hib, hb]
        linarith [hu.2]
      by_cases hic : i = c
      · rw [hic, hc]
        exact hu.1
      · rw [hoff i hib hic]
    · rw [← Finset.sum_subset (Finset.subset_univ {b, c}) (fun i _ hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hoff i hi.1 hi.2), Finset.sum_pair hbc, hb, hc]
      ring
  rw [skeletonMap, dif_pos hmem]
  exact ⟨fun i hib hic => hoff i hib hic, hc⟩

/-- The isotopy keeps the vanishing coordinates. -/
theorem skeletonMap_eq_zero_iff (hbc : b ≠ c) (hs : s ∈ Icc (0 : ℝ) 1)
    {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ edgeOf b c) (i : Fin 4) :
    (skeletonMap Z Z' s x : Fin 4 → ℝ) i = 0 ↔ (x : Fin 4 → ℝ) i = 0 := by
  obtain ⟨hm, hv⟩ := skeletonMap_of_mem_edgeOf Z Z' hbc hs hx
  have hmono := strictMono_edgeFlow Z Z' (b := b) (c := c) hs
  by_cases hic : i = c
  · rw [hic, hv]
    conv_lhs => rw [← edgeFlow_zero Z Z' b c s]
    exact hmono.injective.eq_iff
  by_cases hib : i = b
  · have h1 := add_eq_one_of_mem_edgeOf hbc hm
    have h2 := add_eq_one_of_mem_edgeOf hbc hx
    rw [hv] at h1
    subst hib
    constructor
    · intro h
      have : edgeFlow Z Z' i c s ((x : Fin 4 → ℝ) c) = edgeFlow Z Z' i c s 1 := by
        rw [edgeFlow_one]
        linarith
      linarith [hmono.injective this]
    · intro h
      rw [show (x : Fin 4 → ℝ) c = 1 by linarith, edgeFlow_one] at h1
      linarith
  · exact iff_of_true (hm i hib hic) (hx i hib hic)

/-- At the time `0` nothing moves. -/
theorem skeletonMap_zero (x : stdSimplex ℝ (Fin 4)) : skeletonMap Z Z' 0 x = x := by
  have h : skeletonCoord Z Z' 0 x = (x : Fin 4 → ℝ) := funext fun i => by simp [skeletonCoord]
  rw [skeletonMap, dif_pos (h ▸ x.2)]
  exact Subtype.ext h

/-- The isotopy maps each edge onto itself, monotonically. -/
theorem bijOn_skeletonMap_edgeOf (hbc : b ≠ c) (hs : s ∈ Icc (0 : ℝ) 1) :
    BijOn (skeletonMap Z Z' s) (edgeOf b c) (edgeOf b c) := by
  refine ⟨fun x hx => (skeletonMap_of_mem_edgeOf Z Z' hbc hs hx).1, fun x hx y hy h => ?_,
    fun y hy => ?_⟩
  · refine injOn_edge hbc hx hy ((strictMono_edgeFlow Z Z' (b := b) (c := c) hs).injective ?_)
    rw [← (skeletonMap_of_mem_edgeOf Z Z' hbc hs hx).2,
      ← (skeletonMap_of_mem_edgeOf Z Z' hbc hs hy).2, h]
  · have hcont : Continuous (edgeFlow Z Z' b c s) :=
      continuous_id.add (continuous_const.mul ((continuous_edgeMap _ _).sub continuous_id))
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show (y : Fin 4 → ℝ) c ∈ Icc _ _ by
        rw [edgeFlow_zero, edgeFlow_one]
        exact ⟨coord_nonneg y c, coord_le_one y c⟩)
    have hmem : edgePoint c b u hu.1 hu.2 ∈ edgeOf b c := edgeOf_comm c b ▸ edgePoint_mem _ _ _ _ _
    obtain ⟨hm, hv⟩ := skeletonMap_of_mem_edgeOf Z Z' hbc hs hmem
    rw [edgePoint_apply_left hbc.symm, hue] at hv
    exact ⟨_, hmem, injOn_edge hbc hm hy hv⟩

/-- The isotopy is monotone on an edge. -/
theorem skeletonMap_lt (hbc : b ≠ c) (hs : s ∈ Icc (0 : ℝ) 1) {x y : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ edgeOf b c) (hy : y ∈ edgeOf b c) (h : (x : Fin 4 → ℝ) c < (y : Fin 4 → ℝ) c) :
    (skeletonMap Z Z' s x : Fin 4 → ℝ) c < (skeletonMap Z Z' s y : Fin 4 → ℝ) c := by
  rw [(skeletonMap_of_mem_edgeOf Z Z' hbc hs hx).2, (skeletonMap_of_mem_edgeOf Z Z' hbc hs hy).2]
  exact strictMono_edgeFlow Z Z' hs h

/-- **The end of the isotopy carries the one set of points of an edge onto the other.** -/
theorem image_skeletonMap_one (hbc : b ≠ c) (hZ : ∀ v, cornerPoint v ∉ Z)
    (hZ' : ∀ v, cornerPoint v ∉ Z') (hf : (Z ∩ edgeOf b c).Finite)
    (h : (Z ∩ edgeOf b c).encard = (Z' ∩ edgeOf b c).encard) :
    skeletonMap Z Z' 1 '' (Z ∩ edgeOf b c) = Z' ∩ edgeOf b c := by
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hP : (edgePositions Z b c).Finite := hf.image _
  have henc : (edgePositions Z b c).encard = (edgePositions Z' b c).encard := by
    rw [encard_edgePositions _ hbc, encard_edgePositions _ hbc, h]
  have hQ : (edgePositions Z' b c).Finite :=
    encard_lt_top_iff.1 (henc ▸ hP.encard_lt_top)
  have himg := image_edgeMap (edgePositions_subset_Ioo hZ hbc) (edgePositions_subset_Ioo hZ' hbc)
    hP hQ (by rw [ncard, ncard, henc])
  refine (injOn_edge hbc).image_eq_image_iff ?_ inter_subset_right |>.1 ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (skeletonMap_of_mem_edgeOf Z Z' hbc hone hx.2).1
  · rw [image_image]
    show _ = edgePositions Z' b c
    rw [← himg, edgePositions, image_image]
    refine image_congr fun x hx => ?_
    rw [(skeletonMap_of_mem_edgeOf Z Z' hbc hone hx.2).2]
    simp only [edgeFlow, edgeShift, edgePositions]
    ring

/-- **The isotopy commutes with relabellings.** -/
theorem skeletonMap_permPoint (σ : Equiv.Perm (Fin 4))
    {W W' : Set (stdSimplex ℝ (Fin 4))} (hbc : b ≠ c) (hs : s ∈ Icc (0 : ℝ) 1)
    (hW : ∀ x ∈ edgeOf b c, permPoint σ x ∈ W ↔ x ∈ Z)
    (hW' : ∀ x ∈ edgeOf b c, permPoint σ x ∈ W' ↔ x ∈ Z') {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ edgeOf b c) :
    skeletonMap W W' s (permPoint σ x) = permPoint σ (skeletonMap Z Z' s x) := by
  obtain ⟨hm, hv⟩ := skeletonMap_of_mem_edgeOf Z Z' hbc hs hx
  obtain ⟨hm', hv'⟩ := skeletonMap_of_mem_edgeOf W W' (σ.injective.ne hbc) hs
    ((permPoint_mem_edgeOf_iff σ x b c).2 hx)
  refine injOn_edge (σ.injective.ne hbc) hm' ((permPoint_mem_edgeOf_iff σ _ b c).2 hm) ?_
  show (skeletonMap W W' s (permPoint σ x) : Fin 4 → ℝ) (σ c) =
    (permPoint σ (skeletonMap Z Z' s x) : Fin 4 → ℝ) (σ c)
  rw [hv', permPoint_apply, permPoint_apply, hv, edgeFlow, edgeFlow, edgeShift, edgeShift,
    edgePositions_permPoint σ hW, edgePositions_permPoint σ hW']

/-- The edges of a face. -/
theorem exists_edge_of_mem_faceBoundary {a : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ faceBoundary a) : ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ x ∈ edgeOf b c := by
  obtain ⟨hxa, i, hia, hi⟩ := hx
  obtain ⟨b, c, hba, hca, hbc, hbi, hci⟩ :=
    (by decide : ∀ a i : Fin 4, i ≠ a → ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ b ≠ i ∧ c ≠ i) a i hia
  refine ⟨b, c, hba, hca, hbc, fun j hjb hjc => ?_⟩
  obtain rfl | rfl : j = a ∨ j = i := by
    simp only [ne_eq, Fin.ext_iff] at *
    omega
  exacts [hxa, hi]

/-- The edges of a face lie on its boundary. -/
theorem edgeOf_subset_faceBoundary {a : Fin 4} (hba : b ≠ a) (hca : c ≠ a) :
    edgeOf b c ⊆ faceBoundary a := fun x hx => by
  obtain ⟨d, hda, hdb, hdc⟩ := (by decide : ∀ a b c : Fin 4, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c) a b c
  exact ⟨hx a hba.symm hca.symm, d, hda, hx d hdb hdc⟩

/-- The isotopy maps the boundary of a face onto itself. -/
theorem bijOn_skeletonMap_faceBoundary (hs : s ∈ Icc (0 : ℝ) 1) (a : Fin 4) :
    BijOn (skeletonMap Z Z' s) (faceBoundary a) (faceBoundary a) := by
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · obtain ⟨b, c, hba, hca, hbc, hxe⟩ := exists_edge_of_mem_faceBoundary hx
    exact edgeOf_subset_faceBoundary hba hca ((bijOn_skeletonMap_edgeOf Z Z' hbc hs).mapsTo hxe)
  · obtain ⟨b, c, hba, hca, hbc, hxe⟩ := exists_edge_of_mem_faceBoundary hx
    obtain ⟨b', c', hb'a, hc'a, hbc', hye⟩ := exists_edge_of_mem_faceBoundary hy
    refine (bijOn_skeletonMap_edgeOf Z Z' hbc' hs).injOn (fun i hib hic => ?_) hye h
    rw [← skeletonMap_eq_zero_iff Z Z' hbc hs hxe, h, skeletonMap_eq_zero_iff Z Z' hbc' hs hye]
    exact hye i hib hic
  · obtain ⟨b, c, hba, hca, hbc, hye⟩ := exists_edge_of_mem_faceBoundary hy
    obtain ⟨x, hx, rfl⟩ := (bijOn_skeletonMap_edgeOf Z Z' hbc hs).surjOn hye
    exact ⟨x, edgeOf_subset_faceBoundary hba hca hx, rfl⟩

/-- The isotopy is continuous on the boundary of a face. -/
theorem continuousOn_skeletonMap (a : Fin 4) :
    ContinuousOn (fun p : ℝ × stdSimplex ℝ (Fin 4) => skeletonMap Z Z' p.1 p.2)
      (Icc 0 1 ×ˢ faceBoundary a) := by
  have hedge : ∀ b c : Fin 4, b ≠ c → ContinuousOn
      (fun p : ℝ × stdSimplex ℝ (Fin 4) => skeletonMap Z Z' p.1 p.2)
      (Icc 0 1 ×ˢ edgeOf b c) := fun b c hbc => by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hu : Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) =>
        edgeFlow Z Z' b c p.1 ((p.2 : Fin 4 → ℝ) c) := by
      have hc : Continuous fun p : ℝ × stdSimplex ℝ (Fin 4) => (p.2 : Fin 4 → ℝ) c :=
        (continuous_apply c).comp (continuous_subtype_val.comp continuous_snd)
      exact hc.add (continuous_fst.mul (((continuous_edgeMap _ _).comp hc).sub hc))
    refine ContinuousOn.congr (f := fun p => fun i =>
      edgeFlow Z Z' b c p.1 ((p.2 : Fin 4 → ℝ) c) * (Pi.single c 1 : Fin 4 → ℝ) i +
      (1 - edgeFlow Z Z' b c p.1 ((p.2 : Fin 4 → ℝ) c)) * (Pi.single b 1 : Fin 4 → ℝ) i)
      (continuous_pi fun i =>
        (hu.mul continuous_const).add ((continuous_const.sub hu).mul continuous_const)).continuousOn
      fun p ⟨hps, hpx⟩ => ?_
    obtain ⟨hm, hv⟩ := skeletonMap_of_mem_edgeOf Z Z' hbc hps hpx
    rw [edgeOf_comm] at hm
    funext i
    show (skeletonMap Z Z' p.1 p.2 : Fin 4 → ℝ) i = _
    conv_lhs => rw [eq_edgePoint_of_mem hbc.symm hm, edgePoint_apply, hv]
  have hcov : Icc (0 : ℝ) 1 ×ˢ faceBoundary a ⊆
      ⋃ q : {q : Fin 4 × Fin 4 // q.1 ≠ a ∧ q.2 ≠ a ∧ q.1 ≠ q.2},
        Icc (0 : ℝ) 1 ×ˢ edgeOf q.1.1 q.1.2 := fun p hp => by
    obtain ⟨b, c, hba, hca, hbc, hxe⟩ := exists_edge_of_mem_faceBoundary hp.2
    exact mem_iUnion.2 ⟨⟨(b, c), hba, hca, hbc⟩, hp.1, hxe⟩
  have hcl : ∀ b c, IsClosed (edgeOf b c) := fun b c => by
    simp only [edgeOf, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact ((locallyFinite_of_finite _).continuousOn_iUnion
    (fun q => isClosed_Icc.prod (hcl _ _)) fun q => hedge _ _ q.2.2.2).mono hcov

end NormalSurface
