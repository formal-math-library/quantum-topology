import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.VertexLink
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Chambers
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.StarBall

/-!
# The cell of a neighbour in the link of a vertex is a ball

The cell of `w` in the link of `v` is cut out on each segment from `w` by a bound that depends only
on the end in the link of the edge, so it is the closed unit ball of space carried onto the open
star of `w`. The transposition of `v` and `w` carries it to the cell of `v` in the link of `w`.

## Main results

* `Canon.CraneYetter.exists_cellDisc`: the disc of a cell;
* `Canon.CraneYetter.exists_swappedDisc`: the same disc in the link of the neighbour.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open PLSmoothing

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Swap

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V} {v w : V}
  {y : V → ℝ}

omit [DecidableEq V] in
/-- The weights are at most one. -/
theorem le_one_of_mem (hy : y ∈ geometricRealization K) (u : V) : y u ≤ 1 :=
  sum_eq_one_of_mem hy ▸ Finset.single_le_sum (fun a _ ↦ nonneg_of_mem hy a) (Finset.mem_univ u)

/-- The open star of a neighbour in the link of a vertex is carried by the transposition to that
of the vertex in the link of the neighbour. -/
theorem comp_swap_mem (hy : y ∈ vertexLink K v) (hw : 0 < y w) :
    y ∘ Equiv.swap v w ∈ vertexLink K w := by
  have hne : v ≠ w := fun e ↦ hw.ne' (e ▸ hy.2.1)
  have hv : w ∈ positiveSupport y := mem_positiveSupport.2 hw
  have hface : insert w (positiveSupport (y ∘ Equiv.swap v w)) = insert v (positiveSupport y) := by
    ext u
    simp only [Finset.mem_insert, mem_positiveSupport, Function.comp_apply]
    rcases eq_or_ne u v with rfl | huv
    · simp [hw, hne]
    rcases eq_or_ne u w with rfl | huw
    · simp [hw, hne.symm]
    · simp [huv, huw, Equiv.swap_apply_of_ne_of_ne huv huw]
  have hf : insert w (positiveSupport (y ∘ Equiv.swap v w)) ∈ K.faces := hface.symm ▸ hy.2.2
  refine ⟨mem_geometricRealization hf (fun u ↦ nonneg_of_mem hy.1 _) ?_ fun u hu ↦ ?_, ?_, hf⟩
  · simpa using (Equiv.sum_comp (Equiv.swap v w) y).trans (sum_eq_one_of_mem hy.1)
  · refine le_antisymm (not_lt.1 fun h ↦ hu (Finset.mem_insert_of_mem ?_)) (nonneg_of_mem hy.1 _)
    exact mem_positiveSupport.2 h
  · simp [hy.2.1]

/-- The transposition exchanges the weights off the two vertices. -/
theorem rest_comp_swap (y : V → ℝ) (v w : V) : rest v (y ∘ Equiv.swap v w) = rest w y := by
  refine le_antisymm ((rest_le_iff (rest_nonneg w y)).2 fun u hu ↦ le_rest ?_ y)
    ((rest_le_iff (rest_nonneg v _)).2 fun u hu ↦ ?_)
  · exact fun e ↦ hu ((Equiv.swap v w).injective (by rw [e, Equiv.swap_apply_left]))
  · have h := le_rest (u := Equiv.swap v w u) (w := v)
      (fun e ↦ hu ((Equiv.swap v w).injective (by rw [e, Equiv.swap_apply_right])))
      (y ∘ Equiv.swap v w)
    simpa using h

theorem comp_swap_mem_cell_iff {c : ℝ} :
    y ∘ Equiv.swap v w ∈ cell c v ↔ y ∈ cell c w := by
  simp only [cell, mem_ofPred_eq, rest_comp_swap, Function.comp_apply, Equiv.swap_apply_left]

end Swap

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {c : ℝ} {v w : V}

/-- The open star of `w` in the link of `v`. -/
def linkStar (v w : V) : Set ↥(vertexLink W.toAbstractSimplicialComplex v) := {y | 0 < y.1 w}

theorem continuous_comp_swap :
    Continuous fun y : linkStar W v w ↦ y.1.1 ∘ Equiv.swap v w :=
  continuous_pi fun u ↦
    ((continuous_apply (Equiv.swap v w u)).comp continuous_subtype_val).comp continuous_subtype_val

/-- A point of the open star of a neighbour with the two vertices exchanged. -/
def swapPoint (a b : V) (y : linkStar W a b) : linkStar W b a :=
  ⟨⟨y.1.1 ∘ Equiv.swap a b, comp_swap_mem y.1.2 y.2⟩,
    show 0 < y.1.1 (Equiv.swap a b a) from (Equiv.swap_apply_left a b).symm ▸ y.2⟩

theorem swapPoint_swapPoint (a b : V) (y : linkStar W a b) :
    swapPoint W b a (swapPoint W a b y) = y :=
  Subtype.ext (Subtype.ext (funext fun u ↦ congrArg y.1.1
    (by rw [Equiv.swap_comm b a, Equiv.swap_apply_self])))

theorem continuous_swapPoint (a b : V) : Continuous (swapPoint W a b) :=
  ((continuous_comp_swap W).subtype_mk _).subtype_mk _

/-- The star of a neighbour in one link as its star in the other. -/
def swapStar (a b : V) : linkStar W a b ≃ₜ linkStar W b a where
  toFun := swapPoint W a b
  invFun := swapPoint W b a
  left_inv := swapPoint_swapPoint W a b
  right_inv := swapPoint_swapPoint W b a
  continuous_toFun := continuous_swapPoint W a b
  continuous_invFun := continuous_swapPoint W b a

/-- The bound on the inverse of the length of a segment from `w` inside its cell. -/
def cellBound (c : ℝ) (w : V) (z : V → ℝ) : ℝ := (2 * rest w z + (2 - c)) / (2 - 2 * c)

theorem one_lt_cellBound (h0 : 0 < c) (h1 : c < 1) (w : V) (z : V → ℝ) :
    1 < cellBound c w z := by
  rw [cellBound, one_lt_div (by linarith)]
  linarith [rest_nonneg w z]

/-- The cell on the segments from the neighbour. -/
theorem mem_cell_iff_bound {y : V → ℝ} (hy : y ∈ geometricRealization W.toAbstractSimplicialComplex)
    (h0 : 0 < c) (h1 : c < 1) :
    y ∈ cell c w ↔ 0 < y w ∧ (1 - y w) * cellBound c w (linkPoint w y) ≤ 1 := by
  have hn := nonneg_of_mem hy
  have hd : (0 : ℝ) < 2 - 2 * c := by linarith
  rcases (le_one_of_mem hy w).eq_or_lt with e | hlt
  · have hr : rest w y = 0 := le_antisymm ((rest_le_iff le_rfl).2 fun u hu ↦ by
      have := sum_eq_one_of_mem hy
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), e, add_eq_left] at this
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hn i).1 this u
        (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)).le) (rest_nonneg w y)
    refine iff_of_true (show c + 2 * rest w y ≤ (2 - c) * y w by rw [hr, e]; linarith)
      ⟨e ▸ one_pos, by simp [e]⟩
  · have hr : rest w y = (1 - y w) * rest w (linkPoint w y) := by
      rw [← rest_smul w (sub_pos.2 hlt).le, ← update_eq_smul_linkPoint hlt.ne]
      exact Finset.sup'_congr _ rfl fun u _ ↦ by split_ifs with hu <;> simp [hu]
    show c + 2 * rest w y ≤ _ ↔ _
    rw [cellBound, mul_div_assoc', div_le_one hd, hr]
    constructor
    · intro h
      exact ⟨by nlinarith [rest_nonneg w y], by linarith⟩
    · rintro ⟨-, h⟩
      linarith

/-- A point inside a cell is off its boundary: moving away from the neighbour keeps it inside. -/
theorem lt_of_mem_interior_cell (h0 : 0 < c) (h1 : c < 1) (hvw : v ≠ w)
    {y : ↥(vertexLink W.toAbstractSimplicialComplex v)}
    (hy : y ∈ interior {y : ↥(vertexLink W.toAbstractSimplicialComplex v) | y.1 ∈ cell c w}) :
    c + 2 * rest w y.1 < (2 - c) * y.1 w := by
  have hy' : c + 2 * rest w y.1 ≤ (2 - c) * y.1 w :=
    (interior_subset hy : y ∈ {y : ↥(vertexLink W.toAbstractSimplicialComplex v) | y.1 ∈ cell c w})
  refine lt_of_le_of_ne hy' fun heq ↦ ?_
  have hn := nonneg_of_mem y.2.1
  have hw1 : y.1 w < 1 := by
    refine lt_of_le_of_ne (le_one_of_mem y.2.1 w) fun e ↦ ?_
    have hr : rest w y.1 ≤ 0 := (rest_le_iff le_rfl).2 fun u hu ↦ by
      have := sum_eq_one_of_mem y.2.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), e, add_eq_left] at this
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hn i).1 this u
        (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)).le
    rw [e] at heq
    linarith [rest_nonneg w y.1]
  have hw0 : 0 < y.1 w := by nlinarith [rest_nonneg w y.1, hn w]
  have hd : 0 < 1 - y.1 w := sub_pos.2 hw1
  let p : ℝ → V → ℝ := fun t u ↦
    if u = w then y.1 u * (1 - t) else y.1 u * (1 + t * (y.1 w / (1 - y.1 w)))
  have hfac : ∀ t, 0 ≤ t → 1 ≤ 1 + t * (y.1 w / (1 - y.1 w)) := fun t ht ↦
    le_add_of_nonneg_right (mul_nonneg ht (div_nonneg (hn w) hd.le))
  have hpmem : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ vertexLink W.toAbstractSimplicialComplex v := by
    intro t ht
    have hnn : ∀ u, 0 ≤ p t u := fun u ↦ by
      simp only [p]
      split_ifs
      · exact mul_nonneg (hn u) (by linarith [ht.2])
      · exact mul_nonneg (hn u) (by linarith [hfac t ht.1])
    have hz : ∀ u, u ∉ positiveSupport y.1 → p t u = 0 := fun u hu ↦ by
      simp [p, eq_zero_of_notMem_positiveSupport y.2.1 hu]
    refine ⟨mem_geometricRealization (positiveSupport_mem_faces y.2.1) hnn ?_ hz,
      by simp [p, y.2.2.1, hvw], (W.toAbstractSimplicialComplex.isRelLowerSet_faces y.2.2.2).2
        (Finset.insert_subset_insert _ fun u hu ↦ by_contra fun h ↦
          (mem_positiveSupport.1 hu).ne' (hz u h)) (Finset.insert_nonempty _ _)⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), Finset.sum_congr rfl fun u hu ↦
      show p t u = y.1 u * (1 + t * (y.1 w / (1 - y.1 w))) from
        if_neg (Finset.mem_erase.1 hu).1,
      ← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ w), sum_eq_one_of_mem y.2.1]
    simp only [p, if_pos]
    field_simp
    ring
  let γ : ℝ → ↥(vertexLink W.toAbstractSimplicialComplex v) := fun t ↦
    ⟨p (projIcc 0 1 zero_le_one t), hpmem _ (projIcc 0 1 zero_le_one t).2⟩
  have hγ : Continuous γ := Continuous.subtype_mk (continuous_pi fun u ↦ by
    simp only [p]
    have hp : Continuous fun t ↦ ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    split_ifs <;> fun_prop) _
  have hγ0 : γ 0 = y := Subtype.ext (funext fun u ↦ by
    simp [γ, p])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hγ.continuousAt.preimage_mem_nhds (x := 0)
    (isOpen_interior.mem_nhds (hγ0.symm ▸ hy)))
  set t := min (δ / 2) 1
  have ht : 0 < t := lt_min (half_pos hδ) one_pos
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.le, min_le_right _ _⟩
  have hmem : p t ∈ cell c w := by
    have h := interior_subset (hball (show t ∈ ball (0 : ℝ) δ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)))
    simpa [γ, projIcc_of_mem _ htI] using h
  have hrest : rest w y.1 ≤ rest w (p t) := (rest_le_iff (rest_nonneg w _)).2 fun u hu ↦ by
    refine le_trans ?_ (le_rest hu (p t))
    simp only [p, if_neg hu]
    exact le_mul_of_one_le_right (hn u) (hfac t ht.le)
  have : c + 2 * rest w (p t) ≤ (2 - c) * p t w := hmem
  rw [show p t w = y.1 w * (1 - t) from if_pos rfl] at this
  nlinarith [mul_pos (mul_pos ht hw0) (show 0 < 2 - c by linarith)]

/-- The cell of a neighbour is the closed unit ball of space carried onto its open star. -/
theorem exists_cellDisc (h0 : 0 < c) (h1 : c < 1) (hwv : w ≠ v) (he : {v, w} ∈ W.faces) :
    ∃ d : E → ↥(vertexLink W.toAbstractSimplicialComplex v), IsOpenEmbedding d ∧
      range d = linkStar W v w ∧ d '' closedBall 0 1 = {y | y.1 ∈ cell c w} := by
  obtain ⟨θ, hθc, hθ⟩ := W.exists_bijOn_sphere_edgeLink v hwv he
  set K := W.toAbstractSimplicialComplex
  set T := W.vertexLinkManifold v
  set ε := W.linkEmb v
  obtain ⟨i, hi⟩ : w ∈ range ε := by
    rw [W.range_linkEmb v]
    exact ⟨by simpa using hwv, by rwa [Finset.pair_comm] at he⟩
  set ext' : (Fin (W.linkSize v) → ℝ) → V → ℝ := fun x ↦ Function.extend ε x 0 with hext
  have happ : ∀ x a, ext' x (ε a) = x a := fun x a ↦ ε.injective.extend_apply _ _ a
  have hoff : ∀ x u, u ∉ range ε → ext' x u = 0 := fun x u hu ↦
    Function.extend_apply' _ _ _ hu
  have hcont : Continuous ext' := continuous_pi fun u ↦ by
    by_cases hu : u ∈ range ε
    · obtain ⟨a, rfl⟩ := hu
      simpa only [happ] using continuous_apply a
    · simpa only [hoff _ _ hu] using continuous_const
  have hψ : ∀ x, (W.linkPoints v x).1 = ext' x.1 := fun x ↦ funext fun u ↦ by
    by_cases hu : u ∈ range ε
    · obtain ⟨a, rfl⟩ := hu
      rw [happ]; exact W.linkPoints_apply_linkEmb v x a
    · rw [hoff _ _ hu]
      have hy := (W.linkPoints v x).2
      refine le_antisymm (not_lt.1 fun hlt ↦ hu ?_) (nonneg_of_mem hy.1 u)
      rw [W.range_linkEmb v]
      refine ⟨by simpa using fun e : u = v ↦ hlt.ne' (by rw [e]; exact hy.2.1), ?_⟩
      exact (K.isRelLowerSet_faces hy.2.2).2 (Finset.insert_subset
        (Finset.mem_insert_of_mem (mem_positiveSupport.2 hlt))
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))) (Finset.insert_nonempty _ _)
  have hsupp : ∀ x, positiveSupport (ext' x) = (positiveSupport x).map ε := fun x ↦ by
    ext u
    simp only [mem_positiveSupport, Finset.mem_map]
    constructor
    · intro h
      obtain ⟨a, rfl⟩ : u ∈ range ε := by
        by_contra hu; rw [hoff _ _ hu] at h; exact lt_irrefl 0 h
      exact ⟨a, happ x a ▸ h, rfl⟩
    · rintro ⟨a, ha, rfl⟩; rwa [happ]
  have hface : ∀ x, insert w (insert v (positiveSupport (ext' x))) ∈ W.faces ↔
      insert i (positiveSupport x) ∈ T.faces := fun x ↦ by
    rw [hsupp, Finset.insert_comm, ← hi, ← Finset.map_insert]
    exact ⟨fun h ↦ ⟨Finset.insert_nonempty _ _, h⟩, fun h ↦ h.2⟩
  have hmaps : ∀ {x}, x ∈ vertexLink T.toAbstractSimplicialComplex i →
      ext' x ∈ {y ∈ vertexLink K v | y w = 0 ∧ insert w (insert v (positiveSupport y)) ∈ W.faces} :=
    fun {x} hx ↦ ⟨hψ ⟨x, hx.1⟩ ▸ (W.linkPoints v ⟨x, hx.1⟩).2, by rw [← hi, happ]; exact hx.2.1,
      (hface x).2 hx.2.2⟩
  let T' : Triangulation (geometricRealization T.toAbstractSimplicialComplex) :=
    ⟨W.linkSize v, T.toAbstractSimplicialComplex, Homeomorph.refl _⟩
  have hbij : BijOn (θ ∘ ext') (vertexLink T.toAbstractSimplicialComplex i) (sphere 0 1) := by
    refine hθ.comp ⟨fun x hx ↦ hmaps hx, fun x _ x' _ e ↦ funext fun a ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← happ x a, ← happ x' a, e]
    · set x := (W.linkPoints v).symm ⟨y, hy.1⟩ with hx
      have e : ext' x.1 = y := by rw [← hψ, hx, Homeomorph.apply_symm_apply]
      refine ⟨x.1, ⟨x.2, ?_, ?_⟩, e⟩
      · rw [← happ x.1 i, e, hi]; exact hy.2.1
      · rw [← hface, e]; exact hy.2.2
  have hlp : ∀ x, ext' (linkPoint i x) = linkPoint w (ext' x) := fun x ↦ funext fun u ↦ by
    by_cases hu : u ∈ range ε
    · obtain ⟨a, rfl⟩ := hu
      simp only [happ, linkPoint, ← hi]
      simp [ε.injective.eq_iff]
    · rw [hoff _ _ hu, linkPoint, if_neg fun e ↦ hu ⟨i, hi.trans e.symm⟩, hoff _ _ hu, zero_div]
  obtain ⟨d, hd, hrange, hball⟩ := T'.exists_starBall (v := i)
    (θ := θ ∘ ext') (hθc.comp hcont.continuousOn fun x hx ↦ hmaps hx) hbij
    (D := cellBound c w ∘ ext')
    (((continuous_const.mul (continuous_rest w)).add continuous_const).div_const _
      |>.comp hcont).continuousOn fun x _ ↦ one_lt_cellBound h0 h1 w _
  have hwi : ∀ y : ↥(vertexLink K v), y.1 w = ((W.linkPoints v).symm y).1 i := fun y ↦ by
    conv_lhs => rw [← (W.linkPoints v).apply_symm_apply y, hψ, ← hi, happ]
  refine ⟨W.linkPoints v ∘ d, (W.linkPoints v).isOpenEmbedding.comp hd, ?_, ?_⟩
  · rw [range_comp, hrange, Homeomorph.image_eq_preimage_symm]
    ext y
    show 0 < ((W.linkPoints v).symm y).1 i ↔ 0 < y.1 w
    rw [hwi]
  · rw [image_comp, hball, Homeomorph.image_eq_preimage_symm]
    ext y
    show (0 < ((W.linkPoints v).symm y).1 i ∧ (1 - ((W.linkPoints v).symm y).1 i) *
      cellBound c w (ext' (linkPoint i ((W.linkPoints v).symm y).1)) ≤ 1) ↔ y.1 ∈ cell c w
    rw [← hwi, hlp, ← hψ, Homeomorph.apply_symm_apply, mem_cell_iff_bound W y.2.1 h0 h1]

/-- The disc of the cell of a neighbour followed by the transposition is the disc of the cell of
the vertex in the link of the neighbour. -/
theorem exists_swappedDisc {d : E → ↥(vertexLink W.toAbstractSimplicialComplex v)}
    (hd : IsOpenEmbedding d) (hrange : range d = linkStar W v w)
    (hball : d '' closedBall 0 1 = {y | y.1 ∈ cell c w}) (h0 : 0 < c) (h1 : c < 1) :
    ∃ d' : E → ↥(vertexLink W.toAbstractSimplicialComplex w), IsOpenEmbedding d' ∧
      range d' = linkStar W w v ∧ d' '' closedBall 0 1 = {y | y.1 ∈ cell c v} ∧
      ∀ z, (d' z).1 = (d z).1 ∘ Equiv.swap v w := by
  have hopen : IsOpen (linkStar W w v) :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  let e : E ≃ₜ linkStar W w v :=
    (hd.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans (swapStar W v w)
  refine ⟨Subtype.val ∘ e, hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    by rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe], ?_, fun z ↦ ?_⟩
  swap
  · change (hd.isEmbedding.toHomeomorph z).1.1 ∘ Equiv.swap v w = _
    rfl
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    show (d z).1 ∘ Equiv.swap v w ∈ cell c v
    exact comp_swap_mem_cell_iff.2 (hball.subset (mem_image_of_mem d hz))
  · intro hy
    have hpos : 0 < y.1 v := ((mem_cell_iff_bound W y.2.1 h0 h1).1 hy).1
    set x := (swapStar W v w).symm ⟨y, hpos⟩ with hx
    have hxy : x.1.1 ∘ Equiv.swap v w = y.1 :=
      congrArg (fun p : linkStar W w v ↦ p.1.1) ((swapStar W v w).apply_symm_apply ⟨y, hpos⟩)
    obtain ⟨z, hz, hzx⟩ : x.1 ∈ d '' closedBall 0 1 :=
      hball.symm.subset (comp_swap_mem_cell_iff.1 (by rw [hxy]; exact hy))
    exact ⟨z, hz, Subtype.ext (by show (d z).1 ∘ _ = y.1; rw [hzx, hxy])⟩

end Canon.CraneYetter

end
