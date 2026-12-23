/-
The hexagon times the disc.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Fold
import Canon.NormalSurfaces.Crushing.Proofs.FibredFilling

/-!
# The hexagon times the disc

The sides of the hexagon times the disc are balls, and its boundary with the disc is a 3-sphere.

## Main definitions

* `NormalSurfaces.chainHexagon`, `chainModel`: the hexagon, the boundary of hexagon times disc.

## Main results

* `NormalSurfaces.nonempty_homeomorph_chainModel`: the boundary is a 3-sphere.
-/

open Set Metric Topology Function

namespace NormalSurfaces

/-- The hexagon: the triangle without its corners. -/
def chainHexagon : Set (Fin 3 → ℝ) := {w | w ∈ stdSimplex ℝ (Fin 3) ∧ ∀ i, w i ≤ 3 / 4}

/-- The coordinates of a point of the hexagon add up to one. -/
theorem sum_eq_of_mem_chainHexagon {w : Fin 3 → ℝ} (hw : w ∈ chainHexagon) (i : Fin 3) :
    w i + w (i + 1) + w (i + 2) = 1 := by
  have := hw.1.2
  rw [Fin.sum_univ_three] at this
  fin_cases i <;> simp <;> linarith

/-- The hexagon is invariant under renaming the coordinates. -/
theorem comp_mem_chainHexagon {w : Fin 3 → ℝ} (hw : w ∈ chainHexagon) (σ : Equiv.Perm (Fin 3)) :
    w ∘ σ ∈ chainHexagon :=
  ⟨⟨fun _ => hw.1.1 _, (Equiv.sum_comp σ w).trans hw.1.2⟩, fun _ => hw.2 _⟩

/-- The hexagon is compact. -/
theorem isCompact_chainHexagon : IsCompact chainHexagon := by
  refine (isCompact_stdSimplex ℝ (Fin 3)).of_isClosed_subset ?_ fun w hw => hw.1
  simp only [chainHexagon, ofPred_and, ofPred_forall]
  exact (isClosed_stdSimplex ℝ (Fin 3)).inter
    (isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const)

/-- A special value is taken at one place. -/
theorem eq_of_mem_chainHexagon {w : Fin 3 → ℝ} (hw : w ∈ chainHexagon)
    {c : ℝ} (hc : c = 0 ∨ c = 3 / 4)
    {i j : Fin 3} (hi : w i = c) (hj : w j = c) : i = j := by
  have hs := sum_eq_of_mem_chainHexagon hw i
  have h0 := hw.1.1
  have h1 := hw.2
  have h : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> simp
  rcases h with rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    rcases hc with rfl | rfl <;>
      linarith [h0 i, h0 (i + 1), h0 (i + 2), h1 i, h1 (i + 1), h1 (i + 2)]

/-- The point at `s` on the side where the coordinate `i` is `c`, between the values `lo` and
`hi`. -/
noncomputable def hexagonPoint (c lo hi : ℝ) (i : Fin 3) (s : ℝ) : Fin 3 → ℝ := fun j =>
  if j = i then c else if j = i + 1 then lo + s * (hi - lo) else hi - s * (hi - lo)

/-- The coordinates of a point on a side of the hexagon. -/
theorem hexagonPoint_apply (c lo hi : ℝ) (i : Fin 3) (s : ℝ) :
    hexagonPoint c lo hi i s i = c ∧ hexagonPoint c lo hi i s (i + 1) = lo + s * (hi - lo) ∧
      hexagonPoint c lo hi i s (i + 2) = hi - s * (hi - lo) := by
  fin_cases i <;> simp [hexagonPoint]

/-- A side of the hexagon is parametrised continuously. -/
theorem continuous_hexagonPoint (c lo hi : ℝ) (i : Fin 3) : Continuous (hexagonPoint c lo hi i) :=
  continuous_pi fun j => by
    unfold hexagonPoint
    split_ifs <;> fun_prop

/-- The sides of the hexagon alternate between two special values: on a side a coordinate is
`c`, the two others run between `lo` and `hi`, and at the ends one of them is `d`. -/
def IsHexagonSide (c lo hi d : ℝ) : Prop :=
  (c = 0 ∧ lo = 1 / 4 ∧ hi = 3 / 4 ∧ d = 3 / 4) ∨ (c = 3 / 4 ∧ lo = 0 ∧ hi = 1 / 4 ∧ d = 0)

/-- The points of a side lie in the hexagon. -/
theorem hexagonPoint_mem {c lo hi d : ℝ} (hv : IsHexagonSide c lo hi d) (i : Fin 3) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : hexagonPoint c lo hi i s ∈ chainHexagon := by
  obtain ⟨h0, h1⟩ := hs
  refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_⟩
  · unfold hexagonPoint
    rcases hv with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> split_ifs <;> linarith
  · obtain ⟨e0, e1, e2⟩ := hexagonPoint_apply c lo hi i s
    rw [Fin.sum_univ_three]
    rcases hv with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> fin_cases i <;>
      simp [hexagonPoint] <;> ring
  · unfold hexagonPoint
    rcases hv with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> split_ifs <;> linarith

/-- The points of the hexagon with the special value form the side. -/
theorem exists_hexagonPoint_eq {c lo hi d : ℝ} (hv : IsHexagonSide c lo hi d) {i : Fin 3}
    {w : Fin 3 → ℝ} (hw : w ∈ chainHexagon) (hi' : w i = c) :
    ∃ s ∈ Icc (0 : ℝ) 1, w = hexagonPoint c lo hi i s := by
  have hs := sum_eq_of_mem_chainHexagon hw i
  have h0 := hw.1.1
  have h1 := hw.2
  have hlh : lo < hi ∧ c + lo + hi = 1 := by
    rcases hv with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> norm_num
  have hl : lo ≤ w (i + 1) ∧ w (i + 1) ≤ hi := by
    rcases hv with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;>
      constructor <;> linarith [h0 (i + 1), h0 (i + 2), h1 (i + 1), h1 (i + 2)]
  have hd : 0 < hi - lo := sub_pos.2 hlh.1
  refine ⟨(w (i + 1) - lo) / (hi - lo), ⟨div_nonneg (sub_nonneg.2 hl.1) hd.le,
    (div_le_one hd).2 (by linarith)⟩, funext fun j => ?_⟩
  have hj : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> simp
  obtain ⟨e0, e1, e2⟩ := hexagonPoint_apply c lo hi i ((w (i + 1) - lo) / (hi - lo))
  rw [div_mul_cancel₀ _ hd.ne'] at e1 e2
  rcases hj with rfl | rfl | rfl
  · rw [e0, hi']
  · rw [e1]; ring
  · rw [e2]; linarith [hlh.2]

/-- The ends of a side are where the other special value is taken. -/
theorem hexagonPoint_eq_other_iff {c lo hi d : ℝ} (hv : IsHexagonSide c lo hi d) (i : Fin 3)
    {s : ℝ} : (∃ a, hexagonPoint c lo hi i s a = d) ↔ s = 0 ∨ s = 1 := by
  obtain ⟨e0, e1, e2⟩ := hexagonPoint_apply c lo hi i s
  constructor
  · rintro ⟨a, ha⟩
    have hj : a = i ∨ a = i + 1 ∨ a = i + 2 := by fin_cases i <;> fin_cases a <;> simp
    rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hj with rfl | rfl | rfl <;> simp only [e0, e1, e2] at ha <;>
      first
        | exact .inl (by linarith)
        | exact .inr (by linarith)
  · rintro (rfl | rfl)
    · rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨i + 2, by rw [e2]; ring⟩
      · exact ⟨i + 1, by rw [e1]; ring⟩
    · rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨i + 1, by rw [e1]; ring⟩
      · exact ⟨i + 2, by rw [e2]; ring⟩

/-- A side of the hexagon is parametrised injectively. -/
theorem hexagonPoint_injective {c lo hi d : ℝ} (hv : IsHexagonSide c lo hi d) (i : Fin 3) :
    Injective (hexagonPoint c lo hi i) := fun s t h => by
  have h' := congrFun h (i + 1)
  rw [(hexagonPoint_apply c lo hi i s).2.1, (hexagonPoint_apply c lo hi i t).2.1] at h'
  rcases hv with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;> linarith

/-- The closed disc of the plane as a ball pair. -/
theorem isBallPair_closedBall_complex : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 2))
    (closedBall (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
  isBallPair_congr_model Complex.orthonormalBasisOneI.repr
    ⟨Homeomorph.refl _, fun _ => mem_sphere_zero_iff_norm⟩

/-- A side of the hexagon times the disc is a ball. -/
theorem isBallPair_side {c lo hi d : ℝ} (hv : IsHexagonSide c lo hi d) (i : Fin 3) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
      ({w | w ∈ chainHexagon ∧ w i = c} ×ˢ closedBall (0 : ℂ) 1)
      {p | p.1 ∈ chainHexagon ∧ p.1 i = c ∧ ‖p.2‖ ≤ 1 ∧ (‖p.2‖ = 1 ∨ ∃ a, p.1 a = d)} := by
  let f : ℂ × unitInterval → (Fin 3 → ℝ) × ℂ := fun p => (hexagonPoint c lo hi i p.2, p.1)
  have hf : Continuous f :=
    ((continuous_hexagonPoint c lo hi i).comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst
  have hfi : Injective f := fun p q h =>
    Prod.ext (congrArg Prod.snd h :)
      (Subtype.ext (hexagonPoint_injective hv i (congrArg Prod.fst h)))
  have key := isBallPair_image_of_injOn (isBallPair_prod_unitInterval isBallPair_closedBall_complex)
    hf.continuousOn hfi.injOn
  convert key using 1
  · ext ⟨w, z⟩
    constructor
    · rintro ⟨⟨hw, hc⟩, hz⟩
      obtain ⟨s, hs, rfl⟩ := exists_hexagonPoint_eq hv hw hc
      exact ⟨(z, ⟨s, hs⟩), ⟨hz, trivial⟩, rfl⟩
    · rintro ⟨⟨z', s⟩, ⟨hz, -⟩, h⟩
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨hexagonPoint_mem hv i s.2, (hexagonPoint_apply c lo hi i s).1⟩, hz⟩
  · ext ⟨w, z⟩
    constructor
    · rintro ⟨hw, hc, hz, he⟩
      obtain ⟨s, hs, rfl⟩ := exists_hexagonPoint_eq hv hw hc
      refine ⟨(z, ⟨s, hs⟩), ⟨⟨mem_closedBall_zero_iff.2 hz, trivial⟩, ?_⟩, rfl⟩
      rcases he with he | he
      · exact .inl ⟨mem_sphere_zero_iff_norm.2 he, trivial⟩
      · refine .inr ⟨trivial, ?_⟩
        rcases (hexagonPoint_eq_other_iff hv i).1 he with rfl | rfl
        exacts [.inl rfl, .inr rfl]
    · rintro ⟨⟨z', s⟩, ⟨⟨hz, -⟩, hT⟩, h⟩
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hexagonPoint_mem hv i s.2, (hexagonPoint_apply c lo hi i s).1,
        mem_closedBall_zero_iff.1 hz, ?_⟩
      rcases hT with ⟨hz', -⟩ | ⟨-, hs⟩
      · exact .inl (mem_sphere_zero_iff_norm.1 hz')
      · refine .inr ((hexagonPoint_eq_other_iff hv i).2 ?_)
        rcases hs with rfl | hs
        · exact .inl rfl
        · obtain rfl : s = 1 := hs
          exact .inr rfl

/-- The boundary of the hexagon times the disc. -/
def chainModel : Set ((Fin 3 → ℝ) × ℂ) :=
  {p | p.1 ∈ chainHexagon ∧ ‖p.2‖ ≤ 1 ∧ (‖p.2‖ = 1 ∨ ∃ i, p.1 i = 0 ∨ p.1 i = 3 / 4)}

/-- The boundary of the hexagon times the disc is compact. -/
theorem isCompact_chainModel : IsCompact chainModel := by
  refine (isCompact_chainHexagon.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset ?_
    fun p hp => ⟨hp.1, mem_closedBall_zero_iff.2 hp.2.1⟩
  have h1 : IsClosed {p : (Fin 3 → ℝ) × ℂ | p.1 ∈ chainHexagon} :=
    isCompact_chainHexagon.isClosed.preimage continuous_fst
  have h2 : IsClosed {p : (Fin 3 → ℝ) × ℂ | ∃ i, p.1 i = 0 ∨ p.1 i = 3 / 4} := by
    simp only [ofPred_exists, ofPred_or]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const).union
        (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const)
  exact h1.inter ((isClosed_le continuous_snd.norm continuous_const).inter
    ((isClosed_eq continuous_snd.norm continuous_const).union h2))

/-- The boundary of the hexagon times the disc is a 3-sphere. -/
theorem nonempty_homeomorph_chainModel :
    Nonempty (chainModel ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let w : ℝ × ℝ → Fin 3 → ℝ := fun p => ![p.1, p.2, 1 - p.1 - p.2]
  have hw : Continuous w := continuous_pi fun i => by fin_cases i <;> simp [w] <;> fun_prop
  have hsum : ∀ p, ∑ i, w p i = 1 := fun p => by simp [w, Fin.sum_univ_three]
  have hwH : ∀ p, w p ∈ chainHexagon ↔ ∀ i, w p i ∈ Icc (0 : ℝ) (3 / 4) := fun p =>
    ⟨fun h i => ⟨h.1.1 i, h.2 i⟩, fun h => ⟨⟨fun i => (h i).1, hsum p⟩, fun i => (h i).2⟩⟩
  let A : Set (ℝ × ℝ) := {p | ∀ i, w p i ∈ Icc (0 : ℝ) (3 / 4)}
  let S : Set (ℝ × ℝ) := {p | ∀ i, w p i ∈ Ioo (0 : ℝ) (3 / 4)}
  have hAc : IsCompact A := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ)
      (3 / 4))).of_isClosed_subset ?_ fun p hp => ⟨hp 0, hp 1⟩
    simp only [A, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage ((continuous_apply i).comp hw)
  have hAconv : Convex ℝ A := by
    intro p hp q hq a b ha hb hab i
    have key : w (a • p + b • q) i = a * w p i + b * w q i := by
      fin_cases i
      · simp [w]
      · simp [w]
      · simp [w]
        linear_combination hab.symm
    rw [key]
    exact ⟨add_nonneg (mul_nonneg ha (hp i).1) (mul_nonneg hb (hq i).1), by
      calc a * w p i + b * w q i ≤ a * (3 / 4) + b * (3 / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left (hp i).2 ha)
              (mul_le_mul_of_nonneg_left (hq i).2 hb)
        _ = 3 / 4 := by rw [← add_mul, hab, one_mul]⟩
  have hint : interior A = S := by
    refine Subset.antisymm (fun p hp i => ?_) (interior_maximal
      (fun p hp i => Ioo_subset_Icc_self (hp i)) ?_)
    · have hopen : IsOpenMap fun p : ℝ × ℝ => w p i := by
        fin_cases i
        · simpa [w] using isOpenMap_fst
        · simpa [w] using isOpenMap_snd
        · let L : ℝ × ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
          have hL : IsOpenMap L := L.isOpenMap fun y => ⟨(-y, 0), by simp [L]⟩
          have h := (Homeomorph.addLeft (1 : ℝ)).isOpenMap.comp hL
          convert h using 1
          funext p
          simp [w, L]
          ring
      have h : p ∈ interior ((fun p : ℝ × ℝ => w p i) ⁻¹' Icc (0 : ℝ) (3 / 4)) :=
        interior_mono (fun q hq => (show ∀ j, w q j ∈ Icc (0 : ℝ) (3 / 4) from hq) i) hp
      rw [← hopen.preimage_interior_eq_interior_preimage ((continuous_apply i).comp hw),
        interior_Icc] at h
      exact h
    · simp only [S, ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((continuous_apply i).comp hw)
  have hne : (interior A).Nonempty :=
    ⟨(1 / 3, 1 / 3), hint.symm.subset fun i => by fin_cases i <;> norm_num [w]⟩
  have hfr : ∀ p, p ∈ frontier A ↔ p ∈ A ∧ ∃ i, w p i = 0 ∨ w p i = 3 / 4 := by
    intro p
    rw [hAc.isClosed.frontier_eq, hint]
    refine and_congr_right fun hp => ⟨fun h => ?_, fun ⟨i, hi⟩ h => ?_⟩
    · by_contra hne'
      push Not at hne'
      exact h fun i => ⟨(hp i).1.lt_of_ne (Ne.symm (hne' i).1), (hp i).2.lt_of_ne (hne' i).2⟩
    · rcases hi with hi | hi <;> linarith [(h i).1, (h i).2]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := (ℝ × ℝ) × ℂ) (F := EuclideanSpace ℝ (Fin 4)) (by simp [Complex.finrank_real_complex])
    (hAconv.prod (convex_closedBall (0 : ℂ) 1)) (hAc.prod (isCompact_closedBall _ _))
    (by
      rw [interior_prod_eq]
      exact hne.prod ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall))
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (isCompact_closedBall _ _)
    ((nonempty_ball.2 one_pos).mono ball_subset_interior_closedBall)
  obtain ⟨e', -⟩ := exists_homeomorph_subset (S := A ×ˢ closedBall (0 : ℂ) 1)
    (D := frontier (A ×ˢ closedBall (0 : ℂ) 1)) (T := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (D' := frontier (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hAc.prod (isCompact_closedBall _ _)).isClosed.frontier_subset
    isClosed_closedBall.frontier_subset
    e he
  have hmem : ∀ q : (ℝ × ℝ) × ℂ,
      q ∈ frontier (A ×ˢ closedBall (0 : ℂ) 1) ↔ (w q.1, q.2) ∈ chainModel := by
    intro q
    simp only [frontier_prod_eq, hAc.isClosed.closure_eq, closure_closedBall,
      frontier_closedBall _ one_ne_zero, mem_union, mem_prod, hfr, mem_sphere_zero_iff_norm,
      mem_closedBall_zero_iff, chainModel, mem_ofPred_eq, hwH]
    constructor
    · rintro (⟨hA, hn⟩ | ⟨⟨hA, hi⟩, hn⟩)
      exacts [⟨hA, hn.le, .inl hn⟩, ⟨hA, hn, .inr hi⟩]
    · rintro ⟨hA, hn, hn' | hi⟩
      exacts [.inl ⟨hA, hn'⟩, .inr ⟨⟨hA, hi⟩, hn⟩]
  have hback : ∀ p : chainModel, w (p.1.1 0, p.1.1 1) = p.1.1 := fun p => by
    have h := sum_eq_of_mem_chainHexagon p.2.1 0
    funext i
    fin_cases i <;> simp [w]
    simp at h
    linarith
  let j : chainModel ≃ₜ frontier (A ×ˢ closedBall (0 : ℂ) 1) :=
    { toFun := fun p => ⟨((p.1.1 0, p.1.1 1), p.1.2), (hmem _).2 (by rw [hback]; exact p.2)⟩
      invFun := fun q => ⟨(w q.1.1, q.1.2), (hmem _).1 q.2⟩
      left_inv := fun p => Subtype.ext (Prod.ext (hback p) rfl)
      right_inv := fun q => Subtype.ext (Prod.ext (Prod.ext (by simp [w]) (by simp [w])) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := ((hw.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  exact ⟨j.trans (e'.trans (Homeomorph.setCongr (frontier_closedBall _ one_ne_zero)))⟩

end NormalSurfaces
