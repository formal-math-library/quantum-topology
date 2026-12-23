import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily

/-!
# The first times as coordinates

Reading the first `d` of `d + r` times as coordinates of `ℝ^∞`, put in front, is a linear
homeomorphism. It carries a family of bordisms in `d + r` directions lying in the gaps of the first
`d` to one of the same dimension in the last `r` directions, and back.

## Main definitions

* `Canon.Bordism.prependTimesEquiv`, `Canon.Bordism.prependTimesHomeomorph`: the linear
  isomorphism and the homeomorphism of the spaces of points.
* `Canon.Bordism.IntervalGrid.IsTailOf`: the last intervals of one grid are those of another.
-/

open CategoryTheory Set Filter Topology

noncomputable section

namespace Canon.Bordism

variable {d r m l N : ℕ} {K : Fin (d + r) → ℕ} {M : Set (Point (d + r) l)}

/-- Reading the first `d` times as coordinates, as a continuous linear isomorphism. -/
def prependTimesEquiv (d r : ℕ) : Ambient (d + r) ≃L[ℝ] Ambient r where
  toFun p := (fun j ↦ if h : j < d then p.2 (Fin.castAdd r ⟨j, h⟩) else p.1 (j - d),
    fun i ↦ p.2 (Fin.natAdd d i))
  invFun q := (fun j ↦ q.1 (j + d), Fin.append (fun i : Fin d ↦ q.1 i) q.2)
  map_add' a b := Prod.ext (funext fun j ↦ by
    simp only [Prod.fst_add, Pi.add_apply]; split <;> simp) rfl
  map_smul' c a := Prod.ext (funext fun j ↦ by
    simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]
    split <;> simp) rfl
  left_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · simp
    · refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp
  right_inv q := by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · by_cases h : j < d
      · simp [h, -Fin.castAdd_mk]
      · simp [h, Nat.sub_add_cancel (Nat.not_lt.1 h)]
    · simp
  continuous_toFun := by
    refine (continuous_pi fun j ↦ ?_).prodMk (by fun_prop)
    by_cases h : j < d
    · simp only [dif_pos h]; fun_prop
    · simp only [dif_neg h]; fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun i ↦ ?_)
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i <;> simp <;> fun_prop

theorem prependTimesEquiv_fst (p : Ambient (d + r)) (j : ℕ) :
    (prependTimesEquiv d r p).1 j =
      if h : j < d then p.2 (Fin.castAdd r ⟨j, h⟩) else p.1 (j - d) := rfl

/-- Reading the first `d` times as coordinates, as a homeomorphism of the spaces of points. -/
def prependTimesHomeomorph (d r l : ℕ) : Point (d + r) l ≃ₜ Point r l :=
  (prependTimesEquiv d r).toHomeomorph.prodCongr (Homeomorph.refl _)

@[simp]
theorem prependTimesHomeomorph_apply_eq (p : Point (d + r) l) :
    prependTimesHomeomorph d r l p = (prependTimesEquiv d r p.1, p.2) := rfl

/-- A linear isomorphism carries fibrewise submanifolds to fibrewise submanifolds. -/
theorem IsFibrewiseSubmanifold.preimage_continuousLinearEquiv {E E' P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace P] {S : Set (E' × P)}
    (hS : IsFibrewiseSubmanifold m S) (e : E ≃L[ℝ] E') :
    IsFibrewiseSubmanifold m (Prod.map e id ⁻¹' S) := by
  convert hS.image_of_retraction e.symm.toContinuousLinearMap e.toContinuousLinearMap
    e.apply_symm_apply using 1
  ext q
  exact ⟨fun hq ↦ ⟨_, hq, Prod.ext (e.symm_apply_apply q.1) rfl⟩,
    by rintro ⟨x, hx, rfl⟩; exact ((Prod.ext (e.apply_symm_apply x.1) rfl :
      Prod.map e id (Prod.map e.symm id x) = x).symm ▸ hx :
        Prod.map e id (Prod.map e.symm id x) ∈ S)⟩

/-- The same isomorphism in finitely many coordinates. -/
def prependCoordsEquiv (d r N : ℕ) :
    ((Fin N → ℝ) × (Fin (d + r) → ℝ)) ≃L[ℝ] (Fin (d + N) → ℝ) × (Fin r → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (Fin.append (fun i ↦ v.2 (Fin.castAdd r i)) v.1,
        fun i ↦ v.2 (Fin.natAdd d i))
      map_add' := fun v w ↦ Prod.ext (funext fun i ↦
        Fin.addCases (fun a ↦ by simp) (fun a ↦ by simp) i) rfl
      map_smul' := fun c v ↦ Prod.ext (funext fun i ↦
        Fin.addCases (fun a ↦ by simp) (fun a ↦ by simp) i) rfl
      invFun := fun v ↦ (fun i ↦ v.1 (Fin.natAdd d i),
        Fin.append (fun i ↦ v.1 (Fin.castAdd N i)) v.2)
      left_inv := fun v ↦ Prod.ext (funext fun i ↦ by simp)
        (funext fun i ↦ Fin.addCases (fun a ↦ by simp) (fun a ↦ by simp) i)
      right_inv := fun v ↦ Prod.ext
        (funext fun i ↦ Fin.addCases (fun a ↦ by simp) (fun a ↦ by simp) i)
        (funext fun i ↦ by simp) }

theorem prependTimesHomeomorph_inclPoint
    (q : ((Fin N → ℝ) × (Fin (d + r) → ℝ)) × TopologicalSimplex l) :
    prependTimesHomeomorph d r l (inclPoint N q) =
      inclPoint (d + N) (Prod.map (prependCoordsEquiv d r N) id q) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) rfl) rfl
  show (prependTimesEquiv d r (inclPoint N q).1).1 j = _
  by_cases hj : j < d
  · simp only [prependTimesEquiv_fst, inclPoint, Prod.map_fst, dif_pos hj,
      dif_pos (show j < d + N by omega)]
    exact (Fin.append_left (fun i ↦ q.1.2 (Fin.castAdd r i)) q.1.1 ⟨j, hj⟩).symm
  · by_cases hj' : j < d + N
    · simp only [prependTimesEquiv_fst, inclPoint, Prod.map_fst, dif_neg hj, dif_pos hj',
        dif_pos (show j - d < N by omega)]
      rw [show (⟨j, hj'⟩ : Fin (d + N)) = Fin.natAdd d ⟨j - d, by omega⟩ from
        Fin.ext (show j = d + (j - d) by omega)]
      exact (Fin.append_right (fun i ↦ q.1.2 (Fin.castAdd r i)) q.1.1 _).symm
    · simp [prependTimesEquiv_fst, inclPoint, hj, hj', show ¬ j - d < N by omega]

/-- Prepending commutes with the vertical tangent spaces. -/
theorem verticalTangent_image_prependTimes (M : Set (Point (d + r) l)) (p : Point (d + r) l) :
    verticalTangent (prependTimesHomeomorph d r l '' M) (prependTimesHomeomorph d r l p) =
      (verticalTangent M p).map (prependTimesEquiv d r).toLinearMap := by
  have h : fibre (prependTimesHomeomorph d r l '' M) p.2 =
      prependTimesEquiv d r '' fibre M p.2 := by
    ext e
    constructor
    · rintro ⟨x, hx, hxe⟩
      simp only [prependTimesHomeomorph_apply_eq, Prod.mk.injEq] at hxe
      exact ⟨x.1, by simpa [fibre, ← hxe.2] using hx, hxe.1⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, p.2), hx, rfl⟩
  rw [verticalTangent, verticalTangent, Submodule.map_span]
  show Submodule.span ℝ (tangentConeAt ℝ (fibre _ p.2) (prependTimesEquiv d r p.1)) = _
  rw [h]
  exact congrArg _ (tangentConeAt_image (prependTimesEquiv d r).toContinuousLinearMap
    (prependTimesEquiv d r).symm.toContinuousLinearMap (prependTimesEquiv d r).symm_apply_apply _ _)

/-- The image of a family in the gaps of the first directions is a family of the same dimension
in the remaining directions. -/
theorem IsBordismFamilyOfDim.image_prependTimes {I : IntervalGrid K l}
    {D : ℕ} (hM : IsBordismFamilyOfDim D I M)
    (hgap : ∀ p ∈ M, ∀ (i : Fin d) (j : Fin (K (Fin.castAdd r i) + 1)),
      p.1.2 (Fin.castAdd r i) ∉
        Icc ((I (Fin.castAdd r i)).lo j p.2) ((I (Fin.castAdd r i)).hi j p.2)) :
    IsBordismFamilyOfDim D (k := fun i ↦ K (Fin.natAdd d i)) (fun i ↦ I (Fin.natAdd d i))
      (prependTimesHomeomorph d r l '' M) := by
  set h := prependTimesHomeomorph d r l with hh
  have hlim : ∀ p ∈ closure M, ∀ i : Fin d, p.1.2 (Fin.castAdd r i) ∈
      Ioo ((I (Fin.castAdd r i)).lo 0 p.2) ((I (Fin.castAdd r i)).hi (Fin.last _) p.2) := by
    intro p hp i
    set J := I (Fin.castAdd r i)
    have h₀ : M ⊆ {q | J.hi 0 q.2 ≤ q.1.2 (Fin.castAdd r i)} := fun q hq ↦
      le_of_not_ge fun hle ↦ hgap q hq i 0 ⟨(hM.mem_box q hq _).1.le, hle⟩
    have h₁ : M ⊆ {q | q.1.2 (Fin.castAdd r i) ≤ J.lo (Fin.last _) q.2} := fun q hq ↦
      le_of_not_ge fun hle ↦ hgap q hq i (Fin.last _) ⟨hle, (hM.mem_box q hq _).2.le⟩
    have hc : Continuous fun q : Point (d + r) l ↦ q.1.2 (Fin.castAdd r i) := by fun_prop
    exact ⟨(J.lo_lt_hi _ _).trans_le
        (closure_minimal h₀ (isClosed_le ((J.continuous_hi _).comp continuous_snd) hc) hp),
      (closure_minimal h₁ (isClosed_le hc ((J.continuous_lo _).comp continuous_snd))
        hp).trans_lt (J.lo_lt_hi _ _)⟩
  have hclosed : ∀ q ∈ closure (h '' M),
      timeParam q ∈ IntervalGrid.box (k := fun i ↦ K (Fin.natAdd d i))
        (fun i ↦ I (Fin.natAdd d i)) → q ∈ h '' M := by
    intro q hq hb
    rw [← h.image_closure] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨p, hM.isClosed p hp fun i ↦ Fin.addCases (fun a ↦ hlim p hp a) (fun a ↦ hb a) i, rfl⟩
  have hbdd : Bornology.IsBounded ((fun q : Point r l ↦ q.1.1) '' (h '' M)) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    rw [image_image, image_image]
    by_cases hj : j < d
    · let J := I (Fin.castAdd r ⟨j, hj⟩)
      obtain ⟨A, hA⟩ := (isCompact_range (J.continuous_lo 0)).bddBelow
      obtain ⟨B, hB⟩ := (isCompact_range (J.continuous_hi (Fin.last _))).bddAbove
      refine (Metric.isBounded_Icc A B).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      show (prependTimesEquiv d r p.1).1 j ∈ Icc A B
      simp only [prependTimesEquiv_fst, dif_pos hj]
      exact ⟨(hA ⟨p.2, rfl⟩).trans (hM.mem_box p hp _).1.le,
        (hM.mem_box p hp _).2.le.trans (hB ⟨p.2, rfl⟩)⟩
    · refine ((Bornology.forall_isBounded_image_eval_iff.2 hM.bounded (j - d))).subset ?_
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨p.1.1, ⟨p, hp, rfl⟩, ?_⟩
      show p.1.1 (j - d) = (prependTimesEquiv d r p.1).1 j
      simp [prependTimesEquiv_fst, hj]
  refine
    .intro (mem_box := ?_)
      (exists_chart := ?_)
      (isClosed := hclosed)
      (proper := fun C hC hCb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hC hCb)
      (bounded := hbdd)
      (submersive := ?_)
  · rintro _ ⟨p, hp, rfl⟩ i
    exact hM.mem_box p hp _
  · obtain ⟨N, hN, hS⟩ := hM.exists_chart
    refine ⟨d + N, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ j hj
      show (prependTimesEquiv d r p.1).1 j = 0
      simp only [prependTimesEquiv_fst, dif_neg (show ¬ j < d by omega)]
      exact hN p hp _ (by omega)
    · convert hS.preimage_continuousLinearEquiv (prependCoordsEquiv d r N).symm using 1
      ext q
      rw [mem_preimage, mem_preimage, mem_preimage,
        ← h.injective.mem_set_image (s := M), hh, prependTimesHomeomorph_inclPoint]
      simp [Prod.map]
  · rintro _ ⟨p, hp, rfl⟩ i j hij w
    obtain ⟨v, hv, hvw⟩ := hM.submersive p hp (Fin.natAdd d i) j hij
      (Fin.append (0 : Fin d → ℝ) w)
    refine ⟨prependTimesEquiv d r v, ?_, fun x hx ↦ ?_⟩
    · rw [verticalTangent_image_prependTimes]
      exact ⟨v, hv, rfl⟩
    · show v.2 (Fin.natAdd d x) = w x
      rw [hvw _ (show (d + (i : ℕ)) ≤ d + x from Nat.add_le_add_left hx d), Fin.append_right]

/-- The image of a family in the gaps of the first directions is a family of dimension `d + r` in
the remaining directions. -/
theorem IsBordismFamily.image_prependTimes {I : IntervalGrid K l}
    (hM : IsBordismFamily I M)
    (hgap : ∀ p ∈ M, ∀ (i : Fin d) (j : Fin (K (Fin.castAdd r i) + 1)),
      p.1.2 (Fin.castAdd r i) ∉
        Icc ((I (Fin.castAdd r i)).lo j p.2) ((I (Fin.castAdd r i)).hi j p.2)) :
    IsBordismFamilyOfDim (d + r) (k := fun i ↦ K (Fin.natAdd d i)) (fun i ↦ I (Fin.natAdd d i))
      (prependTimesHomeomorph d r l '' M) :=
  IsBordismFamilyOfDim.image_prependTimes
    (.intro hM.mem_box hM.exists_chart hM.isClosed hM.proper hM.bounded hM.submersive) hgap

variable {k' : Fin r → ℕ}

/-! ### Back to all directions -/

/-- The last `r` intervals of `I` are those of `J`: the relation between the grids of a looping
and of what it loops. -/
def IntervalGrid.IsTailOf (J : IntervalGrid k' l) (I : IntervalGrid K l) : Prop :=
  ∀ i, ∃ h : k' i = K (Fin.natAdd d i), ∀ j s,
    (J i).lo j s = (I (Fin.natAdd d i)).lo (Fin.cast (by rw [h]) j) s ∧
      (J i).hi j s = (I (Fin.natAdd d i)).hi (Fin.cast (by rw [h]) j) s

/-- A grid has at most one tail. -/
theorem IntervalGrid.IsTailOf.eq {J J' : IntervalGrid k' l} {I : IntervalGrid K l}
    (h : J.IsTailOf I) (h' : J'.IsTailOf I) : J = J' := funext fun i ↦ by
  obtain ⟨_, e⟩ := h i
  obtain ⟨_, e'⟩ := h' i
  exact IntervalFamily.ext (funext fun j ↦ funext fun s ↦ (e j s).1.trans (e' j s).1.symm)
    (funext fun j ↦ funext fun s ↦ (e j s).2.trans (e' j s).2.symm)

/-- A point lies over the box in all directions when its first times are inside and it lies over
the box of the tail after prepending. -/
theorem IntervalGrid.IsTailOf.mem_box_iff {J : IntervalGrid k' l} {I : IntervalGrid K l}
    (h : J.IsTailOf I) {p : Point (d + r) l} :
    timeParam p ∈ I.box ↔
      (∀ a : Fin d, p.1.2 (Fin.castAdd r a) ∈ Ioo ((I (Fin.castAdd r a)).lo 0 p.2)
        ((I (Fin.castAdd r a)).hi (Fin.last _) p.2)) ∧
      timeParam (prependTimesHomeomorph d r l p) ∈ J.box := by
  have key : ∀ b : Fin r, (J b).lo 0 p.2 = (I (Fin.natAdd d b)).lo 0 p.2 ∧
      (J b).hi (Fin.last _) p.2 = (I (Fin.natAdd d b)).hi (Fin.last _) p.2 := fun b ↦ by
    obtain ⟨hk, e⟩ := h b
    refine ⟨(e 0 p.2).1.trans ?_, (e (Fin.last _) p.2).2.trans ?_⟩
    · exact congrArg (fun j ↦ (I (Fin.natAdd d b)).lo j p.2) (Fin.ext rfl)
    · exact congrArg (fun j ↦ (I (Fin.natAdd d b)).hi j p.2) (Fin.ext hk)
  refine ⟨fun hp ↦ ⟨fun a ↦ hp _, fun b ↦ ?_⟩, fun hp i ↦ ?_⟩
  · show p.1.2 (Fin.natAdd d b) ∈ Ioo ((J b).lo 0 p.2) ((J b).hi (Fin.last _) p.2)
    rw [(key b).1, (key b).2]
    exact hp _
  · refine Fin.addCases (fun a ↦ hp.1 a) (fun b ↦ ?_) i
    show p.1.2 (Fin.natAdd d b) ∈ Ioo ((I (Fin.natAdd d b)).lo 0 p.2)
      ((I (Fin.natAdd d b)).hi (Fin.last _) p.2)
    rw [← (key b).1, ← (key b).2]
    exact hp.2 b

/-- A family of any dimension whose first `d` coordinates avoid the intervals of the first `d`
directions of `I` is, cut to the box and with those coordinates read as times, a family in all
directions. -/
theorem IsBordismFamilyOfDim.preimage_prependTimes {D : ℕ} {J : IntervalGrid k' l}
    {I : IntervalGrid K l} {V : Set (Point r l)} (hV : IsBordismFamilyOfDim D J V)
    (hI : J.IsTailOf I)
    (hgap : ∀ q ∈ V, ∀ (a : Fin d) (j : Fin (K (Fin.castAdd r a) + 1)),
      q.1.1 a ∉ Icc ((I (Fin.castAdd r a)).lo j q.2) ((I (Fin.castAdd r a)).hi j q.2)) :
    IsBordismFamilyOfDim D I {p | timeParam p ∈ I.box ∧ prependTimesHomeomorph d r l p ∈ V} := by
  set h := prependTimesHomeomorph d r l with hh
  set M := {p : Point (d + r) l | timeParam p ∈ I.box ∧ h p ∈ V}
  have hclosed : ∀ p ∈ closure M, timeParam p ∈ I.box → p ∈ M := fun p hp hb ↦ by
    refine ⟨hb, hV.isClosed _ ?_ (hI.mem_box_iff.1 hb).2⟩
    exact map_mem_closure h.continuous hp fun q hq ↦ hq.2
  have hbdd : Bornology.IsBounded ((fun p : Point (d + r) l ↦ p.1.1) '' M) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    refine ((Bornology.forall_isBounded_image_eval_iff.2 hV.bounded (j + d))).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨_, ⟨h p, hp.2, rfl⟩, ?_⟩
    show (prependTimesEquiv d r p.1).1 (j + d) = p.1.1 j
    simp [prependTimesEquiv_fst]
  refine
    .intro (mem_box := fun p hp ↦ hp.1)
      (exists_chart := ?_)
      (isClosed := hclosed)
      (proper := fun C hC hCb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hC hCb)
      (bounded := hbdd)
      (submersive := ?_)
  · obtain ⟨N, hN⟩ := hV.exists_chart_le
    obtain ⟨hzero, hS⟩ := hN (d + N) (Nat.le_add_left N d)
    refine ⟨N, fun p hp j hj ↦ ?_, IsFibrewiseSubmanifold.of_local fun q hq ↦
      ⟨_, inclPoint N ⁻¹' (timeParam ⁻¹' I.box),
        hS.preimage_continuousLinearEquiv (prependCoordsEquiv d r N), ?_,
        (I.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint N), hq.1,
        fun x hx ↦ ?_⟩⟩
    · have := hzero _ hp.2 (j + d) (by omega)
      simpa [hh, prependTimesEquiv_fst] using this
    · show inclPoint (d + N) _ ∈ V
      rw [← prependTimesHomeomorph_inclPoint]
      exact hq.2
    · show (_ ∧ h (inclPoint N x) ∈ V) ↔ inclPoint (d + N) _ ∈ V
      rw [hh, prependTimesHomeomorph_inclPoint]
      exact and_iff_right hx
  · rintro p ⟨hb, hp⟩ i
    revert i
    refine Fin.addCases (fun a j hij ↦ absurd hij ?_) fun b j hij w ↦ ?_
    · simpa [hh, prependTimesEquiv_fst] using hgap _ hp a j
    · obtain ⟨hk, e⟩ := hI b
      have hij' : (h p).1.2 b ∈ Icc ((J b).lo (Fin.cast (by rw [hk]) j) p.2)
          ((J b).hi (Fin.cast (by rw [hk]) j) p.2) := by
        rw [(e _ p.2).1, (e _ p.2).2]
        exact hij
      obtain ⟨v, hv, hvw⟩ := hV.submersive _ hp b _ hij' fun x ↦ w (Fin.natAdd d x)
      have hloc : verticalTangent M p = verticalTangent (h ⁻¹' V) p := by
        unfold verticalTangent
        congr 1
        refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_))
        exact ((Continuous.prodMk_left (X := Ambient (d + r)) p.2).continuousAt.eventually
          ((I.isOpen_box.preimage continuous_timeParam).mem_nhds hb)).mono fun x hx ↦
            and_iff_right hx
      have heq := verticalTangent_image_prependTimes (h ⁻¹' V) p
      rw [← hh, h.image_preimage] at heq
      rw [heq] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      refine ⟨u, hloc ▸ hu, fun x hx ↦ ?_⟩
      revert x
      refine Fin.addCases (fun a hx ↦ ?_) fun y hy ↦ ?_
      · exact absurd (show d + (b : ℕ) ≤ a from hx) (by omega)
      · exact hvw y (Nat.add_le_add_iff_left.1 (show d + (b : ℕ) ≤ d + y from hy))

end Canon.Bordism
