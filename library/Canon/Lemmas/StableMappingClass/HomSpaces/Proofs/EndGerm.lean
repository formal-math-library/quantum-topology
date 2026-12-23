/-
The germ at the boundary of a surface with the curves at the two ends as outgoing end.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EndCurves

/-!
# The germ at the boundary

Let `W` be a bordism from the empty manifold to the curves at the two levels.  Its collar followed
by the motion along the line of time, upwards from the lower level and downwards from the upper,
is an embedding near the boundary into the family of the two ends, and the structure of complex
lines gives there the orientation of `W`.

## Main results

* `StableMappingClass.HomSpaces.skewPairing_pos`
* `StableMappingClass.HomSpaces.exists_endGerm`
-/

open Bundle Set Filter Topology Function Module Manifold HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open StableMappingClass.Classifying (exists_linear_of_bundleMap)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- An alternating pairing negative on a frame is positive on the frames of the other
orientation. -/
theorem skewPairing_pos {T : Type*} [AddCommGroup T] [Module ℝ T] {n : ℕ} (hn : n = 2)
    (β : T →ₗ[ℝ] T →ₗ[ℝ] ℝ) (hβ : ∀ u, β u u = 0) (b b' : Basis (Fin n) ℝ T)
    (h : b'.orientation = -b.orientation) {i j : Fin n} (hi : i.1 = 0) (hj : j.1 = 1)
    (hb : β (b i) (b j) < 0) : 0 < β (b' i) (b' j) := by
  subst hn
  obtain rfl : i = 0 := Fin.ext hi
  obtain rfl : j = 1 := Fin.ext hj
  have hd : ¬0 < b.det b' := fun hpos => Module.Ray.ne_neg_self b'.orientation
    (h.trans (congrArg Neg.neg ((Basis.orientation_eq_iff_det_pos b b').2 hpos)))
  have hne : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  have hskew : β (b 1) (b 0) = -β (b 0) (b 1) := by
    have := hβ (b 0 + b 1)
    simp only [map_add, LinearMap.add_apply, hβ] at this
    linarith
  have hexp : ∀ k, b' k = b.repr (b' k) 0 • b 0 + b.repr (b' k) 1 • b 1 := fun k => by
    conv_lhs => rw [← b.sum_repr (b' k)]
    rw [Fin.sum_univ_two]
  have key : β (b' 0) (b' 1) = b.det b' * β (b 0) (b 1) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply]
    conv_lhs => rw [hexp 0, hexp 1]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hβ, hskew]
    ring
  rw [key]
  exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 hd) hne) hb

/-- The frame of a collar by the half line and a positive vector of the base has the orientation
carried over by the collar. -/
theorem exists_collarFrame {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) L] [IsManifold (𝓡 1) 1 L] {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {oL : Manifold.Orientation (𝓡 1) L} {o : Manifold.Orientation (𝓡∂ 2) S}
    {c : EuclideanHalfSpace 1 × L → S} {p : EuclideanHalfSpace 1 × L}
    (hc : (BordismB.halfLine.prod oL).PreservesAt o c p) :
    ∃ (bz : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) (c p))) (e₁ : EuclideanSpace ℝ (Fin 1))
      (bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) p.2))
      (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))),
      bz.orientation = o.toFun (c p) ∧ bN.orientation = oL.toFun p.2 ∧ e₁ 0 = 1 ∧
      (∀ i : Fin planeRank, i.1 = 0 → bz i =
        mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p (e₁, (0 : TangentSpace (𝓡 1) p.2))) ∧
      ∀ j : Fin planeRank, j.1 = 1 → bz j =
        mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p ((0 : EuclideanSpace ℝ (Fin 1)), bN k) := by
  obtain ⟨A, hA, hor⟩ := hc
  have hone : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have _ : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := ⟨⟨0, by omega⟩⟩
  let e₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  obtain ⟨bN, hbN⟩ : ∃ bN : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)), bN.orientation = oL.toFun p.2 :=
    ⟨Basis.adjustToOrientation (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1)))
      (oL.toFun p.2), Basis.orientation_adjustToOrientation _ _⟩
  let φ := _root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))
  let bp : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) ℝ
      (TangentSpace ((𝓡∂ 1).prod (𝓡 1)) p) := (e₀.prod bN).reindex φ
  let k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by omega⟩
  let bz : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) (c p)) :=
    (bp.map A).reindex (finCongr A.finrank_eq)
  have hp' : bp.orientation = (BordismB.halfLine.prod oL).toFun p :=
    (_root_.Orientation.prod_basis_orientation e₀ bN).symm.trans
      (congrArg₂ _root_.Orientation.prod rfl hbN)
  have hbz : ∀ (i : Fin planeRank) (s), (finCongr A.finrank_eq).symm i = φ s →
      bz i = mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p (e₀.prod bN s) := fun i s hs => by
    refine (Basis.reindex_apply _ _ _).trans ((Basis.map_apply _ _ _).trans ((hA _).trans
      (congrArg _ ?_)))
    exact (Basis.reindex_apply (e₀.prod bN) φ _).trans
      (congrArg (e₀.prod bN) (φ.symm_apply_eq.2 hs))
  refine ⟨bz, e₀ k, bN, k, ?_, hbN, by simp [e₀, k], fun i hi => ?_, fun j hj => ?_⟩
  · refine (Basis.orientation_reindex _ _).trans (Eq.trans ?_ hor)
    exact congrArg (_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq))
      ((Basis.orientation_map _ _).trans (congrArg (_root_.Orientation.map _ A) hp'))
  · refine (hbz i (Sum.inl k) (Fin.ext ?_)).trans (congrArg _ ?_)
    · show i.1 = _
      simp [φ, _root_.Orientation.finSumFinrankEquiv, k, hi]
    · simp [Basis.prod_apply]
      rfl
  · refine (hbz j (Sum.inr k) (Fin.ext ?_)).trans (congrArg _ ?_)
    · show j.1 = _
      simp [φ, _root_.Orientation.finSumFinrankEquiv, k, hj, hone]
    · simp [Basis.prod_apply]
      rfl

/-- The motion from a level into the slab. -/
def levelMotion (r : ℕ) (a b : ℝ) (q : ℝ × ((Fin r → ℝ) × (Fin 1 → ℝ))) :
    (Fin r → ℝ) × (Fin 1 → ℝ) :=
  q.2 + (q.1 * ((a + b - 2 * q.2.2 0) / (b - a))) •
    ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ))

/-- The motion is smooth. -/
theorem contDiff_levelMotion (r : ℕ) (a b : ℝ) : ContDiff ℝ ∞ (levelMotion r a b) := by
  unfold levelMotion
  fun_prop

/-- The differential of the motion on vectors along a level. -/
theorem fderiv_levelMotion {r : ℕ} {a b : ℝ} (q : ℝ × ((Fin r → ℝ) × (Fin 1 → ℝ))) (τ : ℝ)
    {w : (Fin r → ℝ) × (Fin 1 → ℝ)} (hw : w.2 0 = 0) :
    fderiv ℝ (levelMotion r a b) q (τ, w) = w + (τ * ((a + b - 2 * q.2.2 0) / (b - a))) •
      ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) := by
  let H : ℝ × ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hσ : HasFDerivAt (fun q : ℝ × ((Fin r → ℝ) × (Fin 1 → ℝ)) =>
      (a + b - 2 * q.2.2 0) / (b - a)) ((-2 / (b - a)) • H) q := by
    have h := ((H.hasFDerivAt (x := q)).const_smul (-2 / (b - a))).const_add ((a + b) / (b - a))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    show (a + b - 2 * p.2.2 0) / (b - a) = (a + b) / (b - a) + -2 / (b - a) * p.2.2 0
    ring
  have h : HasFDerivAt (levelMotion r a b) _ q := hasFDerivAt_snd.add
    ((hasFDerivAt_fst.mul hσ).smul_const ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)))
  rw [h.fderiv]
  simp [H, hw, mul_comm τ]

variable {A B : CobObj ComplexModel ComplexFibre 2 0} {m : ℝ} {r : ℕ} {M : Set (Total r 1 0)}
  {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}

/-- An open set containing the start of the half line times a compact space contains a tube. -/
theorem exists_halfLine_tube {L : Type*} [TopologicalSpace L] [CompactSpace L]
    {O : Set (EuclideanHalfSpace 1 × L)} (hO : IsOpen O) (h0 : ∀ x, (halfLineMk 0, x) ∈ O) :
    ∃ ε > 0, ∀ s x, 0 ≤ s → s < ε → (halfLineMk s, x) ∈ O := by
  obtain ⟨u, v, hu, -, h0u, huniv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ (X := L)) hO (s := {halfLineMk 0}) (by
      rintro ⟨s, x⟩ ⟨rfl, -⟩
      exact h0 x)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1
    ((hu.preimage continuous_halfLineMk).mem_nhds (show halfLineMk 0 ∈ u from h0u rfl))
  refine ⟨ε, hε, fun s x hs hlt => huv ⟨hεu ?_, huniv (mem_univ x)⟩⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs]

/-- The points of the family near the levels are moved from the levels. -/
theorem exists_levelMotion_eq (hG : bundleGraph f = endGraph A B m) {a b : ℝ} (hab : a < b)
    (hm : m = (a + b) / 2) {L : Type*} {ι : L → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hιr : range ι = endLevels M a b) {ε : ℝ} (hε : ε ≤ (b - a) / 2)
    {y : (Fin r → ℝ) × (Fin 1 → ℝ)} (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M)
    (hI : y.2 0 ∈ Icc a b) (hnear : y.2 0 < a + ε ∨ b - ε < y.2 0) :
    ∃ s x, 0 ≤ s ∧ s < ε ∧ levelMotion r a b (s, ι x) = y := by
  subst hm
  have hfoot : ∀ e, e = a ∨ e = b → 0 < (y.2 0 - (a + b) / 2) * (e - (a + b) / 2) →
      ∃ x, ι x = (y.1, fun _ => e) := by
    intro e he hc
    obtain ⟨h, -, -⟩ := exists_translate_of_endFamily hG hy (Submodule.zero_mem _) (c := e - y.2 0)
      (by rwa [add_sub_cancel])
    have hmem : (y.1, fun _ : Fin 1 => e) ∈ endLevels M a b := by
      refine ⟨?_, he⟩
      convert h using 4 with i
      rw [Subsingleton.elim i 0, add_sub_cancel]
    rwa [← hιr] at hmem
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  rcases hnear with h | h
  · obtain ⟨x, hx⟩ := hfoot a (Or.inl rfl)
      (mul_pos_of_neg_of_neg (by linarith [hI.1]) (by linarith))
    refine ⟨y.2 0 - a, x, sub_nonneg.2 hI.1, by linarith, ?_⟩
    rw [levelMotion, hx]
    refine Prod.ext (by simp) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    field_simp
    ring
  · obtain ⟨x, hx⟩ := hfoot b (Or.inr rfl) (mul_pos (by linarith [hI.2]) (by linarith))
    refine ⟨b - y.2 0, x, sub_nonneg.2 hI.2, by linarith, ?_⟩
    rw [levelMotion, hx]
    refine Prod.ext (by simp) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    field_simp
    ring

/-- The side of the middle on which a level lies: one at the lower end, minus one at the upper. -/
def levelSide (a b t : ℝ) : ℝ := (a + b - 2 * t) / (b - a)

/-- The lower level has side one. -/
theorem levelSide_left {a b : ℝ} (hab : a < b) : levelSide a b a = 1 := by
  rw [levelSide, div_eq_one_iff_eq (by linarith)]
  ring

/-- The upper level has side minus one. -/
theorem levelSide_right {a b : ℝ} (hab : a < b) : levelSide a b b = -1 := by
  rw [levelSide, div_eq_iff (by linarith)]
  ring

/-- The levels have nonzero sides. -/
theorem levelSide_ne_zero {a b t : ℝ} (hab : a < b) (ht : t = a ∨ t = b) :
    levelSide a b t ≠ 0 := by
  rcases ht with rfl | rfl
  · rw [levelSide_left hab]; norm_num
  · rw [levelSide_right hab]; norm_num

/-- The motion of the points of the levels along the half line into the slab. -/
def endMotion {L : Type*} {r : ℕ} (a b : ℝ) (ι : L → (Fin r → ℝ) × (Fin 1 → ℝ))
    (p : EuclideanHalfSpace 1 × L) : (Fin r → ℝ) × (Fin 1 → ℝ) :=
  levelMotion r a b (halfLineCoord p.1, ι p.2)

/-- The time of a moved point. -/
theorem endMotion_time {L : Type*} {r : ℕ} (a b : ℝ) (ι : L → (Fin r → ℝ) × (Fin 1 → ℝ))
    (p : EuclideanHalfSpace 1 × L) : (endMotion a b ι p).2 0 =
      (ι p.2).2 0 + halfLineCoord p.1 * levelSide a b ((ι p.2).2 0) := by
  simp [endMotion, levelMotion, levelSide]

/-- Within half the slab a point moved from a level stays on its side of the middle. -/
theorem endMotion_side_pos {a b m x t δ : ℝ} (hab : a < b) (hm : m = (a + b) / 2)
    (hx : x = a ∨ x = b) (hδ : δ < (b - a) / 2) (ht : t ∈ Icc 0 δ) :
    0 < (x - m) * (x + t * levelSide a b x - m) := by
  subst hm
  rcases hx with rfl | rfl
  · rw [levelSide_left hab]
    nlinarith [ht.1, ht.2]
  · rw [levelSide_right hab]
    nlinarith [ht.1, ht.2]

/-- Within half the slab moved points are off the middle, and inside once they have moved. -/
theorem endMotion_time_mem {L : Type*} {r : ℕ} {a b m : ℝ} (hab : a < b) (hm : m = (a + b) / 2)
    {ι : L → (Fin r → ℝ) × (Fin 1 → ℝ)} {p : EuclideanHalfSpace 1 × L}
    (hx : (ι p.2).2 0 = a ∨ (ι p.2).2 0 = b) (hp : halfLineCoord p.1 < (b - a) / 2) :
    (endMotion a b ι p).2 0 ∈ Icc a b ∧ (endMotion a b ι p).2 0 ≠ m ∧
      (halfLineCoord p.1 ≠ 0 → (endMotion a b ι p).2 0 ∈ Ioo a b) := by
  have hp0 := halfLineCoord_nonneg p.1
  refine ⟨?_, fun h => ?_, fun hne => ?_⟩
  · rw [endMotion_time]
    rcases hx with h | h
    · rw [h, levelSide_left hab]
      constructor <;> linarith
    · rw [h, levelSide_right hab]
      constructor <;> linarith
  · have := endMotion_side_pos hab hm hx hp ⟨hp0, le_rfl⟩
    rw [← endMotion_time, h, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  · have hlt := hp0.lt_of_ne (Ne.symm hne)
    rw [endMotion_time]
    rcases hx with h | h
    · rw [h, levelSide_left hab]
      constructor <;> linarith
    · rw [h, levelSide_right hab]
      constructor <;> linarith

/-- The motion from the levels is injective within half the slab. -/
theorem injOn_endMotion {L : Type*} {r : ℕ} {a b : ℝ} (hab : a < b)
    {ι : L → (Fin r → ℝ) × (Fin 1 → ℝ)} (hιi : Injective ι)
    (hN : ∀ x, (ι x).2 0 = a ∨ (ι x).2 0 = b) :
    InjOn (endMotion a b ι) {p | halfLineCoord p.1 < (b - a) / 2} := by
  intro p hp q hq h
  have hp' : halfLineCoord p.1 < (b - a) / 2 := hp
  have hq' : halfLineCoord q.1 < (b - a) / 2 := hq
  have h2 := congrArg (fun y : (Fin r → ℝ) × (Fin 1 → ℝ) => y.2 0) h
  simp only [endMotion_time] at h2
  have h1 : (ι p.2).1 = (ι q.2).1 := by
    have := congrArg Prod.fst h
    simpa [endMotion, levelMotion] using this
  have hp0 := halfLineCoord_nonneg p.1
  have hq0 := halfLineCoord_nonneg q.1
  have hxy : p.2 = q.2 := by
    refine hιi (Prod.ext h1 (funext fun i => ?_))
    rw [Subsingleton.elim i 0]
    have hba : b - a ≠ 0 := by linarith
    simp only [levelSide] at h2
    rcases hN p.2 with hpt' | hpt' <;> rcases hN q.2 with hqt | hqt <;>
      rw [hpt', hqt] at h2 ⊢ <;> field_simp at h2 <;> nlinarith
  rw [hxy] at h2
  have hs : halfLineCoord p.1 = halfLineCoord q.1 :=
    mul_right_cancel₀ (levelSide_ne_zero hab (hN q.2)) (by linarith)
  exact (Prod.ext (Subtype.ext (PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]; exact hs)) hxy)

/-- The differential of the motion from the levels. -/
theorem mfderiv_endMotion {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) L] {r : ℕ} {a b : ℝ} {ι : L → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ ι) (p : EuclideanHalfSpace 1 × L)
    (τ : EuclideanSpace ℝ (Fin 1)) {u : TangentSpace (𝓡 1) p.2}
    (h0 : (id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
      (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u)).2 0 = 0) :
    mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (endMotion a b ι) p (τ, u) =
      id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
        (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u) +
      (τ 0 * levelSide a b ((ι p.2).2 0)) • ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) := by
  have hD : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (endMotion a b ι) p
      ((fderiv ℝ (levelMotion r a b) (halfLineCoord p.1, ι p.2)).comp
        (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))).prod
          ((id (α := EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ))
            (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2)).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
              (EuclideanSpace ℝ (Fin 1)))))) := by
    have hA := (hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p (I' := 𝓡 1))
    have hB := (hι.mdifferentiableAt (x := p.2) (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_snd p (I := 𝓡∂ 1))
    have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ((Fin r → ℝ) × (Fin 1 → ℝ)))
        (fun q : EuclideanHalfSpace 1 × L => (halfLineCoord q.1, ι q.2)) p _ :=
      ⟨hA.1.prodMk hB.1, hA.2.prodMk hB.2⟩
    exact ((((contDiff_levelMotion r a b).differentiable (by simp))
        _).hasFDerivAt.hasMFDerivAt).comp
      p h1
  rw [hD.mfderiv]
  exact fderiv_levelMotion _ _ h0

/-- The differential of the motion from the levels is injective. -/
theorem eq_zero_of_mfderiv_endMotion {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) L] {r : ℕ} {a b : ℝ} (hab : a < b)
    {ι : L → (Fin r → ℝ) × (Fin 1 → ℝ)} {p : EuclideanHalfSpace 1 × L}
    (hx : (ι p.2).2 0 = a ∨ (ι p.2).2 0 = b)
    (hιd : Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2))
    {τ : EuclideanSpace ℝ (Fin 1)} {u : TangentSpace (𝓡 1) p.2}
    (h0 : (id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
      (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u)).2 0 = 0)
    (hw : id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
        (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u) +
      (τ 0 * levelSide a b ((ι p.2).2 0)) • ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) =
        (0 : (Fin r → ℝ) × (Fin 1 → ℝ))) : τ = 0 ∧ u = 0 := by
  have h2 := congrArg (fun y : (Fin r → ℝ) × (Fin 1 → ℝ) => y.2 0) hw
  simp [levelSide_ne_zero hab hx, h0] at h2
  have h3 : id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
      (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u) = 0 := by
    rwa [h2, zero_mul, zero_smul, add_zero] at hw
  exact ⟨PiLp.ext fun i => by rw [Subsingleton.elim i 0]; simpa using h2,
    hιd (h3.trans (map_zero _).symm)⟩

/-- The moved points and vectors lie in the family, with the pairing of the levels. -/
theorem exists_endMotion_pairing (hG : bundleGraph f = endGraph A B m) {a b : ℝ} (hab : a < b)
    (hm : m = (a + b) / 2) {N : BordismB.ClosedOrientedManifold 1}
    {ι : N.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hιo : ∀ x (u : TangentSpace (𝓡 1) x), ∃ (hy : ((ι x).1, (ι x).2, ExtSimplex.vertex 0) ∈ M)
        (he : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
          verticalSpace M ((ι x).1, (ι x).2, ExtSimplex.vertex 0))
        (hu : mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x u ∈
          verticalSpace M ((ι x).1, (ι x).2, ExtSimplex.vertex 0)),
        (id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
          (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x u)).2 0 = 0 ∧
        ∀ bas : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x),
          bas.orientation = N.orientation.toFun x → ∀ i, bas i = u →
            (a + b - 2 * (ι x).2 0) * coordDot (complexJ (vec (f ⟨(_, _), hy, he⟩).snd))
              (vec (f ⟨(_, _), hy, hu⟩).snd) < 0)
    {p : EuclideanHalfSpace 1 × N.carrier} (hx : (ι p.2).2 0 = a ∨ (ι p.2).2 0 = b)
    (hp : halfLineCoord p.1 < (b - a) / 2) (u : TangentSpace (𝓡 1) p.2) :
      ∃ (hy : ((endMotion a b ι p).1, (endMotion a b ι p).2, ExtSimplex.vertex 0) ∈ M)
        (he : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
          verticalSpace M ((endMotion a b ι p).1, (endMotion a b ι p).2, ExtSimplex.vertex 0))
        (hu : mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u ∈
          verticalSpace M ((endMotion a b ι p).1, (endMotion a b ι p).2, ExtSimplex.vertex 0)),
        ∀ bas : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) p.2),
          bas.orientation = N.orientation.toFun p.2 → ∀ i, bas i = u →
            levelSide a b ((ι p.2).2 0) * coordDot (complexJ (vec (f ⟨(_, _), hy, he⟩).snd))
              (vec (f ⟨(_, _), hy, hu⟩).snd) < 0 := by
  obtain ⟨hy, he, hu, -, hor⟩ := hιo p.2 u
  have hc : 0 < ((ι p.2).2 0 - m) *
      ((ι p.2).2 0 + halfLineCoord p.1 * levelSide a b ((ι p.2).2 0) - m) :=
    endMotion_side_pos hab hm hx hp ⟨halfLineCoord_nonneg _, le_rfl⟩
  obtain ⟨h₁, he', ee⟩ := exists_translate_of_endFamily hG hy he hc
  obtain ⟨_, hu', eu⟩ := exists_translate_of_endFamily hG hy hu hc
  have hΓ : endMotion a b ι p =
      ((ι p.2).1, fun i => (ι p.2).2 i + halfLineCoord p.1 * levelSide a b ((ι p.2).2 0)) := by
    simp only [endMotion, levelMotion, levelSide]
    exact Prod.ext (by simp) (funext fun i => by simp)
  rw [hΓ]
  refine ⟨h₁, he', hu', fun bas hbas i hi => ?_⟩
  rw [ee, eu]
  have h := hor bas hbas i hi
  have hba : (0 : ℝ) < b - a := by linarith
  simp only [levelSide]
  rw [div_mul_eq_mul_div]
  exact div_neg_of_neg_of_pos h hba

/-- A smooth map composed with the inverse of an injective local diffeomorphism is smooth at the
points of the image. -/
theorem contMDiffAt_comp_invFun {E E' H H' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nonempty M] {c : M → M'}
    (hcl : IsLocalDiffeomorph I I' ∞ c) (hci : Injective c) {Γ₀ : M → V}
    (hs : ContMDiff I 𝓘(ℝ, V) ∞ Γ₀) (p : M) :
    ContMDiffAt I' 𝓘(ℝ, V) ∞ (Γ₀ ∘ invFun c) (c p) := by
  obtain ⟨Φ, hpΦ, hΦ⟩ := hcl p
  have ht : c p ∈ Φ.target := Set.mem_of_eq_of_mem (hΦ hpΦ) (Φ.map_source hpΦ)
  refine ((hs _).comp (c p) (Φ.contMDiffOn_invFun.contMDiffAt
    (Φ.open_target.mem_nhds ht))).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds ht] with z hz
  refine congrArg Γ₀ (hci ?_)
  have hz' : c (Φ.invFun z) = z := (hΦ (Φ.map_target hz)).trans (Φ.right_inv hz)
  exact (invFun_eq ⟨_, hz'⟩).trans hz'.symm

/-- At the points moved from the levels the orientation of the bordism is that of the structure. -/
theorem exists_collar_pairing_pos (hf : IsBundleMap ComplexModel M f) {a b : ℝ}
    {N : BordismB.ClosedOrientedManifold 1} {ι : N.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)}
    {N₀ : BordismB.ClosedOrientedManifold 1} (W : BordismB N₀ N)
    {Γ : W.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)} {p : EuclideanHalfSpace 1 × N.carrier}
    (hΓc : Γ (W.outCollar p) = endMotion a b ι p)
    (hderiv : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (u : TangentSpace (𝓡 1) p.2),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar p (τ, u)) =
      id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
        (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u) +
      (τ 0 * levelSide a b ((ι p.2).2 0)) • ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)))
    (hpt : ∀ u : TangentSpace (𝓡 1) p.2,
      ∃ (hy : ((endMotion a b ι p).1, (endMotion a b ι p).2, ExtSimplex.vertex 0) ∈ M)
        (he : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
          verticalSpace M ((endMotion a b ι p).1, (endMotion a b ι p).2, ExtSimplex.vertex 0))
        (hu : mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι p.2 u ∈
          verticalSpace M ((endMotion a b ι p).1, (endMotion a b ι p).2, ExtSimplex.vertex 0)),
        ∀ bas : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) p.2),
          bas.orientation = N.orientation.toFun p.2 → ∀ i, bas i = u →
            levelSide a b ((ι p.2).2 0) * coordDot (complexJ (vec (f ⟨(_, _), hy, he⟩).snd))
              (vec (f ⟨(_, _), hy, hu⟩).snd) < 0)
    (bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) (W.outCollar p)))
    (hbas : bas.orientation = W.orientation.toFun (W.outCollar p)) (i j : Fin planeRank)
    (hi : i.1 = 0) (hj : j.1 = 1) :
    ∃ (hy : ((Γ (W.outCollar p)).1, (Γ (W.outCollar p)).2, ExtSimplex.vertex 0) ∈ M)
      (hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p) (bas i) ∈
        verticalSpace M ((Γ (W.outCollar p)).1, (Γ (W.outCollar p)).2, ExtSimplex.vertex 0))
      (hw : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p) (bas j) ∈
        verticalSpace M ((Γ (W.outCollar p)).1, (Γ (W.outCollar p)).2, ExtSimplex.vertex 0)),
      0 < coordDot (complexJ (vec (f ⟨(_, _), hy, hu⟩).snd))
        (vec (f ⟨(_, _), hy, hw⟩).snd) := by
  obtain ⟨line, L, hL⟩ := exists_linear_of_bundleMap hf
  have hdc : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar p) :=
    (W.isLocalDiffeomorph_outCollar p).bijective_mfderiv (by simp)
  obtain ⟨hy₀, he₀, -, -⟩ := hpt 0
  have hy : ((Γ (W.outCollar p)).1, (Γ (W.outCollar p)).2, ExtSimplex.vertex 0) ∈ M := by rwa [hΓc]
  have hvert : ∀ w, mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p) w ∈
      verticalSpace M ((Γ (W.outCollar p)).1, (Γ (W.outCollar p)).2, ExtSimplex.vertex 0) := by
    intro w
    obtain ⟨⟨τ, u⟩, rfl⟩ := (hdc).2 w
    obtain ⟨-, he, hu, -⟩ := hpt u
    erw [hderiv, hΓc]
    exact add_mem hu (Submodule.smul_mem _ _ he)
  refine ⟨hy, hvert _, hvert _, ?_⟩
  let pM : M := ⟨_, hy⟩
  let T : TangentSpace (𝓡∂ 2) (W.outCollar p) →ₗ[ℝ] (ℕ →₀ ℝ) := L pM ∘ₗ
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p)).toLinearMap.codRestrict _
      hvert
  let β : TangentSpace (𝓡∂ 2) (W.outCollar p) →ₗ[ℝ] TangentSpace (𝓡∂ 2) (W.outCollar p) →ₗ[ℝ] ℝ :=
    coordDot.compl₁₂ (complexJ ∘ₗ T) T
  have hβ : ∀ w, β w w = 0 := fun w => (coordDot_comm _ _).trans (coordDot_self_complexJ _)
  have hval : ∀ w, vec (f ⟨(pM.1,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p) w),
      hy, hvert w⟩).snd = T w := fun w => ((hL pM).2.2 ⟨_, hvert w⟩).2
  refine lt_of_lt_of_eq ?_ (congrArg₂ (fun s t => coordDot (complexJ s) t) (hval _) (hval _)).symm
  show 0 < β (bas i) (bas j)
  -- a negative frame on which the pairing is negative
  obtain ⟨bz, e₁, bN, k₀, hbz, hbN, he₁, hi', hj'⟩ := exists_collarFrame (W.reverses_outCollar p)
  refine skewPairing_pos finrank_euclideanSpace_fin β hβ bz bas ?_ hi hj ?_
  · rw [hbas, hbz]
    exact (neg_neg (W.orientation.toFun (W.outCollar p))).symm
  replace hi' := hi' i hi
  replace hj' := hj' j hj
  obtain ⟨hy', he', hu', hneg⟩ := hpt (bN k₀)
  have hTi : T (bz i) = levelSide a b ((ι p.2).2 0) • vec (f ⟨(_, _), hy', he'⟩).snd := by
    rw [← hval, hi']
    have e : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (W.outCollar p)
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar p (e₁, (0 : TangentSpace (𝓡 1) p.2))) =
        levelSide a b ((ι p.2).2 0) • ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) := by
      refine (hderiv e₁ 0).trans ?_
      rw [map_zero, he₁, one_mul]
      exact zero_add _
    let x' : M := ⟨_, hy'⟩
    have h1 := ((hL x').2.2 (levelSide a b ((ι p.2).2 0) • ⟨_, he'⟩)).2
    rw [map_smul, ← ((hL x').2.2 ⟨_, he'⟩).2] at h1
    refine Eq.trans ?_ h1
    refine congrArg (fun q => vec (f q).snd) (Subtype.ext (Prod.ext ?_ e))
    simp [pM, x', hΓc]
  have hTj : T (bz j) = vec (f ⟨(_, _), hy', hu'⟩).snd := by
    rw [← hval, hj']
    refine congrArg (fun q => vec (f q).snd) (Subtype.ext (Prod.ext ?_ ?_))
    · simp [pM, hΓc]
    · refine (hderiv 0 (bN k₀)).trans ?_
      simp
      rfl
  show coordDot (complexJ (T (bz i))) (T (bz j)) < 0
  rw [hTi, hTj, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact hneg bN hbN k₀ rfl

/-- **The germ at the boundary.** -/
theorem exists_endGerm (hf : IsBundleMap ComplexModel M f) (hG : bundleGraph f = endGraph A B m)
    {a b : ℝ} (hab : a < b) (hm : m = (a + b) / 2) {N : BordismB.ClosedOrientedManifold 1}
    {ι : N.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hι : ContMDiff (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ ι) (hιi : Injective ι)
    (hιd : ∀ x, Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x))
    (hιr : range ι = endLevels M a b)
    (hιo : ∀ x (u : TangentSpace (𝓡 1) x), ∃ (hy : ((ι x).1, (ι x).2, ExtSimplex.vertex 0) ∈ M)
        (he : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
          verticalSpace M ((ι x).1, (ι x).2, ExtSimplex.vertex 0))
        (hu : mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x u ∈
          verticalSpace M ((ι x).1, (ι x).2, ExtSimplex.vertex 0)),
        (id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
          (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x u)).2 0 = 0 ∧
        ∀ bas : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x),
          bas.orientation = N.orientation.toFun x → ∀ i, bas i = u →
            (a + b - 2 * (ι x).2 0) * coordDot (complexJ (vec (f ⟨(_, _), hy, he⟩).snd))
              (vec (f ⟨(_, _), hy, hu⟩).snd) < 0)
    {N₀ : BordismB.ClosedOrientedManifold 1} [IsEmpty N₀.carrier] (W : BordismB N₀ N) :
    ∃ (U : Set W.carrier) (Γ : W.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)),
      IsOpen U ∧ (𝓡∂ 2).boundary W.carrier ⊆ U ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ Γ U ∧ InjOn Γ U ∧
      (∀ z ∈ U, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z)) ∧
      (∀ z ∈ U, ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M ∧ (Γ z).2 0 ∈ Icc a b ∧
        (Γ z).2 0 ≠ m ∧ (z ∉ (𝓡∂ 2).boundary W.carrier → (Γ z).2 0 ∈ Ioo a b)) ∧
      (∀ z ∈ (𝓡∂ 2).boundary W.carrier, (Γ z).2 0 = a ∨ (Γ z).2 0 = b) ∧
      (∀ O, IsOpen O → (𝓡∂ 2).boundary W.carrier ⊆ O → ∃ ε > 0,
        ∀ y : (Fin r → ℝ) × (Fin 1 → ℝ), (y.1, y.2, ExtSimplex.vertex 0) ∈ M → y.2 0 ∈ Icc a b →
          (y.2 0 < a + ε ∨ b - ε < y.2 0) → ∃ z ∈ U ∩ O, Γ z = y) ∧
      ∀ z ∈ U, ∀ bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z),
        bas.orientation = W.orientation.toFun z → ∀ i j : Fin planeRank, i.1 = 0 → j.1 = 1 →
          ∃ (hy : ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M)
            (hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas i) ∈
              verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0))
            (hw : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas j) ∈
              verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0)),
            0 < coordDot (complexJ (vec (f ⟨(_, _), hy, hu⟩).snd))
              (vec (f ⟨(_, _), hy, hw⟩).snd) := by
  have hN : ∀ x, (ι x).2 0 = a ∨ (ι x).2 0 = b := fun x =>
    ((hιr ▸ mem_range_self x : ι x ∈ endLevels M a b)).2
  rcases isEmpty_or_nonempty N.carrier with hemp | hne
  · refine ⟨∅, fun _ => 0, isOpen_empty, ?_, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim, fun _ h => h.elim, fun z hz => ?_, fun O _ _ =>
        ⟨(b - a) / 2, by linarith, fun y hy hI hnear => ?_⟩, fun _ h => h.elim⟩
    · rw [W.boundary_eq]
      rintro z (⟨p, -, -⟩ | ⟨p, -, -⟩)
      · exact isEmptyElim p.2
      · exact isEmptyElim p.2
    · rw [W.boundary_eq] at hz
      rcases hz with ⟨p, -, -⟩ | ⟨p, -, -⟩
      · exact isEmptyElim p.2
      · exact isEmptyElim p.2
    · obtain ⟨-, x, -⟩ := exists_levelMotion_eq hG hab hm hιr le_rfl hy hI hnear
      exact isEmptyElim x
  set c := W.outCollar
  have hcl := W.isLocalDiffeomorph_outCollar
  have hci : Injective c := W.injective_outCollar
  set δ : ℝ := (b - a) / 2 with hδ
  set P : Set (EuclideanHalfSpace 1 × N.carrier) := {p | halfLineCoord p.1 < δ}
  have hPo : IsOpen P :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  set Γ₀ := endMotion a b ι
  have hDval := fun p τ (u : TangentSpace (𝓡 1) (p : EuclideanHalfSpace 1 × N.carrier).2) =>
    mfderiv_endMotion (a := a) (b := b) hι p τ (u := u) (hιo p.2 u).2.2.2.1
  -- the open set and the map
  set U : Set W.carrier := c '' P
  set Γ : W.carrier → (Fin r → ℝ) × (Fin 1 → ℝ) := Γ₀ ∘ invFun c
  have hΓc : ∀ p, Γ (c p) = Γ₀ p := fun p => congrArg Γ₀ (leftInverse_invFun hci p)
  have hΓs : ∀ p, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ Γ (c p) :=
    contMDiffAt_comp_invFun hcl hci ((contDiff_levelMotion r a b).contMDiff.comp
      ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space (hι.comp contMDiff_snd)))
  have hbd : (𝓡∂ 2).boundary W.carrier = c '' {p | p.1.1 0 = 0} := by
    rw [W.boundary_eq]
    refine union_eq_right.2 ?_
    rintro _ ⟨p, -, -⟩
    exact isEmptyElim p.2
  have hdc : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p) := fun p =>
    (hcl p).bijective_mfderiv (by simp)
  have hchain : ∀ p v, mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ (c p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c p v) =
        mfderiv ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ₀ p v := by
    intro p v
    have h := mfderiv_comp p ((hΓs p).mdifferentiableAt (by simp))
      ((hcl p).mdifferentiableAt (by simp))
    rw [show Γ ∘ c = Γ₀ from funext hΓc] at h
    exact (DFunLike.congr_fun h v).symm
  refine ⟨U, Γ, hcl.isLocalHomeomorph.isOpenMap P hPo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbd]
    exact image_mono fun p hp => show p.1.1 0 < δ by rw [show p.1.1 0 = 0 from hp, hδ]; linarith
  · rintro _ ⟨p, -, rfl⟩
    exact (hΓs p).contMDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [hΓc, hΓc] at h
    exact congrArg c (injOn_endMotion hab hιi hN hp hq h)
  · rintro _ ⟨p, hp, rfl⟩
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨⟨τ, u⟩, rfl⟩ := (hdc p).2 w
    erw [hchain, hDval] at hw
    obtain ⟨hτ, hu⟩ := eq_zero_of_mfderiv_endMotion hab (hN p.2) (hιd p.2)
      (hιo p.2 u).2.2.2.1 hw
    rw [hu, hτ]
    exact map_zero _
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hy, -, -, -⟩ := exists_endMotion_pairing hG hab hm hιo (hN p.2) hp 0
    obtain ⟨hI, hne', hin⟩ := endMotion_time_mem hab hm (hN p.2) hp
    rw [hΓc]
    exact ⟨hy, hI, hne', fun hz => hin fun h => hz (hbd ▸ ⟨p, h, rfl⟩)⟩
  · rw [hbd]
    rintro _ ⟨p, hp, rfl⟩
    rw [hΓc, endMotion_time, show halfLineCoord p.1 = 0 from hp, zero_mul, add_zero]
    exact hN p.2
  · intro O hO hbO
    obtain ⟨ε, hε, hεO⟩ := exists_halfLine_tube (hO.preimage hcl.isLocalHomeomorph.continuous)
      fun x => hbO (hbd ▸ ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
    refine ⟨min ε δ, lt_min hε (by rw [hδ]; linarith), fun y hy hI hnear => ?_⟩
    obtain ⟨s, x, hs, hlt, hxy⟩ :=
      exists_levelMotion_eq hG hab hm hιr (min_le_right ε δ) hy hI hnear
    refine ⟨c (halfLineMk s, x), ⟨⟨_, ?_, rfl⟩, hεO s x hs (hlt.trans_le (min_le_left _ _))⟩, ?_⟩
    · show halfLineCoord (halfLineMk s) < δ
      rw [halfLineCoord_mk_of_nonneg hs]
      exact hlt.trans_le (min_le_right _ _)
    · rw [hΓc, ← hxy]
      simp [Γ₀, endMotion, halfLineCoord_mk_of_nonneg hs]
  · rintro _ ⟨p, hp, rfl⟩
    exact exists_collar_pairing_pos hf W (hΓc p)
      (fun τ u => (hchain p (τ, u)).trans (hDval p τ u))
      (exists_endMotion_pairing hG hab hm hιo (hN p.2) hp)

end StableMappingClass.HomSpaces
