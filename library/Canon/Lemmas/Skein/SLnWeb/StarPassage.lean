/-
A half-edge of a star at a wall that passes the others.
-/
import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Lemmas.Skein.SLnWeb.LiftedStar
import Canon.Lemmas.Skein.SLnWeb.LooseUnion
import Canon.Lemmas.Skein.SLnWeb.OrderedWeb

/-!
# A half-edge of a star at a wall that passes the others

A star at a wall is a vertex whose edges go straight to the wall.  If webs may pass through webs
with half-edges in equal directions, then the last half-edge can pass the others, those that end
lower from above and those that end higher from below.  Then it is the first one, all the others are
one place further on, and the cyclic order of the half-edges is the same as before.

## Main results

* `Skein.WallTangle.exists_isotopic_univ_plug_star`: the two stars, next to any other web, are
  isotopic through webs with cyclic orders as data.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}
  {ψ : EuclideanHalfSpace 2 → S}

/-! ### The half-edges at the vertex -/

/-- The point of a star and the framing there, in terms of the time from the vertex. -/
theorem liftedEdge_apply (b : Bool) (D h : Fin n → ℝ) (w : ℝ) (a : Fin n) (t : ℝ) :
    liftedEdge ψ b D h w a t = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map ψ id) ⟨modelPoint (liftedCurve D h w a (depth b t)),
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :=
  rfl

/-- The vertex of a star. -/
theorem liftedCurve_zero (D h : Fin n → ℝ) (w : ℝ) (a : Fin n) :
    liftedCurve D h w a 0 = (!₂[1, 0], 0) := by
  simp [liftedCurve, rayCurve, fan_zero, spreadProfile_zero]

/-- The edges of a star have the same framing at the vertex. -/
theorem endFrame_liftedEdge (b : Bool) (D h : Fin n → ℝ) (w : ℝ) (a : Fin n) :
    endFrame (liftedEdge ψ b D h w) (a, b) = tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id) ⟨modelPoint (!₂[1, 0], 0),
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ := by
  show liftedEdge ψ b D h w a (endTime b) = _
  rw [liftedEdge_apply, depth_endTime, liftedCurve_zero]

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {b : Bool}
  {D h : Fin n → ℝ} {w : ℝ}

/-- Two ends of edges of a star are equal only at the vertex. -/
theorem endFrame_liftedEdge_eq_iff (hψ : IsOrientedHalfDisc o ψ)
    (hl : IsLooseWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (liftedEdge ψ b D h w)) (x y : Fin n × Bool) :
    (endFrame (liftedEdge ψ b D h w) x).proj = (endFrame (liftedEdge ψ b D h w) y).proj ↔
      x = y ∨ x.2 = b ∧ y.2 = b := by
  have hwall : ∀ x : Fin n × Bool, (endFrame (liftedEdge ψ b D h w) x).proj.1 ∈
      (𝓡∂ 2).interior S → x.2 = b := fun x hx => by
    by_contra hb
    have h1 : depth b (endTime x.2) = 1 := by
      rw [Bool.eq_not_of_ne hb]
      cases b <;> simp [depth, endTime]
    have h2 : (Prod.map ψ (id : ℝ → ℝ)
        (modelPoint (liftedCurve D h w x.1 (depth b (endTime x.2))))).1 ∈ (𝓡∂ 2).boundary S := by
      rw [h1, wallChart_mem_boundary_iff hψ (by simp [liftedCurve, rayCurve])]
      simp [liftedCurve, rayCurve]
    rw [← (𝓡∂ 2).compl_interior] at h2
    exact h2 hx
  constructor
  · intro hxy
    refine or_iff_not_imp_left.2 fun hn => ⟨hwall x ?_, hwall y ?_⟩
    exacts [hl.mem_interior hxy.symm (Ne.symm hn), hl.mem_interior hxy hn]
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · obtain ⟨a, i⟩ := x
      obtain ⟨a', i'⟩ := y
      obtain rfl : i = b := hx
      obtain rfl : i' = i := hy
      rw [endFrame_liftedEdge, endFrame_liftedEdge]

/-- The velocities at the vertex of a star that is level there. -/
theorem endVelocity_liftedEdge (hψ : IsOrientedHalfDisc o ψ) (b : Bool) (hD : ∀ a, |D a| ≤ 1)
    (hh : ∀ a, |h a| ≤ 1) (a : Fin n) : endVelocity (liftedEdge ψ b D h 0) (a, b) =
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id)
        (modelPoint (!₂[1, 0], 0)) (bandSign b • ((!₂[-1, D a * 2], 0) : ModelVec)) :
          EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hF := isFan_liftedCurve hD hh ⟨le_rfl, zero_le_one⟩ a
  have hT := hF.isTangle (side := Fin.elim0) (line := Fin.elim0) (b := b) (sA := id) (sB := id)
  refine (curveVelocity_tangentMap
    ((contMDiff_wallChart hψ ⟨contDiff_id, fun x => by simp⟩).mdifferentiableAt (by simp))
    (((hT.isFramedCurve (.inr 0)).1 _ (endTime_mem b)).mdifferentiableWithinAt (by simp))
    (uniqueMDiffOn_Icc one_pos _ (endTime_mem b))).trans ?_
  have hp : ((bandTangle b (fun _ : Fin 1 => liftedCurve D h 0 a) id id).curve (.inr 0)
      (endTime b)).proj = modelPoint (!₂[1, 0], 0) := by
    show modelPoint (liftedCurve D h 0 a (depth b (endTime b))) = _
    rw [depth_endTime, liftedCurve_zero]
  have h0 : (fun u => h a * (spreadProfile u + 0 * u)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    rw [spreadProfile, smoothTransition.zero_of_nonpos (by linarith)]
    ring
  rw [hT.curveVelocity_endTime (.inr 0, b), endVelocity_band hF.deriv, hp, deriv_fan_mul,
    h0.deriv_eq, deriv_const]

/-- The half-edges of a star that is level at the vertex leave in the order of their directions. -/
theorem exists_isLeftOf_iff (hψ : IsOrientedHalfDisc o ψ) (b : Bool) : ∃ κ : ℝ,
    ∀ D h : Fin n → ℝ, (∀ a, |D a| ≤ 1) → (∀ a, |h a| ≤ 1) → ∀ a a',
      (IsLeftOf o (liftedEdge ψ b D h 0) (a', b) (a, b) ↔ 0 < κ * (D a' - D a)) := by
  let L : ModelVec →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id) (modelPoint (!₂[1, 0], 0))
  let P : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id) ⟨modelPoint (!₂[1, 0], 0),
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩
  have hP : P.2 ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd (injective_mfderiv_wallChart hψ
    ⟨contDiff_id, fun x => by simp⟩ (modelPoint (!₂[1, 0], 0))
      (a₁ := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) (a₂ := 0) (by rw [map_zero]; exact h0)))
  obtain ⟨V, hV⟩ := (thickenedOrientation o).exists_isView (P := P) (by simp) hP
  let V' : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℂ := V
  let M : ModelVec →L[ℝ] ℂ := V'.comp L
  refine ⟨(conj (M (!₂[-1, 0], 0)) * M (!₂[0, 2], 0)).im, fun D h hD hh a a' => ?_⟩
  have hM : ∀ a, M (bandSign b • ((!₂[-1, D a * 2], 0) : ModelVec)) =
      bandSign b * (M (!₂[-1, 0], 0) + D a * M (!₂[0, 2], 0)) := fun a => by
    have h1 : ((!₂[-1, D a * 2], 0) : ModelVec) = (!₂[-1, 0], 0) + D a • (!₂[0, 2], 0) := by
      ext i
      · fin_cases i <;> simp
      · simp
    rw [h1, map_smul, map_add, map_smul, Complex.real_smul, Complex.real_smul]
  have h1 : IsLeftOf o (liftedEdge ψ b D h 0) (a', b) (a, b) ↔
      (thickenedOrientation o).IsPositiveBasis (x := P.proj)
        ![L (bandSign b • (!₂[-1, D a * 2], 0)), L (bandSign b • (!₂[-1, D a' * 2], 0)), P.2] := by
    unfold IsLeftOf endFraming
    rw [endFrame_liftedEdge, endVelocity_liftedEdge hψ b hD hh, endVelocity_liftedEdge hψ b hD hh]
    exact Iff.rfl
  refine (h1.trans (hV.isPositiveBasis_iff _ _)).trans ?_
  show 0 < (conj (M (bandSign b • (!₂[-1, D a * 2], 0))) *
    M (bandSign b • (!₂[-1, D a' * 2], 0))).im ↔ _
  rw [hM, hM]
  generalize M (!₂[-1, 0], 0) = α
  generalize M (!₂[0, 2], 0) = β
  have h2 : (conj ((bandSign b : ℂ) * (α + D a * β)) * (bandSign b * (α + D a' * β))).im =
      bandSign b * bandSign b * ((conj α * β).im * (D a' - D a)) := by
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hb : bandSign b * bandSign b = 1 := by cases b <;> norm_num [bandSign]
  rw [h2, hb, one_mul]

/-! ### The places moved on -/

/-- The positions of the strands, reversed, lie between `-1` and `1`. -/
theorem abs_neg_strandPos_le (a : Fin n) : |-strandPos n a| ≤ 1 := by
  rw [abs_neg]
  exact (abs_strandPos_lt_one a).le

/-- Three half-edges of a star keep their cyclic order when all half-edges are moved on by one
place. -/
theorem leaveInOrder_rotate (hψ : IsOrientedHalfDisc o ψ) (hh : ∀ a, |h a| ≤ 1) {x y z : Fin n}
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hl : LeaveInOrder o (liftedEdge ψ b (fun a => -strandPos n a) h 0) (x, b) (y, b) (z, b)) :
    LeaveInOrder o (liftedEdge ψ b (fun a => -strandPos n (finRotate n a)) h 0)
      (x, b) (y, b) (z, b) := by
  obtain ⟨κ, hκ⟩ := exists_isLeftOf_iff (n := n) hψ b
  have hκ' := hκ (fun a => -strandPos n (finRotate n a)) h (fun _ => abs_neg_strandPos_le _) hh
  have hlt : ∀ i j : Fin n, 0 < κ * (-strandPos n j - -strandPos n i) ↔
      0 < κ ∧ (j : ℕ) < i ∨ κ < 0 ∧ (i : ℕ) < j := fun i j => by
    have hmono : StrictMono (strandPos n) := fun _ _ => strandPos_lt
    rw [mul_pos_iff, neg_sub_neg, sub_pos, sub_neg, hmono.lt_iff_lt, hmono.lt_iff_lt]
    rfl
  simp only [LeaveInOrder, hκ _ h abs_neg_strandPos_le hh, hlt] at hl
  simp only [LeaveInOrder, hκ', hlt]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.pos; omega⟩
  have hv : ∀ i : Fin (m + 1), (i : ℕ) = m ∧ (finRotate (m + 1) i : ℕ) = 0 ∨
      (i : ℕ) < m ∧ (finRotate (m + 1) i : ℕ) = i + 1 := fun i => by
    have h1 := coe_finRotate i
    by_cases h2 : i = Fin.last m
    · rw [if_pos h2] at h1
      exact .inl ⟨by rw [h2]; rfl, h1⟩
    · rw [if_neg h2] at h1
      exact .inr ⟨Fin.val_lt_last h2, h1⟩
  have hx := hv x
  have hy := hv y
  have hz := hv z
  rw [Ne, Fin.ext_iff] at hxy hyz hzx
  rcases lt_trichotomy κ 0 with hκ0 | hκ0 | hκ0
  · simp only [hκ0, hκ0.not_gt, false_and, true_and, false_or] at hl ⊢
    omega
  · simp only [hκ0, lt_irrefl, false_and, or_self] at hl
  · simp only [hκ0, hκ0.not_gt, false_and, true_and, or_false] at hl ⊢
    omega

/-! ### A star next to a web -/

variable {nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The points of a star lie in the box of its chart. -/
theorem liftedCurve_mem_box (hD : ∀ a, |D a| ≤ 1) (hh : ∀ a, |h a| ≤ 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (b : Bool) (a : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    liftedCurve D h w a (depth b t) ∈ box :=
  (isFan_liftedCurve hD hh hw a).mem_box 0 _ (depth_mem ht)

/-- The points of a star are not on a web that avoids its box. -/
theorem liftedEdge_notMem (hB : IsBase o ψ id n c e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0
    Fin.elim0) (hD : ∀ a, |D a| ≤ 1) (hh : ∀ a, |h a| ≤ 1) (hw : w ∈ Icc (0 : ℝ) 1) (b : Bool)
    (a : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (liftedEdge ψ b D h w a t).proj ∉ Sigma.fst '' webFrames c e := by
  have hx := liftedCurve_mem_box hD hh hw b a ht
  rw [SLnCut.mem_fst_webFrames_iff]
  rintro (⟨i, t', he⟩ | ⟨j, t', ht', he⟩)
  · exact hB.circle_notMem_box i t' _ hx he
  · obtain ⟨i, -⟩ := hB.edge_mem_box j t' ht' _ hx he
    exact i.elim0

/-- **A star next to a web that avoids its box is a loose web.** -/
theorem isLooseWebParam_append (hB : IsBase o ψ id n c e (Fin.elim0 : Fin 0 → Fin nE × Bool)
    Fin.elim0 Fin.elim0) (hD : ∀ a, |D a| ≤ 1) (hh : ∀ a, |h a| ≤ 1) (hinj : Function.Injective h)
    (hw : w ∈ Icc (0 : ℝ) 1) (hsep : 0 < w ∨ Function.Injective D) :
    IsLooseWebParam n c (Fin.append e (liftedEdge ψ b D h w)) := by
  have h1 := (isWebParam_iff_isLooseWebParam.1 hB.param).1.append_of_disjoint
    (isLooseWebParam_liftedEdge (b := b) hB.halfDisc hD hh hinj hw hsep)
    (disjoint_right.2 fun p hp => ?_) fun x y hx hy hxy he => ?_
  · rwa [Fin.append_elim0] at h1
  · obtain ⟨i, -⟩ | ⟨a, t, ht, rfl⟩ := SLnCut.mem_fst_webFrames_iff.1 hp
    · exact i.elim0
    · exact liftedEdge_notMem hB hD hh hw b a ht
  · have h2 := liftedCurve_mem_box hD hh hw b y.1 (endTime_mem y.2)
    refine hB.height_notMem x (fun i => i.elim0) hx (hxy.trans (connectedComponentIn_wallChart
      hB.halfDisc ((wallChart_mem_boundary_iff hB.halfDisc h2.1).1 hy)))
        ⟨_, abs_le.1 h2.2.2, he.symm⟩

/-- Two ends of a web and a star next to it are equal only if both belong to the web or both belong
to the star. -/
theorem endFrame_append_eq_iff (hB : IsBase o ψ id n c e (Fin.elim0 : Fin 0 → Fin nE × Bool)
    Fin.elim0 Fin.elim0) (hD : ∀ a, |D a| ≤ 1) (hh : ∀ a, |h a| ≤ 1) (hinj : Function.Injective h)
    (hw : w ∈ Icc (0 : ℝ) 1) (hsep : 0 < w ∨ Function.Injective D) {x y : Fin (nE + n) × Bool} :
    (endFrame (Fin.append e (liftedEdge ψ b D h w)) x).proj =
        (endFrame (Fin.append e (liftedEdge ψ b D h w)) y).proj ↔
      (∃ x' y' : Fin nE × Bool, x = (Fin.castAdd n x'.1, x'.2) ∧ y = (Fin.castAdd n y'.1, y'.2) ∧
          (endFrame e x').proj = (endFrame e y').proj) ∨
        ∃ x' y' : Fin n × Bool, x = (Fin.natAdd nE x'.1, x'.2) ∧ y = (Fin.natAdd nE y'.1, y'.2) ∧
          (x' = y' ∨ x'.2 = b ∧ y'.2 = b) := by
  have hstar := endFrame_liftedEdge_eq_iff hB.halfDisc
    (isLooseWebParam_liftedEdge (b := b) hB.halfDisc hD hh hinj hw hsep)
  constructor
  · have hne : ∀ j a (i i' : Bool), (e j (endTime i)).proj ≠
        (liftedEdge ψ b D h w a (endTime i')).proj := fun j a i i' he =>
      liftedEdge_notMem hB hD hh hw b a (endTime_mem i')
        (he ▸ edge_proj_mem c e j (endTime_mem i))
    obtain ⟨j, i⟩ := x
    obtain ⟨j', i'⟩ := y
    induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [endFrame, Fin.append_left]
        exact fun he => .inl ⟨(j, i), (j', i'), rfl, rfl, he⟩
      | right a' =>
        simp only [endFrame, Fin.append_left, Fin.append_right]
        exact fun he => absurd he (hne _ _ _ _)
    | right a =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [endFrame, Fin.append_left, Fin.append_right]
        exact fun he => absurd he (hne _ _ _ _).symm
      | right a' =>
        simp only [endFrame, Fin.append_right]
        exact fun he => .inr ⟨(a, i), (a', i'), rfl, rfl, (hstar _ _).1 he⟩
  · rintro (⟨x', y', rfl, rfl, he⟩ | ⟨x', y', rfl, rfl, he⟩)
    · simpa only [endFrame, Fin.append_left] using he
    · simpa only [endFrame, Fin.append_right] using (hstar x' y').2 he

/-- **The half-edges of a web and a star next to it keep their counterclockwise order when those of
the star are moved on by one place.** -/
theorem isCounterclockwise_append_rotate (hB : IsBase o ψ id n c e
    (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 Fin.elim0) (hh : ∀ a, |h a| ≤ 1)
    (hinj : Function.Injective h) {τ : Equiv.Perm (Fin (nE + n) × Bool)}
    (hw : IsWebParam n c (Fin.append e (liftedEdge ψ b (fun a => -strandPos n a) h 0)))
    (hw' : IsWebParam n c
      (Fin.append e (liftedEdge ψ b (fun a => -strandPos n (finRotate n a)) h 0)))
    (hτ : IsCounterclockwise o (Fin.append e (liftedEdge ψ b (fun a => -strandPos n a) h 0)) τ) :
    IsCounterclockwise o
      (Fin.append e (liftedEdge ψ b (fun a => -strandPos n (finRotate n a)) h 0)) τ := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hD : Function.Injective fun a => -strandPos n a :=
    neg_injective.comp (strandPos_injective n)
  have hm := fun x y => endFrame_append_eq_iff (b := b) (x := x) (y := y) hB abs_neg_strandPos_le hh
    hinj ⟨le_rfl, zero_le_one⟩ (.inr hD)
  have hm' := fun x y => endFrame_append_eq_iff (b := b) (x := x) (y := y) hB
    (D := fun a => -strandPos n (finRotate n a)) (fun _ => abs_neg_strandPos_le _) hh
    hinj ⟨le_rfl, zero_le_one⟩ (.inr (hD.comp (finRotate n).injective))
  have hτ' : IsCyclicOrder (Fin.append e
      (liftedEdge ψ b (fun a => -strandPos n (finRotate n a)) h 0)) τ :=
    fun x y => (hτ.1 x y).trans ((hm x y).trans (hm' x y).symm)
  refine (hw'.isCounterclockwise_iff hE hτ').2 fun x y hxy hyx hyτ => ?_
  have h1 := (hm' y x).1 hxy
  have h2 := hτ'.apply_ne hxy hyx
  have h3 := (hm' (τ x) x).1 (hτ'.endFrame_apply x)
  have h4 := (hw.isCounterclockwise_iff hE hτ.1).1 hτ x y ((hm y x).2 h1) hyx hyτ
  generalize τ x = z at h2 h3 h4 hyτ ⊢
  have hne : ∀ (j : Fin nE) (a : Fin n) (i i' : Bool),
      (Fin.castAdd n j, i) ≠ (Fin.natAdd nE a, i') :=
    fun j a i i' he => by
      have h5 : (j : ℕ) = nE + a := congrArg (fun x : Fin (nE + n) × Bool => (x.1 : ℕ)) he
      omega
  rcases h1 with ⟨y', x', rfl, rfl, -⟩ | ⟨⟨a', i'⟩, ⟨a, i⟩, rfl, rfl, h1⟩
  · obtain ⟨z', -, rfl, -, -⟩ | ⟨z', x'', -, hx, -⟩ := h3
    · have hl : ∀ g : Fin n → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
          LeaveInOrder o (Fin.append e g) (Fin.castAdd n x'.1, x'.2) (Fin.castAdd n z'.1, z'.2)
            (Fin.castAdd n y'.1, y'.2) ↔ LeaveInOrder o e x' z' y' := fun g => by
        nth_rw 2 [← show Fin.append e g ∘ Fin.castAdd n = e from funext (Fin.append_left e g)]
        rfl
      exact (hl _).2 ((hl _).1 h4)
    · exact absurd hx (hne _ _ _ _)
  · obtain ⟨z', x'', -, hx, -⟩ | ⟨⟨a'', i''⟩, ⟨a₁, i₁⟩, rfl, hx, h3⟩ := h3
    · exact absurd hx.symm (hne _ _ _ _)
    obtain ⟨rfl, rfl⟩ : a = a₁ ∧ i = i₁ := by simpa using hx
    obtain ⟨rfl, rfl⟩ : i' = b ∧ i = i' := by
      have h5 := h1.resolve_left fun h5 => hyx (by rw [h5])
      exact ⟨h5.1, h5.2.trans h5.1.symm⟩
    obtain rfl : i'' = i :=
      (h3.resolve_left fun h5 => h2 (by rw [h5])).1
    have hr : ∀ g : Fin n → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ),
        LeaveInOrder o (Fin.append e g) (Fin.natAdd nE a, i'') (Fin.natAdd nE a'', i'')
          (Fin.natAdd nE a', i'') ↔ LeaveInOrder o g (a, i'') (a'', i'') (a', i'') := fun g => by
      nth_rw 2 [← show Fin.append e g ∘ Fin.natAdd nE = g from funext (Fin.append_right e g)]
      rfl
    exact (hr _).2 (leaveInOrder_rotate hB.halfDisc hh (fun h5 => h2 (by rw [h5]))
      (fun h5 => hyτ (by rw [h5])) (fun h5 => hyx (by rw [h5])) ((hr _).1 h4))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Edges that are named anew are the edges of the same web. -/
theorem web_comp_surjective {N M : ℕ} {f : Fin M → Fin N} (hf : Function.Surjective f)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin N → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin N → Bool → Fin n) :
    webFrames c (e ∘ f) = webFrames c e ∧ webVertices (e ∘ f) = webVertices e ∧
      webStates (e ∘ f) (s ∘ f) = webStates e s := by
  refine ⟨congrArg (_ ∪ ·) (hf.iUnion_comp fun j => framedPoints (e j) (Icc 0 1)), ?_, ?_⟩
  · refine Set.ext fun p => and_congr_right fun _ => ⟨fun ⟨x, hx⟩ => ⟨(f x.1, x.2), hx⟩, ?_⟩
    rintro ⟨⟨j, i⟩, hx⟩
    obtain ⟨a, rfl⟩ := hf j
    exact ⟨(a, i), hx⟩
  · refine funext fun k => Set.ext fun p => and_congr_right fun _ =>
      ⟨fun ⟨x, hx⟩ => ⟨(f x.1, x.2), hx⟩, ?_⟩
    rintro ⟨⟨j, i⟩, hx⟩
    obtain ⟨a, rfl⟩ := hf j
    exact ⟨(a, i), hx⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The edges of a spread star next to a web. -/
theorem plugEdge_spreadStar (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (b : Bool) (h : Fin n → ℝ) (st : Fin n → Fin n) :
    plugEdge ψ id e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 (spreadStar n b h st) =
      Fin.append e (liftedEdge ψ b (fun a => -strandPos n a) h 0) := by
  have hc : liftedCurve (fun a => -strandPos n a) h 0 = spreadCurve n h := by
    funext a u
    simp [liftedCurve, spreadCurve, rayCurve]
  have he : windowEdge ψ id e (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0
      (spreadStar n b h st) = e := by
    funext j t
    simp [windowEdge]
  rw [plugEdge, he]
  congr 1
  funext a
  rw [liftedEdge, hc]
  rfl

/-- The states of a spread star next to a web. -/
theorem plugState_spreadStar (s : Fin nE → Bool → Fin n) (b : Bool) (h : Fin n → ℝ)
    (st : Fin n → Fin n) :
    plugState s (Fin.elim0 : Fin 0 → Fin nE × Bool) (spreadStar n b h st) =
      Fin.append s fun a _ => st a := by
  refine congrArg₂ Fin.append (funext fun j => funext fun i => ?_)
    (funext fun a => funext fun i => ?_)
  · simp
  · simp [spreadStar, bandTangle, vertical]

/-- **A half-edge of a star can pass all the others** in an isotopy through webs with cyclic orders
as data, next to any web that avoids the box of the star.  The star whose edges end at the heights
`h` with the states `st` is isotopic to the one whose edges, with the same ends on the wall, leave
the vertex one place further on. -/
theorem exists_isotopic_univ_plug_star (hB : IsBase o ψ id n c e
    (Fin.elim0 : Fin 0 → Fin nE × Bool) Fin.elim0 Fin.elim0) (s : Fin nE → Bool → Fin n) (b : Bool)
    (hh : ∀ a, |h a| ≤ 1) (hinj : Function.Injective h) (st : Fin n → Fin n) :
    ∃ P P' : {P : OrderedWeb (𝓡∂ 2) S n // P.IsCounterclockwise o}, P.1.Isotopic univ P'.1 ∧
      OrderedWeb.toFramedWeb P = hB.plug s
        (isTangle_spreadStar (b := b) (fun a => (hh a).trans (by norm_num)) hinj st) ∧
      OrderedWeb.toFramedWeb P' = hB.plug s
        (isTangle_spreadStar (b := b) (fun a => (hh ((finRotate n).symm a)).trans (by norm_num))
          (hinj.comp (finRotate n).symm.injective) (st ∘ (finRotate n).symm)) := by
  let D₀ : Fin n → ℝ := fun a => -strandPos n a
  let D₁ : Fin n → ℝ := fun a => -strandPos n (finRotate n a)
  have hD₀ : Function.Injective D₀ := neg_injective.comp (strandPos_injective n)
  have hD₁ : Function.Injective D₁ := hD₀.comp (finRotate n).injective
  let F (r : ℝ) := Fin.append e
    (liftedEdge ψ b (fun a => (1 - r) * D₀ a + r * D₁ a) h (r * (1 - r)))
  have hF₀ : F 0 = Fin.append e (liftedEdge ψ b D₀ h 0) := by simp [F]
  have hF₁ : F 1 = Fin.append e (liftedEdge ψ b D₁ h 0) := by simp [F]
  have hD : ∀ r ∈ Icc (0 : ℝ) 1, ∀ a, |(1 - r) * D₀ a + r * D₁ a| ≤ 1 := fun r hr a =>
    abs_interp_le (abs_neg_strandPos_le a) (abs_neg_strandPos_le _) hr
  have hw : ∀ r ∈ Icc (0 : ℝ) 1, r * (1 - r) ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨mul_nonneg hr.1 (by linarith [hr.2]), by nlinarith [hr.1, hr.2]⟩
  have hsep : ∀ r ∈ Icc (0 : ℝ) 1,
      0 < r * (1 - r) ∨ Function.Injective fun a => (1 - r) * D₀ a + r * D₁ a := fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h0
    · exact .inr (by simpa using hD₀)
    rcases hr.2.eq_or_lt with rfl | h1
    · exact .inr (by simpa using hD₁)
    · exact .inl (mul_pos h0 (sub_pos.2 h1))
  have hl : ∀ r ∈ Icc (0 : ℝ) 1, IsLooseWebParam n c (F r) := fun r hr =>
    isLooseWebParam_append hB (hD r hr) hh hinj (hw r hr) (hsep r hr)
  have hT := isTangle_spreadStar (side := fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2)
    (line := Fin.elim0) (b := b) (fun a => (hh a).trans (by norm_num)) hinj st
  have hT' := isTangle_spreadStar (side := fun i => ((Fin.elim0 : Fin 0 → Fin nE × Bool) i).2)
    (line := Fin.elim0) (b := b) (fun a => (hh ((finRotate n).symm a)).trans (by norm_num))
    (hinj.comp (finRotate n).symm.injective) (st ∘ (finRotate n).symm)
  have hW := hB.isWebParam_plug hT
  have hW' := hB.isWebParam_plug hT'
  rw [plugEdge_spreadStar, ← hF₀] at hW
  rw [plugEdge_spreadStar] at hW'
  -- the second star is the first one with its half-edges moved on
  let f : Fin (nE + n) → Fin (nE + n) := Fin.append (Fin.castAdd n) (Fin.natAdd nE ∘ finRotate n)
  have hf : Function.Surjective f := fun j => by
    induction j using Fin.addCases with
    | left j => exact ⟨Fin.castAdd n j, Fin.append_left _ _ j⟩
    | right a =>
      exact ⟨Fin.natAdd nE ((finRotate n).symm a), by
        simp only [f, Fin.append_right, Function.comp_apply, Equiv.apply_symm_apply]⟩
  have hFf : F 1 = Fin.append e (liftedEdge ψ b D₀ (h ∘ (finRotate n).symm) 0) ∘ f := by
    rw [hF₁]
    funext j
    induction j using Fin.addCases with
    | left j => simp [f]
    | right a =>
      have h1 : liftedCurve D₁ h 0 a =
          liftedCurve D₀ (h ∘ (finRotate n).symm) 0 (finRotate n a) := by
        simp only [liftedCurve, D₀, D₁, Function.comp_apply, Equiv.symm_apply_apply]
      funext t
      simp only [f, Function.comp_apply, Fin.append_right]
      rw [liftedEdge_apply, liftedEdge_apply, h1]
  have hsf : Fin.append s (fun a _ => st a) =
      Fin.append s (fun a _ => (st ∘ (finRotate n).symm) a) ∘ f := by
    funext j
    induction j using Fin.addCases with
    | left j => simp [f]
    | right a => simp only [f, Function.comp_apply, Fin.append_right, Equiv.symm_apply_apply]
  obtain ⟨r1, r2, r3⟩ := web_comp_surjective hf c
    (Fin.append e (liftedEdge ψ b D₀ (h ∘ (finRotate n).symm) 0))
    (Fin.append s fun a _ => (st ∘ (finRotate n).symm) a)
  rw [← hFf] at r1 r2 r3
  rw [← hsf] at r3
  have hw₁ : IsWebParam n c (F 1) :=
    (hl 1 ⟨zero_le_one, le_rfl⟩).isWebParam_of_frames_eq hW' r1 r2
  obtain ⟨τ, hτ⟩ := hW.exists_isCounterclockwise finrank_euclideanSpace_fin o
  have hτ₁ : IsCounterclockwise o (F 1) τ := by
    rw [hF₁]
    exact isCounterclockwise_append_rotate hB hh hinj (hF₀ ▸ hW) (hF₁ ▸ hw₁) (hF₀ ▸ hτ)
  obtain ⟨P, hP, hP₀⟩ := OrderedWeb.exists_toFramedWeb_eq (W := hB.plug s hT) hW hτ
    (congrArg (webFrames c) ((plugEdge_spreadStar e b h st).trans hF₀.symm))
    (congrArg webVertices ((plugEdge_spreadStar e b h st).trans hF₀.symm))
    (congrArg₂ webStates ((plugEdge_spreadStar e b h st).trans hF₀.symm)
      (plugState_spreadStar s b h st))
  obtain ⟨P', hP', hP₁⟩ := OrderedWeb.exists_toFramedWeb_eq (W := hB.plug s hT')
    (s := Fin.append s fun a _ => st a) hw₁ hτ₁
    ((congrArg (webFrames c) (plugEdge_spreadStar e b _ _)).trans r1.symm)
    ((congrArg webVertices (plugEdge_spreadStar e b _ _)).trans r2.symm)
    ((congrArg₂ webStates (plugEdge_spreadStar e b _ _) (plugState_spreadStar s b _ _)).trans
      r3.symm)
  refine ⟨P, P', .rel _ _ ⟨nC, nE + n, fun _ => c, F, Fin.append s fun a _ => st a, τ,
    fun i => ?_, fun j => ?_, fun u hu => ?_, hP₀, hP₁⟩, hP, hP'⟩
  · have h1 := (hB.param.1 i).1
    exact ⟨(contMDiffOn_univ.1 h1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 h1.2.1).comp continuous_snd⟩
  · induction j using Fin.addCases with
    | left j =>
      have h1 := (hB.param.2.1 j).1
      simp only [F, Fin.append_left]
      exact ⟨h1.1.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
        h1.2.1.comp continuousOn_snd fun p hp => hp.2⟩
    | right a =>
      simp only [F, Fin.append_right]
      exact contMDiffOn_liftedEdge hB.halfDisc b (D := fun r a => (1 - r) * D₀ a + r * D₁ a) h
        (fun a => ((contDiff_const.sub contDiff_id).mul contDiff_const).add
          (contDiff_id.mul contDiff_const)) (contDiff_id.mul (contDiff_const.sub contDiff_id)) a
  · obtain ⟨Q, hQ⟩ := OrderedWeb.exists_isParam (hl u hu) (Fin.append s fun a _ => st a) (τ := τ)
      fun x y => (hτ.1 x y).trans ((endFrame_append_eq_iff hB (hD 0 ⟨le_rfl, zero_le_one⟩) hh hinj
        (hw 0 ⟨le_rfl, zero_le_one⟩) (hsep 0 ⟨le_rfl, zero_le_one⟩)).trans
          (endFrame_append_eq_iff hB (hD u hu) hh hinj (hw u hu) (hsep u hu)).symm)
    exact ⟨Q, trivial, hQ⟩

end WallTangle

end Skein
