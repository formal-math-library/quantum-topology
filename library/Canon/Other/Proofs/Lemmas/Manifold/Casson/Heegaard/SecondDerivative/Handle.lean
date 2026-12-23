import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Collar
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle

/-!
# The torus less a disc about the puncture

Outside the closed disc of radius `2` the torus in angle coordinates is covered by the points with
first angle not zero and those with second angle not zero. Both parts shrink onto a circle through
the point opposite the puncture and their meet is star shaped about it, so the two circles
generate the fundamental group. The two angles, collapsed twice on the disc, are maps to the
circle that are `1` outside a closed set of that region.

## Main definitions

* `Canon.CassonHeegaard.openHandle`, `Canon.CassonHeegaard.closedHandle`
* `Canon.CassonHeegaard.handleLoop`, `Canon.CassonHeegaard.handleAngle`,
  `Canon.CassonHeegaard.handleSupport`

## Main results

* `Canon.CassonHeegaard.closure_handleLoop_eq_top`
* `Canon.CassonHeegaard.windingHom_handleAngle`
-/

noncomputable section

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.CassonHeegaard

/-- The torus less the closed disc of radius `2` about the puncture. -/
def openHandle : Set (Circle × Circle) := (angleDisc 2)ᶜ

/-- The torus less the open disc of radius `2` about the puncture. -/
def closedHandle : Set (Circle × Circle) :=
  ((fun v : ℝ × ℝ => (Circle.exp v.1, Circle.exp v.2)) '' {v | v.1 ^ 2 + v.2 ^ 2 < 4})ᶜ

theorem isOpen_openHandle : IsOpen openHandle := (isClosed_angleDisc 2).isOpen_compl

theorem isClosed_closedHandle : IsClosed closedHandle :=
  ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap) _
      (isOpen_lt (f := fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) (by fun_prop)
        continuous_const)).isClosed_compl

theorem openHandle_subset_closedHandle : openHandle ⊆ closedHandle := fun _ hz ⟨v, hv, e⟩ =>
  hz ⟨v, show v.1 ^ 2 + v.2 ^ 2 ≤ 2 ^ 2 by norm_num; exact hv.out.le, e⟩

theorem prod_closedHandle_subset_thickDomain :
    closedHandle ×ˢ (univ : Set ℝ) ⊆ thickDomain := fun _ hp ⟨v, hv, e⟩ =>
  hp.1 ⟨v, show v.1 ^ 2 + v.2 ^ 2 < 4 by linarith [hv.out], e⟩

/-- The distance of an angle in `[0, 2π]` from the whole turns. -/
def turnDist (x : ℝ) : ℝ := min x (2 * π - x)

theorem turnDist_nonneg {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) : 0 ≤ turnDist x :=
  le_min hx.1 (by linarith [hx.2])

theorem turnDist_sq_le {x : ℝ} (hx : x ∈ Icc 0 (2 * π)) (m : ℤ) :
    turnDist x ^ 2 ≤ (x + m * (2 * π)) ^ 2 := by
  rw [sq_le_sq, abs_of_nonneg (turnDist_nonneg hx)]
  rcases le_or_gt 0 m with hm | hm
  · have : (0 : ℝ) ≤ m * (2 * π) := by positivity
    exact ((min_le_left _ _).trans (by linarith)).trans (le_abs_self _)
  · have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have : (m : ℝ) * (2 * π) ≤ -(2 * π) := by nlinarith [pi_pos]
    exact ((min_le_right _ _).trans (by linarith)).trans (neg_le_abs _)

theorem exists_eq_turnDist_sq (x : ℝ) :
    ∃ u, Circle.exp u = Circle.exp x ∧ u ^ 2 = turnDist x ^ 2 := by
  rcases min_choice x (2 * π - x) with h | h
  · exact ⟨x, rfl, by rw [turnDist, h]⟩
  · exact ⟨x - 2 * π, by rw [Circle.exp_sub, Circle.exp_two_pi, div_one],
      by rw [turnDist, h]; ring⟩

/-- Membership in the open handle, on angles in `[0, 2π]`. -/
theorem mem_openHandle_iff {x y : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π)) :
    (Circle.exp x, Circle.exp y) ∈ openHandle ↔ 4 < turnDist x ^ 2 + turnDist y ^ 2 := by
  constructor
  · intro h
    by_contra hle
    obtain ⟨u, hu, hu2⟩ := exists_eq_turnDist_sq x
    obtain ⟨v, hv, hv2⟩ := exists_eq_turnDist_sq y
    exact h ⟨(u, v), show u ^ 2 + v ^ 2 ≤ 2 ^ 2 by norm_num; linarith [not_lt.1 hle],
      Prod.ext hu hv⟩
  · rintro h ⟨w, hw, e⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 e).1
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 e).2
    have h1 := turnDist_sq_le hx m
    have h2 := turnDist_sq_le hy k
    rw [← hm] at h1
    rw [← hk] at h2
    linarith [hw.out]

/-- Moving an angle towards the half turn keeps it in range and takes it further from the whole
turns. -/
theorem turnDist_towards {x s : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hs : s ∈ Icc (0 : ℝ) 1) :
    x + s * (π - x) ∈ Icc 0 (2 * π) ∧ turnDist x ≤ turnDist (x + s * (π - x)) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, le_min ?_ ?_⟩ <;>
    rcases le_total x π with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

/-- Moving both angles towards the half turn stays in the open handle. -/
theorem towards_mem_openHandle {x y s s' : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π))
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : (Circle.exp x, Circle.exp y) ∈ openHandle) :
    (Circle.exp (x + s * (π - x)), Circle.exp (y + s' * (π - y))) ∈ openHandle := by
  obtain ⟨hx', hdx⟩ := turnDist_towards hx hs
  obtain ⟨hy', hdy⟩ := turnDist_towards hy hs'
  rw [mem_openHandle_iff hx' hy']
  rw [mem_openHandle_iff hx hy] at h
  have := pow_le_pow_left₀ (turnDist_nonneg hx) hdx 2
  have := pow_le_pow_left₀ (turnDist_nonneg hy) hdy 2
  linarith

/-- The angle in `[0, 2π]`, `π` at the half turn, continuous off the whole turns. -/
def fullAngle (z : Circle) : ℝ := Complex.arg (-(z : ℂ)) + π

theorem fullAngle_mem (z : Circle) : fullAngle z ∈ Icc 0 (2 * π) :=
  ⟨by unfold fullAngle; linarith [Complex.neg_pi_lt_arg (-(z : ℂ))],
    by unfold fullAngle; linarith [Complex.arg_le_pi (-(z : ℂ))]⟩

theorem exp_fullAngle (z : Circle) : Circle.exp (fullAngle z) = z := by
  refine Circle.ext ?_
  rw [Circle.coe_exp, fullAngle, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  have := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  rw [this]
  ring

theorem fullAngle_exp_pi : fullAngle (Circle.exp π) = π := by
  simp [fullAngle, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem continuousAt_fullAngle {z : Circle} (hz : z ≠ 1) : ContinuousAt fullAngle z := by
  refine ((Complex.continuousAt_arg ?_).comp (f := fun w : Circle => -(w : ℂ))
    (by fun_prop)).add continuousAt_const
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => hz ?_, neg_ne_zero.2 (Circle.coe_ne_zero z)⟩
  rw [← exp_fullAngle z, fullAngle, h, ← two_mul, Circle.exp_two_pi]

theorem exp_add_pi_ne_one {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : Circle.exp x ≠ 1 := fun h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have h0 : (0 : ℝ) < m := pos_of_mul_pos_left (hm ▸ hx.1) (by positivity)
  have h1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right
    (by linarith [hm ▸ hx.2] : (m : ℝ) * (2 * π) < 1 * (2 * π)) (by positivity)
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h1' : m < 1 := by exact_mod_cast h1
  omega

/-- The point opposite the puncture. -/
def handleBase : openHandle :=
  ⟨(Circle.exp π, Circle.exp π), by
    rw [mem_openHandle_iff ⟨pi_pos.le, by linarith [pi_pos]⟩ ⟨pi_pos.le, by linarith [pi_pos]⟩,
      show turnDist π = π by rw [turnDist, show 2 * π - π = π by ring, min_self]]
    nlinarith [pi_gt_three]⟩

/-- The circle through the base point in which only the angle `i` runs. -/
def handleCircle (i : Fin 2) (z : Circle) : openHandle :=
  ⟨(![(Circle.exp π * z, Circle.exp π), (Circle.exp π, Circle.exp π * z)] : _ → _) i, by
    obtain ⟨u, hu⟩ : ∃ u, u = fullAngle (Circle.exp π * z) := ⟨_, rfl⟩
    have hu' : Circle.exp u = Circle.exp π * z := by rw [hu, exp_fullAngle]
    have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨pi_pos.le, by linarith [pi_pos]⟩
    have hd : turnDist π = π := by rw [turnDist, show 2 * π - π = π by ring, min_self]
    fin_cases i
    · show (Circle.exp π * z, Circle.exp π) ∈ openHandle
      rw [← hu', mem_openHandle_iff (hu ▸ fullAngle_mem _) hπ, hd]
      nlinarith [pi_gt_three, sq_nonneg (turnDist u)]
    · show (Circle.exp π, Circle.exp π * z) ∈ openHandle
      rw [← hu', mem_openHandle_iff hπ (hu ▸ fullAngle_mem _), hd]
      nlinarith [pi_gt_three, sq_nonneg (turnDist u)]⟩

theorem continuous_handleCircle (i : Fin 2) : Continuous (handleCircle i) := by
  refine Continuous.subtype_mk ?_ _
  fin_cases i
  · exact (continuous_const.mul continuous_id).prodMk continuous_const
  · exact continuous_const.prodMk (continuous_const.mul continuous_id)

theorem handleCircle_one (i : Fin 2) : handleCircle i 1 = handleBase := by
  fin_cases i <;> simp [handleCircle, handleBase]

/-- The loop in which only the angle `i` runs, once upwards. -/
def handleLoop (i : Fin 2) : Path handleBase handleBase :=
  ((Circle.powerLoop 1).map (continuous_handleCircle i)).cast (handleCircle_one i).symm
    (handleCircle_one i).symm

theorem handleLoop_apply (i : Fin 2) (t : I) :
    (handleLoop i t : Circle × Circle) = ![(Circle.exp (π + 2 * π * t), Circle.exp π),
      (Circle.exp π, Circle.exp (π + 2 * π * t))] i := by
  show ((handleCircle i (Circle.powerLoop 1 t) : openHandle) : Circle × Circle) = _
  fin_cases i <;> simp [handleCircle, Circle.powerLoop, Circle.exp_add]

/-- The other coordinate. -/
private def other (i : Fin 2) : Fin 2 := 1 - i

private def coord (i : Fin 2) (z : Circle × Circle) : Circle := ![z.1, z.2] i

private theorem continuous_coord (i : Fin 2) : Continuous (coord i) := by
  fin_cases i
  exacts [continuous_fst, continuous_snd]

private theorem mem_closure_of_avoids {i : Fin 2} (γ : Path handleBase handleBase)
    (h : ∀ t, coord (other i) (γ t : Circle × Circle) ≠ 1) :
    FundamentalGroup.fromPath (mk γ) ∈
      Subgroup.closure (range fun j => FundamentalGroup.fromPath (mk (handleLoop j))) := by
  set F : openHandle → ℝ := fun z => fullAngle (coord (other i) z)
  have hF : Continuous fun t => F (γ t) := continuous_iff_continuousAt.2 fun t =>
    (continuousAt_fullAngle (h t)).comp
      (f := fun t => coord (other i) (γ t : Circle × Circle))
      ((continuous_coord _).comp (continuous_subtype_val.comp γ.continuous)).continuousAt
  let G : I × I → Circle × Circle := fun q =>
    ![((γ q.2 : Circle × Circle).1, Circle.exp (F (γ q.2) + q.1 * (π - F (γ q.2)))),
      (Circle.exp (F (γ q.2) + q.1 * (π - F (γ q.2))), (γ q.2 : Circle × Circle).2)] i
  have hG : ∀ q, G q ∈ openHandle := fun q => by
    have hz := (γ q.2).2
    have key : ∀ a b : Circle, (a, b) ∈ openHandle →
        (a, Circle.exp (fullAngle b + q.1 * (π - fullAngle b))) ∈ openHandle ∧
        (Circle.exp (fullAngle a + q.1 * (π - fullAngle a)), b) ∈ openHandle := fun a b hab => by
      have h' : (Circle.exp (fullAngle a), Circle.exp (fullAngle b)) ∈ openHandle := by
        rwa [exp_fullAngle, exp_fullAngle]
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      constructor
      · simpa [exp_fullAngle] using
          towards_mem_openHandle (fullAngle_mem a) (fullAngle_mem b) h0 q.1.2 h'
      · simpa [exp_fullAngle] using
          towards_mem_openHandle (fullAngle_mem a) (fullAngle_mem b) q.1.2 h0 h'
    fin_cases i
    · exact (key _ _ hz).1
    · exact (key _ _ hz).2
  have hGc : Continuous G := by
    have hF' : Continuous fun q : I × I => F (γ q.2) := hF.comp continuous_snd
    have hγ : Continuous fun q : I × I => (γ q.2 : Circle × Circle) := by fun_prop
    fin_cases i
    · exact hγ.fst.prodMk (Circle.exp.continuous.comp
        (hF'.add ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub hF'))))
    · exact (Circle.exp.continuous.comp (hF'.add ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.sub hF')))).prodMk hγ.snd
  -- the end of the shrinking is a loop of the circle
  let w : Path (1 : Circle) 1 :=
    { toFun := fun t => (Circle.exp π)⁻¹ * coord i (γ t)
      continuous_toFun := continuous_const.mul
        ((continuous_coord i).comp (continuous_subtype_val.comp γ.continuous))
      source' := by rw [γ.source]; fin_cases i <;> simp [coord, handleBase]
      target' := by rw [γ.target]; fin_cases i <;> simp [coord, handleBase] }
  let δ : Path handleBase handleBase :=
    (w.map (continuous_handleCircle i)).cast (handleCircle_one i).symm (handleCircle_one i).symm
  have hhom : γ.Homotopic δ := ⟨{
    toFun := fun q => ⟨G q, hG q⟩
    continuous_toFun := hGc.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by
      fin_cases i <;> simp [G, F, other, coord, exp_fullAngle])
    map_one_left := fun t => Subtype.ext (by
      show G (1, t) = (handleCircle i ((Circle.exp π)⁻¹ * coord i (γ t : Circle × Circle))
        : Circle × Circle)
      fin_cases i <;> simp [G, handleCircle, coord, other, F])
    prop' := fun s t ht => Subtype.ext (by
      have hb : (γ t : Circle × Circle) = (Circle.exp π, Circle.exp π) := by
        rcases ht with rfl | ht
        · rw [γ.source]; rfl
        · rw [mem_singleton_iff.1 ht, γ.target]; rfl
      fin_cases i <;> simp [G, F, other, coord, hb, fullAngle_exp_pi]) }⟩
  rw [Path.Homotopic.Quotient.eq.2 hhom]
  obtain ⟨k, hk⟩ := Circle.bijective_powerLoopHom.2 (FundamentalGroup.fromPath (mk w))
  let j : C(Circle, openHandle) := ⟨handleCircle i, continuous_handleCircle i⟩
  have hw : FundamentalGroup.fromPath (mk δ) = FundamentalGroup.mapOfEq j (handleCircle_one i)
      (FundamentalGroup.fromPath (mk w)) := (mapOfEq_fromPath j (handleCircle_one i) w).symm
  have h1 : FundamentalGroup.fromPath (mk (handleLoop i)) = FundamentalGroup.mapOfEq j
      (handleCircle_one i) (Circle.powerLoopHom (Multiplicative.ofAdd 1)) :=
    (mapOfEq_fromPath j (handleCircle_one i) _).symm
  have hk' : k = Multiplicative.ofAdd (1 : ℤ) ^ k.toAdd :=
    Multiplicative.toAdd.injective (by simp)
  rw [hw, ← hk, hk', map_zpow, map_zpow, ← h1]
  exact zpow_mem (Subgroup.subset_closure (mem_range_self i)) _

/-- The straight path from the base point to a point of the handle. -/
def handleRay (z : openHandle) : Path handleBase z where
  toFun t := ⟨(Circle.exp (fullAngle z.1.1 + (1 - t : ℝ) * (π - fullAngle z.1.1)),
      Circle.exp (fullAngle z.1.2 + (1 - t : ℝ) * (π - fullAngle z.1.2))),
    towards_mem_openHandle (fullAngle_mem _) (fullAngle_mem _)
      ⟨sub_nonneg.2 t.2.2, by linarith [t.2.1]⟩ ⟨sub_nonneg.2 t.2.2, by linarith [t.2.1]⟩
      (by rw [exp_fullAngle, exp_fullAngle]; exact z.2)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [handleBase])
  target' := Subtype.ext (by simp [exp_fullAngle])

theorem handleRay_ne_one (z : openHandle) (i : Fin 2)
    (h : (![z.1.1, z.1.2] : _ → _) i ≠ 1) (t : I) :
    (![(handleRay z t).1.1, (handleRay z t).1.2] : _ → _) i ≠ 1 := by
  have key : ∀ a : Circle, a ≠ 1 →
      Circle.exp (fullAngle a + (1 - t : ℝ) * (π - fullAngle a)) ≠ 1 := fun a ha => by
    obtain ⟨h0, h1⟩ := fullAngle_mem a
    rcases eq_or_lt_of_le h0 with e | e
    · exact absurd (by rw [← exp_fullAngle a, ← e, Circle.exp_zero]) ha
    rcases eq_or_lt_of_le h1 with e' | e'
    · exact absurd (by rw [← exp_fullAngle a, e', Circle.exp_two_pi]) ha
    refine exp_add_pi_ne_one ⟨?_, ?_⟩ <;> nlinarith [t.2.1, t.2.2, pi_pos]
  fin_cases i <;> exact key _ h

/-- The handle is path connected. -/
theorem pathConnectedSpace_openHandle : PathConnectedSpace openHandle :=
  ⟨⟨handleBase⟩, fun a b => ⟨(handleRay a).symm.trans (handleRay b)⟩⟩

/-- The two circles generate the fundamental group of the handle. -/
theorem closure_handleLoop_eq_top :
    Subgroup.closure (range fun j => FundamentalGroup.fromPath (mk (handleLoop j))) = ⊤ := by
  classical
  set S := Subgroup.closure (range fun j => FundamentalGroup.fromPath (mk (handleLoop j)))
  let W : openHandle → Set openHandle := fun z =>
    {y | if (z : Circle × Circle).1 = 1 then (y : Circle × Circle).2 ≠ 1
      else (y : Circle × Circle).1 ≠ 1}
  have hWo : ∀ z, IsOpen (W z) := fun z => by
    simp only [W]
    by_cases h : (z : Circle × Circle).1 = 1
    · simp only [h, ↓reduceIte]
      exact isClosed_singleton.isOpen_compl.preimage (by fun_prop)
    · simp only [h, ↓reduceIte]
      exact isClosed_singleton.isOpen_compl.preimage (by fun_prop)
  have hWm : ∀ z, z ∈ W z := fun z => by
    by_cases h : (z : Circle × Circle).1 = 1
    · simp only [W, mem_ofPred_eq, h, ↓reduceIte]
      refine fun h2 => z.2 ⟨0, show (0 : ℝ) ^ 2 + 0 ^ 2 ≤ 2 ^ 2 by norm_num, ?_⟩
      simp [Prod.ext_iff, h, h2]
    · simp [W, h]
  let P : ∀ {a b : openHandle}, Path.Homotopic.Quotient a b → Prop := fun {a b} q =>
    FundamentalGroup.fromPath (((mk (handleRay a)).trans q).trans (mk (handleRay b).symm)) ∈ S
  have hall : ∀ q : Path.Homotopic.Quotient handleBase handleBase, P q := fun q => by
    refine pathClass_induction_of_small hWo hWm (P := @P) (fun z a b p hp => ?_)
      (fun {a b c} p q hp hq => ?_) q
    · show _ ∈ S
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
      have hmem : ∀ i : Fin 2, (∀ t, coord i (p t : Circle × Circle) ≠ 1) →
          ∀ t, coord i ((((handleRay a).trans p).trans (handleRay b).symm) t : Circle × Circle)
            ≠ 1 := fun i hi => by
        have ha := hi 0
        have hb := hi 1
        rw [p.source] at ha
        rw [p.target] at hb
        intro t
        obtain (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩ : (((handleRay a).trans p).trans (handleRay b).symm) t ∈
            (range (handleRay a) ∪ range p) ∪ range (handleRay b) := by
          rw [← Path.trans_range, ← Path.symm_range (handleRay b), ← Path.trans_range]
          exact mem_range_self t
        · rw [← hu]; exact handleRay_ne_one a i ha _
        · rw [← hu]; exact hi _
        · rw [← hu]; exact handleRay_ne_one b i hb _
      by_cases hz : (z : Circle × Circle).1 = 1
      · refine mem_closure_of_avoids (i := 0) _ (hmem 1 fun t => ?_)
        simpa [W, hz, coord] using hp ⟨t, rfl⟩
      · refine mem_closure_of_avoids (i := 1) _ (hmem 0 fun t => ?_)
        simpa [W, hz, coord] using hp ⟨t, rfl⟩
    · show _ ∈ S
      have e : (((mk (handleRay a)).trans (p.trans q)).trans (mk (handleRay c).symm)) =
          (((mk (handleRay a)).trans p).trans (mk (handleRay b).symm)).trans
            (((mk (handleRay b)).trans q).trans (mk (handleRay c).symm)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm]
        rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      rw [e]
      exact S.mul_mem hq hp
  refine eq_top_iff.2 fun γ _ => ?_
  have hbase : handleRay handleBase = Path.refl handleBase :=
    Path.ext (funext fun t => Subtype.ext (by
      show (_, _) = ((handleBase : openHandle) : Circle × Circle)
      simp [handleBase, fullAngle_exp_pi]))
  have := hall (FundamentalGroup.toPath γ)
  simp only [P, hbase, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl] at this
  simpa using this

/-- The angle `i`, collapsed twice on the angles at most `2`. -/
def handleAngle (i : Fin 2) : C(Circle × Circle, Circle) :=
  ⟨fun z => collapse (collapse (coord i z)),
    collapse.continuous.comp (collapse.continuous.comp (continuous_coord i))⟩

/-- A closed part of the open handle outside which the angle `i` is collapsed. -/
def handleSupport (i : Fin 2) : Set (Circle × Circle) :=
  {z | ((collapse ((![z.1, z.2] : _ → _) i) : Circle) : ℂ).re ≤ Real.cos 2}

theorem isClosed_handleSupport (i : Fin 2) : IsClosed (handleSupport i) :=
  isClosed_le (f := fun z : Circle × Circle => ((collapse (coord i z) : Circle) : ℂ).re)
    (Complex.continuous_re.comp (continuous_subtype_val.comp
      (collapse.continuous.comp (continuous_coord i)))) continuous_const

theorem handleSupport_subset (i : Fin 2) : handleSupport i ⊆ openHandle := by
  rintro z hz ⟨v, hv, rfl⟩
  have h1 : |v.1| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [hv.out, sq_nonneg v.2]) (by norm_num)
  have h2 : |v.2| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [hv.out, sq_nonneg v.1]) (by norm_num)
  have h0 : collapse ((![Circle.exp v.1, Circle.exp v.2] : _ → _) i) = 1 := by
    fin_cases i
    exacts [collapse_exp_eq_one h1, collapse_exp_eq_one h2]
  have hlt : Real.cos 2 < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl Real.two_le_pi (by norm_num)
  have := hz.out
  rw [h0, Circle.coe_one, Complex.one_re] at this
  linarith

theorem handleAngle_eq_one {i : Fin 2} {z : Circle × Circle} (h : z ∉ handleSupport i) :
    handleAngle i z = 1 :=
  collapse_eq_one (le_of_lt (not_le.1 h))

/-- The collapsed angle `i` goes once round on the loop `i` and not at all on the other. -/
theorem windingHom_handleAngle (i j : Fin 2) :
    windingHom ((handleAngle i).comp ⟨Subtype.val, continuous_subtype_val⟩) handleBase
      (FundamentalGroup.fromPath (mk (handleLoop j))) =
      Multiplicative.ofAdd (if i = j then 1 else 0) := by
  rw [show (handleAngle i).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(openHandle, _)) =
      collapse.comp (collapse.comp
        ((⟨coord i, continuous_coord i⟩ : C(Circle × Circle, Circle)).comp
          ⟨Subtype.val, continuous_subtype_val⟩)) from rfl,
    windingHom_collapse, windingHom_collapse]
  refine windingHom_of_lift _ _ ⟨fun t => π + (if i = j then 2 * π * (t : ℝ) else 0),
    by split_ifs <;> fun_prop⟩ (fun t => ?_) ?_
  · show Circle.exp (π + _) = coord i ((handleLoop j t : openHandle) : Circle × Circle)
    rw [handleLoop_apply]
    fin_cases i <;> fin_cases j <;> simp [coord]
  · split_ifs <;> simp

end Canon.CassonHeegaard

end
