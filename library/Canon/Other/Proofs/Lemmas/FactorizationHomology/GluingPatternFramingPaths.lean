import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath
import Canon.Other.Proofs.Lemmas.FactorizationHomology.HalfPlaneTuples
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Paths of families on which only the order or only the framings matter

A property of paths of families of framed points which is kept by compositions and inverses and
holds on the canonical paths holds on the paths which keep the order with constant framings; if it
also holds on the turns of one framing, it holds on the paths which move framings only.

## Main definitions

* `Canon.GluingPattern.ofTuple`: the family of a tuple in the half plane, with framings `1`.
* `Canon.GluingPattern.framingTurn`: one turn of a framing of a standard family.

## Main results

* `Canon.GluingPattern.holdsAlong_of_constant_order`, `Canon.GluingPattern.holdsAlong_framing`
-/

open Set Topology Complex CategoryTheory
open scoped unitInterval

noncomputable section

namespace Canon

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The family of a tuple in the half plane, with every framing `1`. -/
def ofTuple : C(HalfPlaneTuple r, P.PointFamily r) :=
  ⟨fun z => ⟨fun i => (P.unfold (z.1 i), 1), fun i j h => z.2.1 (by
      have h' := congrArg P.position h
      dsimp only at h'
      rwa [P.position_unfold_of_im_pos (z.2.2 i), P.position_unfold_of_im_pos (z.2.2 j)] at h'),
    fun _ => one_ne_zero⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ continuous_const) _
    exact P.continuousOn_unfold.comp_continuous
      ((continuous_apply i).comp continuous_subtype_val)
      fun z => P.mem_range_position_of_im_pos (z.2.2 i)⟩

theorem position_ofTuple (z : HalfPlaneTuple r) (i : Fin r) :
    P.position ((P.ofTuple z).point i) = z.1 i :=
  P.position_unfold_of_im_pos (z.2.2 i)

theorem inHalfPlane_ofTuple (z : HalfPlaneTuple r) : P.InHalfPlane (P.ofTuple z) := fun i => by
  rw [position_ofTuple]
  exact z.2.2 i

theorem ofTuple_standard (ν : Equiv.Perm (Fin r)) :
    P.ofTuple (HalfPlaneTuple.standard ν) = P.standardFamily ν :=
  rfl

/-- The standard family of an order with the framings `exp (L i)`. -/
def framedStandard (ν : Equiv.Perm (Fin r)) : C(Fin r → ℂ, P.PointFamily r) :=
  ⟨fun L => ⟨fun i => ((P.standardFamily ν).point i, Complex.exp (L i)),
    (P.standardFamily ν).2.1, fun i => Complex.exp_ne_zero _⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_const.prodMk ?_) _
    exact (continuous_apply i).cexp⟩

/-- The straight path between two points of a space of tuples. -/
def linePath (L L' : Fin r → ℂ) : Path L L' where
  toFun t := AffineMap.lineMap L L' (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- One turn of the framing of the point `i` of a standard family. -/
def framingTurn (ν : Equiv.Perm (Fin r)) (i : Fin r) :
    Path (P.framedStandard ν 0) (P.framedStandard ν (Pi.single i (2 * Real.pi * Complex.I))) :=
  (linePath 0 _).map (P.framedStandard ν).continuous

variable {P} {W : MorphismProperty (FundamentalGroupoid (P.PointFamily r))} [W.IsMultiplicative]
  (hinv : ∀ {x y : FundamentalGroupoid (P.PointFamily r)} (f : x ⟶ y), W f → W (Groupoid.inv f))
  (hcanon : ∀ c : P.PointFamily r, HoldsAlong W (P.canonicalPath c))

section Straight

theorem log_framing_straight {c c' : P.PointFamily r} (hc hc' h) (s : I) (i : Fin r) :
    log ((P.straight c c' hc hc' h s).framing i) =
      lineMapPoint (log (c.framing i)) (log (c'.framing i)) s := by
  have h₁ := Complex.neg_pi_lt_log_im (c.framing i)
  have h₂ := Complex.log_im_le_pi (c.framing i)
  have h₃ := Complex.neg_pi_lt_log_im (c'.framing i)
  have h₄ := Complex.log_im_le_pi (c'.framing i)
  refine Complex.log_exp ?_ ?_
  · simp only [lineMapPoint, add_im, im_ofReal_mul]
    rcases s.2.1.eq_or_lt with e | e
    · simp [← e, h₁]
    · nlinarith [mul_lt_mul_of_pos_left h₃ e, mul_le_mul_of_nonneg_left h₁.le
        (sub_nonneg.2 s.2.2)]
  · simp only [lineMapPoint, add_im, im_ofReal_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₄ s.2.1,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 s.2.2)]

include hcanon in
omit hinv [W.IsMultiplicative] in
/-- The straight path to the standard family from a family in the half plane. -/
theorem holdsAlong_straight_standard (c : P.PointFamily r) (hc : P.InHalfPlane c)
    {ν : Equiv.Perm (Fin r)} (h : P.order c = P.order (P.standardFamily ν)) :
    HoldsAlong W (P.straightPath c _ hc (P.inHalfPlane_standardFamily _) h) := by
  obtain rfl : ν = P.order c := by simpa using h.symm
  refine HoldsAlong.of_homotopic ?_ (hcanon c)
  have hp : ∀ i, Continuous fun x : I × I => P.position ((P.raise c x.1).point i) := fun i => by
    simp only [position_raise]
    fun_prop
  let H : C(I × I, P.PointFamily r) := ⟨fun x => P.straight (P.raise c x.1)
      (P.standardFamily (P.order c)) (fun i => by
        rw [position_raise]
        simp
        have := hc i
        have := x.1.2.1
        linarith) (P.inHalfPlane_standardFamily _) (injective_lineMapPoint (by simp)) x.2,
    P.continuous_straight _ _ (fun _ => injective_lineMapPoint (by simp)) hp
      (fun _ => continuous_const)
      (fun i => (continuous_const (y := log (c.framing i))).congr fun _ => rfl)
      (fun _ => continuous_const) continuous_snd⟩
  have hsq := trans_homotopic_trans_of_square H (P.raisePath c) (Path.refl _)
    (P.straightPath c _ hc (P.inHalfPlane_standardFamily _) h)
    (P.straightPath (P.raise c 1) _ (P.inHalfPlane_raise c) (P.inHalfPlane_standardFamily _)
      (by simp))
    (fun t => by simp only [H, ContinuousMap.coe_mk]; exact (P.straight_zero _ _ _ _ _).symm)
    (fun t => by simp only [H, ContinuousMap.coe_mk]; exact (P.straight_one _ _ _ _ _).symm)
    (fun s => by simp [H, straightPath]) fun s => by simp [H, straightPath]
  exact (Path.Homotopic.trans ⟨(Path.Homotopy.transRefl _).symm⟩ hsq.symm)

include hinv hcanon in
/-- A straight path in the half plane. -/
theorem holdsAlong_straight {c c' : P.PointFamily r} (hc : P.InHalfPlane c)
    (hc' : P.InHalfPlane c') (h : P.order c = P.order c') :
    HoldsAlong W (P.straightPath c c' hc hc' h) := by
  have hin (t : I) : P.InHalfPlane (P.straight c c' hc hc' (injective_lineMapPoint h) t) :=
    fun i => by
    show 0 < (P.position (P.unfold _)).im
    rw [P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc i) (hc' i) t)]
    exact im_lineMapPoint_pos (hc i) (hc' i) t
  have hord (t : I) :
      P.order (P.straight c c' hc hc' (injective_lineMapPoint h) t) = P.order c :=
    P.order_eq_order fun i j hij => by
      simp only [key, straight, PointFamily.point]
      rw [P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc i) (hc' i) t),
        P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc j) (hc' j) t)]
      refine lexKey_lineMapPoint_lt hij ?_ t
      obtain ⟨a, rfl⟩ := (P.order c).surjective i
      obtain ⟨b, rfl⟩ := (P.order c).surjective j
      have hs := P.strictMono_key_order c'
      rw [← h] at hs
      exact hs ((P.strictMono_key_order c).lt_iff_lt.1 hij)
  let l := P.straightPath c (P.standardFamily (P.order c)) hc (P.inHalfPlane_standardFamily _)
    (by simp)
  let m := P.straightPath c' (P.standardFamily (P.order c)) hc' (P.inHalfPlane_standardFamily _)
    (by simp [h])
  have hm : HoldsAlong W m := holdsAlong_straight_standard hcanon c' hc' _
  let H : C(I × I, P.PointFamily r) := ⟨fun x => P.straight
      (P.straight c c' hc hc' (injective_lineMapPoint h) x.1)
      (P.standardFamily (P.order c)) (hin x.1) (P.inHalfPlane_standardFamily _)
      (injective_lineMapPoint (by simp [hord])) x.2,
    P.continuous_straight _ _ (fun _ => injective_lineMapPoint (by simp [hord]))
      (fun i => by
        simp only [straight, PointFamily.point]
        refine Continuous.congr (f := fun x : I × I => lineMapPoint (P.position (c.point i))
          (P.position (c'.point i)) x.1) ?_ fun x =>
          (P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc i) (hc' i) x.1)).symm
        simp only [lineMapPoint]
        fun_prop)
      (fun _ => continuous_const)
      (fun i => by
        simp only [log_framing_straight, lineMapPoint]
        fun_prop)
      (fun _ => continuous_const) continuous_snd⟩
  have hsq := trans_homotopic_trans_of_square H (P.straightPath c c' hc hc' h) (Path.refl _) l m
    (fun t => by simp only [H, ContinuousMap.coe_mk]; exact (P.straight_zero _ _ _ _ _).symm)
    (fun t => by simp only [H, ContinuousMap.coe_mk]; exact (P.straight_one _ _ _ _ _).symm)
    (fun s => by simp [H, l, straightPath, straight_zero])
    fun s => by simp [H, m, straightPath, straight_one]
  exact HoldsAlong.of_trans_homotopic hinv hsq (holdsAlong_straight_standard hcanon c hc _) hm
    (HoldsAlong.refl _)

include hinv hcanon in
/-- Raising. -/
theorem holdsAlong_raisePath (c : P.PointFamily r) : HoldsAlong W (P.raisePath c) :=
  HoldsAlong.of_trans_homotopic hinv
    (show ((P.raisePath c).trans (P.straightPath (P.raise c 1) (P.standardFamily (P.order c))
        (P.inHalfPlane_raise c) (P.inHalfPlane_standardFamily _) (by simp))).Homotopic
        ((P.canonicalPath c).trans (Path.refl _)) from
      Path.Homotopic.symm ⟨Path.Homotopy.transRefl _⟩)
    (hcanon c) (holdsAlong_straight hinv hcanon _ _ _) (HoldsAlong.refl _)

include hinv hcanon in
/-- A path on which the positions move continuously holds if the raised one does. -/
theorem holdsAlong_of_raise {c c' : P.PointFamily r} (p : Path c c')
    (hpos : ∀ i, Continuous fun t => P.position ((p t).point i))
    (q : Path (P.raise c 1) (P.raise c' 1)) (hq : ∀ t, q t = P.raise (p t) 1)
    (h : HoldsAlong W q) : HoldsAlong W p := by
  let H : C(I × I, P.PointFamily r) := ⟨fun x => P.raise (p x.1) x.2,
    P.continuous_raise (p.continuous.comp continuous_fst) (fun i => (hpos i).comp continuous_fst)
      continuous_snd⟩
  have hsq := trans_homotopic_trans_of_square H p q (P.raisePath c) (P.raisePath c')
    (fun t => (P.raise_zero _).symm) hq (fun s => by simp [H, raisePath])
    fun s => by simp [H, raisePath]
  exact HoldsAlong.of_trans_homotopic hinv hsq (holdsAlong_raisePath hinv hcanon c)
    (holdsAlong_raisePath hinv hcanon c') h

include hinv hcanon in
/-- A path with continuous positions on which the comparisons of points and the framings are
constant. -/
theorem holdsAlong_of_constant_order {c c' : P.PointFamily r} (p : Path c c')
    (hpos : ∀ i, Continuous fun t => P.position ((p t).point i))
    (hord : ∀ t, P.order (p t) = P.order c) (hf : ∀ t i, (p t).framing i = c.framing i) :
    HoldsAlong W p := by
  let ν := P.order c
  have hend : P.order (P.raise c' 1) = ν := by rw [order_raise, ← p.target, hord]
  let q : Path (P.raise c 1) (P.raise c' 1) :=
    { toFun := fun t => P.raise (p t) 1
      continuous_toFun := P.continuous_raise p.continuous hpos continuous_const
      source' := by simp
      target' := by simp }
  refine holdsAlong_of_raise hinv hcanon p hpos q (fun _ => rfl) ?_
  let H : C(I × I, P.PointFamily r) := ⟨fun x => P.straight (P.raise (p x.1) 1)
      (P.standardFamily ν) (P.inHalfPlane_raise _) (P.inHalfPlane_standardFamily _)
      (injective_lineMapPoint (by simp [hord, ν])) x.2,
    P.continuous_straight _ _ (fun _ => injective_lineMapPoint (by simp [hord, ν]))
      (fun i => by
        simp only [position_raise]
        exact ((hpos i).comp continuous_fst).add continuous_const)
      (fun _ => continuous_const)
      (fun i => (continuous_const (y := log (c.framing i))).congr fun x => by
        rw [show (P.raise (p x.1) 1).framing i = (p x.1).framing i from rfl, hf])
      (fun _ => continuous_const) continuous_snd⟩
  let l := P.straightPath (P.raise c 1) (P.standardFamily ν) (P.inHalfPlane_raise _)
    (P.inHalfPlane_standardFamily _) (by simp [ν])
  let m := P.straightPath (P.raise c' 1) (P.standardFamily ν) (P.inHalfPlane_raise _)
    (P.inHalfPlane_standardFamily _) (by simp [hend])
  have hsq := trans_homotopic_trans_of_square H q (Path.refl _) l m
    (fun t => by simp only [H, ContinuousMap.coe_mk]; exact (P.straight_zero _ _ _ _ _).symm)
    (fun t => by simp only [H, ContinuousMap.coe_mk]; exact (P.straight_one _ _ _ _ _).symm)
    (fun s => by simp [H, l, straightPath]) fun s => by simp [H, m, straightPath]
  exact HoldsAlong.of_trans_homotopic hinv hsq (holdsAlong_straight hinv hcanon _ _ _)
    (holdsAlong_straight hinv hcanon _ _ _) (HoldsAlong.refl _)

end Straight

section Framing

variable (hframe : ∀ ν i, HoldsAlong W (P.framingTurn ν i))

/-- Integral multiples of a full turn of each framing. -/
def fullTurns (K : Fin r → ℤ) : Fin r → ℂ := fun i => (K i : ℂ) * (2 * Real.pi * Complex.I)

theorem fullTurns_add (K K' : Fin r → ℤ) : fullTurns (K + K') = fullTurns K + fullTurns K' := by
  funext i
  simp [fullTurns, add_mul]

theorem framedStandard_add_fullTurns (ν : Equiv.Perm (Fin r)) (L : Fin r → ℂ) (K : Fin r → ℤ) :
    P.framedStandard ν (L + fullTurns K) = P.framedStandard ν L :=
  Subtype.ext (funext fun i => Prod.ext rfl (by
    show Complex.exp (L i + fullTurns K i) = Complex.exp (L i)
    rw [fullTurns, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]))

/-- The property holds on the line of logarithms of framings at a standard family. -/
def HoldsOnLine (W : MorphismProperty (FundamentalGroupoid (P.PointFamily r)))
    (ν : Equiv.Perm (Fin r)) (L L' : Fin r → ℂ) : Prop :=
  HoldsAlong W ((linePath L L').map (P.framedStandard ν).continuous)

omit hinv hcanon in
theorem HoldsOnLine.trans {ν : Equiv.Perm (Fin r)} {L L' L'' : Fin r → ℂ}
    (h : HoldsOnLine W ν L L') (h' : HoldsOnLine W ν L' L'') : HoldsOnLine W ν L L'' := by
  have e := (SimplyConnectedSpace.paths_homotopic (linePath L L'')
    ((linePath L L').trans (linePath L' L''))).map (P.framedStandard ν)
  rw [Path.map_trans] at e
  exact HoldsAlong.of_homotopic e (HoldsAlong.trans h h')

include hinv in
omit hcanon [W.IsMultiplicative] in
theorem HoldsOnLine.symm {ν : Equiv.Perm (Fin r)} {L L' : Fin r → ℂ}
    (h : HoldsOnLine W ν L L') : HoldsOnLine W ν L' L := by
  have e := (SimplyConnectedSpace.paths_homotopic (linePath L' L) (linePath L L').symm).map
    (P.framedStandard ν)
  rw [← Path.map_symm] at e
  exact HoldsAlong.of_homotopic e (HoldsAlong.symm hinv h)

omit hinv hcanon [W.IsMultiplicative] in
theorem HoldsOnLine.shift {ν : Equiv.Perm (Fin r)} {L L' : Fin r → ℂ}
    (h : HoldsOnLine W ν L L') (K : Fin r → ℤ) :
    HoldsOnLine W ν (L + fullTurns K) (L' + fullTurns K) := by
  have := HoldsAlong.pathCast (framedStandard_add_fullTurns ν L K)
    (framedStandard_add_fullTurns ν L' K) h
  unfold HoldsOnLine
  convert this using 2
  refine Path.ext (funext fun t => ?_)
  simp only [Path.map_coe, Path.cast_coe, Function.comp_apply]
  show P.framedStandard ν (linePath (L + fullTurns K) (L' + fullTurns K) t) =
    P.framedStandard ν (linePath L L' t)
  rw [← framedStandard_add_fullTurns ν (linePath L L' t) K]
  congr 1
  simp only [linePath, Path.coe_mk', ContinuousMap.coe_mk, AffineMap.lineMap_apply_module]
  module

include hinv hcanon in
theorem holdsOnLine_zero (ν : Equiv.Perm (Fin r)) {L : Fin r → ℂ}
    (h : ∀ i, L i = log (Complex.exp (L i))) : HoldsOnLine W ν 0 L := by
  have hc (L : Fin r → ℂ) : P.InHalfPlane (P.framedStandard ν L) :=
    P.inHalfPlane_standardFamily ν
  have ho (L : Fin r → ℂ) : P.order (P.framedStandard ν L) = ν := by
    exact (P.order_eq_order (c := P.standardFamily ν) fun _ _ h => h).trans
      (P.order_standardFamily ν)
  have := holdsAlong_straight hinv hcanon (hc 0) (hc L) ((ho 0).trans (ho L).symm)
  unfold HoldsOnLine
  convert this using 2
  refine Path.ext (funext fun t => ?_)
  refine Subtype.ext (funext fun i => Prod.ext ?_ ?_)
  · simp only [straightPath, straight, Path.coe_mk', ContinuousMap.coe_mk, Path.map_coe,
      Function.comp_apply, PointFamily.point]
    show (P.standardFamily ν).point i = P.unfold (lineMapPoint _ _ t)
    simp only [framedStandard, ContinuousMap.coe_mk]
    rw [show ∀ z : ℂ, lineMapPoint z z t = z from fun z => by simp [lineMapPoint]; ring]
    simp [standardFamily, P.position_unfold_of_im_pos]
  · show Complex.exp (linePath 0 L t i) =
      Complex.exp (lineMapPoint (log (Complex.exp 0)) (log (Complex.exp (L i))) t)
    simp [linePath, lineMapPoint, ← h i, AffineMap.lineMap_apply_module]

include hinv hcanon hframe in
omit hcanon in
theorem holdsOnLine_fullTurns (ν : Equiv.Perm (Fin r)) (K : Fin r → ℤ) :
    HoldsOnLine W ν 0 (fullTurns K) := by
  have hz : fullTurns (0 : Fin r → ℤ) = 0 := by funext i; simp [fullTurns]
  have hadd {K K' : Fin r → ℤ} (h : HoldsOnLine W ν 0 (fullTurns K))
      (h' : HoldsOnLine W ν 0 (fullTurns K')) : HoldsOnLine W ν 0 (fullTurns (K + K')) := by
    refine h.trans ?_
    have := h'.shift K
    rwa [zero_add, add_comm, ← fullTurns_add] at this
  have hneg {K : Fin r → ℤ} (h : HoldsOnLine W ν 0 (fullTurns K)) :
      HoldsOnLine W ν 0 (fullTurns (-K)) := by
    have := (h.shift (-K)).symm hinv
    rwa [zero_add, ← fullTurns_add, add_neg_cancel, hz] at this
  have hzero : HoldsOnLine W ν 0 (fullTurns 0) := by
    rw [hz]
    unfold HoldsOnLine
    convert HoldsAlong.refl (W := W) (P.framedStandard ν 0) using 2
    refine Path.ext (funext fun t => ?_)
    simp [linePath]
  have hone (i : Fin r) : HoldsOnLine W ν 0 (fullTurns (Pi.single i 1)) := by
    have e : fullTurns (Pi.single i 1 : Fin r → ℤ) = Pi.single i (2 * Real.pi * Complex.I) := by
      funext l
      rcases eq_or_ne l i with rfl | hl <;> simp [fullTurns, *]
    rw [e]
    exact hframe ν i
  suffices ∀ (s : Finset (Fin r)) (K : Fin r → ℤ),
      HoldsOnLine W ν 0 (fullTurns (∑ i ∈ s, Pi.single i (K i))) by
    simpa [Finset.univ_sum_single] using this Finset.univ K
  intro s K
  induction s using Finset.induction with
  | empty => simpa using hzero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine hadd ?_ ih
    induction K i using Int.induction_on with
    | zero => simpa using hzero
    | succ m hm => rw [Pi.single_add]; exact hadd hm (hone i)
    | pred m hm =>
      rw [sub_eq_add_neg, Pi.single_add]
      exact hadd hm (by rw [Pi.single_neg]; exact hneg (hone i))

include hinv hcanon hframe in
/-- A path on which only the framings move. -/
theorem holdsAlong_framing {c c' : P.PointFamily r} (p : Path c c')
    (hp : ∀ t i, (p t).point i = c.point i) : HoldsAlong W p := by
  have hpos (i : Fin r) : Continuous fun t => P.position ((p t).point i) := by
    simp only [hp]
    fun_prop
  let ν := P.order c
  let q : Path (P.raise c 1) (P.raise c' 1) :=
    { toFun := fun t => P.raise (p t) 1
      continuous_toFun := P.continuous_raise p.continuous hpos continuous_const
      source' := by simp
      target' := by simp }
  refine holdsAlong_of_raise hinv hcanon p hpos q (fun _ => rfl) ?_
  -- lift the framings to their logarithms
  let γ (i : Fin r) : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨(p t).framing i, (p t).2.2 i⟩,
      ((PointFamily.continuous_framing i).comp p.continuous).subtype_mk _⟩
  have hγ (i : Fin r) :
      γ i 0 = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (log (c.framing i)) :=
    Subtype.ext (by simp [γ, Complex.exp_log (c.2.2 i)])
  let G (t : I) (i : Fin r) : ℂ := Complex.isCoveringMap_exp.liftPath (γ i) _ (hγ i) t
  have hG : Continuous G :=
    continuous_pi fun i => (Complex.isCoveringMap_exp.liftPath (γ i) _ (hγ i)).continuous
  have hexp (t : I) (i : Fin r) : Complex.exp (G t i) = (p t).framing i :=
    congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftPath_lifts (γ i) _ (hγ i)) t)
  have hG₀ : G 0 = fun i => log (c.framing i) :=
    funext fun i => Complex.isCoveringMap_exp.liftPath_zero (γ i) _ (hγ i)
  -- the square to the standard family
  let sp := P.straightPath (P.raise c 1) (P.standardFamily ν) (P.inHalfPlane_raise _)
    (P.inHalfPlane_standardFamily _) (by simp [ν])
  let std : C(I × I, P.PointFamily r) := ⟨fun x =>
    ⟨fun i => ((sp x.2).point i, (p x.1).framing i), (sp x.2).2.1, (p x.1).2.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ ?_) _
    · exact (PointFamily.continuous_point i).comp (sp.continuous.comp continuous_snd)
    · exact (PointFamily.continuous_framing i).comp (p.continuous.comp continuous_fst)⟩
  let Γ : Path (G 0) (G 1) := ⟨⟨G, hG⟩, rfl, rfl⟩
  let bot := Γ.map (P.framedStandard ν).continuous
  have hso (L : Fin r → ℂ) : P.order (P.framedStandard ν L) = ν := by
    exact (P.order_eq_order (c := P.standardFamily ν) fun _ _ h => h).trans
      (P.order_standardFamily ν)
  let l := P.straightPath (P.raise c 1) (P.framedStandard ν (G 0)) (P.inHalfPlane_raise _)
    (P.inHalfPlane_standardFamily ν) (by simp [hso, ν])
  have hpt (i : Fin r) : c'.point i = c.point i := by
    have := hp 1 i
    rwa [p.target] at this
  have hc' : P.order c' = ν := P.order_eq_order fun i j h => by simpa [key, hpt] using h
  let m := P.straightPath (P.raise c' 1) (P.framedStandard ν (G 1)) (P.inHalfPlane_raise _)
    (P.inHalfPlane_standardFamily ν) (by simp [hso, hc'])
  have side (t : I) {z : P.PointFamily r} (hz : z = P.raise (p t) 1) (hin : P.InHalfPlane z)
      (ho : P.order z = P.order (P.framedStandard ν (G t))) (s : I) :
      P.straight z (P.framedStandard ν (G t)) hin (P.inHalfPlane_standardFamily ν)
        (injective_lineMapPoint ho) s = std (t, s) := by
    subst hz
    refine Subtype.ext (funext fun i => Prod.ext ?_ ?_)
    · simp [std, sp, straightPath, straight, framedStandard, PointFamily.point, position_raise,
        hp t i]
    · simp only [straight, std, framedStandard, ContinuousMap.coe_mk, PointFamily.framing, hexp]
      show Complex.exp (lineMapPoint (log ((p t).framing i)) (log ((p t).framing i)) s) = _
      rw [show ∀ w : ℂ, lineMapPoint w w s = w from fun w => by simp [lineMapPoint]; ring]
      · exact Complex.exp_log ((p t).2.2 i)
  have hbot : HoldsAlong W bot := by
    obtain ⟨K, hK⟩ : ∃ K : Fin r → ℤ,
        G 1 = (fun i => log (c'.framing i)) + fullTurns K := by
      have h1 (i : Fin r) : ∃ m : ℤ,
          G 1 i = log (c'.framing i) + m * (2 * Real.pi * Complex.I) := by
        refine Complex.exp_eq_exp_iff_exists_int.1 ?_
        rw [hexp, p.target, Complex.exp_log (c'.2.2 i)]
      choose K hK using h1
      exact ⟨K, funext hK⟩
    have hlog (z : P.PointFamily r) (i : Fin r) :
        log (z.framing i) = log (Complex.exp (log (z.framing i))) := by
      rw [Complex.exp_log (z.2.2 i)]
    have h₀ := (holdsOnLine_zero hinv hcanon ν (hlog c)).symm hinv
    have h₁ := (holdsOnLine_zero hinv hcanon ν (hlog c')).shift K
    rw [zero_add, ← hK] at h₁
    rw [← hG₀] at h₀
    exact HoldsAlong.of_homotopic
      ((SimplyConnectedSpace.paths_homotopic Γ (linePath (G 0) (G 1))).map (P.framedStandard ν))
      ((h₀.trans (holdsOnLine_fullTurns hinv hframe ν K)).trans h₁)
  have hord (t : I) : P.order (P.raise (p t) 1) = P.order (P.framedStandard ν (G t)) := by
    rw [order_raise, hso]
    exact P.order_eq_order fun i j h => by simpa [key, hp] using h
  have hsq := trans_homotopic_trans_of_square std q bot l m (fun t => ?_) (fun t => ?_)
    (fun s => side 0 (by simp) (P.inHalfPlane_raise _) (by simp [hso, ν]) s)
    (fun s => side 1 (by simp) (P.inHalfPlane_raise _) (by simp [hso, hc']) s)
  · exact HoldsAlong.of_trans_homotopic hinv hsq (holdsAlong_straight hinv hcanon _ _ _)
      (holdsAlong_straight hinv hcanon _ _ _) hbot
  · exact (P.straight_zero _ (P.framedStandard ν (G t)) (P.inHalfPlane_raise _)
      (P.inHalfPlane_standardFamily ν)
      (injective_lineMapPoint (hord t))).symm.trans (side t rfl (P.inHalfPlane_raise _) (hord t) 0)
  · exact (P.straight_one _ (P.framedStandard ν (G t)) (P.inHalfPlane_raise _)
      (P.inHalfPlane_standardFamily ν)
      (injective_lineMapPoint (hord t))).symm.trans (side t rfl (P.inHalfPlane_raise _) (hord t) 1)

end Framing

end GluingPattern

end Canon

end
