import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPointFamily
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Canonical paths of families of points

A family is raised by three into the upper half plane and then moved straight, which keeps its
points apart as their order is kept, to the standard family of that order, with every framing `1`.
Paths between families in the half plane which keep one order and framings in the slit plane are
homotopic, and along a path of families without jumps the canonical paths are compatible.

## Main definitions

* `Canon.GluingPattern.standardFamily`: the standard family of an order.
* `Canon.GluingPattern.raisePath`, `Canon.GluingPattern.straightPath`: the two kinds of paths.
* `Canon.GluingPattern.canonicalPath`: the canonical path of a family.

## Main results

* `Canon.GluingPattern.homotopic_of_inHalfPlane`: paths in one cell are homotopic, and, more
  generally, `homotopic_of_injective_lineMapPoint`, paths whose segments keep the points apart.
* `Canon.GluingPattern.canonicalPath_natural`: canonical paths agree along a path on which the
  positions are continuous.
-/

open Set Topology Filter Complex
open scoped unitInterval

noncomputable section

namespace Canon

/-- Two sides of a square in a space are homotopic to the other two. -/
theorem trans_homotopic_trans_of_square {X : Type*} [TopologicalSpace X] (H : C(I × I, X))
    {a b c d : X}
    (p : Path a b) (q : Path c d) (l : Path a c) (m : Path b d) (hp : ∀ t, p t = H (t, 0))
    (hq : ∀ t, q t = H (t, 1)) (hl : ∀ s, l s = H (0, s)) (hm : ∀ s, m s = H (1, s)) :
    (p.trans m).Homotopic (l.trans q) := by
  have hI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let Pb : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let Pt : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let Pl : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let Pr : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have ha : a = H (0, 0) := p.source.symm.trans (hp 0)
  have hd : d = H (1, 1) := q.target.symm.trans (hq 1)
  have e := ((SimplyConnectedSpace.paths_homotopic (Pb.trans Pr) (Pl.trans Pt)).map
    H).pathCast ha hd
  rw [Path.map_trans, Path.map_trans] at e
  convert e using 1 <;>
    (ext t
     simp only [Path.cast_coe, Path.trans_apply]
     split_ifs
     all_goals first
       | exact hp _
       | exact hq _
       | exact hl _
       | exact hm _)

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- All positions of a family are in the upper half plane. -/
def InHalfPlane (c : P.PointFamily r) : Prop :=
  ∀ i, 0 < (P.position (c.point i)).im

theorem mem_range_position_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ range P.position :=
  ⟨P.discMap ⟨z, Or.inl hz⟩, rfl⟩

theorem position_unfold_of_im_pos {z : ℂ} (hz : 0 < z.im) : P.position (P.unfold z) = z :=
  P.position_unfold (P.mem_range_position_of_im_pos hz)

/-- The standard family of an order: positions `k + I` in that order, framings `1`. -/
def standardFamily (ν : Equiv.Perm (Fin r)) : P.PointFamily r :=
  ⟨fun i => (P.unfold (((ν.symm i : ℕ) : ℂ) + Complex.I), 1), fun i j h => by
    have := congrArg P.position h
    simp only at this
    rw [P.position_unfold_of_im_pos (by simp), P.position_unfold_of_im_pos (by simp)] at this
    exact ν.symm.injective (Fin.ext (by exact_mod_cast add_right_cancel this)),
    fun _ => one_ne_zero⟩

theorem position_standardFamily (ν : Equiv.Perm (Fin r)) (i : Fin r) :
    P.position ((P.standardFamily ν).point i) = ((ν.symm i : ℕ) : ℂ) + Complex.I :=
  P.position_unfold_of_im_pos (by simp)

theorem inHalfPlane_standardFamily (ν : Equiv.Perm (Fin r)) :
    P.InHalfPlane (P.standardFamily ν) := fun i => by simp [position_standardFamily]

@[simp]
theorem order_standardFamily (ν : Equiv.Perm (Fin r)) : P.order (P.standardFamily ν) = ν :=
  P.order_eq_iff.2 fun a b hab => by
    simp only [Function.comp_apply, key, position_standardFamily, Equiv.symm_apply_apply]
    exact lexKey_lt_lexKey.2 (.inl (by simpa using hab))

/-- A family moved up by `3 s`. -/
def raise (c : P.PointFamily r) (s : I) : P.PointFamily r :=
  ⟨fun i => (P.unfold (P.position (c.point i) + ((3 * (s : ℝ) : ℝ) : ℂ) * Complex.I), c.framing i),
    fun i j h => by
      have := congrArg P.position h
      simp only at this
      rw [P.position_unfold (P.add_mul_I_mem_range_position _ (mul_nonneg (by norm_num) s.2.1)),
        P.position_unfold (P.add_mul_I_mem_range_position _ (mul_nonneg (by norm_num) s.2.1))]
        at this
      exact c.2.1 (P.injective_position (add_right_cancel this)), c.2.2⟩

theorem position_raise (c : P.PointFamily r) (s : I) (i : Fin r) :
    P.position ((P.raise c s).point i) =
      P.position (c.point i) + ((3 * (s : ℝ) : ℝ) : ℂ) * Complex.I :=
  P.position_unfold (P.add_mul_I_mem_range_position _ (mul_nonneg (by norm_num) s.2.1))

@[simp]
theorem raise_zero (c : P.PointFamily r) : P.raise c 0 = c := by
  refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
  simp [raise]

theorem inHalfPlane_raise (c : P.PointFamily r) : P.InHalfPlane (P.raise c 1) := fun i => by
  rw [position_raise]
  simp
  linarith [P.neg_two_le_im_position (c.point i)]

@[simp]
theorem order_raise (c : P.PointFamily r) (s : I) : P.order (P.raise c s) = P.order c :=
  P.order_eq_order fun i j h => by
    simp only [key, position_raise, lexKey_add_lt_lexKey_add]
    exact h

/-- Raising is continuous where the positions are. -/
theorem continuous_raise {Z : Type*} [TopologicalSpace Z] {f : Z → P.PointFamily r} {g : Z → I}
    (hf : Continuous f) (hp : ∀ i, Continuous fun z => P.position ((f z).point i))
    (hg : Continuous g) : Continuous fun z => P.raise (f z) (g z) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.prodMk ?_ ((PointFamily.continuous_framing i).comp hf)
  exact P.continuousOn_unfold.comp_continuous
    ((hp i).add ((continuous_ofReal.comp (continuous_const.mul
      (continuous_subtype_val.comp hg))).mul continuous_const))
    fun z => P.add_mul_I_mem_range_position _ (mul_nonneg (by norm_num) (g z).2.1)

/-- The path which raises a family by three. -/
def raisePath (c : P.PointFamily r) : Path c (P.raise c 1) where
  toFun := P.raise c
  continuous_toFun :=
    P.continuous_raise continuous_const (fun _ => continuous_const) continuous_id
  source' := P.raise_zero c
  target' := rfl

/-- A point of the straight line between two. -/
def lineMapPoint (z z' : ℂ) (s : I) : ℂ := ((1 - (s : ℝ) : ℝ) : ℂ) * z + ((s : ℝ) : ℂ) * z'

theorem im_lineMapPoint_pos {z z' : ℂ} (h : 0 < z.im) (h' : 0 < z'.im) (s : I) :
    0 < (lineMapPoint z z' s).im := by
  obtain ⟨h₀, h₁⟩ := s.2
  simp only [lineMapPoint, add_im, im_ofReal_mul]
  rcases h₀.eq_or_lt with e | e
  · simp [← e, h]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h.le) (mul_pos e h')

theorem lexKey_lineMapPoint_lt {z z' w w' : ℂ} (h : lexKey z < lexKey w)
    (h' : lexKey z' < lexKey w') (s : I) :
    lexKey (lineMapPoint z z' s) < lexKey (lineMapPoint w w' s) := by
  obtain ⟨h₀, h₁⟩ := s.2
  rcases h₀.eq_or_lt with e | e
  · simpa [lineMapPoint, ← e] using h
  rcases h₁.eq_or_lt with e₁ | e₁
  · simpa [lineMapPoint, e₁] using h'
  have t : 0 < 1 - (s : ℝ) := sub_pos.2 e₁
  rw [lexKey_lt_lexKey] at h h' ⊢
  simp only [lineMapPoint, add_re, add_im, re_ofReal_mul, im_ofReal_mul]
  rcases h with h | ⟨h, hi⟩ <;> rcases h' with h' | ⟨h', hi'⟩
  · exact .inl (by nlinarith)
  · exact .inl (by rw [h']; nlinarith)
  · exact .inl (by rw [h]; nlinarith)
  · exact .inr ⟨by rw [h, h'], by nlinarith⟩

variable {P} in
theorem injective_lineMapPoint {c c' : P.PointFamily r} (h : P.order c = P.order c') (s : I) :
    Function.Injective fun i =>
      lineMapPoint (P.position (c.point i)) (P.position (c'.point i)) s := by
  have hm : StrictMono fun k => lexKey (lineMapPoint (P.position (c.point (P.order c k)))
      (P.position (c'.point (P.order c k))) s) := fun a b hab =>
    lexKey_lineMapPoint_lt (P.strictMono_key_order c hab)
      (h ▸ P.strictMono_key_order c' hab) s
  intro i j e
  simpa using congrArg (P.order c) (hm.injective (a₁ := (P.order c).symm i)
    (a₂ := (P.order c).symm j) (by simpa using congrArg lexKey e))

/-- The family at a time of the straight motion between two families in the half plane, whose
segments keep the points apart. The framings move straight in the logarithm. -/
def straight (c c' : P.PointFamily r) (hc : P.InHalfPlane c) (hc' : P.InHalfPlane c')
    (h : ∀ s, Function.Injective fun i =>
      lineMapPoint (P.position (c.point i)) (P.position (c'.point i)) s) (s : I) :
    P.PointFamily r :=
  ⟨fun i => (P.unfold (lineMapPoint (P.position (c.point i)) (P.position (c'.point i)) s),
      Complex.exp (lineMapPoint (log (c.framing i)) (log (c'.framing i)) s)),
    fun i j e => by
      have := congrArg P.position e
      simp only at this
      rw [P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc i) (hc' i) s),
        P.position_unfold_of_im_pos (im_lineMapPoint_pos (hc j) (hc' j) s)] at this
      exact h s this,
    fun _ => Complex.exp_ne_zero _⟩

theorem straight_zero (c c' : P.PointFamily r) (hc hc' h) :
    P.straight c c' hc hc' h 0 = c := by
  refine Subtype.ext (funext fun i => Prod.ext ?_ ?_) <;>
    simp [straight, lineMapPoint, exp_log (c.2.2 i)]

theorem straight_one (c c' : P.PointFamily r) (hc hc' h) :
    P.straight c c' hc hc' h 1 = c' := by
  refine Subtype.ext (funext fun i => Prod.ext ?_ ?_) <;>
    simp [straight, lineMapPoint, exp_log (c'.2.2 i)]

theorem straight_self (c : P.PointFamily r) (hc hc' h) (s : I) :
    P.straight c c hc hc' h s = c := by
  have e : ∀ z : ℂ, lineMapPoint z z s = z := fun z => by simp [lineMapPoint]; ring
  refine Subtype.ext (funext fun i => Prod.ext ?_ ?_) <;> simp [straight, e, exp_log (c.2.2 i)]

/-- Straight motion is continuous where the positions and the logarithms of the framings are. -/
theorem continuous_straight {Z : Type*} [TopologicalSpace Z] {f f' : Z → P.PointFamily r}
    {g : Z → I} (hc : ∀ z, P.InHalfPlane (f z)) (hc' : ∀ z, P.InHalfPlane (f' z))
    (h : ∀ z s, Function.Injective fun i =>
      lineMapPoint (P.position ((f z).point i)) (P.position ((f' z).point i)) s)
    (hp : ∀ i, Continuous fun z => P.position ((f z).point i))
    (hp' : ∀ i, Continuous fun z => P.position ((f' z).point i))
    (hl : ∀ i, Continuous fun z => log ((f z).framing i))
    (hl' : ∀ i, Continuous fun z => log ((f' z).framing i)) (hg : Continuous g) :
    Continuous fun z => P.straight (f z) (f' z) (hc z) (hc' z) (h z) (g z) := by
  have hs : Continuous fun z => ((g z : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_subtype_val.comp hg)
  have hline : ∀ {u u' : Z → ℂ}, Continuous u → Continuous u' →
      Continuous fun z => lineMapPoint (u z) (u' z) (g z) := fun hu hu' => by
    simp only [lineMapPoint, ofReal_sub, ofReal_one]
    fun_prop
  refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ ?_) _
  · exact P.continuousOn_unfold.comp_continuous (hline (hp i) (hp' i)) fun z =>
      P.mem_range_position_of_im_pos (im_lineMapPoint_pos (hc z i) (hc' z i) (g z))
  · exact (hline (hl i) (hl' i)).cexp

/-- The straight path between two families in the half plane of one order. -/
def straightPath (c c' : P.PointFamily r) (hc : P.InHalfPlane c) (hc' : P.InHalfPlane c')
    (h : P.order c = P.order c') : Path c c' where
  toFun := P.straight c c' hc hc' (injective_lineMapPoint h)
  continuous_toFun := P.continuous_straight (fun _ => hc) (fun _ => hc')
    (fun _ => injective_lineMapPoint h)
    (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ => continuous_const) continuous_id
  source' := P.straight_zero c c' hc hc' _
  target' := P.straight_one c c' hc hc' _

/-- The canonical path of a family to the standard one of its order. -/
def canonicalPath (c : P.PointFamily r) : Path c (P.standardFamily (P.order c)) :=
  (P.raisePath c).trans (P.straightPath (P.raise c 1) _ (P.inHalfPlane_raise c)
    (P.inHalfPlane_standardFamily _) (by simp))

/-- The positions and the logarithms of the framings of a family that stays off the cocores, with
framings in the slit plane, move continuously. -/
theorem continuous_position_log {Z : Type*} [TopologicalSpace Z] {f : Z → P.PointFamily r}
    (hf : Continuous f) (hc : ∀ z i a, (f z).point i ∉ P.cocore a)
    (hs : ∀ z i, (f z).framing i ∈ slitPlane) :
    (∀ i, Continuous fun z => P.position ((f z).point i)) ∧
      ∀ i, Continuous fun z => log ((f z).framing i) :=
  ⟨fun i => continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := P.position)
      (P.continuousAt_position (hc z i)) ((PointFamily.continuous_point i).comp hf).continuousAt,
    fun i => ((PointFamily.continuous_framing i).comp hf).clog fun z => hs z i⟩

/-- Points in the half plane are off the cocores. -/
theorem notMem_cocore_of_inHalfPlane {c : P.PointFamily r} (hc : P.InHalfPlane c) (i : Fin r)
    (a : Fin n) : c.point i ∉ P.cocore a := by
  rintro ⟨w, hw, e⟩
  simp only [mem_ofPred_eq] at hw
  have := hc i
  rw [← e, position_bandMap, P.bandPosition_of_nonpos hw.le] at this
  simp [lowerEnd, hw] at this
  norm_num at this

/-- Paths in the half plane with framings in the slit plane are homotopic when they have the same
ends and at each time the segments between their points keep these apart. -/
theorem homotopic_of_injective_lineMapPoint {c c' : P.PointFamily r} (p q : Path c c')
    (hp : ∀ t, P.InHalfPlane (p t) ∧ ∀ i, (p t).framing i ∈ slitPlane)
    (hq : ∀ t, P.InHalfPlane (q t) ∧ ∀ i, (q t).framing i ∈ slitPlane)
    (hinj : ∀ t s, Function.Injective fun i =>
      lineMapPoint (P.position ((p t).point i)) (P.position ((q t).point i)) s) :
    p.Homotopic q := by
  have cp := P.continuous_position_log p.continuous
    (fun t i => P.notMem_cocore_of_inHalfPlane (hp t).1 i) fun t => (hp t).2
  have cq := P.continuous_position_log q.continuous
    (fun t i => P.notMem_cocore_of_inHalfPlane (hq t).1 i) fun t => (hq t).2
  have hc₁ : ∀ z : I × I, P.InHalfPlane (p z.1) := fun z => (hp z.1).1
  have hc₂ : ∀ z : I × I, P.InHalfPlane (q z.1) := fun z => (hq z.1).1
  have hcont : Continuous fun z : I × I =>
      P.straight (p z.1) (q z.1) (hc₁ z) (hc₂ z) (hinj z.1) z.2 :=
    P.continuous_straight hc₁ hc₂ (fun z => hinj z.1) (fun i => (cp.1 i).comp continuous_fst)
      (fun i => (cq.1 i).comp continuous_fst) (fun i => (cp.2 i).comp continuous_fst)
      (fun i => (cq.2 i).comp continuous_fst) continuous_snd
  let H : C(I × I, P.PointFamily r) := ⟨_, hcont⟩
  have key : ∀ (x y : P.PointFamily r) hx hy hxy s, x = y → P.straight x y hx hy hxy s = x := by
    rintro x y hx hy hxy s rfl
    exact P.straight_self x hx hy hxy s
  have := trans_homotopic_trans_of_square H p q (Path.refl c) (Path.refl c')
    (fun t => (P.straight_zero _ _ (hc₁ (t, 0)) (hc₂ (t, 0)) (hinj t)).symm)
    (fun t => (P.straight_one _ _ (hc₁ (t, 1)) (hc₂ (t, 1)) (hinj t)).symm)
    (fun s => ((key _ _ (hc₁ (0, s)) (hc₂ (0, s)) (hinj 0) s
      (p.source.trans q.source.symm)).trans p.source).symm)
    (fun s => ((key _ _ (hc₁ (1, s)) (hc₂ (1, s)) (hinj 1) s
      (p.target.trans q.target.symm)).trans p.target).symm)
  exact Path.Homotopic.trans ⟨(Path.Homotopy.transRefl p).symm⟩
    (this.trans ⟨Path.Homotopy.reflTrans q⟩)

/-- Paths in the half plane which keep one order and framings in the slit plane are homotopic
when they have the same ends. -/
theorem homotopic_of_inHalfPlane {c c' : P.PointFamily r} (p q : Path c c')
    (hp : ∀ t, P.InHalfPlane (p t) ∧ ∀ i, (p t).framing i ∈ slitPlane)
    (hq : ∀ t, P.InHalfPlane (q t) ∧ ∀ i, (q t).framing i ∈ slitPlane)
    (hord : ∀ t, P.order (p t) = P.order (q t)) : p.Homotopic q :=
  P.homotopic_of_injective_lineMapPoint p q hp hq fun t => injective_lineMapPoint (hord t)

/-- Along a path of families with continuous positions, framings in the slit plane and one order,
the canonical paths agree. -/
theorem canonicalPath_natural {c c' : P.PointFamily r} (p : Path c c')
    (hpos : ∀ i, Continuous fun t => P.position ((p t).point i))
    (hs : ∀ t i, (p t).framing i ∈ slitPlane)
    (hord : ∀ t, P.order (p t) = P.order c) (h' : P.order c' = P.order c) :
    (p.trans ((P.canonicalPath c').cast rfl (congrArg P.standardFamily h'.symm))).Homotopic
      (P.canonicalPath c) := by
  have hlog (i : Fin r) : Continuous fun t => log ((p t).framing i) :=
    ((PointFamily.continuous_framing i).comp p.continuous).clog fun t => hs t i
  let ν := P.order c
  let γ₁ : ∀ t : I, Path (p t) (P.raise (p t) 1) := fun t => P.raisePath (p t)
  let γ₂ : ∀ t : I, Path (P.raise (p t) 1) (P.standardFamily ν) := fun t =>
    P.straightPath _ _ (P.inHalfPlane_raise _) (P.inHalfPlane_standardFamily _) (by simp [hord, ν])
  have h₁ : Continuous ↿γ₁ := P.continuous_raise (f := fun z : I × I => p z.1)
    (p.continuous.comp continuous_fst) (fun i => (hpos i).comp continuous_fst) continuous_snd
  have h₂ : Continuous ↿γ₂ := P.continuous_straight (f := fun z : I × I => P.raise (p z.1) 1)
    (f' := fun _ => P.standardFamily ν) (fun _ => P.inHalfPlane_raise _)
    (fun _ => P.inHalfPlane_standardFamily _) (fun _ => injective_lineMapPoint (by simp [hord, ν]))
    (fun i => by simpa only [position_raise, Function.comp_def] using
      ((continuous_add_const _).comp ((hpos i).comp continuous_fst)))
    (fun i => continuous_const) (fun i => (hlog i).comp continuous_fst)
    (fun i => continuous_const) continuous_snd
  let H : C(I × I, P.PointFamily r) :=
    ⟨fun z => (γ₁ z.1).trans (γ₂ z.1) z.2, Path.trans_continuous_family γ₁ h₁ γ₂ h₂⟩
  have key : ∀ (x y : P.PointFamily r) (e : x = y) (τ : Equiv.Perm (Fin r)) (he : ν = τ)
      (hx : P.order y = τ) (ho : P.order (P.raise x 1) = P.order (P.standardFamily ν)) (s : I),
      ((P.raisePath x).trans (P.straightPath _ _ (P.inHalfPlane_raise x)
        (P.inHalfPlane_standardFamily ν) ho)) s = P.canonicalPath y s := by
    rintro x y rfl τ rfl hx ho s
    have : ∀ (τ : Equiv.Perm (Fin r)) (_ : ν = τ) ho',
        ((P.raisePath x).trans (P.straightPath _ _ (P.inHalfPlane_raise x)
          (P.inHalfPlane_standardFamily ν) ho)) s =
        ((P.raisePath x).trans (P.straightPath _ _ (P.inHalfPlane_raise x)
          (P.inHalfPlane_standardFamily τ) ho')) s := by
      rintro τ rfl ho'
      rfl
    exact this _ hx.symm _
  have := trans_homotopic_trans_of_square H p (Path.refl (P.standardFamily ν)) (P.canonicalPath c)
    ((P.canonicalPath c').cast rfl (congrArg P.standardFamily h'.symm))
    (fun t => ((γ₁ t).trans (γ₂ t)).source.symm) (fun t => ((γ₁ t).trans (γ₂ t)).target.symm)
    (fun s => (key _ _ p.source _ rfl rfl _ s).symm)
    (fun s => (key _ _ p.target _ rfl h' _ s).symm)
  exact this.trans ⟨Path.Homotopy.transRefl _⟩

end GluingPattern

end Canon

end
