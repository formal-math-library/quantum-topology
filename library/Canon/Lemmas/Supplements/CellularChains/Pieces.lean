/-
The cocycles of discs and annuli.
-/
import Canon.Lemmas.Supplements.CellularChains.Surface

/-!
# The cocycles of discs and annuli

The first cohomology of a union of discs and annuli has a basis of cocycles that count the turns
around one annulus.

## Main definitions

* `Supplements.winding`: the cocycle that counts the turns around a piece.
* `Supplements.IsPieces`: discs and annuli with points on their boundary circles.

## Main results

* `Supplements.IsPieces.isNodalData`
-/

open Set Topology DetCohomology StatementNotions.OpenModuli

noncomputable section

namespace Supplements

/-- A cocycle on the disc is a coboundary. -/
theorem exists_primitive_disc (c : relCocycles (∅ : Set (Metric.closedBall (0 : ℂ) 1))) :
    ∃ f : Metric.closedBall (0 : ℂ) 1 → ℤ, ∀ {x y} (r : Path x y), c.1 _ _ r = f y - f x := by
  let F : (ContinuousMap.id (Metric.closedBall (0 : ℂ) 1)).Homotopy (.const _ ⟨0, by simp⟩) :=
    { toFun := fun p => ⟨(1 - p.1 : ℝ) • (p.2 : ℂ), by
        have h := mem_closedBall_zero_iff.1 p.2.2
        have h₁ := sub_nonneg.2 p.1.2.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h₁]
        nlinarith [p.1.2.1, norm_nonneg (p.2 : ℂ)]⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp }
  refine ⟨fun x => -c.1 _ _ (F.evalAt x), fun r => ?_⟩
  rw [eq_sub_of_homotopy F c.2 r ((VanKampen.congr_of_forall_eq c.1 _ (Path.refl ⟨0, by simp⟩)
    fun _ => rfl).trans (c.2.refl _))]
  ring

/-- The cocycle that counts the turns around the annulus. -/
def ringCocycle : relCocycles (∅ : Set Ring) := exists_cocycle_ring.choose

theorem ringCocycle_loop : ringCocycle.1 _ _ ringLoop = 1 := exists_cocycle_ring.choose_spec

variable {ι : Type} {P : ι → Set ℂ}

open Classical in
/-- The map to an annulus that is constant on the other pieces. -/
def toRing (i : ι) (h : P i = Ring) : C(Σ i, P i, Ring) where
  toFun x := if e : x.1 = i then ⟨x.2, h.le (e ▸ x.2.2)⟩ else ⟨1, by norm_num⟩
  continuous_toFun := by
    refine continuous_sigma fun j => ?_
    by_cases e : j = i
    · simp only [e, dite_true]
      fun_prop
    · simp only [e, dite_false]
      fun_prop

/-- The inclusion of an annulus. -/
def ofRing (i : ι) (h : P i = Ring) : C(Ring, Σ i, P i) where
  toFun z := ⟨i, z, h.ge z.2⟩
  continuous_toFun := continuous_sigmaMk.comp (by fun_prop)

theorem coe_toRing {i : ι} (h : P i = Ring) {x : Σ i, P i} (e : x.1 = i) :
    (toRing i h x : ℂ) = x.2 :=
  congrArg Subtype.val (dif_pos e)

theorem toRing_of_ne {i : ι} (h : P i = Ring) {x : Σ i, P i} (e : x.1 ≠ i) :
    toRing i h x = ⟨1, by norm_num⟩ :=
  dif_neg e

open Classical in
/-- The cocycle that counts the turns around the piece `i`; it is zero if this is no annulus. -/
def winding (P : ι → Set ℂ) (i : ι) : relCocycles (∅ : Set (Σ i, P i)) :=
  if h : P i = Ring then (relRestrict (toRing i h) (mapsTo_empty _ ∅)).φ₁ ringCocycle else 0

open Classical in
theorem winding_loop (i j : ι) (h : P j = Ring) :
    (winding P i).1 _ _ (ringLoop.map (ofRing j h).continuous) = if i = j then 1 else 0 := by
  by_cases hi : P i = Ring
  · rw [winding, dif_pos hi]
    by_cases e : i = j
    · subst e
      rw [if_pos rfl, ← ringCocycle_loop]
      exact VanKampen.congr_of_forall_eq ringCocycle.1 _ _ fun t =>
        Subtype.ext (coe_toRing (x := ofRing i h _) h rfl)
    · rw [if_neg e, ← ringCocycle.2.refl ⟨1, by norm_num⟩]
      exact VanKampen.congr_of_forall_eq ringCocycle.1 _ _ fun t =>
        toRing_of_ne hi (x := ofRing j h _) (Ne.symm e)
  · rw [winding, dif_neg hi, if_neg fun e : i = j => hi (e ▸ h)]
    rfl

theorem winding_ne_zero {i : ι} : winding P i ≠ 0 ↔ P i = Ring := by
  refine ⟨fun h => by_contra fun h' => h (dif_neg h'), fun h h' => ?_⟩
  have := winding_loop i i h
  rw [h', if_pos rfl] at this
  exact zero_ne_one this

/-- Paths do not leave the pieces. -/
theorem fst_apply {x y : Σ i, P i} (p : Path x y) (t : unitInterval) : (p t).1 = x.1 := by
  have hx : IsClopen (Sigma.fst ⁻¹' {x.1} : Set (Σ i, P i)) :=
    ⟨isClosed_sigma_iff.2 fun j => isClosed_const (p := j = x.1),
      isOpen_sigma_iff.2 fun j => isOpen_const (p := j = x.1)⟩
  exact (isPreconnected_range p.continuous).subset_isClopen hx ⟨x, ⟨0, p.source⟩, rfl⟩ ⟨t, rfl⟩

theorem fst_eq_of_path {x y : Σ i, P i} (p : Path x y) : x.1 = y.1 := by
  rw [← fst_apply p 1, p.target]

/-- The pieces are discs and annuli, or empty for nodes and outgoing points, which lie on boundary
circles. Several nodes may share their second point, so that more than two points are glued: the
results below hold for these as well. -/
structure IsPieces (P : ι → Set ℂ) (pt : ι → Option ((Σ i, P i) × Option (Σ i, P i))) : Prop where
  shape : ∀ i, P i = Metric.closedBall 0 1 ∨ P i = Ring ∨ P i = ∅
  eq_empty : ∀ i, pt i ≠ none → P i = ∅
  norm_eq : ∀ i z t, pt i = some (z, t) → ‖(z.2 : ℂ)‖ = 1
  norm_partner : ∀ i z q, pt i = some (z, some q) → ‖(q.2 : ℂ)‖ = 1
  inj : ∀ {i j z t t'}, pt i = some (z, t) → pt j = some (z, t') → i = j
  partner : ∀ {i j z q t}, pt i = some (z, some q) → pt j ≠ some (q, t)

theorem isPathConnected_ring : IsPathConnected Ring := by
  have h : Ring = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
      (Icc (1 / 2) 1 ×ˢ univ) := by
    ext z
    refine ⟨fun hz => ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
    rintro ⟨p, ⟨hp, -⟩, rfl⟩
    have : ‖(p.1 : ℂ) * Complex.exp (p.2 * Complex.I)‖ = p.1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (one_half_pos.le.trans hp.1)]
    exact ⟨hp.1.trans_eq this.symm, this.trans_le hp.2⟩
  rw [h]
  refine IsPathConnected.image ?_ (by fun_prop)
  exact ((convex_Icc _ _).prod convex_univ).isPathConnected ⟨(1, 0), by norm_num, trivial⟩

theorem nonempty_path {T : Set ℂ} (hT : T = Metric.closedBall 0 1 ∨ T = Ring ∨ T = ∅) (x y : T) :
    Nonempty (Path x y) := by
  have h : IsPathConnected T := by
    rcases hT with rfl | rfl | rfl
    · exact (convex_closedBall 0 1).isPathConnected ⟨0, by simp⟩
    · exact isPathConnected_ring
    · exact absurd x.2 (notMem_empty _)
  have := isPathConnected_iff_pathConnectedSpace.1 h
  exact ⟨PathConnectedSpace.somePath x y⟩

/-- A cocycle on a piece is a coboundary if it vanishes on the circle of an annulus. -/
theorem exists_primitive {T : Set ℂ} (hT : T = Metric.closedBall 0 1 ∨ T = Ring ∨ T = ∅)
    (c : relCocycles (∅ : Set T))
    (hc : ∀ h : T = Ring, c.1 _ _ (ringLoop.map (continuous_inclusion h.ge)) = 0) :
    ∃ f : T → ℤ, ∀ {x y} (r : Path x y), c.1 _ _ r = f y - f x := by
  rcases hT with rfl | rfl | rfl
  · exact exists_primitive_disc c
  · exact exists_primitive_ring c (hc rfl)
  · exact ⟨0, fun {x} => absurd x.2 (notMem_empty _)⟩

theorem IsPieces.isNodalData [Fintype ι] {pt : ι → Option ((Σ i, P i) × Option (Σ i, P i))}
    (h : IsPieces P pt) : IsNodalData Sigma.fst pt (winding P) where
  joined x y := by
    refine ⟨fun ⟨p⟩ => fst_eq_of_path p, fun e => ?_⟩
    obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    obtain rfl : i = j := e
    exact (nonempty_path (h.shape i) x y).map fun p => p.map continuous_sigmaMk
  inj := h.inj
  partner := h.partner
  free n := by
    obtain ⟨i, x⟩ := n
    have hi : (1 / 2 : ℂ) ∈ P i := by
      rcases h.shape i with h | h | h
      · rw [h]
        norm_num
      · rw [h]
        norm_num
      · exact absurd (h.le x.2) (notMem_empty _)
    refine ⟨⟨i, _, hi⟩, rfl, fun j t hj => ?_⟩
    have := h.norm_eq _ _ _ hj
    norm_num at this
  wind_eq_zero i hi := by
    by_contra h'
    have := (winding_ne_zero.1 h').symm.trans (h.eq_empty i hi)
    exact notMem_empty _ (this.le (show (1 : ℂ) ∈ Ring by norm_num))
  span c := by
    classical
    let y : ι → ℤ := fun i => if h : P i = Ring then
      c.1 _ _ (ringLoop.map (ofRing i h).continuous) else 0
    let c' := c - ∑ i, y i • winding P i
    have hc' : ∀ {x y' : Σ i, P i} (p : Path x y'),
        c'.1 _ _ p = c.1 _ _ p - ∑ i, y i * (winding P i).1 _ _ p := fun p => by
      simp [c', AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have hp : ∀ i, ∃ f : P i → ℤ, ∀ {x y} (r : Path x y),
        ((relRestrict ⟨_, continuous_sigmaMk⟩ (mapsTo_empty (Sigma.mk i) ∅)).φ₁ c').1 _ _ r =
          f y - f x := fun i => by
      refine exists_primitive (h.shape i) _ fun hi => ?_
      refine (VanKampen.congr_of_forall_eq c'.1 _ (ringLoop.map (ofRing i hi).continuous)
        fun _ => rfl).trans ((hc' _).trans ?_)
      rw [Finset.sum_eq_single i, winding_loop, if_pos rfl, mul_one, sub_eq_zero]
      · change _ = if h : P i = Ring then _ else 0
        rw [dif_pos hi]
      · intro j _ hj
        rw [winding_loop, if_neg hj, mul_zero]
      · simp
    choose g hg using hp
    refine ⟨y, fun x => g x.1 x.2, sub_eq_iff_eq_add'.1 (Subtype.ext (funext fun a => funext fun b =>
      funext fun p => ?_))⟩
    change c'.1 _ _ p = g b.1 b.2 - g a.1 a.2
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    obtain rfl : i = j := fst_eq_of_path p
    have hi : IsOpenEmbedding (Sigma.mk (β := fun i => P i) i) := .sigmaMk
    have hr : ∀ t, p t ∈ range (Sigma.mk (β := fun i => P i) i) := fun t => by
      have := fst_apply p t
      generalize p t = z at this
      obtain ⟨k, z⟩ := z
      obtain rfl : k = i := this
      exact ⟨z, rfl⟩
    have hs : ∀ (z : P i) (h : (⟨i, z⟩ : Σ i, P i) ∈ range (Sigma.mk i)),
        hi.toHomeomorph.symm ⟨⟨i, z⟩, h⟩ = z := fun z h => by
      rw [Homeomorph.symm_apply_eq]
      rfl
    exact (VanKampen.congr_of_forall_eq c'.1 _ ((liftPath hi p hr).map continuous_sigmaMk)
      fun t => (apply_liftPath hi p hr t).symm).trans ((hg i (liftPath hi p hr)).trans
        (congrArg₂ (fun z z' => g i z - g i z') (hs b _) (hs a _)))
  indep y g hg i hi := by
    classical
    have hi := winding_ne_zero.1 hi
    have := congrFun (congrFun (congrFun (congrArg Subtype.val hg) _) _)
      (ringLoop.map (ofRing i hi).continuous)
    rw [pathDiff_apply, sub_self, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_apply] at this
    rw [← this, Finset.sum_eq_single i]
    · exact (mul_one _).symm.trans (congrArg (y i * ·) ((winding_loop i i hi).trans (if_pos rfl)).symm)
    · exact fun j _ hj => (congrArg (y j * ·) ((winding_loop j i hi).trans (if_neg hj))).trans
        (mul_zero _)
    · simp

end Supplements
