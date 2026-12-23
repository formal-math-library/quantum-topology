import Canon.Lemmas.Surface.PolygonHausdorff
import Canon.Lemmas.Surface.PolygonAngle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# The chords between glued sides generate the first homology of the polygon model

The closed surface `Canon.Skein.ClosedSurface g` is the closed disc with the sides of the polygon
with `4 g` sides glued in pairs: the side `k` with `k % 4 < 2` is glued to the side `k + 2`.  The
chord between the midpoints of two glued sides becomes a loop of the surface.  An additive
homotopy invariant function `c` of paths that kills these loops kills every loop
(`Surface.polygonModel_loop_eq_zero`): this is the form, free of a model of homology, in which
these loops generate the first homology.

The proof finds a potential of `c`: a function `D` of the points with `c γ = D y - D x` for
every path `γ` from `x` to `y` (`Surface.polygonModel_exists_potential`).  The disc is simply
connected, so `c` has a potential on the disc; it is the same at glued points, since it changes by
the same amount along two glued sides and agrees at their midpoints.  The surface is covered by three open sets: the open cell, and the classes of the
points off the rays through the midpoints of the sides and of those off the rays through the
corners.  Each of them deforms along images of paths of the disc to a finite set, so `D` is a
potential on each of them, hence on the surface.
-/

noncomputable section

open Canon.Skein (polygonCode)
open Complex Set Topology unitInterval

namespace Surface

variable {g : ℕ}

local instance : SimplyConnectedSpace Canon.Skein.Disc :=
  have : ContractibleSpace Canon.Skein.Disc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  inferInstance

/-- The point `exp (2 π i t)` in the closed disc. -/
private def turnPoint (t : ℝ) : Canon.Skein.Disc :=
  ⟨Circle.exp (2 * Real.pi * t), circleExp_mem_closedBall _⟩

/-- The complex number under `turnPoint t`. -/
private theorem coe_turnPoint (t : ℝ) : (turnPoint t : ℂ) = Circle.exp (2 * Real.pi * t) := rfl

/-- The point `turnPoint t` lies on the unit circle. -/
private theorem norm_turnPoint (t : ℝ) : ‖(turnPoint t : ℂ)‖ = 1 := Circle.norm_coe _

/-! ### The gluing of the sides -/

/-- The code of the boundary point at the position `s` of the side `k`. -/
private theorem polygonCode_turnPoint {k : ℕ} (hk : k < 4 * g) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    polygonCode g (turnPoint ((k + s) / (4 * g))) = if s = 0 then .inr none else
      .inr (some (k / 4, k % 2 == 1, if k % 4 < 2 then s else 1 - s)) := by
  have hg : 0 < g := by omega
  have h1 : (k : ℝ) + 1 ≤ 4 * g := mod_cast hk
  rw [polygonCode, Canon.Skein.polygonEdgeCode, if_neg (by rw [norm_turnPoint]; exact lt_irrefl 1),
    coe_turnPoint, polygonParam_circleExp hg (add_nonneg k.cast_nonneg hs.1) (by linarith [hs.2]),
    show Int.fract ((k : ℝ) + s) = s by
      rw [Int.fract_natCast_add]
      exact Int.fract_eq_self.2 ⟨hs.1, hs.2⟩,
    show ⌊(k : ℝ) + s⌋₊ = k from
      (Nat.floor_eq_iff (add_nonneg k.cast_nonneg hs.1)).2 ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  split_ifs <;> rfl

/-- The power of order `4 g` of a boundary point knows its position in its side. -/
private theorem turnPoint_pow (hg : 0 < g) (x : ℝ) :
    (turnPoint (x / (4 * g)) : ℂ) ^ (4 * g) = Circle.exp (2 * Real.pi * x) := by
  have hg0 : (g : ℝ) ≠ 0 := by positivity
  rw [coe_turnPoint, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  rw [← mul_assoc]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  push_cast
  field_simp

/-- Every boundary point has a side and a position in it. -/
private theorem exists_eq_turnPoint (hg : 0 < g) {a : Canon.Skein.Disc} (ha : ‖(a : ℂ)‖ = 1) :
    ∃ k : ℕ, k < 4 * g ∧ ∃ s ∈ Ico (0 : ℝ) 1, a = turnPoint ((k + s) / (4 * g)) := by
  have hg' : (0 : ℝ) < 4 * g := by positivity
  have hpi := Real.pi_pos
  set v := Int.fract (arg (a : ℂ) / (2 * Real.pi)) with hv
  have hv0 : 0 ≤ v := Int.fract_nonneg _
  have hv1 : v < 1 := Int.fract_lt_one _
  refine ⟨⌊4 * g * v⌋₊, ?_, Int.fract (4 * g * v),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Subtype.ext ?_⟩
  · exact (Nat.floor_lt (by positivity)).2 (by push_cast; nlinarith)
  · rw [natCast_floor_eq_intCast_floor (by positivity), Int.floor_add_fract,
      mul_div_cancel_left₀ v hg'.ne', coe_turnPoint,
      show Circle.exp (2 * Real.pi * v) = Circle.exp (arg (a : ℂ)) from Circle.exp_eq_exp.2
        ⟨-⌊arg (a : ℂ) / (2 * Real.pi)⌋, by rw [hv, Int.fract]; push_cast; field_simp; ring⟩,
      Circle.coe_exp]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (a : ℂ), ha, Complex.ofReal_one, one_mul]

/-- A boundary point whose power of order `4 g` is `1` is coded as a corner. -/
private theorem polygonCode_of_pow_eq_one {a : Canon.Skein.Disc} (ha : ‖(a : ℂ)‖ = 1)
    (h : (a : ℂ) ^ (4 * g) = 1) : polygonCode g a = .inr none := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [polygonCode, Canon.Skein.polygonEdgeCode, ha]
  · obtain ⟨k, hk, s, hs, rfl⟩ := exists_eq_turnPoint hg ha
    rw [polygonCode_turnPoint hk hs, if_pos]
    rw [turnPoint_pow hg, Circle.coe_eq_one, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    have e : (k : ℝ) + s = n := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (hn.trans (mul_comm _ _))
    have := congrArg Int.fract e
    rwa [Int.fract_natCast_add, Int.fract_intCast, Int.fract_eq_self.2 ⟨hs.1, hs.2⟩] at this

/-- Glued sides carry the same points, the ends included. -/
private theorem mk_turnPoint_partner {m : ℕ} (hm : m < 4 * g) (hm2 : m % 4 < 2) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Quotient.mk (Setoid.ker (polygonCode g)) (turnPoint ((m + r) / (4 * g))) =
      Quotient.mk (Setoid.ker (polygonCode g)) (turnPoint ((m + 3 - r) / (4 * g))) := by
  refine Quotient.sound (show polygonCode g _ = polygonCode g _ from ?_)
  have corner : ∀ n : ℕ, polygonCode g (turnPoint ((n : ℝ) / (4 * g))) = .inr none := fun n =>
    polygonCode_of_pow_eq_one (norm_turnPoint _) (by
      rw [turnPoint_pow (by omega), Circle.coe_eq_one, Circle.exp_eq_one]
      exact ⟨n, by push_cast; ring⟩)
  rcases hr.1.eq_or_lt with rfl | h0
  · rw [add_zero, sub_zero, show (m : ℝ) + 3 = (m + 3 : ℕ) by norm_cast, corner, corner]
  rcases hr.2.eq_or_lt with rfl | h1
  · rw [show (m : ℝ) + 3 - 1 = (m + 2 : ℕ) by push_cast; ring,
      show (m : ℝ) + 1 = (m + 1 : ℕ) by norm_cast, corner, corner]
  · rw [show (m : ℝ) + 3 - r = (m + 2 : ℕ) + (1 - r) by push_cast; ring,
      polygonCode_turnPoint hm ⟨hr.1, h1⟩,
      polygonCode_turnPoint (by omega) ⟨by linarith, by linarith⟩, if_neg h0.ne',
      if_neg (sub_ne_zero.2 h1.ne'), if_pos hm2, if_neg (by omega : ¬(m + 2) % 4 < 2),
      sub_sub_cancel, show (m + 2) / 4 = m / 4 by omega, show (m + 2) % 2 = m % 2 by omega]

/-- Two glued points are equal, or two corners, or opposite points of two glued sides. -/
private theorem mk_eq_mk_cases {a b : Canon.Skein.Disc}
    (h : Quotient.mk (Setoid.ker (polygonCode g)) a = Quotient.mk (Setoid.ker (polygonCode g)) b) :
    a = b ∨ (‖(a : ℂ)‖ = 1 ∧ ‖(b : ℂ)‖ = 1 ∧ (a : ℂ) ^ (4 * g) = 1 ∧ (b : ℂ) ^ (4 * g) = 1) ∨
      ∃ m : ℕ, m < 4 * g ∧ m % 4 < 2 ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
        (a = turnPoint ((m + r) / (4 * g)) ∧ b = turnPoint ((m + 3 - r) / (4 * g))) ∨
        (b = turnPoint ((m + r) / (4 * g)) ∧ a = turnPoint ((m + 3 - r) / (4 * g))) := by
  have hc : polygonCode g a = polygonCode g b := Setoid.mk_ker_eq_mk_ker_iff.1 h
  unfold polygonCode at hc
  split_ifs at hc with ha hb
  · exact Or.inl (Subtype.ext (Sum.inl.inj hc))
  have ha1 := le_antisymm (mem_closedBall_zero_iff.1 a.2) (not_lt.1 ha)
  have hb1 := le_antisymm (mem_closedBall_zero_iff.1 b.2) (not_lt.1 ‹_›)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact Or.inr (Or.inl ⟨ha1, hb1, pow_zero _, pow_zero _⟩)
  obtain ⟨k, hk, s, hs, rfl⟩ := exists_eq_turnPoint hg ha1
  obtain ⟨l, hl, t, ht, rfl⟩ := exists_eq_turnPoint hg hb1
  have hc := Setoid.mk_ker_eq_mk_ker_iff.1 h
  rw [polygonCode_turnPoint hk hs, polygonCode_turnPoint hl ht] at hc
  have hpow : ∀ n : ℕ, (turnPoint (((n : ℝ) + 0) / (4 * g)) : ℂ) ^ (4 * g) = 1 := fun n => by
    rw [turnPoint_pow hg, Circle.coe_eq_one, Circle.exp_eq_one]
    exact ⟨n, by push_cast; ring⟩
  rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
  · exact Or.inr (Or.inl ⟨ha1, hb1, hpow k, hpow l⟩)
  · simp [ht0.ne'] at hc
  · simp [hs0.ne'] at hc
  rw [if_neg hs0.ne', if_neg ht0.ne'] at hc
  simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨h4, h2, hpos⟩ := hc
  have h2 : k % 2 = l % 2 := by
    rcases Nat.mod_two_eq_zero_or_one k with hk' | hk' <;>
      rcases Nat.mod_two_eq_zero_or_one l with hl' | hl' <;> simp_all
  split_ifs at hpos with hk4 hl4 hl4
  · exact Or.inl (by rw [show k = l by omega, hpos])
  · obtain rfl : l = k + 2 := by omega
    refine Or.inr (Or.inr ⟨k, hk, hk4, s, ⟨hs0, hs.2⟩, Or.inl ⟨rfl, ?_⟩⟩)
    rw [show (k : ℝ) + 3 - s = (k + 2 : ℕ) + t by push_cast; linarith]
  · obtain rfl : k = l + 2 := by omega
    refine Or.inr (Or.inr ⟨l, hl, hl4, t, ⟨ht0, ht.2⟩, Or.inr ⟨rfl, ?_⟩⟩)
    rw [show (l : ℝ) + 3 - t = (l + 2 : ℕ) + s by push_cast; linarith]
  · exact Or.inl (by rw [show k = l by omega, show s = t by linarith])

/-! ### Additive homotopy invariant functions of paths -/

section Potential

variable {X : Type} [TopologicalSpace X] {A : Type*} [AddCommGroup A]
  {c : ∀ {a b : X}, Path a b → A}

omit [AddCommGroup A] in
/-- Such a function only sees the points of a path. -/
private theorem congr_of_coe_eq {a b a' b' : X} (γ : Path a b) (δ : Path a' b')
    (h : ∀ t, γ t = δ t) : c γ = c δ := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  rw [show γ = δ from Path.ext (funext h)]

/-- Such a function is zero on a constant path. -/
private theorem apply_eq_zero_of_const
    (htrans : ∀ {a b d : X} (γ : Path a b) (δ : Path b d), c (γ.trans δ) = c γ + c δ)
    {a b : X} (γ : Path a b) (h : ∀ t, γ t = a) : c γ = 0 := by
  have e := htrans (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl, left_eq_add] at e
  rw [congr_of_coe_eq (c := c) γ (Path.refl a) h, e]

/-- A potential on each of open sets covering the space is a potential on the space. -/
private theorem eq_sub_of_cover
    (htrans : ∀ {a b d : X} (γ : Path a b) (δ : Path b d), c (γ.trans δ) = c γ + c δ)
    (hhom : ∀ {a b : X} {γ δ : Path a b}, γ.Homotopic δ → c γ = c δ)
    {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {D : X → A}
    (hloc : ∀ i {a b : X} (γ : Path a b), (∀ t, γ t ∈ U i) → c γ = D b - D a)
    {a b : X} (γ : Path a b) : c γ = D b - D a := by
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    fun s _ => mem_iUnion.2 (hcov (γ s))
  have key : ∀ m, c (γ.subpath 0 (t m)) = D (γ (t m)) - D (γ 0) := by
    intro m
    induction m with
    | zero => rw [ht0, Path.subpath_self, sub_self,
        apply_eq_zero_of_const (c := c) htrans _ fun _ => rfl]
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      rw [← hhom ⟨Path.Homotopy.subpathTransSubpath γ 0 (t m) (t (m + 1))⟩, htrans, ih,
        hloc i (γ.subpath (t m) (t (m + 1))) fun s => ?_]
      · abel
      · have hs : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ (htmono m.le_succ)] at hs
        obtain ⟨r, hr, hrs⟩ := hs
        exact hrs ▸ hi hr
  have h1 := key n
  rw [hn n le_rfl, congr_of_coe_eq (c := c) (γ.subpath 0 1) γ fun s => by simp] at h1
  rw [h1, γ.source, γ.target]

/-- **Potentials on a set that deforms to a finite set.**  Let `q` be a quotient map, `S` an open
saturated set, and `F` a deformation of `S` that respects `q` and ends over a finite set.  A
potential for the images of paths under `q` is a potential for the paths in the image of `S`. -/
private theorem eq_sub_of_deformation [T1Space X]
    (htrans : ∀ {a b d : X} (γ : Path a b) (δ : Path b d), c (γ.trans δ) = c γ + c δ)
    (hhom : ∀ {a b : X} {γ δ : Path a b}, γ.Homotopic δ → c γ = c δ)
    {Z : Type} [TopologicalSpace Z] {q : Z → X} (hq : IsQuotientMap q) {D : X → A}
    (hD : ∀ {z z' : Z} (α : Path z z'), c (α.map hq.continuous) = D (q z') - D (q z))
    {S : Set Z} (hS : IsOpen S) (hsat : ∀ ⦃z z' : Z⦄, q z = q z' → z ∈ S → z' ∈ S)
    {F : Z → I → Z} (hF : ContinuousOn (fun p : Z × I => F p.1 p.2) (S ×ˢ univ))
    (hF0 : ∀ z ∈ S, F z 0 = z)
    (hglue : ∀ ⦃z z' : Z⦄, z ∈ S → q z = q z' → ∀ t, q (F z t) = q (F z' t))
    (hfin : (q '' ((fun z => F z 1) '' S)).Finite) :
    IsOpen (q '' S) ∧
      ∀ {a b : X} (γ : Path a b), (∀ t, γ t ∈ q '' S) → c γ = D b - D a := by
  have hpre : q ⁻¹' (q '' S) = S :=
    Subset.antisymm (fun z ⟨z', hz', h⟩ => hsat h hz') (subset_preimage_image q S)
  have ho : IsOpen (q '' S) := hq.isOpen_preimage.1 (by rwa [hpre])
  refine ⟨ho, fun {a b} γ hγ => ?_⟩
  have hrep : ∀ x : q '' S, ∃ z ∈ S, q z = x := fun x => x.2
  choose r hrS hrq using hrep
  have hH : Continuous fun p : (q '' S : Set X) × I => q (F (r p.1) p.2) := by
    refine (hq.restrictPreimage_isOpen ho).continuous_lift_prod_left ?_
    refine Continuous.congr (hq.continuous.comp (hF.comp_continuous
      (continuous_subtype_val.prodMap continuous_id) fun p => ⟨hpre.subset p.1.2, mem_univ _⟩)) ?_
    exact fun p =>
      hglue (hpre.subset p.1.2) (hrq ((q '' S).restrictPreimage q p.1)).symm p.2
  let e : C((q '' S : Set X), X) :=
    ⟨fun x => q (F (r x) 1), hH.comp (continuous_id.prodMk continuous_const)⟩
  let H : ContinuousMap.Homotopy ⟨Subtype.val, continuous_subtype_val⟩ e :=
    { toFun := fun p => q (F (r p.2) p.1)
      continuous_toFun := hH.comp continuous_swap
      map_zero_left := fun x => (congrArg q (hF0 _ (hrS x))).trans (hrq x)
      map_one_left := fun x => rfl }
  have hev : ∀ x : q '' S, c (H.evalAt x) = D (e x) - D x := fun x => by
    let α : Path (r x) (F (r x) 1) :=
      { toFun := fun t => F (r x) t
        continuous_toFun := hF.comp_continuous (continuous_const.prodMk continuous_id)
          fun t => ⟨hrS x, mem_univ _⟩
        source' := hF0 _ (hrS x)
        target' := rfl }
    rw [congr_of_coe_eq (c := c) (H.evalAt x) (α.map hq.continuous) fun _ => rfl, hD α, hrq]
    rfl
  let p : Path (⟨a, by simpa using hγ 0⟩ : q '' S) ⟨b, by simpa using hγ 1⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have := hfin.to_subtype
  have he : ∀ t, e (p t) = e ⟨a, by simpa using hγ 0⟩ := fun t => by
    let w : I → (q '' ((fun z => F z 1) '' S) : Set X) :=
      fun t => ⟨e (p t), mem_image_of_mem q (mem_image_of_mem _ (hrS _))⟩
    have hw : w t = w 0 := PreconnectedSpace.constant inferInstance
      (Continuous.subtype_mk (e.continuous.comp p.continuous) _ : Continuous w)
    exact (congrArg Subtype.val hw).trans (congrArg e p.source)
  have hh := hhom (Path.Homotopic.map_trans_evalAt H p)
  rw [htrans, htrans, congr_of_coe_eq (c := c) (p.map _) γ fun _ => rfl, hev, hev,
    apply_eq_zero_of_const (c := c) htrans (p.map (map_continuous e)) he, add_zero] at hh
  have hab : e ⟨b, by simpa using hγ 1⟩ = e ⟨a, by simpa using hγ 0⟩ := by simpa using he 1
  rw [hab] at hh
  rw [eq_sub_of_add_eq hh]
  abel

end Potential

/-! ### The deformation towards the corners or towards the midpoints of the sides -/

/-- The point reached at time `t` from `z` on the way to the boundary point whose power of order
`4 g` is `ε`, a sign. -/
private def pushPoint (g : ℕ) (ε : ℝ) (z : Canon.Skein.Disc) (t : I) : Canon.Skein.Disc :=
  ⟨(((1 - (t : ℝ)) + t / ‖(z : ℂ)‖ : ℝ) : ℂ) * z *
      Complex.exp ((-(t * arg ((ε : ℂ) * (z : ℂ) ^ (4 * g)) / (4 * g)) : ℝ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by
        have := t.2.1; have := t.2.2; positivity)]
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    rcases (norm_nonneg (z : ℂ)).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact zero_le_one
    · rw [add_mul, div_mul_cancel₀ _ h.ne']
      nlinarith [t.2.1, t.2.2]⟩

/-- At time zero nothing has moved. -/
private theorem pushPoint_zero (ε : ℝ) (z : Canon.Skein.Disc) : pushPoint g ε z 0 = z :=
  Subtype.ext (by simp [pushPoint])

/-- The points from which `pushPoint` moves continuously. -/
private def pushSet (g : ℕ) (ε : ℝ) : Set Canon.Skein.Disc :=
  {z | (z : ℂ) ≠ 0 ∧ (ε : ℂ) * (z : ℂ) ^ (4 * g) ∈ slitPlane}

/-- The points from which `pushPoint` moves continuously form an open set. -/
private theorem isOpen_pushSet (ε : ℝ) : IsOpen (pushSet g ε) :=
  (isOpen_ne_fun continuous_subtype_val continuous_const).inter
    (isOpen_slitPlane.preimage (by fun_prop))

/-- The deformation is continuous off the centre and off the excluded rays. -/
private theorem continuousOn_pushPoint (ε : ℝ) :
    ContinuousOn (fun p : Canon.Skein.Disc × I => pushPoint g ε p.1 p.2)
      (pushSet g ε ×ˢ univ) := by
  refine continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk ?_ _)
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hn : ‖((p.1.1 : Canon.Skein.Disc) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 p.2.1.1
  have harg : ContinuousAt (fun p : (pushSet g ε ×ˢ univ : Set (Canon.Skein.Disc × I)) =>
      arg ((ε : ℂ) * (p.1.1 : ℂ) ^ (4 * g))) p :=
    (continuousAt_arg p.2.1.2).comp
      (f := fun p : (pushSet g ε ×ˢ univ : Set (Canon.Skein.Disc × I)) =>
        (ε : ℂ) * (p.1.1 : ℂ) ^ (4 * g)) (by fun_prop)
  refine ContinuousAt.mul (ContinuousAt.mul ?_ (by fun_prop)) ?_
  · exact (Complex.continuous_ofReal.continuousAt).comp
      (ContinuousAt.add (by fun_prop) (ContinuousAt.div₀ (by fun_prop) (by fun_prop) hn))
  · refine Complex.continuous_exp.continuousAt.comp (ContinuousAt.mul ?_ continuousAt_const)
    exact (Complex.continuous_ofReal.continuousAt).comp
      ((ContinuousAt.mul (by fun_prop) harg).div_const _).neg

/-- On the boundary circle `pushPoint` only turns. -/
private theorem pushPoint_turnPoint (ε x : ℝ) (t : I) :
    pushPoint g ε (turnPoint (x / (4 * g))) t = turnPoint
      ((x - t * arg ((ε : ℂ) * (turnPoint (x / (4 * g)) : ℂ) ^ (4 * g)) / (2 * Real.pi)) /
        (4 * g)) := by
  apply Subtype.ext
  simp only [pushPoint, norm_turnPoint, div_one, sub_add_cancel, Complex.ofReal_one, one_mul]
  rw [coe_turnPoint, Circle.coe_exp, coe_turnPoint, Circle.coe_exp, ← Complex.exp_add]
  congr 1
  rw [← add_mul, ← Complex.ofReal_add]
  congr 2
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- Opposite points of glued sides have conjugate powers of order `4 g`. -/
private theorem conj_mul_turnPoint_pow (hg : 0 < g) (ε : ℝ) (m : ℕ) (r : ℝ) :
    starRingEnd ℂ ((ε : ℂ) * (turnPoint ((m + r) / (4 * g)) : ℂ) ^ (4 * g)) =
      (ε : ℂ) * (turnPoint ((m + 3 - r) / (4 * g)) : ℂ) ^ (4 * g) := by
  rw [map_mul, Complex.conj_ofReal, turnPoint_pow hg, turnPoint_pow hg,
    ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 2
  exact Circle.exp_eq_exp.2 ⟨-(2 * m + 3), by push_cast; ring⟩

/-- The two ways agree on glued points. -/
private theorem mk_pushPoint_partner {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {m : ℕ} (hm : m < 4 * g)
    (hm2 : m % 4 < 2) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (ha : turnPoint ((m + r) / (4 * g)) ∈ pushSet g ε) :
    turnPoint ((m + 3 - r) / (4 * g)) ∈ pushSet g ε ∧ ∀ t,
      Quotient.mk (Setoid.ker (polygonCode g))
          (pushPoint g ε (turnPoint ((m + r) / (4 * g))) t) =
        Quotient.mk (Setoid.ker (polygonCode g))
          (pushPoint g ε (turnPoint ((m + 3 - r) / (4 * g))) t) := by
  have hg : 0 < g := by omega
  set w : ℂ := (ε : ℂ) * (turnPoint ((m + r) / (4 * g)) : ℂ) ^ (4 * g) with hwdef
  have hconj : (ε : ℂ) * (turnPoint ((m + 3 - r) / (4 * g)) : ℂ) ^ (4 * g) =
      starRingEnd ℂ w := (conj_mul_turnPoint_pow hg ε m r).symm
  have hw : w ∈ slitPlane := ha.2
  have hpi := Real.pi_pos
  have hne : arg w ≠ Real.pi := slitPlane_arg_ne_pi hw
  refine ⟨⟨fun h => by simpa [h] using norm_turnPoint ((m + 3 - r) / (4 * g)), ?_⟩, fun t => ?_⟩
  · rw [hconj, mem_slitPlane_iff_arg, arg_conj, if_neg hne]
    exact ⟨fun h => (neg_pi_lt_arg w).ne' (by linarith),
      (map_ne_zero (starRingEnd ℂ)).2 (slitPlane_ne_zero hw)⟩
  rw [pushPoint_turnPoint, pushPoint_turnPoint, hconj, arg_conj, if_neg hne, ← hwdef]
  set c : ℝ := r - arg w / (2 * Real.pi) with hc
  have hθ : arg w = 2 * Real.pi * (r - c) := by rw [hc]; field_simp; ring
  -- `c` is one of `0`, `1 / 2`, `1`
  have hnorm : ‖w‖ = 1 := by
    rw [hwdef, norm_mul, norm_pow, norm_turnPoint, one_pow, mul_one, Complex.norm_real]
    rcases hε with rfl | rfl <;> simp
  have hexp : Circle.exp (2 * arg w) = Circle.exp (2 * (2 * Real.pi * (m + r))) := by
    rw [two_mul, Circle.exp_add, two_mul (2 * Real.pi * ((m : ℝ) + r)), Circle.exp_add]
    refine Circle.coe_injective ?_
    have e : (Circle.exp (arg w) : ℂ) = w := by
      rw [Circle.coe_exp]
      conv_rhs => rw [← norm_mul_exp_arg_mul_I w, hnorm, Complex.ofReal_one, one_mul]
    rw [Circle.coe_mul, Circle.coe_mul, e, hwdef, turnPoint_pow hg]
    rcases hε with rfl | rfl <;> push_cast <;> ring
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
  have hcn : c = -(2 * (m : ℤ) + n : ℤ) / 2 := by
    rw [hc]
    push_cast
    field_simp
    linarith
  have hlo := neg_pi_lt_arg w
  have hhi : arg w < Real.pi := (arg_le_pi w).lt_of_ne hne
  have hc01 : c ∈ Icc (0 : ℝ) 1 := by
    have h1 : -(1 / 2 : ℝ) < c := by nlinarith [hr.1]
    have h2 : c < 3 / 2 := by nlinarith [hr.2]
    rw [hcn] at h1 h2 ⊢
    have h1' : (2 * (m : ℤ) + n : ℤ) < (1 : ℤ) := by
      exact_mod_cast (by push_cast at h1 ⊢; linarith : ((2 * (m : ℤ) + n : ℤ) : ℝ) < (1 : ℤ))
    have h2' : (-3 : ℤ) < (2 * (m : ℤ) + n : ℤ) := by
      exact_mod_cast (by push_cast at h2 ⊢; linarith :
        ((-3 : ℤ) : ℝ) < ((2 * (m : ℤ) + n : ℤ) : ℝ))
    have h3 : ((2 * (m : ℤ) + n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega)
    have h4 : (-2 : ℝ) ≤ ((2 * (m : ℤ) + n : ℤ) : ℝ) := by exact_mod_cast (by omega)
    exact ⟨by linarith, by linarith⟩
  have hq := mk_turnPoint_partner hm hm2 (r := (1 - (t : ℝ)) * r + t * c)
    ⟨by nlinarith [t.2.1, t.2.2, hc01.1, hr.1], by nlinarith [t.2.1, t.2.2, hc01.2, hr.2]⟩
  convert hq using 4
  · rw [hθ]; field_simp; ring
  · rw [hθ]; field_simp; ring

/-- The deformation and the set where it is continuous respect the gluing. -/
private theorem pushPoint_respects {ε : ℝ} (hε : ε = 1 ∨ ε = -1) ⦃z z' : Canon.Skein.Disc⦄
    (hz : z ∈ pushSet g ε)
    (h : Quotient.mk (Setoid.ker (polygonCode g)) z = Quotient.mk (Setoid.ker (polygonCode g)) z') :
    z' ∈ pushSet g ε ∧ ∀ t, Quotient.mk (Setoid.ker (polygonCode g)) (pushPoint g ε z t) =
      Quotient.mk (Setoid.ker (polygonCode g)) (pushPoint g ε z' t) := by
  rcases mk_eq_mk_cases h with rfl | ⟨ha, hb, hpa, hpb⟩ | ⟨m, hm, hm2, r, hr, hab | hab⟩
  · exact ⟨hz, fun t => rfl⟩
  · have h1 : ε = 1 := hε.resolve_right fun h1 => by
      have := hz.2
      rw [hpa, mul_one, h1] at this
      norm_num [mem_slitPlane_iff] at this
    subst h1
    have hfix : ∀ (w : Canon.Skein.Disc), ‖(w : ℂ)‖ = 1 → (w : ℂ) ^ (4 * g) = 1 →
        ∀ t, pushPoint g 1 w t = w := fun w hw hp t => Subtype.ext (by simp [pushPoint, hw, hp])
    refine ⟨⟨norm_ne_zero_iff.1 (by simp [hb]), by simp [hpb]⟩, fun t => ?_⟩
    rw [hfix z ha hpa, hfix z' hb hpb, h]
  · obtain ⟨rfl, rfl⟩ := hab
    exact mk_pushPoint_partner hε hm hm2 hr hz
  · obtain ⟨rfl, rfl⟩ := hab
    have hr' : turnPoint ((m + r) / (4 * g)) ∈ pushSet g ε := by
      have hg : 0 < g := by omega
      have he : (ε : ℂ) * (turnPoint ((m + r) / (4 * g)) : ℂ) ^ (4 * g) = starRingEnd ℂ
          ((ε : ℂ) * (turnPoint ((m + 3 - r) / (4 * g)) : ℂ) ^ (4 * g)) := by
        rw [← conj_mul_turnPoint_pow hg, Complex.conj_conj]
      refine ⟨fun h0 => by simpa [h0] using norm_turnPoint ((m + r) / (4 * g)), ?_⟩
      rw [he, mem_slitPlane_iff, conj_re, conj_im, neg_ne_zero]
      exact mem_slitPlane_iff.1 hz.2
    exact ⟨hr', fun t => ((mk_pushPoint_partner hε hm hm2 hr hr').2 t).symm⟩

/-- At time one the deformation ends over finitely many points of the surface. -/
private theorem finite_mk_pushPoint_one {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (Quotient.mk (Setoid.ker (polygonCode g)) ''
      ((fun z => pushPoint g ε z 1) '' pushSet g ε)).Finite := by
  have hend : ∀ z ∈ pushSet g ε, ‖(pushPoint g ε z 1 : ℂ)‖ = 1 ∧
      (0 < g → (pushPoint g ε z 1 : ℂ) ^ (4 * g) = (ε : ℂ)) := by
    intro z hz
    have hn : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 hz.1
    refine ⟨by simp [pushPoint, hn, Complex.norm_exp, Complex.div_im], fun hg => ?_⟩
    have hg0 : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
    have hnC : ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (4 * g) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hn)
    have hε2 : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> simp
    have he := norm_mul_exp_arg_mul_I ((ε : ℂ) * (z : ℂ) ^ (4 * g))
    rw [norm_mul, norm_pow, Complex.norm_real, show ‖ε‖ = 1 by rcases hε with rfl | rfl <;> simp,
      one_mul, Complex.ofReal_pow] at he
    set θ := arg ((ε : ℂ) * (z : ℂ) ^ (4 * g))
    have hsplit : (pushPoint g ε z 1 : ℂ) = z / (‖(z : ℂ)‖ : ℝ) *
        Complex.exp ((-(θ / (4 * g)) : ℝ) * Complex.I) := by
      simp [pushPoint, θ, div_eq_inv_mul]
    rw [hsplit, mul_pow, div_pow, ← Complex.exp_nat_mul,
      show ((4 * g : ℕ) : ℂ) * (((-(θ / (4 * g)) : ℝ) : ℂ) * Complex.I) =
        -((θ : ℂ) * Complex.I) by push_cast; field_simp,
      Complex.exp_neg]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    linear_combination ((z : ℂ) ^ (4 * g)) * hε2.symm - (ε : ℂ) * he
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine (finite_singleton (Quotient.mk (Setoid.ker (polygonCode 0)) (turnPoint 0))).subset ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact mem_singleton_iff.2 (Setoid.mk_ker_eq_mk_ker_iff.2 ((polygonCode_of_pow_eq_one
      (hend z hz).1 (pow_zero _)).trans (polygonCode_of_pow_eq_one (norm_turnPoint 0)
        (pow_zero _)).symm))
  · refine Finite.image _ (Finite.of_finite_image ?_ Subtype.val_injective.injOn)
    refine ((Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (by omega : 0 < 4 * g) (ε : ℂ)))).subset ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa [sub_eq_zero] using (hend z hz).2 hg

/-! ### The potential -/

/-- **A potential on the polygon model.**  An additive homotopy invariant function of paths that
is zero on the loops along the chords from the midpoint of the side `k`, for `k % 4 < 2`, to the
midpoint of the side `k + 2` glued to it, is the difference of a function at the two ends. -/
theorem polygonModel_exists_potential (g : ℕ) {A : Type*} [AddCommGroup A]
    {c : ∀ {a b : Quotient (Setoid.ker (polygonCode g))}, Path a b → A}
    (htrans : ∀ {a b d : Quotient (Setoid.ker (polygonCode g))} (γ : Path a b) (δ : Path b d),
      c (γ.trans δ) = c γ + c δ)
    (hhom : ∀ {a b : Quotient (Setoid.ker (polygonCode g))} {γ δ : Path a b},
      γ.Homotopic δ → c γ = c δ)
    (h : ∀ k, k < 4 * g → k % 4 < 2 →
      ∀ (x : Quotient (Setoid.ker (polygonCode g))) (γ : Path x x),
        (∀ t : I, ∃ z : Canon.Skein.Disc, (z : ℂ) = AffineMap.lineMap
            (Circle.exp (2 * Real.pi * (((k : ℝ) + 1 / 2) / (4 * g))) : ℂ)
            (Circle.exp (2 * Real.pi * (((k : ℝ) + 2 + 1 / 2) / (4 * g))) : ℂ) (t : ℝ) ∧
          γ t = Quotient.mk _ z) →
        c γ = 0) :
    ∃ D : Quotient (Setoid.ker (polygonCode g)) → A,
      ∀ {a b : Quotient (Setoid.ker (polygonCode g))} (γ : Path a b), c γ = D b - D a := by
  let X := Quotient (Setoid.ker (polygonCode g))
  let q : Canon.Skein.Disc → X := Quotient.mk (Setoid.ker (polygonCode g))
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have : T2Space X := Canon.Skein.ClosedSurface.t2Space g
  let o : Canon.Skein.Disc := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  -- a potential on the disc
  let d : Canon.Skein.Disc → A := fun z =>
    c ((PathConnectedSpace.somePath o z).map hq.continuous)
  have hd : ∀ {z z' : Canon.Skein.Disc} (α : Path z z'),
      c (α.map hq.continuous) = d z' - d z := by
    intro z z' α
    have e := hhom ((SimplyConnectedSpace.paths_homotopic
      ((PathConnectedSpace.somePath o z).trans α) (PathConnectedSpace.somePath o z')).map
        ⟨q, hq.continuous⟩)
    rw [Path.map_trans, htrans] at e
    exact eq_sub_of_add_eq' e
  -- it changes by the same amount along two glued sides
  have hside : ∀ m, m < 4 * g → m % 4 < 2 → ∀ r ∈ Icc (0 : ℝ) 1,
      d (turnPoint (((m : ℝ) + r) / (4 * g))) = d (turnPoint (((m : ℝ) + 3 - r) / (4 * g))) := by
    intro m hm hm2 r hr
    have hcont : Continuous turnPoint := Continuous.subtype_mk (by fun_prop) _
    let α : Path (turnPoint (((m : ℝ) + r) / (4 * g)))
        (turnPoint (((m : ℝ) + 1 / 2) / (4 * g))) :=
      { toFun := fun t => turnPoint (((m : ℝ) + ((1 - (t : ℝ)) * r + t * (1 / 2))) / (4 * g))
        continuous_toFun := hcont.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    let β : Path (turnPoint (((m : ℝ) + 3 - r) / (4 * g)))
        (turnPoint (((m : ℝ) + 2 + 1 / 2) / (4 * g))) :=
      { toFun := fun t => turnPoint (((m : ℝ) + 3 - ((1 - (t : ℝ)) * r + t * (1 / 2))) / (4 * g))
        continuous_toFun := hcont.comp (by fun_prop)
        source' := by simp
        target' := by norm_num; ring_nf }
    have hαβ : c (α.map hq.continuous) = c (β.map hq.continuous) :=
      congr_of_coe_eq (c := c) _ _ fun t => mk_turnPoint_partner hm hm2
        ⟨by nlinarith [t.2.1, t.2.2, hr.1], by nlinarith [t.2.1, t.2.2, hr.2]⟩
    rw [hd, hd] at hαβ
    let u := turnPoint (((m : ℝ) + 1 / 2) / (4 * g))
    let v := turnPoint (((m : ℝ) + 2 + 1 / 2) / (4 * g))
    let chord : Path u v :=
      { toFun := fun t => ⟨AffineMap.lineMap (u : ℂ) (v : ℂ) (t : ℝ),
          (convex_closedBall (0 : ℂ) 1).lineMap_mem u.2 v.2 t.2⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    have huv : q u = q v := by
      have := mk_turnPoint_partner hm hm2 (r := 1 / 2) ⟨by norm_num, by norm_num⟩
      rwa [show (m : ℝ) + 3 - 1 / 2 = m + 2 + 1 / 2 by ring] at this
    let γ : Path (q u) (q u) := (chord.map hq.continuous).cast rfl huv
    have hγ : c γ = 0 := h m hm hm2 (q u) γ fun t => ⟨chord t, rfl, rfl⟩
    rw [congr_of_coe_eq (c := c) γ (chord.map hq.continuous) fun _ => rfl, hd,
      sub_eq_zero] at hγ
    rw [hγ] at hαβ
    exact (sub_right_inj.1 hαβ)
  -- it is the same at all corners
  have hcorner : ∀ a : Canon.Skein.Disc, ‖(a : ℂ)‖ = 1 → (a : ℂ) ^ (4 * g) = 1 →
      d a = d (turnPoint 0) := by
    intro a ha hpa
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · let α : Path (turnPoint (arg (a : ℂ) / (2 * Real.pi))) (turnPoint 0) :=
        { toFun := fun t => turnPoint ((1 - (t : ℝ)) * (arg (a : ℂ) / (2 * Real.pi)))
          continuous_toFun := Continuous.subtype_mk (by fun_prop) _
          source' := by simp
          target' := by simp }
      have ha' : turnPoint (arg (a : ℂ) / (2 * Real.pi)) = a := by
        refine Subtype.ext ?_
        rw [coe_turnPoint, mul_div_cancel₀ _ (by positivity), Circle.coe_exp]
        conv_rhs => rw [← norm_mul_exp_arg_mul_I (a : ℂ), ha, Complex.ofReal_one, one_mul]
      have h0 : c (α.map hq.continuous) = 0 := apply_eq_zero_of_const (c := c) htrans _ fun t =>
        Setoid.mk_ker_eq_mk_ker_iff.2 ((polygonCode_of_pow_eq_one (norm_turnPoint _)
          (pow_zero _)).trans (polygonCode_of_pow_eq_one (norm_turnPoint _) (pow_zero _)).symm)
      rw [hd, ha', sub_eq_zero] at h0
      exact h0.symm
    · have hrel : ∀ m, m < 4 * g → m % 4 < 2 →
          d (turnPoint (((m + 3 : ℕ) : ℝ) / (4 * g))) = d (turnPoint ((m : ℝ) / (4 * g))) ∧
          d (turnPoint (((m + 2 : ℕ) : ℝ) / (4 * g))) =
            d (turnPoint (((m + 1 : ℕ) : ℝ) / (4 * g))) := fun m hm hm2 => by
        refine ⟨?_, ?_⟩
        · simpa using (hside m hm hm2 0 (left_mem_Icc.2 zero_le_one)).symm
        · convert (hside m hm hm2 1 (right_mem_Icc.2 zero_le_one)).symm using 4 <;>
            push_cast <;> ring
      have hblock : ∀ j, j < g → ∀ r ≤ 4, d (turnPoint (((4 * j + r : ℕ) : ℝ) / (4 * g))) =
          d (turnPoint (((4 * j : ℕ) : ℝ) / (4 * g))) := by
        intro j hj r hr
        obtain ⟨h03, h12⟩ := hrel (4 * j) (by omega) (by omega)
        obtain ⟨h14, h23⟩ := hrel (4 * j + 1) (by omega) (by omega)
        simp only [show 4 * j + 1 + 3 = 4 * j + 4 by omega,
          show 4 * j + 1 + 2 = 4 * j + 3 by omega, show 4 * j + 1 + 1 = 4 * j + 2 by omega]
          at h14 h23
        interval_cases r
        · rfl
        · rw [← h12, ← h23, h03]
        · rw [← h23, h03]
        · rw [h03]
        · rw [h14, ← h12, ← h23, h03]
      have hall : ∀ j ≤ g, d (turnPoint (((4 * j : ℕ) : ℝ) / (4 * g))) = d (turnPoint 0) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          rw [Nat.mul_succ, hblock j (by omega) 4 le_rfl, ih (by omega)]
      obtain ⟨k, hk, s, hs, rfl⟩ := exists_eq_turnPoint hg ha
      obtain rfl : s = 0 := by
        have hcode := polygonCode_of_pow_eq_one ha hpa
        rw [polygonCode_turnPoint hk hs] at hcode
        by_contra hs0
        simp [hs0] at hcode
      rw [add_zero, ← Nat.div_add_mod k 4, hblock (k / 4) (by omega) (k % 4) (by omega),
        hall (k / 4) (by omega)]
  have hglued : ∀ {z z' : Canon.Skein.Disc}, q z = q z' → d z = d z' := by
    intro z z' hzz'
    rcases mk_eq_mk_cases hzz' with rfl | ⟨ha, hb, hpa, hpb⟩ | ⟨m, hm, hm2, r, hr, hab | hab⟩
    · rfl
    · rw [hcorner z ha hpa, hcorner z' hb hpb]
    · rw [hab.1, hab.2]
      exact hside m hm hm2 r (Ioo_subset_Icc_self hr)
    · rw [hab.1, hab.2]
      exact (hside m hm hm2 r (Ioo_subset_Icc_self hr)).symm
  let D : X → A := fun x => d x.out
  have hD : ∀ {z z' : Canon.Skein.Disc} (α : Path z z'),
      c (α.map hq.continuous) = D (q z') - D (q z) := fun {z z'} α => by
    rw [hd α, show D (q z') = d z' from hglued (Quotient.out_eq _),
      show D (q z) = d z from hglued (Quotient.out_eq _)]
  -- the three open sets
  have hcell := eq_sub_of_deformation (c := c) htrans hhom hq (D := D) hD
    (S := {z : Canon.Skein.Disc | ‖(z : ℂ)‖ < 1})
    (isOpen_lt (by fun_prop) continuous_const)
    (fun z z' hzz' hz => by
      rcases mk_eq_mk_cases hzz' with rfl | ⟨ha, -⟩ | ⟨m, -, -, r, -, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
      · exact hz
      · exact absurd ha (ne_of_lt hz)
      all_goals exact absurd (norm_turnPoint _) (ne_of_lt hz))
    (F := fun z t => ⟨(1 - (t : ℝ)) • (z : ℂ),
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (Metric.mem_closedBall_self zero_le_one)
        z.2 ⟨sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩⟩)
    (Continuous.continuousOn (Continuous.subtype_mk (by fun_prop) _))
    (fun z _ => Subtype.ext (by simp))
    (fun z z' hz hzz' t => by
      rcases mk_eq_mk_cases hzz' with rfl | ⟨ha, -⟩ | ⟨m, -, -, r, -, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
      · rfl
      · exact absurd ha (ne_of_lt hz)
      all_goals exact absurd (norm_turnPoint _) (ne_of_lt hz))
    ((finite_singleton (q o)).subset (by
      rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact congrArg q (Subtype.ext (by simp [o]))))
  have hpush : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → IsOpen (q '' pushSet g ε) ∧
      ∀ {a b : X} (γ : Path a b), (∀ t, γ t ∈ q '' pushSet g ε) → c γ = D b - D a :=
    fun ε hε => eq_sub_of_deformation (c := c) htrans hhom hq (D := D) hD (isOpen_pushSet ε)
      (fun z z' hzz' hz => (pushPoint_respects hε hz hzz').1) (continuousOn_pushPoint ε)
      (fun z _ => pushPoint_zero ε z)
      (fun z z' hz hzz' => (pushPoint_respects hε hz hzz').2) (finite_mk_pushPoint_one hε)
  let U : Option Bool → Set X := fun i =>
    i.elim (q '' {z : Canon.Skein.Disc | ‖(z : ℂ)‖ < 1})
      fun b => q '' pushSet g (if b then 1 else -1)
  have hsign : ∀ b : Bool, (if b then (1 : ℝ) else -1) = 1 ∨ (if b then (1 : ℝ) else -1) = -1 :=
    fun b => by cases b <;> simp
  have hU : ∀ i, IsOpen (U i) := fun i => match i with
    | none => hcell.1
    | some b => (hpush _ (hsign b)).1
  have hcov : ∀ x, ∃ i, x ∈ U i := by
    intro x
    obtain ⟨z, rfl⟩ := hq.surjective x
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · exact ⟨none, z, hz, rfl⟩
    have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by simp [hz])
    by_cases hs : (z : ℂ) ^ (4 * g) ∈ slitPlane
    · exact ⟨some true, z, ⟨hz0, by simpa using hs⟩, rfl⟩
    · refine ⟨some false, z, ⟨hz0, ?_⟩, rfl⟩
      have hp : (z : ℂ) ^ (4 * g) ≠ 0 := pow_ne_zero _ hz0
      rw [mem_slitPlane_iff] at hs
      push Not at hs
      have hre : ((z : ℂ) ^ (4 * g)).re < 0 :=
        hs.1.lt_of_ne fun h0 => hp (Complex.ext h0 hs.2)
      simp [mem_slitPlane_iff, hre]
  have hloc : ∀ i {a b : X} (γ : Path a b), (∀ t, γ t ∈ U i) → c γ = D b - D a := fun i => by
    cases i with
    | none => exact hcell.2
    | some b => exact (hpush _ (hsign b)).2
  exact ⟨D, fun {a b} γ => eq_sub_of_cover (c := c) htrans hhom hU hcov hloc γ⟩

/-- **The chords between glued sides generate.**  An additive homotopy invariant function of
paths of the polygon model is zero on every loop if it is zero on the loops along the chords
between the midpoints of glued sides. -/
theorem polygonModel_loop_eq_zero (g : ℕ) {A : Type*} [AddCommGroup A]
    {c : ∀ {a b : Quotient (Setoid.ker (polygonCode g))}, Path a b → A}
    (htrans : ∀ {a b d : Quotient (Setoid.ker (polygonCode g))} (γ : Path a b) (δ : Path b d),
      c (γ.trans δ) = c γ + c δ)
    (hhom : ∀ {a b : Quotient (Setoid.ker (polygonCode g))} {γ δ : Path a b},
      γ.Homotopic δ → c γ = c δ)
    (h : ∀ k, k < 4 * g → k % 4 < 2 →
      ∀ (x : Quotient (Setoid.ker (polygonCode g))) (γ : Path x x),
        (∀ t : I, ∃ z : Canon.Skein.Disc, (z : ℂ) = AffineMap.lineMap
            (Circle.exp (2 * Real.pi * (((k : ℝ) + 1 / 2) / (4 * g))) : ℂ)
            (Circle.exp (2 * Real.pi * (((k : ℝ) + 2 + 1 / 2) / (4 * g))) : ℂ) (t : ℝ) ∧
          γ t = Quotient.mk _ z) →
        c γ = 0)
    {x : Quotient (Setoid.ker (polygonCode g))} (γ : Path x x) : c γ = 0 := by
  obtain ⟨D, hD⟩ := polygonModel_exists_potential g (c := c) htrans hhom h
  rw [hD γ, sub_self]

end Surface
