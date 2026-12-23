import Canon.Topology.MappingClassGroup.StandardCurves

/-!
# The topology of a chain of tori

The pieces of `StandardSurface.ChainSpace g` are open in it, two pieces meet exactly in a neck, and
the chain is Hausdorff and compact.
-/

open Set Real Topology Filter StandardSurface

noncomputable section

namespace StandardSurface.TorusChain.Topo

/-- `|arg x| = arccos (re x)` for `x` on the unit circle. -/
theorem abs_arg_eq_arccos {x : ℂ} (hx : ‖x‖ = 1) : |Complex.arg x| = arccos x.re := by
  have h0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  have h1 : Real.cos |Complex.arg x| = x.re := by
    rw [Real.cos_abs, Complex.cos_arg h0, hx, div_one]
  rw [← h1, arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]

/-- The square of the angle of a circle point is `arccos (re z) ^ 2`. -/
theorem arg_sq (z : Circle) : Complex.arg (z : ℂ) ^ 2 = arccos (z : ℂ).re ^ 2 := by
  rw [← abs_arg_eq_arccos (Circle.norm_coe z), sq_abs]

/-- The square of the angle of `-z` is `arccos (- re z) ^ 2`. -/
theorem arg_neg_sq (z : Circle) : Complex.arg (-(z : ℂ)) ^ 2 = arccos (-(z : ℂ).re) ^ 2 := by
  have h : ‖-(z : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
  rw [← Complex.neg_re, ← abs_arg_eq_arccos h, sq_abs]

/-- `distSqOne` is continuous on the torus. -/
theorem continuous_distSqOne : Continuous distSqOne := by
  have h : distSqOne =
      fun p : Circle × Circle => arccos (p.1 : ℂ).re ^ 2 + arccos (p.2 : ℂ).re ^ 2 :=
    funext fun p => by rw [distSqOne, arg_sq, arg_sq]
  rw [h]
  fun_prop

/-- `distSqNegOne` is continuous on the torus. -/
theorem continuous_distSqNegOne : Continuous distSqNegOne := by
  have h : distSqNegOne =
      fun p : Circle × Circle => arccos (-(p.1 : ℂ).re) ^ 2 + arccos (p.2 : ℂ).re ^ 2 :=
    funext fun p => by rw [distSqNegOne, arg_neg_sq, arg_sq]
  rw [h]
  fun_prop

/-- A point of the torus is not within angle distance `1` of both `(1, 1)` and `(-1, 1)`. -/
theorem not_near_both (q : Circle × Circle) (h1 : distSqOne q < 1) (h2 : distSqNegOne q < 1) :
    False := by
  have a1 : arccos ((q.1 : ℂ).re) ^ 2 < 1 := by
    rw [← arg_sq]
    unfold distSqOne at h1
    nlinarith [sq_nonneg (Complex.arg (q.2 : ℂ))]
  have a2 : arccos (-(q.1 : ℂ).re) ^ 2 < 1 := by
    rw [← arg_neg_sq]
    unfold distSqNegOne at h2
    nlinarith [sq_nonneg (Complex.arg (q.2 : ℂ))]
  rw [arccos_neg] at a2
  have b1 := arccos_nonneg ((q.1 : ℂ).re)
  have b2 := arccos_le_pi ((q.1 : ℂ).re)
  have c1 : arccos ((q.1 : ℂ).re) < 1 := by nlinarith
  have c2 : π - arccos ((q.1 : ℂ).re) < 1 := by nlinarith
  linarith [two_le_pi]

/-- On the circle, `arg (exp t) = t` for `|t| < π`. -/
theorem arg_exp_of_abs_lt {t : ℝ} (h : |t| < π) : Complex.arg (Circle.exp t : ℂ) = t :=
  Circle.arg_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le

/-- `exp (π - s) = - exp (- s)` on the circle. -/
theorem exp_pi_sub (s : ℝ) : (Circle.exp (π - s) : ℂ) = -(Circle.exp (-s) : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp]
  have h : ((π - s : ℝ) : ℂ) * Complex.I = π * Complex.I + ((-s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `exp (arg (-z)) = -z` on the circle. -/
theorem exp_arg_neg (z : Circle) : (Circle.exp (Complex.arg (-(z : ℂ))) : ℂ) = -(z : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [Circle.coe_exp, h]

/-- The neck annulus about `(1, 1)`: `ε/2 < ρ < 2ε`. -/
def Ann (p : Circle × Circle) : Prop := 1 / 16 < distSqOne p ∧ distSqOne p < 1

/-- The neck annulus about `(-1, 1)`: `ε/2 < ρ' < 2ε`. -/
def AnnNeg (q : Circle × Circle) : Prop := 1 / 16 < distSqNegOne q ∧ distSqNegOne q < 1

/-- The inverse of the neck map: `(x', y') ↦ (-x', y') / 4s` in coordinates about `(-1, 1)`. -/
def neckInv (q : Circle × Circle) : Circle × Circle :=
  (Circle.exp (-(Complex.arg (-(q.1 : ℂ)) / (4 * distSqNegOne q))),
    Circle.exp (Complex.arg (q.2 : ℂ) / (4 * distSqNegOne q)))

/-- The plane map `(x, y) ↦ (x, y) / 4r`, `r = x² + y²`, keeps the annulus `1/16 < r < 1`. -/
theorem inv_bounds {x y r : ℝ} (hr : r = x ^ 2 + y ^ 2) (h1 : 1 / 16 < r) (h2 : r < 1) :
    |x / (4 * r)| < 1 ∧ |y / (4 * r)| < 1 ∧
      (x / (4 * r)) ^ 2 + (y / (4 * r)) ^ 2 = 1 / (16 * r) ∧
      1 / 16 < 1 / (16 * r) ∧ 1 / (16 * r) < 1 := by
  have hr0 : 0 < r := by linarith
  have hsum : (x / (4 * r)) ^ 2 + (y / (4 * r)) ^ 2 = 1 / (16 * r) := by
    rw [div_pow, div_pow, ← add_div, ← hr]
    field_simp
    ring
  have hlt : 1 / (16 * r) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hgt : 1 / 16 < 1 / (16 * r) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  refine ⟨?_, ?_, hsum, hgt, hlt⟩
  · rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg (y / (4 * r))]
  · rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg (x / (4 * r))]

/-- `1 < π`, for the angle bounds. -/
theorem one_lt_pi' : (1 : ℝ) < π := by linarith [two_le_pi]

/-- The coordinates of `neckMap p` about `(-1, 1)`: `(-x, y) / 4r`. -/
theorem neckMap_coords {p : Circle × Circle} (hp : Ann p) :
    Complex.arg (-((neckMap p).1 : ℂ)) = -(Complex.arg (p.1 : ℂ) / (4 * distSqOne p)) ∧
      Complex.arg ((neckMap p).2 : ℂ) = Complex.arg (p.2 : ℂ) / (4 * distSqOne p) := by
  obtain ⟨hu, hv, -, -, -⟩ := inv_bounds (r := distSqOne p) rfl hp.1 hp.2
  simp only [neckMap]
  constructor
  · rw [exp_pi_sub, neg_neg, arg_exp_of_abs_lt]
    rw [abs_neg]
    exact hu.trans one_lt_pi'
  · exact arg_exp_of_abs_lt (hv.trans one_lt_pi')

/-- `ρ' = 1 / 4ρ`: the neck map is the inversion in `ρ = ε` (then a reflection). -/
theorem distSqNegOne_neckMap {p : Circle × Circle} (hp : Ann p) :
    distSqNegOne (neckMap p) = 1 / (16 * distSqOne p) := by
  obtain ⟨-, -, hs, -, -⟩ := inv_bounds (r := distSqOne p) rfl hp.1 hp.2
  obtain ⟨c1, c2⟩ := neckMap_coords hp
  rw [distSqNegOne, c1, c2, neg_sq]
  exact hs

/-- The neck map carries the annulus about `(1, 1)` into the annulus about `(-1, 1)`. -/
theorem annNeg_neckMap {p : Circle × Circle} (hp : Ann p) : AnnNeg (neckMap p) := by
  obtain ⟨-, -, -, h1, h2⟩ := inv_bounds (r := distSqOne p) rfl hp.1 hp.2
  rw [AnnNeg, distSqNegOne_neckMap hp]
  exact ⟨h1, h2⟩

/-- The coordinates of `neckInv q` about `(1, 1)`. -/
theorem neckInv_coords {q : Circle × Circle} (hq : AnnNeg q) :
    Complex.arg ((neckInv q).1 : ℂ) = -(Complex.arg (-(q.1 : ℂ)) / (4 * distSqNegOne q)) ∧
      Complex.arg ((neckInv q).2 : ℂ) = Complex.arg (q.2 : ℂ) / (4 * distSqNegOne q) := by
  obtain ⟨hu, hv, -, -, -⟩ := inv_bounds (r := distSqNegOne q) rfl hq.1 hq.2
  simp only [neckInv]
  constructor
  · apply arg_exp_of_abs_lt
    rw [abs_neg]
    exact hu.trans one_lt_pi'
  · exact arg_exp_of_abs_lt (hv.trans one_lt_pi')

/-- `ρ = 1 / 4ρ'` for the inverse neck map. -/
theorem distSqOne_neckInv {q : Circle × Circle} (hq : AnnNeg q) :
    distSqOne (neckInv q) = 1 / (16 * distSqNegOne q) := by
  obtain ⟨-, -, hs, -, -⟩ := inv_bounds (r := distSqNegOne q) rfl hq.1 hq.2
  obtain ⟨c1, c2⟩ := neckInv_coords hq
  rw [distSqOne, c1, c2, neg_sq]
  exact hs

/-- The inverse neck map carries the annulus about `(-1, 1)` into the one about `(1, 1)`. -/
theorem ann_neckInv {q : Circle × Circle} (hq : AnnNeg q) : Ann (neckInv q) := by
  obtain ⟨-, -, -, h1, h2⟩ := inv_bounds (r := distSqNegOne q) rfl hq.1 hq.2
  rw [Ann, distSqOne_neckInv hq]
  exact ⟨h1, h2⟩

/-- `neckInv ∘ neckMap = id` on the annulus about `(1, 1)`. -/
theorem neckInv_neckMap {p : Circle × Circle} (hp : Ann p) : neckInv (neckMap p) = p := by
  have hr0 : 0 < distSqOne p := by linarith [hp.1]
  obtain ⟨c1, c2⟩ := neckMap_coords hp
  have hs := distSqNegOne_neckMap hp
  simp only [neckInv]
  rw [c1, c2, hs]
  refine Prod.ext ?_ ?_
  · have h : -(-(Complex.arg (p.1 : ℂ) / (4 * distSqOne p)) / (4 * (1 / (16 * distSqOne p)))) =
        Complex.arg (p.1 : ℂ) := by
      field_simp
      ring
    rw [h, Circle.exp_arg]
  · have h : Complex.arg (p.2 : ℂ) / (4 * distSqOne p) / (4 * (1 / (16 * distSqOne p))) =
        Complex.arg (p.2 : ℂ) := by
      field_simp
      ring
    rw [h, Circle.exp_arg]

/-- `neckMap ∘ neckInv = id` on the annulus about `(-1, 1)`. -/
theorem neckMap_neckInv {q : Circle × Circle} (hq : AnnNeg q) : neckMap (neckInv q) = q := by
  have hs0 : 0 < distSqNegOne q := by linarith [hq.1]
  obtain ⟨c1, c2⟩ := neckInv_coords hq
  have hr := distSqOne_neckInv hq
  simp only [neckMap]
  rw [c1, c2, hr]
  refine Prod.ext (Circle.ext ?_) ?_
  · have h : π - -(Complex.arg (-(q.1 : ℂ)) / (4 * distSqNegOne q)) /
        (4 * (1 / (16 * distSqNegOne q))) = π - -Complex.arg (-(q.1 : ℂ)) := by
      field_simp
      ring
    rw [h, exp_pi_sub, neg_neg, exp_arg_neg, neg_neg]
  · have h : Complex.arg (q.2 : ℂ) / (4 * distSqNegOne q) / (4 * (1 / (16 * distSqNegOne q))) =
        Complex.arg (q.2 : ℂ) := by
      field_simp
      ring
    rw [h, Circle.exp_arg]

/-- The neck map is injective on the annulus about `(1, 1)`. -/
theorem neckMap_injOn {p p' : Circle × Circle} (hp : Ann p) (hp' : Ann p')
    (h : neckMap p = neckMap p') : p = p' := by
  rw [← neckInv_neckMap hp, h, neckInv_neckMap hp']

/-- A neck pair raises the piece index by one. -/
theorem Neck.val_eq {g : ℕ} {a b : ChainPiece g} (h : Neck g a b) :
    b.1.1.val = a.1.1.val + 1 := h.1

/-- The left end of a neck pair lies in the annulus about `(1, 1)`. -/
theorem Neck.ann {g : ℕ} {a b : ChainPiece g} (h : Neck g a b) : Ann a.1.2 := ⟨h.2.1, h.2.2.1⟩

/-- The neck partner on the right is unique. -/
theorem neck_unique_right {g : ℕ} {a b c : ChainPiece g} (h1 : Neck g a b) (h2 : Neck g a c) :
    b = c :=
  Subtype.ext (Prod.ext (Fin.ext (h1.1.trans h2.1.symm)) (h1.2.2.2.trans h2.2.2.2.symm))

/-- The neck partner on the left is unique (`neckMap` is injective on the annulus). -/
theorem neck_unique_left {g : ℕ} {a b c : ChainPiece g} (h1 : Neck g a c) (h2 : Neck g b c) :
    a = b := by
  refine Subtype.ext (Prod.ext (Fin.ext ?_) ?_)
  · have := h1.1
    have := h2.1
    omega
  · exact neckMap_injOn (Neck.ann h1) (Neck.ann h2) (h1.2.2.2.symm.trans h2.2.2.2)

/-- No point is the right end of one neck pair and the left end of another. -/
theorem neck_not_chain {g : ℕ} {a b c : ChainPiece g} (h1 : Neck g a b) (h2 : Neck g b c) :
    False := by
  have hb : AnnNeg b.1.2 := by
    rw [h1.2.2.2]
    exact annNeg_neckMap (Neck.ann h1)
  exact not_near_both b.1.2 (Neck.ann h2).2 hb.2

/-- To be equal or joined by a neck is an equivalence relation. -/
theorem neckStep_equivalence (g : ℕ) :
    Equivalence (fun a b : ChainPiece g => a = b ∨ Neck g a b ∨ Neck g b a) := by
  refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
  · rintro a b (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro a b c (rfl | h1 | h1) (rfl | h2 | h2)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h1)
    · exact (neck_not_chain h1 h2).elim
    · exact Or.inl (neck_unique_left h1 h2)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl (neck_unique_right h1 h2)
    · exact (neck_not_chain h2 h1).elim

/-- Two points of the disjoint union meet in `Σ_g` iff they are equal or one neck step apart. -/
theorem mk_eq_mk_iff {g : ℕ} {a b : ChainPiece g} :
    (Quot.mk (Neck g) a : ChainSpace g) = Quot.mk (Neck g) b ↔
      a = b ∨ Neck g a b ∨ Neck g b a := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    exact (neckStep_equivalence g).eqvGen_iff.mp
      (Relation.EqvGen.mono (r := Neck g) (fun _ _ hxy => Or.inr (Or.inl hxy)) a b h')
  · rintro (rfl | h | h)
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h).symm

/-- Points of one piece are identified only if equal. -/
theorem mk_injective_piece {g : ℕ} {a b : ChainPiece g} (hk : a.1.1 = b.1.1)
    (h : (Quot.mk (Neck g) a : ChainSpace g) = Quot.mk (Neck g) b) : a = b := by
  rcases mk_eq_mk_iff.mp h with h | h | h
  · exact h
  · have := Neck.val_eq h
    rw [hk] at this
    omega
  · have := Neck.val_eq h
    rw [hk] at this
    omega

/-- The case `g = 1`: the neck relation is empty (one whole torus). -/
theorem neck_one_empty (a b : ChainPiece 1) : ¬ Neck 1 a b := by
  intro h
  have h1 := Neck.val_eq h
  have h2 := b.1.1.isLt
  have h3 := a.1.1.isLt
  simp only [chainLength] at h2 h3
  omega

/-- The case `g = 1`: `Σ_1` is the quotient by the empty relation, the map is injective. -/
theorem mk_injective_one : Function.Injective (Quot.mk (Neck 1) : ChainPiece 1 → ChainSpace 1) := by
  intro a b h
  rcases mk_eq_mk_iff.mp h with h | h | h
  · exact h
  · exact (neck_one_empty a b h).elim
  · exact (neck_one_empty b a h).elim

/-- A piece with a successor: its region is `ρ > ε/2` about `(1, 1)`, or for `g = 0` the cap
`ρ < 2ε`. -/
theorem region_one {g : ℕ} (a : ChainPiece g) (h : a.1.1.val + 1 < chainLength g) :
    (g = 0 ∧ distSqOne a.1.2 < 1) ∨ (g ≠ 0 ∧ 1 / 16 < distSqOne a.1.2) := by
  obtain ⟨⟨k, p⟩, hp⟩ := a
  cases g with
  | zero =>
    have hk : k.val = 0 := by
      simp only [chainLength] at h
      omega
    simp only [chainRegion, hk, if_true, mem_ofPred_eq] at hp
    exact Or.inl ⟨rfl, hp⟩
  | succ g =>
    have h' : k.val + 1 < g + 1 := h
    exact Or.inr ⟨Nat.succ_ne_zero g, hp.1 (show k.val < g by omega)⟩

/-- A piece with a predecessor: its region is `ρ' > ε/2` about `(-1, 1)`, or for `g = 0` the cap
`ρ' < 2ε`. -/
theorem region_negOne {g : ℕ} (b : ChainPiece g) (h : 0 < b.1.1.val) :
    (g = 0 ∧ distSqNegOne b.1.2 < 1) ∨ (g ≠ 0 ∧ 1 / 16 < distSqNegOne b.1.2) := by
  obtain ⟨⟨k, p⟩, hp⟩ := b
  cases g with
  | zero =>
    have hk : k.val ≠ 0 := Nat.pos_iff_ne_zero.mp h
    simp only [chainRegion, hk, if_false, mem_ofPred_eq] at hp
    exact Or.inl ⟨rfl, hp⟩
  | succ g =>
    exact Or.inr ⟨Nat.succ_ne_zero g, hp.2 h⟩

/-- FALSIFIER 2 settled (separation at `ρ = 2ε`): a limit `(a, b)` of neck pairs, i.e. with
`b` one piece up, `1/16 ≤ ρ² ≤ 1` and `ρ² ρ'² = 1/256`, lies over the open annulus. -/
theorem neck_limit_ann {g : ℕ} (a b : ChainPiece g) (hk : b.1.1.val = a.1.1.val + 1)
    (h1 : 1 / 16 ≤ distSqOne a.1.2) (h2 : distSqOne a.1.2 ≤ 1)
    (h3 : distSqOne a.1.2 * distSqNegOne b.1.2 = 1 / 16) : Ann a.1.2 := by
  have hb : b.1.1.val < chainLength g := b.1.1.isLt
  rcases region_one a (by omega) with ⟨hg, ha⟩ | ⟨hg, ha⟩ <;>
    rcases region_negOne b (by omega) with ⟨hg', hb'⟩ | ⟨hg', hb'⟩
  · refine ⟨lt_of_le_of_ne h1 fun he => ?_, ha⟩
    rw [← he] at h3
    linarith
  · exact (hg' hg).elim
  · exact (hg hg').elim
  · refine ⟨ha, lt_of_le_of_ne h2 fun he => ?_⟩
    rw [he] at h3
    linarith

/-- `arg ∘ f` is continuous at `x` when `arg (f x) ^ 2 < 1` (away from the jump at `-1`). -/
theorem continuousAt_arg_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (h0 : f x ≠ 0) (h : Complex.arg (f x) ^ 2 < 1) :
    ContinuousAt (fun y => Complex.arg (f y)) x := by
  have hs : f x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun he => ?_, h0⟩
    rw [he] at h
    nlinarith [two_le_pi]
  exact (Complex.continuousAt_arg hs).comp hf

/-- The annulus about `(1, 1)` is open. -/
theorem isOpen_ann : IsOpen {p : Circle × Circle | Ann p} :=
  (isOpen_lt continuous_const continuous_distSqOne).inter
    (isOpen_lt continuous_distSqOne continuous_const)

/-- The annulus about `(-1, 1)` is open. -/
theorem isOpen_annNeg : IsOpen {q : Circle × Circle | AnnNeg q} :=
  (isOpen_lt continuous_const continuous_distSqNegOne).inter
    (isOpen_lt continuous_distSqNegOne continuous_const)

/-- `neckMap` is continuous on the annulus about `(1, 1)`. -/
theorem continuousAt_neckMap {p : Circle × Circle} (hp : Ann p) : ContinuousAt neckMap p := by
  have hx : Complex.arg (p.1 : ℂ) ^ 2 < 1 := by
    have := hp.2
    unfold distSqOne at this
    nlinarith [sq_nonneg (Complex.arg (p.2 : ℂ))]
  have hy : Complex.arg (p.2 : ℂ) ^ 2 < 1 := by
    have := hp.2
    unfold distSqOne at this
    nlinarith [sq_nonneg (Complex.arg (p.1 : ℂ))]
  have c1 := continuousAt_arg_comp (f := fun q : Circle × Circle => (q.1 : ℂ)) (x := p)
    (by fun_prop) (Circle.coe_ne_zero _) hx
  have c2 := continuousAt_arg_comp (f := fun q : Circle × Circle => (q.2 : ℂ)) (x := p)
    (by fun_prop) (Circle.coe_ne_zero _) hy
  have hd : ContinuousAt distSqOne p := continuous_distSqOne.continuousAt
  have hne : 4 * distSqOne p ≠ 0 := by linarith [hp.1]
  unfold neckMap
  exact ContinuousAt.prodMk
    (Circle.exp.continuous.continuousAt.comp
      (continuousAt_const.sub (c1.div (continuousAt_const.mul hd) hne)))
    (Circle.exp.continuous.continuousAt.comp (c2.div (continuousAt_const.mul hd) hne))

/-- `neckInv` is continuous on the annulus about `(-1, 1)`. -/
theorem continuousAt_neckInv {q : Circle × Circle} (hq : AnnNeg q) :
    ContinuousAt neckInv q := by
  have hx : Complex.arg (-(q.1 : ℂ)) ^ 2 < 1 := by
    have := hq.2
    unfold distSqNegOne at this
    nlinarith [sq_nonneg (Complex.arg (q.2 : ℂ))]
  have hy : Complex.arg (q.2 : ℂ) ^ 2 < 1 := by
    have := hq.2
    unfold distSqNegOne at this
    nlinarith [sq_nonneg (Complex.arg (-(q.1 : ℂ)))]
  have c1 := continuousAt_arg_comp (f := fun q : Circle × Circle => -(q.1 : ℂ)) (x := q)
    (by fun_prop) (neg_ne_zero.mpr (Circle.coe_ne_zero _)) hx
  have c2 := continuousAt_arg_comp (f := fun q : Circle × Circle => (q.2 : ℂ)) (x := q)
    (by fun_prop) (Circle.coe_ne_zero _) hy
  have hd : ContinuousAt distSqNegOne q := continuous_distSqNegOne.continuousAt
  have hne : 4 * distSqNegOne q ≠ 0 := by linarith [hq.1]
  unfold neckInv
  exact ContinuousAt.prodMk
    (Circle.exp.continuous.continuousAt.comp
      (c1.div (continuousAt_const.mul hd) hne).neg)
    (Circle.exp.continuous.continuousAt.comp (c2.div (continuousAt_const.mul hd) hne))

/-- A point of the annulus about `(1, 1)` lies in every piece that has a successor. -/
theorem mem_region_of_ann {g : ℕ} (k : Fin (chainLength g)) (hk : k.val + 1 < chainLength g)
    {p : Circle × Circle} (hp : Ann p) : p ∈ chainRegion g k := by
  cases g with
  | zero =>
    have hk0 : k.val = 0 := by
      simp only [chainLength] at hk
      omega
    simp only [chainRegion, hk0, if_true, mem_ofPred_eq]
    exact hp.2
  | succ g =>
    refine ⟨fun _ => hp.1, fun _ => ?_⟩
    by_contra hn
    exact not_near_both p hp.2 (by linarith)

/-- A point of the annulus about `(-1, 1)` lies in every piece that has a predecessor. -/
theorem mem_region_of_annNeg {g : ℕ} (k : Fin (chainLength g)) (hk : 0 < k.val)
    {q : Circle × Circle} (hq : AnnNeg q) : q ∈ chainRegion g k := by
  cases g with
  | zero =>
    have hk0 : k.val ≠ 0 := Nat.pos_iff_ne_zero.mp hk
    simp only [chainRegion, hk0, if_false, mem_ofPred_eq]
    exact hq.2
  | succ g =>
    refine ⟨fun _ => ?_, fun _ => hq.1⟩
    by_contra hn
    exact not_near_both q (by linarith) hq.2

/-- Neighbourhoods through a partner: if `f` is continuous at `a` on an open condition `P`, the
points near `a` in its piece whose `f`-image lies in the open `U'` (on piece `k'`) are a
neighbourhood. -/
theorem partner_mem_nhds {g : ℕ} (a : ChainPiece g) {U' : Set (Fin (chainLength g) ×
    (Circle × Circle))} (hU' : IsOpen U') (k' : Fin (chainLength g))
    {f : Circle × Circle → Circle × Circle} {P : Set (Circle × Circle)} (hP : IsOpen P)
    (hPa : a.1.2 ∈ P) (hf : ContinuousAt f a.1.2) (hfa : (k', f a.1.2) ∈ U') :
    {b : ChainPiece g | b.1.1 = a.1.1 ∧ b.1.2 ∈ P ∧ (k', f b.1.2) ∈ U'} ∈ 𝓝 a := by
  have hW : ({a.1.1} ×ˢ (P ∩ (fun p => (k', f p)) ⁻¹' U')) ∈ 𝓝 a.1 := by
    refine prod_mem_nhds ((isOpen_discrete _).mem_nhds rfl) (inter_mem (hP.mem_nhds hPa) ?_)
    exact (continuousAt_const.prodMk hf).preimage_mem_nhds (hU'.mem_nhds hfa)
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hW] with b hb
  exact ⟨hb.1, hb.2.1, hb.2.2⟩

/-- The quotient map `ChainPiece g → Σ_g` is open. -/
theorem isOpenMap_mk (g : ℕ) : IsOpenMap (Quot.mk (Neck g) : ChainPiece g → ChainSpace g) := by
  intro U hU
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨b, hb, hba⟩
  rcases mk_eq_mk_iff.mp hba with rfl | h | h
  · filter_upwards [hU.mem_nhds hb] with c hc
    exact ⟨c, hc, rfl⟩
  ·
    have ha : AnnNeg a.1.2 := by
      rw [h.2.2.2]
      exact annNeg_neckMap (Neck.ann h)
    have hinv : neckInv a.1.2 = b.1.2 := by
      rw [h.2.2.2, neckInv_neckMap (Neck.ann h)]
    have hk := Neck.val_eq h
    filter_upwards [partner_mem_nhds a hU' b.1.1 isOpen_annNeg ha (continuousAt_neckInv ha)
      (by rw [hinv]; exact hb)] with c ⟨hc1, hc2, hc3⟩
    have hcr : neckInv c.1.2 ∈ chainRegion g b.1.1 :=
      mem_region_of_ann _ (by have := a.1.1.isLt; omega) (ann_neckInv hc2)
    refine ⟨⟨(b.1.1, neckInv c.1.2), hcr⟩, hc3, Quot.sound ?_⟩
    refine ⟨by rw [hc1]; exact hk, (ann_neckInv hc2).1, (ann_neckInv hc2).2, ?_⟩
    exact (neckMap_neckInv hc2).symm
  ·
    have ha : Ann a.1.2 := Neck.ann h
    have hk := Neck.val_eq h
    filter_upwards [partner_mem_nhds a hU' b.1.1 isOpen_ann ha (continuousAt_neckMap ha)
      (by rw [← h.2.2.2]; exact hb)] with c ⟨hc1, hc2, hc3⟩
    have hcr : neckMap c.1.2 ∈ chainRegion g b.1.1 :=
      mem_region_of_annNeg _ (by omega) (annNeg_neckMap hc2)
    refine ⟨⟨(b.1.1, neckMap c.1.2), hcr⟩, hc3, (Quot.sound ?_).symm⟩
    exact ⟨by rw [hc1]; exact hk, hc2.1, hc2.2, rfl⟩

/-- The inclusion of piece `k` into the disjoint union `ChainPiece g`. -/
def pieceIncl {g : ℕ} (k : Fin (chainLength g)) (p : chainRegion g k) : ChainPiece g :=
  ⟨(k, p.1), p.2⟩

/-- The piece map `[k, ·] : chainRegion g k → Σ_g`. -/
def pieceMap {g : ℕ} (k : Fin (chainLength g)) (p : chainRegion g k) : ChainSpace g :=
  Quot.mk (Neck g) (pieceIncl k p)

/-- `PieceEmb`: the quotient map restricted to each piece is an open embedding. -/
def PieceEmb : Prop := ∀ (g : ℕ) (k : Fin (chainLength g)), IsOpenEmbedding (pieceMap (g := g) k)

/-- The inclusion of a piece into the disjoint union is open. -/
theorem isOpenMap_pieceIncl {g : ℕ} (k : Fin (chainLength g)) : IsOpenMap (pieceIncl k) := by
  intro V hV
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  have h : pieceIncl k '' (Subtype.val ⁻¹' V') =
      Subtype.val ⁻¹' (({k} : Set (Fin (chainLength g))) ×ˢ V') := by
    ext b
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨rfl, hp⟩
    · obtain ⟨⟨k', q⟩, hq⟩ := b
      rintro ⟨hb1, hb2⟩
      have hk : k' = k := hb1
      subst hk
      exact ⟨⟨q, hq⟩, hb2, rfl⟩
  rw [h]
  exact continuous_subtype_val.isOpen_preimage _ ((isOpen_discrete _).prod hV')

/-- The inclusion of a piece into the disjoint union is continuous. -/
theorem continuous_pieceIncl {g : ℕ} (k : Fin (chainLength g)) : Continuous (pieceIncl k) :=
  Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _

/-- (1) `PieceEmb` holds. -/
theorem pieceEmb : PieceEmb := by
  intro g k
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_quot_mk.comp (continuous_pieceIncl k)
  · intro p q h
    have h' := mk_injective_piece (a := pieceIncl k p) (b := pieceIncl k q) rfl h
    exact Subtype.ext (congrArg (fun a : ChainPiece g => a.1.2) h')
  · exact (isOpenMap_mk g).comp (isOpenMap_pieceIncl k)

/-- The neck graph `{(a, b) | Neck g a b}` is closed: its limits stay over the open annulus. -/
theorem isClosed_neckGraph (g : ℕ) :
    IsClosed {x : ChainPiece g × ChainPiece g | Neck g x.1 x.2} := by
  have hv1 : Continuous fun x : ChainPiece g × ChainPiece g => x.1.1.2 := by fun_prop
  have hv2 : Continuous fun x : ChainPiece g × ChainPiece g => x.2.1.2 := by fun_prop
  have hk1 : Continuous fun x : ChainPiece g × ChainPiece g => x.1.1.1.val + 1 :=
    (continuous_of_discreteTopology (f := fun k : Fin (chainLength g) => k.val + 1)).comp
      (by fun_prop)
  have hk2 : Continuous fun x : ChainPiece g × ChainPiece g => x.2.1.1.val :=
    (continuous_of_discreteTopology (f := fun k : Fin (chainLength g) => k.val)).comp
      (by fun_prop)
  have hd1 := continuous_distSqOne.comp hv1
  have hd2 := continuous_distSqNegOne.comp hv2
  let C := {x : ChainPiece g × ChainPiece g | x.2.1.1.val = x.1.1.1.val + 1 ∧
    1 / 16 ≤ distSqOne x.1.1.2 ∧ distSqOne x.1.1.2 ≤ 1 ∧
    distSqOne x.1.1.2 * distSqNegOne x.2.1.2 = 1 / 16}
  have hC : IsClosed C :=
    (isClosed_eq hk2 hk1).inter ((isClosed_le continuous_const hd1).inter
      ((isClosed_le hd1 continuous_const).inter (isClosed_eq (hd1.mul hd2) continuous_const)))
  have hGC : {x : ChainPiece g × ChainPiece g | Neck g x.1 x.2} ⊆ C := by
    intro x hx
    have h0 : distSqOne x.1.1.2 ≠ 0 := by linarith [hx.2.1]
    refine ⟨hx.1, hx.2.1.le, hx.2.2.1.le, ?_⟩
    rw [hx.2.2.2, distSqNegOne_neckMap (Neck.ann hx)]
    field_simp
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxC : x ∈ C := closure_minimal hGC hC hx
  have hann : Ann x.1.1.2 := neck_limit_ann x.1 x.2 hxC.1 hxC.2.1 hxC.2.2.1 hxC.2.2.2
  have hF : ContinuousAt (fun y : ChainPiece g × ChainPiece g => (y.2.1.2, neckMap y.1.1.2)) x :=
    hv2.continuousAt.prodMk (ContinuousAt.comp (g := neckMap)
      (f := fun y : ChainPiece g × ChainPiece g => y.1.1.2) (continuousAt_neckMap hann)
      hv1.continuousAt)
  have hmem := hF.continuousWithinAt.mem_closure_image hx
  have hsub : (fun y : ChainPiece g × ChainPiece g => (y.2.1.2, neckMap y.1.1.2)) ''
      {x : ChainPiece g × ChainPiece g | Neck g x.1 x.2} ⊆ diagonal (Circle × Circle) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2.2.2
  have hd : x.2.1.2 = neckMap x.1.1.2 := closure_minimal hsub isClosed_diagonal hmem
  exact ⟨hxC.1, hann.1, hann.2, hd⟩

/-- The relation of giving the same point of the chain is closed in `ChainPiece g × ChainPiece g`.
-/
theorem isClosed_sameClass (g : ℕ) :
    IsClosed {x : ChainPiece g × ChainPiece g |
      (Quot.mk (Neck g) x.1 : ChainSpace g) = Quot.mk (Neck g) x.2} := by
  have hset : {x : ChainPiece g × ChainPiece g |
      (Quot.mk (Neck g) x.1 : ChainSpace g) = Quot.mk (Neck g) x.2} =
      diagonal (ChainPiece g) ∪ {x | Neck g x.1 x.2} ∪
        Prod.swap ⁻¹' {x : ChainPiece g × ChainPiece g | Neck g x.1 x.2} := by
    ext x
    show (Quot.mk (Neck g) x.1 : ChainSpace g) = Quot.mk (Neck g) x.2 ↔
      (x.1 = x.2 ∨ Neck g x.1 x.2) ∨ Neck g x.2 x.1
    rw [mk_eq_mk_iff, or_assoc]
  rw [hset]
  exact (isClosed_diagonal.union (isClosed_neckGraph g)).union
    ((isClosed_neckGraph g).preimage continuous_swap)

/-- (2) `Σ_g` is Hausdorff. -/
theorem chainT2 : ∀ g, T2Space (ChainSpace g) := by
  intro g
  rw [t2_iff_isClosed_diagonal, ← isOpen_compl_iff]
  have himg : (diagonal (ChainSpace g))ᶜ =
      Prod.map (Quot.mk (Neck g)) (Quot.mk (Neck g)) ''
        {x : ChainPiece g × ChainPiece g |
          (Quot.mk (Neck g) x.1 : ChainSpace g) = Quot.mk (Neck g) x.2}ᶜ := by
    ext ⟨u, v⟩
    constructor
    · intro huv
      obtain ⟨a, ha⟩ := Quot.exists_rep u
      obtain ⟨b, hb⟩ := Quot.exists_rep v
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      intro hab
      apply huv
      show u = v
      rw [← ha, ← hb]
      exact hab
    · rintro ⟨⟨a, b⟩, hab, he⟩ huv
      apply hab
      have h1 : Quot.mk (Neck g) a = u := congrArg Prod.fst he
      have h2 : Quot.mk (Neck g) b = v := congrArg Prod.snd he
      show (Quot.mk (Neck g) a : ChainSpace g) = Quot.mk (Neck g) b
      rw [h1, h2]
      exact huv
  rw [himg]
  exact ((isOpenMap_mk g).prodMap (isOpenMap_mk g)) _ (isClosed_sameClass g).isOpen_compl

/-- The compact core of piece `k`: for `g ≥ 1` the part `ρ ≥ ε` away from each neck; for `g = 0`
the disc `ρ ≤ ε` of each cap. -/
def coreRegion (g : ℕ) (k : Fin (chainLength g)) : Set (Circle × Circle) :=
  {p | (k.val + 1 < chainLength g →
      (g = 0 → distSqOne p ≤ 1 / 4) ∧ (g ≠ 0 → 1 / 4 ≤ distSqOne p)) ∧
    (0 < k.val → (g = 0 → distSqNegOne p ≤ 1 / 4) ∧ (g ≠ 0 → 1 / 4 ≤ distSqNegOne p))}

/-- The set of the points `p` with `A → p ∈ S`, for a fixed proposition `A`, is closed when `S` is.
-/
theorem isClosed_imp {α : Type*} [TopologicalSpace α] (A : Prop) {S : Set α} (hS : IsClosed S) :
    IsClosed {p | A → p ∈ S} := by
  by_cases hA : A
  · have h : {p | A → p ∈ S} = S := by
      ext p
      exact ⟨fun h => h hA, fun h _ => h⟩
    rw [h]
    exact hS
  · have h : {p | A → p ∈ S} = univ := by
      ext p
      exact ⟨fun _ => trivial, fun _ h => (hA h).elim⟩
    rw [h]
    exact isClosed_univ

/-- The core of a piece is closed in the torus. -/
theorem isClosed_coreRegion (g : ℕ) (k : Fin (chainLength g)) : IsClosed (coreRegion g k) :=
  (isClosed_imp _ ((isClosed_imp _ (isClosed_le continuous_distSqOne continuous_const)).inter
      (isClosed_imp _ (isClosed_le continuous_const continuous_distSqOne)))).inter
    (isClosed_imp _ ((isClosed_imp _ (isClosed_le continuous_distSqNegOne continuous_const)).inter
      (isClosed_imp _ (isClosed_le continuous_const continuous_distSqNegOne))))

/-- The core of a piece lies in the piece. -/
theorem coreRegion_subset (g : ℕ) (k : Fin (chainLength g)) : coreRegion g k ⊆ chainRegion g k := by
  intro p hp
  cases g with
  | zero =>
    have hk := k.isLt
    simp only [chainLength] at hk
    by_cases hk0 : k.val = 0
    · simp only [chainRegion, hk0, if_true, mem_ofPred_eq]
      have := (hp.1 (by simp only [chainLength]; omega)).1 rfl
      linarith
    · simp only [chainRegion, hk0, if_false, mem_ofPred_eq]
      have := (hp.2 (by omega)).1 rfl
      linarith
  | succ g =>
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have := (hp.1 (by simp only [chainLength]; omega)).2 (Nat.succ_ne_zero g)
      linarith
    · have := (hp.2 hk).2 (Nat.succ_ne_zero g)
      linarith

/-- `1 / 16r ≤ 1/4` for `r ≥ 1/4`. -/
theorem inv16_le {r : ℝ} (h : 1 / 4 ≤ r) : 1 / (16 * r) ≤ 1 / 4 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `1/4 ≤ 1 / 16r` for `0 < r ≤ 1/4`. -/
theorem le_inv16 {r : ℝ} (h0 : 0 < r) (h : r ≤ 1 / 4) : 1 / 4 ≤ 1 / (16 * r) := by
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Every point of `Σ_g` has a representative in the core of its piece. -/
theorem exists_core_rep {g : ℕ} (a : ChainPiece g) :
    ∃ b : ChainPiece g, b.1.2 ∈ coreRegion g b.1.1 ∧
      (Quot.mk (Neck g) b : ChainSpace g) = Quot.mk (Neck g) a := by
  by_cases ha : a.1.2 ∈ coreRegion g a.1.1
  · exact ⟨a, ha, rfl⟩
  have hlen : 0 < chainLength g := Fin.pos a.1.1
  have hk := a.1.1.isLt
  simp only [coreRegion, mem_ofPred_eq] at ha
  rcases not_and_or.mp ha with h | h
  ·
    obtain ⟨hA, hX⟩ := Classical.not_imp.mp h
    have hann : Ann a.1.2 := by
      rcases region_one a hA with ⟨hg, h1⟩ | ⟨hg, h1⟩
      · have : 1 / 4 < distSqOne a.1.2 := by
          by_contra hc
          exact hX ⟨fun _ => le_of_not_gt hc, fun h => (h hg).elim⟩
        exact ⟨by linarith, h1⟩
      · have : distSqOne a.1.2 < 1 / 4 := by
          by_contra hc
          exact hX ⟨fun h => (hg h).elim, fun _ => le_of_not_gt hc⟩
        exact ⟨h1, by linarith⟩
    have hr0 : 0 < distSqOne a.1.2 := by linarith [hann.1]
    let k' : Fin (chainLength g) := ⟨a.1.1.val + 1, hA⟩
    have hbr : neckMap a.1.2 ∈ chainRegion g k' :=
      mem_region_of_annNeg k' (Nat.succ_pos _) (annNeg_neckMap hann)
    refine ⟨⟨(k', neckMap a.1.2), hbr⟩, ⟨fun hk2 => ⟨fun hg => ?_, fun _ => ?_⟩,
      fun _ => ⟨fun hg => ?_, fun hg => ?_⟩⟩, (Quot.sound ⟨rfl, hann.1, hann.2, rfl⟩).symm⟩
    · subst hg
      have hc0 : chainLength 0 = 2 := rfl
      have hk2' : a.1.1.val + 1 + 1 < chainLength 0 := hk2
      omega
    · by_contra hc
      exact not_near_both _ (by linarith) (annNeg_neckMap hann).2
    · show distSqNegOne (neckMap a.1.2) ≤ 1 / 4
      rw [distSqNegOne_neckMap hann]
      apply inv16_le
      by_contra hc
      exact hX ⟨fun _ => le_of_not_ge (fun h => hc (by linarith)), fun h => (h hg).elim⟩
    · show 1 / 4 ≤ distSqNegOne (neckMap a.1.2)
      rw [distSqNegOne_neckMap hann]
      apply le_inv16 hr0
      by_contra hc
      exact hX ⟨fun h => (hg h).elim, fun _ => by linarith⟩
  ·
    obtain ⟨hA, hX⟩ := Classical.not_imp.mp h
    have hann : AnnNeg a.1.2 := by
      rcases region_negOne a hA with ⟨hg, h1⟩ | ⟨hg, h1⟩
      · have : 1 / 4 < distSqNegOne a.1.2 := by
          by_contra hc
          exact hX ⟨fun _ => le_of_not_gt hc, fun h => (h hg).elim⟩
        exact ⟨by linarith, h1⟩
      · have : distSqNegOne a.1.2 < 1 / 4 := by
          by_contra hc
          exact hX ⟨fun h => (hg h).elim, fun _ => le_of_not_gt hc⟩
        exact ⟨h1, by linarith⟩
    have hs0 : 0 < distSqNegOne a.1.2 := by linarith [hann.1]
    let k' : Fin (chainLength g) := ⟨a.1.1.val - 1, by omega⟩
    have hbr : neckInv a.1.2 ∈ chainRegion g k' :=
      mem_region_of_ann k' (by show a.1.1.val - 1 + 1 < chainLength g; omega) (ann_neckInv hann)
    refine ⟨⟨(k', neckInv a.1.2), hbr⟩, ⟨fun _ => ⟨fun hg => ?_, fun hg => ?_⟩,
      fun hk2 => ⟨fun hg => ?_, fun _ => ?_⟩⟩, Quot.sound ?_⟩
    · show distSqOne (neckInv a.1.2) ≤ 1 / 4
      rw [distSqOne_neckInv hann]
      apply inv16_le
      by_contra hc
      exact hX ⟨fun _ => le_of_not_ge (fun h => hc (by linarith)), fun h => (h hg).elim⟩
    · show 1 / 4 ≤ distSqOne (neckInv a.1.2)
      rw [distSqOne_neckInv hann]
      apply le_inv16 hs0
      by_contra hc
      exact hX ⟨fun h => (hg h).elim, fun _ => by linarith⟩
    · subst hg
      have hc0 : chainLength 0 = 2 := rfl
      have hk2' : 0 < a.1.1.val - 1 := hk2
      omega
    · by_contra hc
      exact not_near_both _ (ann_neckInv hann).2 (by linarith)
    · refine ⟨?_, (ann_neckInv hann).1, (ann_neckInv hann).2, (neckMap_neckInv hann).symm⟩
      show a.1.1.val = a.1.1.val - 1 + 1
      omega

/-- (3) `Σ_g` is compact. -/
theorem chainCompact : ∀ g, CompactSpace (ChainSpace g) := by
  intro g
  let K := {a : ChainPiece g | a.1.2 ∈ coreRegion g a.1.1}
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    have h : (Subtype.val '' K) = ⋃ k, ({k} : Set (Fin (chainLength g))) ×ˢ coreRegion g k := by
      ext ⟨k, p⟩
      constructor
      · rintro ⟨a, ha, he⟩
        rw [← he]
        exact mem_iUnion.2 ⟨a.1.1, rfl, ha⟩
      · intro h
        obtain ⟨i, hi1, hi2⟩ := mem_iUnion.1 h
        have hki : k = i := hi1
        subst hki
        exact ⟨⟨(k, p), coreRegion_subset g k hi2⟩, hi2, rfl⟩
    rw [h]
    exact isCompact_iUnion fun k => isCompact_singleton.prod (isClosed_coreRegion g k).isCompact
  have himg : Quot.mk (Neck g) '' K = univ := by
    refine eq_univ_of_forall fun u => ?_
    obtain ⟨a, rfl⟩ := Quot.exists_rep u
    obtain ⟨b, hb, hba⟩ := exists_core_rep a
    exact ⟨b, hb, hba⟩
  have hc := hK.image (continuous_quot_mk (r := Neck g))
  rw [himg] at hc
  exact ⟨hc⟩

end StandardSurface.TorusChain.Topo
