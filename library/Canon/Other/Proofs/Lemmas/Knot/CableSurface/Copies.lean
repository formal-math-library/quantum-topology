import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Slide
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction

/-!
# Parallel copies of a straight surface

In the product neighbourhood of a straight surface with `c` circles there are `q` parallel copies
of it, whose `q c` circles are equally spaced on the boundary torus: they are the roots of order
`q c` of `newValue q v`. When there are two circles the copies take turns in the direction in
which they are pushed, so that neighbours on the torus are pushed to opposite sides of the
surface that the cabling makes of them.

## Main results

* `Canon.CableSurface.exists_push_eq`
* `Canon.CableSurface.newSide_push`
* `Canon.CableSurface.StraightSurface.isOpenEmbedding_copiesWidth`
* `Canon.CableSurface.StraightSurface.exists_copiesWidth_eq_of_mem_torus`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.CableSurface

/-- The height of the `j`-th of `q` copies. -/
def copyHeight (q j : ℕ) : ℝ := -1 + (2 * j + 1) / q

/-- The direction in which the `j`-th copy is pushed. -/
def copyOrient (c j : ℕ) : ℝ := (-1) ^ ((c - 1) * j)

theorem abs_copyOrient (c j : ℕ) : |copyOrient c j| = 1 := abs_neg_one_pow _

theorem abs_copyHeight_add {q : ℕ} (c : ℕ) (j : Fin q) (t : Ioo (-1 : ℝ) 1) :
    |copyHeight q j + copyOrient c j * t / q| < 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 j.pos
  have ht : |copyOrient c j * (t : ℝ)| < 1 := by
    rw [abs_mul, abs_copyOrient, one_mul]
    exact abs_lt.2 t.2
  have hj : (j : ℝ) + 1 ≤ q := by exact_mod_cast j.2
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rw [copyHeight, show -1 + (2 * (j : ℝ) + 1) / q + copyOrient c j * t / q =
    -1 + (2 * j + 1 + copyOrient c j * t) / q by ring, abs_lt]
  constructor
  · have : 0 < (2 * (j : ℝ) + 1 + copyOrient c j * t) / q :=
      div_pos (by linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]) hq
    linarith
  · have : (2 * (j : ℝ) + 1 + copyOrient c j * t) / q < 2 := by
      rw [div_lt_iff₀ hq]
      linarith
    linarith

/-- The parts of the product neighbourhood taken by the copies. -/
def copyStrip (c q : ℕ) (y : Fin q × Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨copyHeight q y.1 + copyOrient c y.1 * y.2 / q, abs_lt.1 (abs_copyHeight_add c y.1 y.2)⟩

/-- Different copies have disjoint parts. -/
theorem isOpenEmbedding_copyStrip (c q : ℕ) : IsOpenEmbedding (copyStrip c q) := by
  have hcomp : ∀ j : Fin q, IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => copyStrip c q (j, t) := by
    intro j
    refine (isOpen_Ioo.isOpenEmbedding_subtypeVal (X := ℝ)).of_comp_iff _ |>.1 ?_
    have hne : copyOrient c j / (q : ℝ) ≠ 0 :=
      div_ne_zero (fun h => by simpa [h] using abs_copyOrient c j)
        (Nat.cast_ne_zero.2 j.pos.ne')
    convert ((Homeomorph.mulLeft₀ _ hne).trans
        (Homeomorph.addLeft (copyHeight q j))).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal (X := ℝ)) using 1
    funext t
    show copyHeight q j + copyOrient c j * t / q = copyHeight q j + copyOrient c j / q * t
    ring
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_prod_of_discrete_left.2 fun j => (hcomp j).continuous
  · rintro ⟨i, s⟩ ⟨j, t⟩ h
    have hij : i = j := by
      have e := congrArg Subtype.val h
      simp only [copyStrip, copyHeight] at e
      have hs : |copyOrient c i * (s : ℝ)| < 1 := by
        rw [abs_mul, abs_copyOrient, one_mul]; exact abs_lt.2 s.2
      have ht : |copyOrient c j * (t : ℝ)| < 1 := by
        rw [abs_mul, abs_copyOrient, one_mul]; exact abs_lt.2 t.2
      have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
      field_simp at e
      refine Fin.ext (by_contra fun hne => ?_)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      all_goals
        have : ((_ : ℕ) : ℝ) + 1 ≤ _ := (Nat.cast_add_one _).symm.trans_le (Nat.cast_le.2 h)
        linarith [(abs_lt.1 hs).1, (abs_lt.1 hs).2, (abs_lt.1 ht).1, (abs_lt.1 ht).2]
    subst hij
    exact Prod.ext rfl ((hcomp i).injective h)
  · intro U hU
    rw [show copyStrip c q '' U =
      ⋃ j, (fun t => copyStrip c q (j, t)) '' ((fun t => (j, t)) ⁻¹' U) from Set.ext fun y => by
        simp]
    exact isOpen_iUnion fun j => (hcomp j).isOpenMap _ (hU.preimage (by fun_prop))

/-- The value on the surface of the cable. -/
def newValue (q : ℕ) (v : Circle) : Circle := v ^ q * Circle.exp (π * (q + 1))

/-- The value of the level function on a circle of a copy. -/
def pushedRoot (c q : ℕ) (side : Circle → ℝ) (θ : Circle) (j : ℕ) : Circle :=
  (Circle.exp (π / c * side θ * copyHeight q j) * θ) ^ q

theorem pushedRoot_pow {c q : ℕ} (hc : 0 < c) (hq : 0 < q) {v θ : Circle} {side : Circle → ℝ}
    (hside : ∀ z, z ^ c = v → side z = 1 ∨ side z = -1) (hθ : θ ^ c = v) (j : ℕ) :
    pushedRoot c q side θ j ^ c = newValue q v := by
  rw [pushedRoot, ← pow_mul, mul_pow, show θ ^ (q * c) = v ^ q by rw [mul_comm q, pow_mul, hθ],
    mul_comm, newValue, ← Circle.exp_natCast_mul, mul_right_inj, Circle.exp_eq_exp]
  have hc' : (c : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  rcases hside θ hθ with h | h <;> rw [h]
  · refine ⟨(j : ℤ) - q, ?_⟩
    rw [copyHeight]
    push_cast
    field_simp
    ring
  · refine ⟨-(j : ℤ) - 1, ?_⟩
    rw [copyHeight]
    push_cast
    field_simp
    ring

variable {c : ℕ} {v : Circle} {side : Circle → ℝ}

/-- A root of the value. -/
def baseRoot (c : ℕ) (v : Circle) : Circle := Classical.epsilon fun θ => θ ^ c = v

theorem baseRoot_pow (hc : 0 < c) (v : Circle) : baseRoot c v ^ c = v := by
  refine Classical.epsilon_spec (p := fun θ => θ ^ c = v) ?_
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv hc v
  exact ⟨_, (r ⟨0, hc⟩).2⟩

open Classical in
/-- The side of the cable's surface at a root of `newValue q v`. -/
def newSide (c q : ℕ) (v : Circle) (side : Circle → ℝ) (z : Circle) : ℝ :=
  if z = pushedRoot c q side (baseRoot c v) 0 then side (baseRoot c v) else -side (baseRoot c v)

variable (hc : 0 < c) (hc' : c ≤ 2) (hside : ∀ z, z ^ c = v → side z = 1 ∨ side z = -1)
  (hside' : ∀ z z', z ^ c = v → z' ^ c = v → z ≠ z' → side z = -side z') {q : ℕ} (hq : 0 < q)

include hc hside in
theorem newSide_eq (z : Circle) :
    newSide c q v side z = 1 ∨ newSide c q v side z = -1 := by
  rw [newSide]
  rcases hside _ (baseRoot_pow hc v) with h | h <;> split_ifs <;> simp [h]

include hc hc' hside hq in
theorem newSide_ne (z z' : Circle) (hz : z ^ c = newValue q v) (hz' : z' ^ c = newValue q v)
    (hne : z ≠ z') : newSide c q v side z = -newSide c q v side z' := by
  have h0 := pushedRoot_pow hc hq hside (baseRoot_pow hc v) 0
  rw [newSide, newSide]
  split_ifs with h h' h'
  · exact absurd (h.trans h'.symm) hne
  · rw [neg_neg]
  · rfl
  · obtain ⟨rfl, e⟩ := eq_mul_exp_pi_of_pow_eq hc hc' h0 hz (Ne.symm h)
    obtain ⟨-, e'⟩ := eq_mul_exp_pi_of_pow_eq hc hc' h0 hz' (Ne.symm h')
    exact absurd (e.trans e'.symm) hne

include hc hc' hside hside' hq in
/-- Each copy is pushed to the new side at each of its circles. -/
theorem newSide_push {θ : Circle} (hθ : θ ^ c = v) (j : ℕ) :
    newSide c q v side (pushedRoot c q side θ j) = side θ * copyOrient c j := by
  set θ₀ := baseRoot c v
  have h0 : θ₀ ^ c = v := baseRoot_pow hc v
  obtain rfl | rfl : c = 1 ∨ c = 2 := by omega
  · have e : pushedRoot 1 q side θ j = pushedRoot 1 q side θ₀ 0 := by
      simpa using (pushedRoot_pow hc hq hside hθ j).trans (pushedRoot_pow hc hq hside h0 0).symm
    rw [newSide, if_pos e, copyOrient, tsub_self, zero_mul, pow_zero, mul_one,
      show θ = θ₀ by simpa using hθ.trans h0.symm]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  -- the root is the base one turned by `n` half turns
  obtain ⟨n, hn, hsn⟩ : ∃ n : ℕ, pushedRoot 2 q side θ j =
      pushedRoot 2 q side θ₀ 0 * Circle.exp π ^ n ∧
      side θ * copyOrient 2 j = side θ₀ * (-1) ^ n := by
    have key : ∀ (θ : Circle) (i : ℕ), pushedRoot 2 q side θ i =
        θ ^ q * Circle.exp (π / 2 * side θ * (2 * i + 1 - q)) := fun θ i => by
      rw [pushedRoot, mul_pow, mul_comm, ← Circle.exp_natCast_mul, copyHeight]
      congr 2
      push_cast
      field_simp
      ring
    simp only [key, copyOrient, show (2 - 1) * j = j by omega, ← Circle.exp_natCast_mul]
    by_cases e : θ = θ₀
    · refine ⟨j, ?_, by rw [e]⟩
      rw [e, mul_assoc (θ₀ ^ q), ← Circle.exp_add, mul_right_inj, Circle.exp_eq_exp]
      rcases hside θ₀ h0 with h | h <;> rw [h]
      · exact ⟨0, by push_cast; ring⟩
      · exact ⟨-(j : ℤ), by push_cast; ring⟩
    · obtain ⟨-, e'⟩ := eq_mul_exp_pi_of_pow_eq hc hc' h0 hθ (Ne.symm e)
      have hs := hside' _ _ hθ h0 e
      refine ⟨j + 1, ?_, by rw [hs, pow_succ]; ring⟩
      rw [hs, e', mul_pow, ← Circle.exp_natCast_mul, mul_assoc (θ₀ ^ q), mul_assoc (θ₀ ^ q),
        mul_right_inj, ← Circle.exp_add, ← Circle.exp_add, Circle.exp_eq_exp]
      rcases hside θ₀ h0 with h | h <;> rw [h]
      · exact ⟨(q : ℤ) - j - 1, by push_cast; ring⟩
      · exact ⟨0, by push_cast; ring⟩
  have hpi : (Circle.exp π * Circle.exp π : Circle) = 1 := by
    rw [← Circle.exp_add, Circle.exp_eq_one]
    exact ⟨1, by push_cast; ring⟩
  rw [hsn, hn]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, pow_mul, pow_mul, sq, hpi, one_pow, mul_one, newSide, if_pos rfl]
    simp [θ₀]
  · rw [pow_succ, pow_mul, pow_succ (-1 : ℝ), pow_mul (-1 : ℝ), sq (Circle.exp π), hpi, one_pow,
      one_mul, newSide, if_neg fun h => ?_]
    · simp [θ₀]
    · rw [mul_eq_left, Circle.exp_eq_one] at h
      obtain ⟨i, hi⟩ := h
      have : (2 * i : ℝ) = 1 := by
        refine mul_right_cancel₀ Real.pi_ne_zero ?_
        linarith
      have : (2 * i : ℤ) = 1 := by exact_mod_cast this
      omega

include hc hc' hside hside' in
/-- Every root of the new value is on the circle of one of the copies. -/
theorem exists_push_eq {θ : Circle} (hθ : θ ^ (q * c) = newValue q v) :
    ∃ (θ' : Circle) (j : Fin q), θ' ^ c = v ∧
      Circle.exp (π / c * side θ' * copyHeight q j) * θ' = θ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [newValue] at hθ
    exact absurd hθ.symm Circle.exp_pi_ne_one
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv hc v
  obtain ⟨r'⟩ := TorusLineFamily.exists_roots_equiv (Nat.mul_pos hq hc) (newValue q v)
  let F : {z : Circle // z ^ c = v} × Fin q → {z : Circle // z ^ (q * c) = newValue q v} :=
    fun y => ⟨Circle.exp (π / c * side y.1 * copyHeight q y.2) * y.1, by
      rw [pow_mul]; exact pushedRoot_pow hc hq hside y.1.2 _⟩
  have : Finite {z : Circle // z ^ c = v} := Finite.of_equiv _ r
  have : Finite {z : Circle // z ^ (q * c) = newValue q v} := Finite.of_equiv _ r'
  have hF : Function.Injective F := by
    rintro ⟨z, i⟩ ⟨z', j⟩ h
    have hmid : ∀ i : Fin q, |copyHeight q i| < 1 := fun i => by
      have := abs_copyHeight_add 1 i ⟨0, by simp⟩
      simpa using this
    obtain ⟨e, e'⟩ := eq_of_push_eq hc hc' hside hside' z.2 z'.2 (hmid i) (hmid j)
      (congrArg Subtype.val h)
    refine Prod.ext (Subtype.ext e) (Fin.ext ?_)
    simp only [copyHeight, add_right_inj] at e'
    rw [div_left_inj' (by positivity)] at e'
    exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ))
  obtain ⟨⟨θ', j⟩, e⟩ := (hF.bijective_of_nat_card_le (by
    rw [Nat.card_prod, Nat.card_congr r.symm, Nat.card_congr r'.symm]
    simp [mul_comm])).2 ⟨θ, hθ⟩
  exact ⟨θ', j, θ'.2, congrArg Subtype.val e⟩

namespace StraightSurface

variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {hτ : IsTube τ} {a : ℤ}
  (S : StraightSurface hτ a)

/-- The `q` copies with their product neighbourhoods. -/
def copiesWidth (q : ℕ) (y : (S.carrier × Fin q) × Ioo (-1 : ℝ) 1) : knotExterior τ :=
  S.width (y.1.1, copyStrip S.numCircles q (y.1.2, y.2))

theorem isOpenEmbedding_copiesWidth (q : ℕ) : IsOpenEmbedding (S.copiesWidth q) :=
  (S.isOpenEmbedding_width.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_copyStrip S.numCircles q))).comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding

/-- A point of the torus pushed along the product neighbourhood. -/
def push (s : ℝ) (x : Torus) : Torus :=
  (x.1 * Circle.exp (S.drift * S.side (lineAngle a x) * s),
    x.2 * Circle.exp ((a * S.drift + π / S.numCircles) * S.side (lineAngle a x) * s))

theorem width_collar_push (x : Torus) (r : Ico (0 : ℝ) 1) (t : Ioo (-1 : ℝ) 1)
    (h : lineAngle a x ^ S.numCircles = S.value) :
    S.width (⟨S.collar (x, r), (S.collar_mem_iff x r).2 h⟩, t) = S.collar (S.push t x, r) :=
  S.width_collar x r t h

theorem lineAngle_push (s : ℝ) (x : Torus) :
    lineAngle a (S.push s x) =
      Circle.exp (π / S.numCircles * S.side (lineAngle a x) * s) * lineAngle a x := by
  simp only [lineAngle, ContinuousMap.coe_mk, push, mul_zpow, ← Circle.exp_intCast_mul]
  rw [mul_mul_mul_comm, ← Circle.exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-- The product neighbourhood meets the boundary torus over the boundary of the surface. -/
theorem width_mem_torus_iff [T2Space X] (hX : manifoldInterior 3 X = univ) (x : S.carrier)
    (t : Ioo (-1 : ℝ) 1) : S.width (x, t) ∈ range (hτ.isTubeFamily.boundaryTorus ()) ↔
      (x : knotExterior τ) ∈ range (hτ.isTubeFamily.boundaryTorus ()) := by
  have key : ∀ t : Ioo (-1 : ℝ) 1, S.width (x, t) ∈ range (hτ.isTubeFamily.boundaryTorus ()) ↔
      x ∈ manifoldBoundary 2 S.carrier := fun t => by
    rw [← hτ.manifoldBoundary_knotExterior hX]
    let ψ : S.carrier × Ioo (-1 : ℝ) 1 ≃ₜ S.carrier × ℝ :=
      (Homeomorph.refl _).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
    have : Nonempty (S.carrier × Ioo (-1 : ℝ) 1) := ⟨(x, t)⟩
    have h1 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
      (S.isOpenEmbedding_width.toOpenPartialHomeomorph S.width) (x := (x, t)) (by simp)
    have h2 := OpenPartialHomeomorph.mem_manifoldBoundary_iff (n := 3)
      ψ.toOpenPartialHomeomorph (x := (x, t)) (mem_univ _)
    simp only [Homeomorph.toOpenPartialHomeomorph_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h1 h2
    rw [← h1, h2, S.isSurface.mem_manifoldBoundary_prod_real_iff]
    rfl
  have h0 := key ⟨0, by simp⟩
  rw [S.width_zero] at h0
  rw [key, h0]

/-- A point of a copy on the boundary torus is a boundary point of the surface, pushed. -/
theorem exists_copiesWidth_eq_of_mem_torus [T2Space X] (hX : manifoldInterior 3 X = univ) {q : ℕ}
    {x : S.carrier} {j : Fin q} {t : Ioo (-1 : ℝ) 1} {z : Torus}
    (hz : S.copiesWidth q ((x, j), t) = hτ.isTubeFamily.boundaryTorus () z) :
    ∃ z₀ : Torus, lineAngle a z₀ ^ S.numCircles = S.value ∧
      (x : knotExterior τ) = hτ.isTubeFamily.boundaryTorus () z₀ ∧
      z = S.push (copyStrip S.numCircles q (j, t)) z₀ := by
  obtain ⟨z₀, hz₀⟩ := (S.width_mem_torus_iff hX x _).1 ⟨z, hz.symm⟩
  have hx : S.collar (z₀, ⟨0, by simp⟩) = x := (S.collar_zero z₀).trans hz₀
  have hl : lineAngle a z₀ ^ S.numCircles = S.value :=
    (S.collar_mem_iff z₀ ⟨0, by simp⟩).1 (hx ▸ x.2)
  refine ⟨z₀, hl, hz₀.symm, ?_⟩
  have h := S.width_collar_push z₀ ⟨0, by simp⟩ (copyStrip S.numCircles q (j, t)) hl
  rw [show (⟨_, (S.collar_mem_iff z₀ ⟨0, by simp⟩).2 hl⟩ : S.carrier) = x from Subtype.ext hx]
    at h
  refine (congrArg Prod.fst (S.isOpenEmbedding_collar.injective (a₁ := (z, ⟨0, by simp⟩))
    (a₂ := (_, ⟨0, by simp⟩)) ?_))
  rw [S.collar_zero]
  exact hz.symm.trans h

end StraightSurface

end Canon.CableSurface

end
