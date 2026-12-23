/-
Two characters that are conjugate loop by loop and not by one element.
-/
import Canon.Lemmas.SpineCalculus.QHExamples.KleinMonodromy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Covering.AddCircle

/-!
# Conjugate loop by loop

On the glued space of six tetrahedra of `KleinMonodromy` the coordinates `z` and `x + y` of the
cube give two maps to the circle, so two integers for every loop, and for a slope `r` the
translation by `m + r n` is a representation in `PSL(2, ℂ)`.  For two irrational slopes the values
on each loop are conjugate, since both are translations that vanish together, and for `√2` and
`√3` no one element conjugates all of them.

## Main results

* `SpineCalculus.PointwiseConjugate.frame_trans_edge`, `frame_trans_loop`: the frame of the
  cocycle of a slope, moved by loops by the representation of that slope.
* `SpineCalculus.PointwiseConjugate.isConj_rho`: the values at `√2` and `√3` are conjugate.
* `SpineCalculus.PointwiseConjugate.not_exists_conj`: not by one element.
-/

noncomputable section

open TuraevViro
open scoped unitInterval

namespace SpineCalculus.PointwiseConjugate

open KleinMonodromy

/-- The group `PSL(2, ℂ)`. -/
private abbrev G₂ : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

/-- The values of the two coordinates at the vertices of the six tetrahedra. -/
def height : Bool → Fin 6 → Fin 4 → ℤ
  | false => fun t a => (place t a).shift
  | true => ![![0, 1, 2, 2], ![0, 1, 2, 2], ![0, 1, 1, 2], ![0, 0, 1, 2], ![0, 1, 1, 2],
      ![0, 0, 1, 2]]

/-- The change of a coordinate across each face. -/
def step (k : Bool) (f : Fin 12) : ℤ :=
  let a : Fin 4 := if (sides (f, false)).2 = 0 then 1 else 0
  height k (sides (f, true)).1 (glue f a) - height k (sides (f, false)).1 a

theorem height_glue : ∀ (k : Bool) (f : Fin 12) (a : Fin 4), a ≠ (sides (f, false)).2 →
    height k (sides (f, true)).1 (glue f a) = height k (sides (f, false)).1 a + step k f := by
  decide

theorem height_base : ∀ k, height k 0 0 = 0 := by
  decide

/-- The affine extension of a coordinate to a tetrahedron. -/
def dev (k : Bool) (t : Fin 6) (x : Fin 4 → ℝ) : ℝ := ∑ a, x a * height k t a

/-- A coordinate as a map of the glued space to the circle. -/
def toCircle (k : Bool) : C(Space, AddCircle (1 : ℝ)) where
  toFun := Quot.lift (fun p => ((dev k p.1 p.2.1 : ℝ) : AddCircle (1 : ℝ)))
    fun p q ⟨f, hp, h0, hq, he⟩ => by
      rw [Equiv.ofBijective_apply] at hp hq h0
      have h : dev k q.1 q.2.1 = dev k p.1 p.2.1 + step k f := by
        rw [hq, hp, he, dev, dev, ← Equiv.sum_comp (glue f)]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        calc _ = ∑ a, (p.2.1 a * height k (sides (f, false)).1 a + p.2.1 a * step k f) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : a = (sides (f, false)).2
              · simp [ha, h0]
              · rw [height_glue k f a ha]; push_cast; ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.2.2.1.2, one_mul]
      show ((dev k p.1 p.2.1 : ℝ) : AddCircle (1 : ℝ)) = (dev k q.1 q.2.1 : ℝ)
      rw [h, AddCircle.coe_add,
          show (((step k f : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 from
            (AddCircle.coe_eq_zero_iff _).2 ⟨step k f, by simp⟩,
        add_zero]
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun t => by
    show Continuous fun x : truncatedTetrahedron _ =>
      ((dev k t x.1 : ℝ) : AddCircle (1 : ℝ))
    exact (AddCircle.continuous_mk' _).comp (continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).mul continuous_const)

theorem toCircle_vertex (k : Bool) (t : Fin 6) (a : Fin 4) :
    toCircle k (vertex t a) = ((height k t a : ℝ) : AddCircle (1 : ℝ)) := by
  show ((dev k t (Pi.single a 1) : ℝ) : AddCircle (1 : ℝ)) = _
  simp [dev, Pi.single_apply]

/-- The origin over the base point. -/
def origin (k : Bool) : (fun s : ℝ => (s : AddCircle (1 : ℝ))) ⁻¹' {toCircle k base} :=
  ⟨0, by show ((0 : ℝ) : AddCircle (1 : ℝ)) = _; rw [base, toCircle_vertex, height_base]; simp⟩

/-- The end of the lift of a class of paths from the base point that starts at the origin. -/
def lifted (k : Bool) (p : Space) (ξ : Path.Homotopic.Quotient base p) : ℝ :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy (ξ.map (toCircle k)) (origin k)

theorem coe_lifted (k : Bool) (p : Space) (ξ : Path.Homotopic.Quotient base p) :
    ((lifted k p ξ : ℝ) : AddCircle (1 : ℝ)) = toCircle k p :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy (ξ.map (toCircle k)) (origin k)).2

theorem map_trans' (k : Bool) {x y z : Space} (ξ : Path.Homotopic.Quotient x y)
    (η : Path.Homotopic.Quotient y z) :
    (ξ.trans η).map (toCircle k) = (ξ.map (toCircle k)).trans (η.map (toCircle k)) := by
  obtain ⟨a⟩ := ξ
  obtain ⟨b⟩ := η
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans a b (toCircle k).continuous)

theorem lifted_refl (k : Bool) : lifted k base (Path.Homotopic.Quotient.refl base) = 0 := by
  have h : (Path.Homotopic.Quotient.refl base).map (toCircle k) =
      Path.Homotopic.Quotient.refl (toCircle k base) :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))
  rw [lifted, h, IsCoveringMap.monodromy_refl]
  rfl

/-- Lifts that start a whole number apart end as far apart. -/
theorem monodromy_add {x y : AddCircle (1 : ℝ)} (γ : Path.Homotopic.Quotient x y) (c : ℝ)
    (e e' : (fun s : ℝ => (s : AddCircle (1 : ℝ))) ⁻¹' {x})
    (hc : (c : AddCircle (1 : ℝ)) = 0) (he : (e' : ℝ) = c + e) :
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy γ e' : ℝ) =
      c + (AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy γ e := by
  obtain ⟨γ⟩ := γ
  have hl := ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_liftPath_iff' _).1
    (rfl : (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ e (γ.source.trans e.2.symm) = _)
  have h : (⟨fun s => c + (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ e
      (γ.source.trans e.2.symm) s, continuous_const.add (ContinuousMap.continuous _)⟩ : C(I, ℝ)) =
      (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ e' (γ.source.trans e'.2.symm) := by
    refine ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_liftPath_iff' _).2 ⟨funext fun s => ?_, ?_⟩
    · show ((c + _ : ℝ) : AddCircle (1 : ℝ)) = γ s
      rw [AddCircle.coe_add, hc, zero_add]
      exact congrFun hl.1 s
    · show c + _ = (e' : ℝ)
      rw [hl.2, he]
  exact (DFunLike.congr_fun h 1).symm

theorem lifted_trans_loop (k : Bool) (p : Space) (ℓ : Path.Homotopic.Quotient base base)
    (ξ : Path.Homotopic.Quotient base p) :
    lifted k p (ℓ.trans ξ) = lifted k base ℓ + lifted k p ξ := by
  have hc : ((lifted k base ℓ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [coe_lifted, base, toCircle_vertex, height_base]; simp
  rw [lifted, map_trans', IsCoveringMap.monodromy_trans_apply]
  exact monodromy_add _ _ _ _ hc (by simp [origin, lifted])

theorem lifted_trans_edge (k : Bool) (t : Fin 6) (a b : Fin 4) (e : Path (vertex t a) (vertex t b))
    (he : ∀ s : I, e s = edgeLine t a b s) (ξ : Path.Homotopic.Quotient base (vertex t a)) :
    lifted k _ (ξ.trans (Path.Homotopic.Quotient.mk e)) =
      lifted k _ ξ + ((height k t b : ℝ) - height k t a) := by
  rw [lifted, map_trans', IsCoveringMap.monodromy_trans_apply]
  change ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath (e.map (toCircle k).continuous) _ _ 1 : ℝ)
    = _
  have h : (⟨fun s : I => lifted k _ ξ + (s : ℝ) * ((height k t b : ℝ) - height k t a),
      by fun_prop⟩ : C(I, ℝ)) = (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
        (e.map (toCircle k).continuous) (lifted k _ ξ)
        ((e.map (toCircle k).continuous).source.trans (coe_lifted k _ ξ).symm) := by
    refine ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_liftPath_iff' _).2 ⟨funext fun s => ?_, ?_⟩
    · show ((lifted k _ ξ + _ : ℝ) : AddCircle (1 : ℝ)) = toCircle k (e s)
      rw [AddCircle.coe_add, coe_lifted, toCircle_vertex, ← AddCircle.coe_add, he]
      show _ = ((dev k t _ : ℝ) : AddCircle (1 : ℝ))
      congr 1
      simp [dev, Pi.single_apply, add_mul, Finset.sum_add_distrib]
      ring
    · show lifted k _ ξ + ((0 : I) : ℝ) * _ = _
      simp
  refine (DFunLike.congr_fun h 1).symm.trans ?_
  show lifted k _ ξ + ((1 : I) : ℝ) * _ = _
  simp

/-- The translation `x ↦ x + c`. -/
def translation (c : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem translation_add (c d : ℂ) : translation (c + d) = translation c * translation d :=
  Subtype.ext (by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [translation, Matrix.mul_apply, Fin.sum_univ_two, add_comm])

theorem translation_zero : translation 0 = 1 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [translation])

/-- The frame of the slope `r`. -/
def frame (r : ℝ) (p : Space) (ξ : Path.Homotopic.Quotient base p) : G₂ :=
  QuotientGroup.mk (translation ((lifted false p ξ + r * lifted true p ξ : ℝ) : ℂ))

theorem frame_add (r : ℝ) (p : Space) (ℓ : Path.Homotopic.Quotient base base)
    (ξ : Path.Homotopic.Quotient base p) :
    frame r p (ℓ.trans ξ) = frame r base ℓ * frame r p ξ := by
  rw [frame, frame, frame, lifted_trans_loop, lifted_trans_loop, ← QuotientGroup.mk_mul,
    ← translation_add]
  push_cast
  ring_nf

theorem frame_refl (r : ℝ) : frame r base (Path.Homotopic.Quotient.refl base) = 1 := by
  rw [frame, lifted_refl, lifted_refl]
  simp [translation_zero]

/-- The representation of the slope `r`. -/
def rho (r : ℝ) : FundamentalGroup Space base →* G₂ where
  toFun ℓ := (frame r base (FundamentalGroup.toPath ℓ))⁻¹
  map_one' := by
    show (frame r base (Path.Homotopic.Quotient.refl base))⁻¹ = 1
    rw [frame_refl, inv_one]
  map_mul' ℓ ℓ' := by
    show (frame r base ((FundamentalGroup.toPath ℓ').trans (FundamentalGroup.toPath ℓ)))⁻¹ = _
    rw [frame_add, mul_inv_rev]

/-- The cocycle of the slope `r`. -/
def cocycle (r : ℝ) (t : Fin 6) (a b : Fin 4) : G₂ :=
  QuotientGroup.mk (translation ((((height false t b : ℝ) - height false t a) +
    r * ((height true t b : ℝ) - height true t a) : ℝ) : ℂ))

theorem frame_trans_loop (r : ℝ) (p : Space) (ℓ : Path.Homotopic.Quotient base base)
    (ξ : Path.Homotopic.Quotient base p) :
    frame r p (ℓ.trans ξ) = (rho r (FundamentalGroup.fromPath ℓ))⁻¹ * frame r p ξ := by
  show _ = ((frame r base ℓ)⁻¹)⁻¹ * _
  rw [inv_inv, frame_add]

theorem frame_trans_edge (r : ℝ) (t : Fin 6) (a b : Fin 4) (e : Path (vertex t a) (vertex t b))
    (he : ∀ s : I, e s = edgeLine t a b s) (ξ : Path.Homotopic.Quotient base (vertex t a)) :
    frame r _ (ξ.trans (Path.Homotopic.Quotient.mk e)) = frame r _ ξ * cocycle r t a b := by
  rw [frame, frame, cocycle, lifted_trans_edge _ _ _ _ _ he, lifted_trans_edge _ _ _ _ _ he,
    ← QuotientGroup.mk_mul, ← translation_add]
  push_cast
  ring_nf

/-- Non-zero translations are conjugate. -/
theorem isConj_translation {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    IsConj (QuotientGroup.mk (translation c) : G₂) (QuotientGroup.mk (translation d)) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (d / c) two_pos
  have ha0 : a ≠ 0 := by rintro rfl; simp [hc, hd, eq_comm] at ha
  let D : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, ha0]⟩
  have h : D * translation c = translation d * D := Subtype.ext (by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [D, translation, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp at ha ⊢
    linear_combination ha)
  refine isConj_iff.2 ⟨QuotientGroup.mk D, ?_⟩
  rw [← QuotientGroup.mk_mul, h, QuotientGroup.mk_mul, mul_inv_cancel_right]

theorem exists_int (k : Bool) (ℓ : Path.Homotopic.Quotient base base) :
    ∃ n : ℤ, lifted k base ℓ = n := by
  have h : ((lifted k base ℓ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [coe_lifted, base, toCircle_vertex, height_base]; simp
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h
  exact ⟨n, by simpa using hn.symm⟩

theorem eq_zero_of_irrational {r : ℝ} (hr : Irrational r) {m n : ℤ} (h : (m : ℝ) + r * n = 0) :
    m = 0 ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn
    exact (hr.mul_intCast hn).ne_int (-m) (by push_cast; linarith)
  subst hn
  exact ⟨by simpa using h, rfl⟩

/-- On every loop the values at `√2` and `√3` are conjugate. -/
theorem isConj_rho (ℓ : FundamentalGroup Space base) :
    IsConj (rho (√2) ℓ)⁻¹ (rho (√3) ℓ)⁻¹ := by
  show IsConj ((frame _ base _)⁻¹)⁻¹ ((frame _ base _)⁻¹)⁻¹
  rw [inv_inv, inv_inv, frame, frame]
  obtain ⟨m, hm⟩ := exists_int false (FundamentalGroup.toPath ℓ)
  obtain ⟨n, hn⟩ := exists_int true (FundamentalGroup.toPath ℓ)
  rw [hm, hn]
  by_cases h : m = 0 ∧ n = 0
  · simp only [h.1, h.2, Int.cast_zero, mul_zero]; exact IsConj.refl _
  · refine isConj_translation ?_ ?_ <;> rw [Complex.ofReal_ne_zero]
    · exact fun e => h (eq_zero_of_irrational irrational_sqrt_two e)
    · exact fun e => h (eq_zero_of_irrational Nat.prime_three.irrational_sqrt (by exact_mod_cast e))

/-- No one element conjugates the values at `√2` to those at `√3` on the loops of two edges. -/
theorem not_exists_conj :
    ¬ ∃ g : G₂, cocycle (√3) 3 0 1 = g * cocycle (√2) 3 0 1 * g⁻¹ ∧
      cocycle (√3) 0 0 1 = g * cocycle (√2) 0 0 1 * g⁻¹ := by
  rintro ⟨g, h1, h2⟩
  obtain ⟨G, rfl⟩ := QuotientGroup.mk_surjective g
  have e : ∀ x y : ℂ, (QuotientGroup.mk (translation y) : G₂) =
      QuotientGroup.mk G * QuotientGroup.mk (translation x) * (QuotientGroup.mk G)⁻¹ →
      ∃ ε : ℂ, ε ^ 2 = 1 ∧ G.1 0 0 = ε * (G.1 0 0 + y * G.1 1 0) ∧
        G.1 0 0 * x + G.1 0 1 = ε * (G.1 0 1 + y * G.1 1 1) ∧
        G.1 1 0 = ε * G.1 1 0 ∧ G.1 1 0 * x + G.1 1 1 = ε * G.1 1 1 := by
    intro x y h
    rw [eq_mul_inv_iff_mul_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      QuotientGroup.eq] at h
    obtain ⟨ε, hε, hε'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    have h' : (G * translation x).1 = (translation y * G).1 * Matrix.scalar (Fin 2) ε := by
      rw [hε', ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    have f : ∀ i j, (G.1 * (translation x).1) i j =
        ((translation y).1 * G.1 * Matrix.scalar (Fin 2) ε) i j := fun i j => by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, h']
    refine ⟨ε, by simpa using hε, ?_, ?_, ?_, ?_⟩
    · simpa [translation, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm] using f 0 0
    · simpa [translation, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm] using f 0 1
    · simpa [translation, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm] using f 1 0
    · simpa [translation, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        mul_comm] using f 1 1
  obtain ⟨q1, q2, q3, q4⟩ : height false 3 1 - height false 3 0 = 1 ∧
      height true 3 1 - height true 3 0 = 0 ∧ height false 0 1 - height false 0 0 = 0 ∧
      height true 0 1 - height true 0 0 = 1 := by decide
  simp only [cocycle, ← Int.cast_sub, q1, q2, q3, q4, Int.cast_one, Int.cast_zero, mul_zero,
    add_zero, mul_one, zero_add, Complex.ofReal_one] at h1 h2
  obtain ⟨ε, hε, a1, b1, c1, d1⟩ := e 1 1 h1
  obtain ⟨δ, -, a2, b2, -, -⟩ := e _ _ h2
  simp only [mul_one, one_mul] at a1 b1 d1
  have hdet := G.2
  rw [Matrix.det_fin_two] at hdet
  have hc : G.1 1 0 = 0 := by
    rcases sq_eq_one_iff.1 hε with rfl | rfl
    · linear_combination d1
    · linear_combination c1 / 2
  rw [hc, mul_zero, sub_zero] at hdet
  rw [hc, add_zero] at a1
  rw [hc, mul_zero, add_zero] at a2
  have ha : G.1 0 0 ≠ 0 := fun h => by simp [h] at hdet
  have hd : G.1 1 1 ≠ 0 := fun h => by simp [h] at hdet
  obtain rfl : ε = 1 := (mul_eq_right₀ ha).1 a1.symm
  obtain rfl : δ = 1 := (mul_eq_right₀ ha).1 a2.symm
  have h3 : G.1 1 1 * (√2 : ℝ) = G.1 1 1 * (√3 : ℝ) := by
    linear_combination b2 - (√2 : ℝ) * b1
  have h4 := congrArg (fun x : ℝ => x ^ 2) (Complex.ofReal_inj.1 (mul_left_cancel₀ hd h3))
  norm_num at h4

end SpineCalculus.PointwiseConjugate
