import Canon.Other.Proofs.FiniteType.Wheeling.ColouredLegs
import Canon.Other.Proofs.FiniteType.Wheeling.WheelsElement
import Canon.Other.Proofs.Lemmas.FiniteType.Strut.Powers

/-!
# The evaluation of the exponential of a strut

Evaluating `y` in the exponential of the strut between `x` and `y` gives the wheels element in
the colour `x`, degree by degree.
-/

noncomputable section

namespace Canon.FiniteType

open JacobiDiagram Finset

set_option synthInstance.maxSize 512

variable {R : Type*} [CommRing R] {C C' : Type*}

namespace OpenJacobiSpace

/-- Recolouring respects the disjoint union. -/
theorem mapColour_mul_strands (g : C → C') (a b : StarredSpace R (Skeleton.strands 0) C) :
    (mapColour R g (a * b) : StarredSpace R (Skeleton.strands 0) C') =
      (mapColour R g a : StarredSpace R (Skeleton.strands 0) C') * mapColour R g b := by
  let L : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C' :=
    mapColour R g
  refine LinearMap.congr_fun₂ (f := (LinearMap.mul R _).compr₂ L)
    (g := (LinearMap.mul R _).compl₁₂ L L)
    (JacobiModule.linearMap_ext fun D hD ↦ JacobiModule.linearMap_ext fun D' hD' ↦ ?_) a b
  have hl : ∀ (E : JacobiDiagram (Skeleton.strands 0) C) (hE : E.HasNoClosedComponent),
      L (JacobiModule.mk E hE) = JacobiModule.mk (E.recolour (g ∘ E.colour)) hE :=
    mapColour_mk R g
  have hc : g ∘ (D.stack D').colour = Fin.append (g ∘ D.colour) (g ∘ D'.colour) := by
    funext j
    change Fin (D.numLegs + D'.numLegs) at j
    induction j using Fin.addCases with
    | left j =>
      exact (congrArg g (Fin.append_left D.colour D'.colour j)).trans
        (Fin.append_left (g ∘ D.colour) (g ∘ D'.colour) j).symm
    | right j =>
      exact (congrArg g (Fin.append_right D.colour D'.colour j)).trans
        (Fin.append_right (g ∘ D.colour) (g ∘ D'.colour) j).symm
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    JacobiSpace.mk_mul_mk, hl, hc, recolour_stack]
  exact (JacobiSpace.mk_mul_mk _ _).symm

/-- Recolouring keeps the unit. -/
theorem mapColour_one_strands (g : C → C') :
    (mapColour R g (1 : StarredSpace R (Skeleton.strands 0) C) :
      StarredSpace R (Skeleton.strands 0) C') = 1 :=
  (mapColour_mk R g (bare 0 C) JacobiSpace.hasNoClosedComponent_bare).trans
    (JacobiModule.mk_eq_of_iso (D := (bare 0 C).mapColour g) _ _
      { vertexEquiv := Equiv.refl _, rotation := fun _ ↦ 0, numPoints_eq := rfl,
        pointPerm := fun _ ↦ 1, isRenumbering := Skeleton.isRenumbering_one _,
        legEquiv := Equiv.refl _, colour_comp := fun j ↦ j.elim0,
        mate_comm := by rintro (⟨w, _⟩ | ⟨_, p⟩ | j) <;> exact Fin.elim0 ‹_› })

end OpenJacobiSpace

variable (R) (x y : C)

/-- The strut from `x` to `y`, as a class. -/
def strutClass : StarredSpace R (Skeleton.strands 0) C :=
  JacobiModule.mk (struts x y 1) (hasNoClosedComponent_struts x y 1)

variable {R x y}

/-- No struts give the unit. -/
theorem mk_struts_zero :
    (JacobiModule.mk (struts x y 0) (hasNoClosedComponent_struts x y 0) :
      StarredSpace R (Skeleton.strands 0) C) = 1 :=
  JacobiModule.mk_eq_of_iso _ _
    { vertexEquiv := Equiv.refl _, rotation := fun _ ↦ 0, numPoints_eq := rfl,
      pointPerm := fun _ ↦ 1, isRenumbering := Skeleton.isRenumbering_one _,
      legEquiv := Equiv.refl _, colour_comp := fun j ↦ j.elim0,
      mate_comm := by rintro (⟨w, _⟩ | ⟨_, p⟩ | j) <;> exact Fin.elim0 ‹_› }

/-- The ends of `a` struts and `b` struts, among those of `a + b`. -/
theorem mk_struts_mul (a b : ℕ) :
    (JacobiModule.mk (struts x y a) (hasNoClosedComponent_struts x y a) :
        StarredSpace R (Skeleton.strands 0) C) *
      JacobiModule.mk (struts x y b) (hasNoClosedComponent_struts x y b) =
      JacobiModule.mk (struts x y (a + b)) (hasNoClosedComponent_struts x y (a + b)) := by
  rw [JacobiSpace.mk_mul_mk]
  let π : (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b) ≃ Fin (a + b) ⊕ Fin (a + b) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  let τ : Fin ((a + a) + (b + b)) ≃ Fin ((a + b) + (a + b)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      (π.trans finSumFinEquiv))
  have hτ : ∀ z, τ (finSumFinEquiv (Sum.map finSumFinEquiv finSumFinEquiv z)) =
      finSumFinEquiv (π z) := fun z ↦ by rcases z with z | z <;> simp [τ]
  have hcol : ∀ (k : ℕ) (z : Fin k ⊕ Fin k), (struts x y k).colour (finSumFinEquiv z) =
      Sum.elim (fun _ ↦ x) (fun _ ↦ y) z := fun k z ↦ by
    rcases z with i | i
    · exact colour_struts_castAdd i
    · exact colour_struts_natAdd i
  refine JacobiModule.mk_eq_of_iso _ _ (Iso.ofParamRotate (D := (struts x y a).stack (struts x y b))
    (D' := struts x y (a + b)) (Equiv.refl _) (fun _ ↦ 0)
    (funext fun c ↦ c.elim (fun i ↦ i.elim0) fun i ↦ i.elim0) τ ?_
    (Sum.map Sum.swap Sum.swap) (fun z ↦ stackEnd _ _ (z.map (strutsEnd a) (strutsEnd b))) ?_
    (fun z ↦ strutsEnd (a + b) (π z)) ?_ ?_ ?_)
  · intro j
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := a + a) (n := b + b)).surjective j
    obtain ⟨z, rfl⟩ :=
      (Equiv.sumCongr (finSumFinEquiv (m := a) (n := a))
        (finSumFinEquiv (m := b) (n := b))).surjective z
    refine ((congrArg (struts x y (a + b)).colour (hτ z)).trans (hcol _ (π z))).trans ?_
    rcases z with z | z
    · refine Eq.trans ?_ ((Fin.append_left (struts x y a).colour (struts x y b).colour _).trans
        (hcol a z)).symm
      rcases z with i | i <;> rfl
    · refine Eq.trans ?_ ((Fin.append_right (struts x y a).colour (struts x y b).colour _).trans
        (hcol b z)).symm
      rcases z with i | i <;> rfl
  · intro e
    obtain ⟨z, rfl⟩ := (stackEnd_bijective _ _).2 e
    rcases z with z | z
    · obtain ⟨i, rfl⟩ := (strutsEnd_bijective a).2 z
      exact ⟨.inl i, rfl⟩
    · obtain ⟨i, rfl⟩ := (strutsEnd_bijective b).2 z
      exact ⟨.inr i, rfl⟩
  · intro e
    refine (JacobiDiagram.mate_stack _ _ _).trans (congrArg (stackEnd _ _) ?_)
    rcases e with e | e
    · exact congrArg Sum.inl (mate_struts e)
    · exact congrArg Sum.inr (mate_struts e)
  · intro e
    refine (mate_struts (π e)).trans (congrArg (strutsEnd (a + b)) ?_)
    rcases e with (i | i) | (i | i) <;> rfl
  · intro e
    refine Eq.trans ?_
      (congrArg (fun j : Fin ((a + b) + (a + b)) ↦ (legEnd j : (struts x y (a + b)).Ends)) (hτ e))
    rcases e with i | i <;> rfl

/-- The class of `k` struts is the `k`-th power of the strut. -/
theorem mk_struts (k : ℕ) :
    (JacobiModule.mk (struts x y k) (hasNoClosedComponent_struts x y k) :
      StarredSpace R (Skeleton.strands 0) C) = strutClass R x y ^ k := by
  induction k with
  | zero => rw [pow_zero, mk_struts_zero]
  | succ k ih => rw [pow_succ, ← ih, strutClass, mk_struts_mul]

variable [Algebra ℚ R]

/-- The divided powers of a strut. -/
def strutTerm (x y : C) (k : ℕ) : StarredSpace R (Skeleton.strands 0) C :=
  algebraMap ℚ R (1 / (k.factorial : ℚ)) • strutClass R x y ^ k

/-- The divided power of order zero of a strut is the unit. -/
theorem strutTerm_zero : (strutTerm x y 0 : StarredSpace R (Skeleton.strands 0) C) = 1 := by
  simp [strutTerm]

variable [DecidableEq C]

/-- A wheel with `n` legs, as an operator on `y`, turns `k` struts, divided by `k!`, into the
wheel in the colour `x` beside `k - n` struts, divided by `(k - n)!`. -/
theorem diagrammaticOperator_strutTerm (hxy : x ≠ y) (n k : ℕ) :
    (diagrammaticOperator R (wheel n) y (strutTerm x y k) :
        StarredSpace R (Skeleton.strands 0) C) =
      if n ≤ k then
        (OpenJacobiSpace.mapColour R (fun _ : Unit ↦ x)
            (JacobiModule.mk (wheel n) (hasNoClosedComponent_wheel n)) :
          StarredSpace R (Skeleton.strands 0) C) * strutTerm x y (k - n)
      else 0 := by
  have h : (diagrammaticOperator R (wheel n) y (strutTerm x y k) :
      StarredSpace R (Skeleton.strands 0) C) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • ((k.descFactorial n : R) •
        ((OpenJacobiSpace.mapColour R (fun _ : Unit ↦ x)
            (JacobiModule.mk (wheel n) (hasNoClosedComponent_wheel n)) :
          StarredSpace R (Skeleton.strands 0) C) * strutClass R x y ^ (k - n))) := by
    rw [strutTerm, ← mk_struts, ← mk_struts, OpenJacobiSpace.mapColour_mk]
    exact (map_smul (diagrammaticOperator R (wheel n) y) _
      (JacobiModule.mk (struts x y k) (hasNoClosedComponent_struts x y k))).trans
      (congrArg _ (diagrammaticOperator_struts hxy (hasNoClosedComponent_wheel n) k))
  rw [h]
  split_ifs with hn
  · rw [strutTerm, mul_smul_comm, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
    congr 2
    have hd := Nat.factorial_mul_descFactorial hn
    rw [← hd]
    push_cast
    have := Nat.factorial_ne_zero (k - n)
    have := (Nat.descFactorial_pos.2 hn).ne'
    field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (not_le.1 hn)]
    simp

omit [Algebra ℚ R] in
open OpenJacobiSpace in
/-- A strut with an end of colour `y` dies when `y` is killed. -/
theorem killColour_strutClass :
    (killColour y (strutClass R x y) : StarredSpace R (Skeleton.strands 0) C) = 0 :=
  killColour_mk_of_leg (D := struts x y 1) (hasNoClosedComponent_struts x y 1)
    (j := ((0 : Fin 1).natAdd 1 : Fin (1 + 1))) (colour_struts_natAdd _)

open OpenJacobiSpace in
/-- A positive power of the strut dies when `y` is killed. -/
theorem killColour_strutTerm {k : ℕ} (hk : k ≠ 0) :
    (killColour y (strutTerm x y k) : StarredSpace R (Skeleton.strands 0) C) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  let K : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    killColour y
  show K (strutTerm x y (m + 1)) = 0
  rw [strutTerm, map_smul, pow_succ,
    show K (strutClass R x y ^ m * strutClass R x y) =
      K (strutClass R x y ^ m) * K (strutClass R x y) from legScale_mul _ _,
    show K (strutClass R x y) = 0 from killColour_strutClass, mul_zero, smul_zero]

omit [DecidableEq C] in
/-- The `k`-th power of a strut has fewer than `2 k + 1` legs. -/
theorem strutTerm_mem_legsBelow (k : ℕ) :
    (strutTerm x y k : OpenJacobiSpace R C) ∈ legsBelow R C (2 * k + 1) := by
  refine Submodule.smul_mem _ _ ?_
  rw [← mk_struts]
  exact mk_mem_legsBelow _ (show k + k < 2 * k + 1 by omega)

/-- The exponent of the wheeling map commutes with a factor in the colours other than `y`. -/
theorem wheelsLogOperator_mapColour_mul {g : C' → C} (hg : ∀ c, g c ≠ y)
    (a : StarredSpace R (Skeleton.strands 0) C') (v : StarredSpace R (Skeleton.strands 0) C) :
    (wheelsLogOperator R y
        ((OpenJacobiSpace.mapColour R g a : StarredSpace R (Skeleton.strands 0) C) * v) :
      StarredSpace R (Skeleton.strands 0) C) =
      (OpenJacobiSpace.mapColour R g a : StarredSpace R (Skeleton.strands 0) C) *
        wheelsLogOperator R y v := by
  let G : StarredSpace R (Skeleton.strands 0) C' →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    OpenJacobiSpace.mapColour R g
  let L : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    wheelsLogOperator R y
  refine LinearMap.congr_fun (f := L ∘ₗ (LinearMap.mulRight R v ∘ₗ G))
    (g := LinearMap.mulRight R (L v) ∘ₗ G) (JacobiModule.linearMap_ext fun D hD ↦ ?_) a
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [show G (JacobiModule.mk D hD) = JacobiModule.mk (D.mapColour g) hD from
    OpenJacobiSpace.mapColour_mk R g D hD]
  exact (map_wheelsLogOperator (T := (LinearMap.mulLeft R
    (JacobiModule.mk (D.mapColour g) hD : StarredSpace R (Skeleton.strands 0) C) :
      OpenJacobiSpace R C →ₗ[R] OpenJacobiSpace R C))
    (fun _ w ↦ (diagrammaticOperator_mk_mul (E := D.mapColour g) hD
        (fun j ↦ hg (D.colour j)) w).symm) v).symm

variable (x) in
/-- The part of degree `p` of a series in one colour, in the colour `x`. -/
def colouredPart (p : ℕ) (f : OpenJacobiSeries R Unit) : StarredSpace R (Skeleton.strands 0) C :=
  OpenJacobiSpace.mapColour R (fun _ : Unit ↦ x) (GradedCompletion.component p f)

omit [DecidableEq C] [Algebra ℚ R] in
/-- The coloured parts of a product are the convolution of the coloured parts. -/
theorem colouredPart_mul (p : ℕ) (f g : OpenJacobiSeries R Unit) :
    colouredPart x p (f * g) =
      ∑ q ∈ antidiagonal p, colouredPart x q.1 f * colouredPart x q.2 g := by
  simp only [colouredPart, GradedCompletion.component_mul]
  exact (map_sum _ _ _).trans
    (Finset.sum_congr rfl fun q _ ↦ OpenJacobiSpace.mapColour_mul_strands _ _ _)

/-- The exponent of the wheeling map on a divided power of the strut, by degrees. -/
theorem wheelsLogOperator_strutTerm (hxy : x ≠ y) (k : ℕ) :
    (wheelsLogOperator R y (strutTerm x y k) : StarredSpace R (Skeleton.strands 0) C) =
      ∑ n ∈ range (k + 1), colouredPart x n (wheelsLogSeries R) * strutTerm x y (k - n) := by
  refine (wheelsLogOperator_eq_sum (strutTerm_mem_legsBelow k)).trans ?_
  refine (Finset.sum_congr rfl fun n _ ↦ congrArg (algebraMap ℚ R (modifiedBernoulli n) • ·)
    (diagrammaticOperator_strutTerm hxy n k)).trans ?_
  refine ((Finset.sum_subset (range_subset_range.2 (by omega)) fun n _ hn ↦ ?_).symm).trans
    (Finset.sum_congr rfl fun n hn ↦ ?_)
  · rw [if_neg fun h ↦ hn (mem_range.2 (by omega))]
    exact smul_zero _
  · rw [if_pos (Nat.lt_succ_iff.1 (mem_range.1 hn)), colouredPart, wheelsLogSeries,
      GradedCompletion.component_mk]
    exact (smul_mul_assoc _ _ _).symm.trans (congrArg (· * _) (map_smul _ _ _).symm)

/-- The powers of the exponent of the wheeling map on a divided power of the strut, by degrees. -/
theorem wheelsLogOperator_pow_strutTerm (hxy : x ≠ y) (j k : ℕ) :
    ((wheelsLogOperator R y ^ j) (strutTerm x y k) : StarredSpace R (Skeleton.strands 0) C) =
      ∑ p ∈ range (k + 1), colouredPart x p (wheelsLogSeries R ^ j) * strutTerm x y (k - p) := by
  induction j with
  | zero =>
    rw [Finset.sum_eq_single 0 (fun p _ hp ↦ ?_) (by simp)]
    · simp only [pow_zero, colouredPart, GradedCompletion.component_one, Nat.sub_zero]
      rw [Module.End.one_apply]
      erw [OpenJacobiSpace.mapColour_one_strands, one_mul]
    · simp [colouredPart, GradedCompletion.component_one, hp]
  | succ j ih =>
    rw [pow_succ' (wheelsLogOperator R y), Module.End.mul_apply]
    let L : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
      wheelsLogOperator R y
    refine (congrArg L ih).trans ?_
    have hp : ∀ p, L (colouredPart x p (wheelsLogSeries R ^ j) * strutTerm x y (k - p)) =
        colouredPart x p (wheelsLogSeries R ^ j) * ∑ n ∈ range (k - p + 1),
          colouredPart x n (wheelsLogSeries R) * strutTerm x y (k - p - n) := fun p ↦
      (wheelsLogOperator_mapColour_mul (fun _ : Unit ↦ hxy) _ _).trans
        (congrArg (_ * ·) (wheelsLogOperator_strutTerm hxy (k - p)))
    rw [map_sum, Finset.sum_congr rfl fun p _ ↦ hp p]
    simp only [Finset.mul_sum, pow_succ, colouredPart_mul, Finset.sum_mul, ← mul_assoc]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun q _ ↦ ⟨q.1 + q.2, (q.1, q.2)⟩) (fun q _ ↦ ⟨q.2.1, q.2.2⟩)
      (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · simp only [mem_sigma, mem_range, mem_antidiagonal] at hq ⊢
      exact ⟨by omega, trivial⟩
    · simp only [mem_sigma, mem_range, mem_antidiagonal] at hq ⊢
      omega
    · obtain ⟨p, a, b⟩ := q
      simp only [mem_sigma, mem_antidiagonal] at hq
      obtain rfl : a + b = p := hq.2
      rfl
    · rw [Nat.sub_sub]

/-- Evaluating `y` in a divided power of the strut from `x` to `y` gives the part of that degree
of the wheels element, in the colour `x`. -/
theorem evalColour_strutTerm (hxy : x ≠ y) (k : ℕ) :
    (OpenJacobiSpace.evalColour y (strutTerm x y k) : StarredSpace R (Skeleton.strands 0) C) =
      colouredPart x k (wheelsElement R) := by
  let K : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    OpenJacobiSpace.killColour y
  let E : StarredSpace R (Skeleton.strands 0) C →ₗ[R] StarredSpace R (Skeleton.strands 0) C :=
    OpenJacobiSpace.evalColour y
  have hfree : ∀ (p : ℕ) (f : OpenJacobiSeries R Unit), K (colouredPart x p f) =
      colouredPart x p f := fun p f ↦ by
    refine LinearMap.congr_fun (f := OpenJacobiSpace.killColour y ∘ₗ
      OpenJacobiSpace.mapColour R (fun _ : Unit ↦ x))
      (g := OpenJacobiSpace.mapColour R (fun _ : Unit ↦ x))
      (JacobiModule.linearMap_ext fun D hD ↦ ?_) (GradedCompletion.component p f)
    rw [LinearMap.comp_apply, OpenJacobiSpace.mapColour_mk]
    exact OpenJacobiSpace.killColour_mk_of_free (D := D.mapColour fun _ ↦ x) hD fun _ ↦ hxy
  show E (strutTerm x y k) = _
  have hW : E (strutTerm x y k) = K (∑ j ∈ range (2 * k + 1),
      algebraMap ℚ R (1 / (j.factorial : ℚ)) •
        ∑ p ∈ range (k + 1), colouredPart x p (wheelsLogSeries R ^ j) * strutTerm x y (k - p)) :=
    (congrArg K (wheelingMap_eq_sum (strutTerm_mem_legsBelow k))).trans
      (congrArg K (Finset.sum_congr rfl fun j _ ↦
        congrArg _ (wheelsLogOperator_pow_strutTerm hxy j k)))
  rw [hW, map_sum]
  have hj : ∀ j, K (algebraMap ℚ R (1 / (j.factorial : ℚ)) •
      ∑ p ∈ range (k + 1), colouredPart x p (wheelsLogSeries R ^ j) * strutTerm x y (k - p)) =
      algebraMap ℚ R (1 / (j.factorial : ℚ)) • colouredPart x k (wheelsLogSeries R ^ j) := by
    intro j
    rw [map_smul, map_sum, Finset.sum_eq_single k (fun p hp hpk ↦ ?_) (by simp)]
    · rw [Nat.sub_self, strutTerm_zero, mul_one, hfree]
    · rw [show K (colouredPart x p (wheelsLogSeries R ^ j) * strutTerm x y (k - p)) =
          K (colouredPart x p (wheelsLogSeries R ^ j)) * K (strutTerm x y (k - p)) from
          OpenJacobiSpace.legScale_mul _ _,
        show K (strutTerm x y (k - p)) = 0 from killColour_strutTerm
          (by have := mem_range.1 hp; omega), mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j]
  refine ((Finset.sum_subset (range_subset_range.2 (show k + 1 ≤ 2 * k + 1 by omega))
    fun j _ hjk ↦ ?_).symm).trans ?_
  · rw [colouredPart, GradedCompletion.pow_mem_degreeGE (component_zero_wheelsLogSeries R) j k
      (by simp at hjk; omega), map_zero]
    exact smul_zero _
  · rw [colouredPart, wheelsElement, GradedCompletion.exp, GradedCompletion.component_evalSeries]
    refine ((map_sum (OpenJacobiSpace.mapColour R (fun _ : Unit ↦ x)) _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ ?_)).symm
    rw [PowerSeries.coeff_exp]
    exact map_smul _ _ _

end Canon.FiniteType
