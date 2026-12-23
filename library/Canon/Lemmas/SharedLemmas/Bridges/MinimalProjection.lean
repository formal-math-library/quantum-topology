import Canon.Lemmas.PlanarAlgebra.Embedding.ShadedPositive
import Mathlib.Algebra.DualNumber

/-!
# Minimal projections of planar algebras and of star algebras

The official `ShadedPlanar.Operations.IsMinimalProjection` speaks of the spaces `P (s, n)` of a
planar algebra: a non-zero projection is minimal when no projection lies strictly below it. The
proof of the embedding theorem uses `PlanarEmbedding.IsMinimalProj`, which speaks of any complex
star algebra: a non-zero projection `p` is minimal when every `p * x * p` is a multiple of `p`.

Every space `P (s, n)` of a planar star algebra whose loops have a value is such a star algebra,
`SharedLemmas.StringAlgebra`. There the second condition implies the first, and for a subfactor planar
algebra the two are equivalent, on all spaces. In a planar star algebra without positivity they
differ, even if its spaces are finite-dimensional; an example is given.
-/

namespace SharedLemmas

open ShadedPlanar PlanarEmbedding

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ} {s : Bool} {n : ℕ}

/-- The space `P (s, n)` of a planar star algebra as a type of its own, which carries the product,
the unit and the involution of the planar algebra. -/
def StringAlgebra (_ : IsPlanarStarAlgebra O) (_ : HasLoopValue O (δ : ℂ)) (s : Bool) (n : ℕ) :
    Type u :=
  P (s, n)

/-- The product of a planar star algebra is composition in its calculus. -/
theorem towerSingle_mul_eq_act (h : IsPlanarStarAlgebra O) (hl : HasLoopValue O (δ : ℂ))
    (a b : P (s, n)) :
    towerSingle (O.mul a b) = (starCalculus h hl).act n n
      (towerSingle (c := (s, n)) a) (towerSingle (c := (s, n)) b) := by
  unfold Operations.mul
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra, SliceCalculus.act_apply,
    (starCalculus h hl).ins_zero_comm (towerSingle_mem (c := (s, n)) a)
      (towerSingle_mem (c := (s, n)) b) ⟨n, two_mul n⟩]
  simp only [Picture.mul, towerWord, List.foldl_cons, foldl_maxes, towerStep, cond_false,
    cond_true]
  rw [towerIns_unit]
  rfl

namespace StringAlgebra

variable {h : IsPlanarStarAlgebra O} {hl : HasLoopValue O (δ : ℂ)}

instance : AddCommGroup (StringAlgebra h hl s n) := inferInstanceAs (AddCommGroup (P (s, n)))

instance : Module ℂ (StringAlgebra h hl s n) := inferInstanceAs (Module ℂ (P (s, n)))

variable (h hl) in
/-- An element of `P (s, n)`, read in the algebra. -/
def of : P (s, n) ≃ₗ[ℂ] StringAlgebra h hl s n := LinearEquiv.refl ℂ (P (s, n))

instance : Mul (StringAlgebra h hl s n) :=
  ⟨fun a b => of h hl (O.mul ((of h hl).symm a) ((of h hl).symm b))⟩

instance : One (StringAlgebra h hl s n) := ⟨of h hl (O.unit s n)⟩

instance : Star (StringAlgebra h hl s n) := ⟨fun a => of h hl (O.star ((of h hl).symm a))⟩

/-- The algebra multiplies as the planar algebra does. -/
theorem of_mul (a b : P (s, n)) : of h hl (O.mul a b) = of h hl a * of h hl b := rfl

/-- The involution of the algebra is that of the planar algebra. -/
theorem of_star (a : P (s, n)) : of h hl (O.star a) = star (of h hl a) := rfl

/-- The box of an element in the calculus of the planar algebra. -/
noncomputable def box : StringAlgebra h hl s n →ₗ[ℂ] Tower P s :=
  (towerSingle (c := (s, n))).comp (of h hl).symm.toLinearMap

/-- An element is determined by its box. -/
theorem ext_box {a b : StringAlgebra h hl s n} (e : box a = box b) : a = b :=
  towerSingle_injective (c := (s, n)) e

/-- The box of an element has `n + n` points. -/
theorem box_mem (a : StringAlgebra h hl s n) : box a ∈ (starCalculus h hl).gr s (n + n) := by
  rw [← two_mul]
  exact towerSingle_mem (c := (s, n)) _

/-- The product is composition of boxes. -/
@[simp] theorem box_mul (a b : StringAlgebra h hl s n) :
    box (a * b) = (starCalculus h hl).act n n (box a) (box b) :=
  towerSingle_mul_eq_act h hl _ _

/-- The unit is nested cups. -/
@[simp] theorem box_one : box (1 : StringAlgebra h hl s n) = (starCalculus h hl).idn s n := by
  show towerSingle (O.unit s n) = _
  rw [Operations.unit, single_act_eq_towerWord h.toIsPlanarAlgebra]
  exact foldl_mins h.toIsPlanarAlgebra _ n

/-- The involution reflects boxes. -/
@[simp] theorem box_star (a : StringAlgebra h hl s n) :
    box (star a) = (starCalculus h hl).adj (box a) :=
  (towerAdj_single h (c := (s, n)) _).symm

instance : Ring (StringAlgebra h hl s n) where
  mul_assoc a b c := ext_box (by
    simp [(starCalculus h hl).act_assoc (box_mem a) (box_mem b) (box_mem c)])
  one_mul a := ext_box (by simp [(starCalculus h hl).idn_act (box_mem a)])
  mul_one a := ext_box (by simp [(starCalculus h hl).act_idn (box_mem a) ⟨n, rfl⟩])
  left_distrib a b c := ext_box (by simp)
  right_distrib a b c := ext_box (by simp)
  zero_mul a := ext_box (by simp)
  mul_zero a := ext_box (by simp)
  __ := (inferInstance : AddCommGroup (StringAlgebra h hl s n))

instance : Algebra ℂ (StringAlgebra h hl s n) :=
  Algebra.ofModule (fun r a b => ext_box (by simp)) (fun r a b => ext_box (by simp))

instance : StarRing (StringAlgebra h hl s n) where
  star_involutive _ := ext_box (by simp [(starCalculus h hl).adj_adj])
  star_mul a b := ext_box (by simp [(starCalculus h hl).adj_act ⟨n, rfl⟩ (box_mem a) (box_mem b)])
  star_add a b := ext_box (by simp)

instance : StarModule ℂ (StringAlgebra h hl s n) where
  star_smul r a := ext_box (by simp)

end StringAlgebra

open StringAlgebra TrivSqZeroExt

/-- Projections of a planar star algebra are those of its star algebras. -/
theorem isProjection_iff_isStarProjection (h : IsPlanarStarAlgebra O)
    (hl : HasLoopValue O (δ : ℂ)) (p : P (s, n)) :
    O.IsProjection p ↔ IsStarProjection (of h hl p) := by
  rw [isStarProjection_iff', and_comm]
  exact Iff.rfl

/-- In every planar star algebra a projection `p` for which each `p * x * p` is a multiple of `p`
has no projection strictly below it. -/
theorem isMinimalProjection_of_isMinimalProj (h : IsPlanarStarAlgebra O)
    (hl : HasLoopValue O (δ : ℂ)) {p : P (s, n)} (hp : IsMinimalProj (of h hl p)) :
    O.IsMinimalProjection p := by
  refine ⟨(isProjection_iff_isStarProjection h hl p).2 hp.1, hp.ne_zero, fun q hq e => ?_⟩
  have hq' := (isProjection_iff_isStarProjection h hl q).1 hq
  have e' : of h hl p * of h hl q = of h hl q := e
  refine hp.eq_zero_or_eq hq'.isIdempotentElem e' ?_
  have := congrArg star e'
  rwa [star_mul, hq'.isSelfAdjoint.star_eq, hp.1.isSelfAdjoint.star_eq] at this

/-- **Minimal projections.** In a subfactor planar algebra the minimal projections of the spaces
`P (s, n)`, with either shading, are the minimal projections of the star algebras `P (s, n)`. -/
theorem isMinimalProjection_iff_isMinimalProj (h : IsSubfactor O δ) (p : P (s, n)) :
    O.IsMinimalProjection p ↔ IsMinimalProj (of h.toIsPlanarStarAlgebra h.loop p) := by
  let K := subfactorCalculus h
  have := h.finiteDimensional (s, n)
  have : FiniteDimensional ℂ (StringAlgebra h.toIsPlanarStarAlgebra h.loop s n) :=
    (of h.toIsPlanarStarAlgebra h.loop).finiteDimensional
  let τ : StringAlgebra h.toIsPlanarStarAlgebra h.loop s n →ₗ[ℂ] ℂ :=
    K.coeff ∘ₗ K.contract 0 n ∘ₗ box
  have hpos : IsPosTrace τ := by
    refine ⟨fun a b => ?_, fun a ha => ?_⟩
    · show K.coeff (K.contract 0 n (box (a * b))) = K.coeff (K.contract 0 n (box (b * a)))
      rw [box_mul, box_mul]
      exact congrArg K.coeff (K.contract_act_comm ⟨n, rfl⟩ (box_mem a) (box_mem b))
    · have e : τ (star a * a) = O.rightTrace (O.mul (O.star (c := (s, n)) a) a) :=
        (trace_eq h _).symm
      rw [e]
      cases s
      · exact h.positive n a ha
      · exact rightTrace_star_mul_pos_shaded h a ha
  refine ⟨fun hp => hpos.isMinimalProj_iff.2 ⟨(isProjection_iff_isStarProjection _ h.loop p).1 hp.1,
    hp.2.1, fun q hq e => hp.2.2 q ((isProjection_iff_isStarProjection _ h.loop q).2 hq) e⟩,
    isMinimalProjection_of_isMinimalProj _ h.loop⟩

/-- Conjugation of both coordinates of a dual number. -/
noncomputable def conjDual : DualNumber ℂ →+* DualNumber ℂ where
  toFun z := inl (starRingEnd ℂ z.fst) + inr (starRingEnd ℂ z.snd)
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

/-- The first coordinate of the conjugate. -/
@[simp] theorem fst_conjDual (z : DualNumber ℂ) : (conjDual z).fst = starRingEnd ℂ z.fst := by
  simp [conjDual]

/-- The second coordinate of the conjugate. -/
@[simp] theorem snd_conjDual (z : DualNumber ℂ) : (conjDual z).snd = starRingEnd ℂ z.snd := by
  simp [conjDual]

/-- One move of an isotopy only changes the order of the discs. -/
theorem discs_perm_of_step {ι : Type} {X : ι → Colour} {w w' : List (Slice ι)}
    (h : Step X w w') : (discs w).Perm (discs w') := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [discs_append]
  refine (List.Perm.append_left _ ?_).append_right _
  rcases h with ⟨⟨p, rfl | rfl⟩, rfl⟩ | ⟨g, k, d, rfl, rfl⟩ | ⟨p, i, rfl, rfl | rfl⟩
  · exact List.Perm.refl []
  · exact List.Perm.refl []
  · cases g <;> cases k <;>
      simp [discs_cons, discs_nil, Slice.setPos, Slice.name?, List.Perm.swap]
  · simp [discs_append, discs_cons, discs_nil, discs_mins, discs_maxes, Slice.name?]
  · simp [discs_append, discs_cons, discs_nil, discs_mins, discs_maxes, Slice.name?]

/-- The planar algebra of dual numbers: every space is the algebra of dual numbers over `ℂ`, a
tangle multiplies what stands in its discs, and the involution conjugates. -/
noncomputable def dualNumberOperations : Operations fun _ : Colour => DualNumber ℂ where
  act T x := ((discs T.word).map x).prod
  star z := conjDual z

/-- The dual numbers form a planar star algebra. -/
theorem dualNumberOperations_isPlanarStarAlgebra : IsPlanarStarAlgebra dualNumberOperations where
  multilinear {ι} {X} {Y} T := by
    classical
    have : Fintype ι := ⟨(discs T.word).toFinset, fun i => List.mem_toFinset.2 (T.mem i)⟩
    refine ⟨MultilinearMap.mkPiAlgebra ℂ ι (DualNumber ℂ), fun x => ?_⟩
    rw [MultilinearMap.mkPiAlgebra_apply]
    show _ = ((discs T.word).map x).prod
    rw [← List.prod_toFinset x T.nodup]
    exact Finset.prod_congr (Finset.ext fun i => by simp [T.mem i]) fun _ _ => rfl
  isotopic h x := by
    induction h with
    | rel a b hab => exact ((discs_perm_of_step hab).map x).prod_eq
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  act_one x := mul_one (x ())
  act_relabel T e x := by
    show ((discs (T.word.map fun g => (g.map e.symm).shift 0)).map _).prod = _
    rw [discs_map_shift, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => by simp)
  act_glue T S x := by
    show ((discs (glueWord _ _)).map x).prod = _
    rw [discs_glueWord, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun j _ => by
      simp only [Function.comp_apply, List.map_map]; rfl)
  star_star z := by
    show conjDual (conjDual z) = z
    ext <;> simp
  star_add := map_add conjDual
  star_smul a z := by
    show conjDual (a • z) = starRingEnd ℂ a • conjDual z
    ext <;> simp
  act_mirror T x := by
    show ((discs (mirrorWord _ 0 T.word)).map _).prod = conjDual _
    rw [discs_mirrorWord]
    show ((discs T.word).map fun i => conjDual (x i)).prod = conjDual ((discs T.word).map x).prod
    rw [map_list_prod, List.map_map]
    rfl

/-- Its loops count one. -/
theorem dualNumberOperations_hasLoopValue : HasLoopValue dualNumberOperations ((1 : ℝ) : ℂ) :=
  fun {ι} {X} {Y} T T' u v p hT' hT x => by
    show ((discs T'.word).map x).prod = ((1 : ℝ) : ℂ) • ((discs T.word).map x).prod
    rw [hT', hT, Complex.ofReal_one, one_smul]
    simp [discs_append, discs_cons, Slice.name?]

/-- Its product is that of dual numbers. -/
theorem dualNumberOperations_mul (s : Bool) (n : ℕ) (z z' : DualNumber ℂ) :
    dualNumberOperations.mul (s := s) (n := n) z z' = z * z' := by
  show ((discs (Slice.disc 0 false :: Slice.disc (2 * n) true :: maxes n n)).map
    fun b => bif b then z' else z).prod = z * z'
  simp [discs_cons, discs_maxes, Slice.name?]

/-- In the planar algebra of dual numbers no projection lies strictly below one. -/
theorem isMinimalProjection_one_dualNumber (s : Bool) (n : ℕ) :
    dualNumberOperations.IsMinimalProjection (s := s) (n := n) (1 : DualNumber ℂ) := by
  refine ⟨⟨map_one conjDual, ?_⟩, one_ne_zero, fun q hq _ => ?_⟩
  · rw [dualNumberOperations_mul, mul_one]
  · have h : (q : DualNumber ℂ) * q = q := by rw [← dualNumberOperations_mul s n]; exact hq.2
    have h1 : q.fst * q.fst = q.fst := by simpa using congrArg fst h
    have h2 : q.fst * q.snd + q.fst * q.snd = q.snd := by
      simpa [mul_comm] using congrArg snd h
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h1 with h0 | h0 <;> rw [h0] at h2
    · exact Or.inl (TrivSqZeroExt.ext h0 (by simpa using h2.symm))
    · exact Or.inr (TrivSqZeroExt.ext h0 (by simpa using h2))

/-- In the same planar algebra one is no minimal projection of the star algebras, as the dual
number `ε` is no multiple of it: without positivity the two notions differ. -/
theorem not_isMinimalProj_one_dualNumber (s : Bool) (n : ℕ) :
    ¬ IsMinimalProj (of (s := s) (n := n) dualNumberOperations_isPlanarStarAlgebra
      dualNumberOperations_hasLoopValue (1 : DualNumber ℂ)) := by
  intro h
  obtain ⟨c, hc⟩ := h.2.2 (of _ _ (DualNumber.eps : DualNumber ℂ))
  have hc' : dualNumberOperations.mul (s := s) (n := n)
      (dualNumberOperations.mul (s := s) (n := n) (1 : DualNumber ℂ) DualNumber.eps) 1 =
      c • (1 : DualNumber ℂ) := hc
  rw [dualNumberOperations_mul, dualNumberOperations_mul, one_mul, mul_one] at hc'
  simpa using congrArg snd hc'

end SharedLemmas
