import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Faithful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MirrorCapping
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCobordismMaps

/-!
# A closing by the mirror image sees chain maps

The signed cappings of the states of a tangle diagram and its mirror image form a cocycle in
degree zero of the complex of the closed diagram. Bending along it shows that chain maps out of
the tangle whose tensor products with the identities of the crossings outside are homotopic up to
sign are themselves homotopic up to sign.

## Main definitions

* `Canon.DrawnTangle.MirrorCapping.unit`: the signed cappings as a unit of the tensor product.

## Main results

* `Canon.DrawnTangle.MirrorCapping.homotopic_of_map_eq`.
-/

noncomputable section

namespace Canon.DrawnTangle

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram Functor

/-- The summand of a bracket at a state. -/
def stateSummand {b : ℕ} (T : VirtualTangleDiagram b) (hT : T.IsPlanar)
    (B : Finset (Fin T.numCrossings)) : Σ r, ((T.bracket ℤ hT).X r).ι :=
  ⟨(B.card : ℤ) - T.numNegative, (⟨B, rfl⟩ : T.Layer _)⟩

@[simp]
theorem summandState_stateSummand {b : ℕ} (T : VirtualTangleDiagram b) (hT : T.IsPlanar)
    (B : Finset (Fin T.numCrossings)) : summandState (stateSummand T hT B) = B :=
  rfl

variable {b N : ℕ} {W : DrawnTangle b} {positive : Fin N → Bool}
  {e : Fin W.code.numCrossings ≃ Fin N}

/-- Mirrored states determine the state of the tangle. -/
theorem twinState_injective : Function.Injective (W.twinState positive e) := by
  intro B B' h
  ext c
  have h' : (if c ∈ B then (∅ : Finset (Fin 1)) else Finset.univ) =
      if c ∈ B' then (∅ : Finset (Fin 1)) else Finset.univ := by
    have := congrFun h (e c)
    simp only [twinState, Equiv.symm_apply_apply] at this
    exact this
  split_ifs at h' with h₁ h₂ h₂ <;> simp_all

/-- Every family of states of the crossings outside is mirrored. -/
theorem exists_twinState (S : ∀ x, Finset (Fin (crossingTangle (positive x)).numCrossings)) :
    ∃ B, W.twinState positive e B = S := by
  refine ⟨Finset.univ.filter fun c => S (e c) = ∅, funext fun x => ?_⟩
  obtain ⟨c, rfl⟩ := e.surjective x
  have h : ∀ T : Finset (Fin 1), (if T = ∅ then (∅ : Finset (Fin 1)) else Finset.univ) = T := by
    decide
  simp only [twinState, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  exact h (S (e c))

/-- An edge between two states of a crossing outside is from the `0`-smoothing. -/
theorem mem_of_twinState_covBy {B : Finset (Fin W.code.numCrossings)} {x : Fin N}
    {T : Finset (Fin (crossingTangle (positive x)).numCrossings)}
    (h : W.twinState positive e B x ⋖ T) : e.symm x ∈ B ∧ T = Finset.univ := by
  by_cases hB : e.symm x ∈ B
  · rw [twinState, if_pos hB] at h
    refine ⟨hB, ?_⟩
    have h' : ∀ T : Finset (Fin 1), T ≠ ∅ → T = Finset.univ := by decide
    exact h' T h.lt.ne'
  · rw [twinState, if_neg hB] at h
    exact absurd h.lt.le (fun h' => h.lt.not_ge (Finset.subset_univ _))

theorem numNegative_crossingTangle (p : Bool) :
    (crossingTangle p).numNegative = if p then 0 else 1 := by
  cases p <;> rfl

variable (positive e) in
/-- The summands of the crossings outside in the mirrored states. -/
abbrev twinSummand (B : Finset (Fin W.code.numCrossings)) (x : Fin N) :
    Σ r, (((crossingTangle (positive x)).bracket ℤ (isPlanar_crossingTangle _)).X r).ι :=
  stateSummand _ (isPlanar_crossingTangle _) (W.twinState positive e B x)

/-- The height of a mirrored crossing is minus that of the crossing. -/
theorem twinSummand_degree (he : ∀ y, positive (e y) = !W.code.isPositive y)
    (B : Finset (Fin W.code.numCrossings)) (y : Fin W.code.numCrossings) :
    (twinSummand positive e B (e y)).1 =
      (if W.code.isPositive y = false then 1 else 0) - if y ∈ B then 1 else 0 := by
  show (((W.twinState positive e B (e y)).card : ℤ) -
    ((crossingTangle (positive (e y))).numNegative : ℤ)) = _
  rw [numNegative_crossingTangle, he, twinState, Equiv.symm_apply_apply]
  by_cases hy : y ∈ B <;> cases W.code.isPositive y <;> simp [hy] <;> rfl

theorem numNegative_eq_sum :
    (W.code.numNegative : ℤ) = ∑ y, if W.code.isPositive y = false then 1 else 0 := by
  rw [Finset.sum_boole]
  rfl

variable (e) in
/-- The exponent of the sign of a capping. -/
def capExponent (B : Finset (Fin W.code.numCrossings)) : ℤ :=
  ∑ c ∈ B, ((∑ y ∈ B, if y < c ∧ e y < e c then 1 else 0) +
    ∑ y, if e y < e c then 0 else if W.code.isPositive y = false then 1 else 0)

theorem capExponent_insert {B : Finset (Fin W.code.numCrossings)} {c : Fin W.code.numCrossings}
    (hc : c ∉ B) : capExponent e (insert c B) = capExponent e B +
      (∑ y ∈ B, if y < c ∧ e y < e c then 1 else 0) +
      (∑ y ∈ B, if c < y ∧ e c < e y then 1 else 0) +
      ∑ y, if e y < e c then 0 else if W.code.isPositive y = false then 1 else 0 := by
  simp only [capExponent, Finset.sum_insert hc, lt_irrefl, false_and, if_false, zero_add,
    Finset.sum_add_distrib]
  ring

/-- The signs at a crossing of the two terms that cancel in the differential of the unit. -/
theorem odd_capExponent (he : ∀ y, positive (e y) = !W.code.isPositive y)
    {B : Finset (Fin W.code.numCrossings)} {c : Fin W.code.numCrossings} (hc : c ∉ B) :
    Odd (capExponent e B + ((B.filter fun y => y < c).card : ℤ) + capExponent e (insert c B) +
      ((((insert c B).card : ℤ) - W.code.numNegative) +
        ∑ x, if x < e c then (twinSummand positive e (insert c B) x).1 else 0)) := by
  have hx : (∑ x, if x < e c then (twinSummand positive e (insert c B) x).1 else 0) =
      (∑ y, if e y < e c then (if W.code.isPositive y = false then 1 else 0 : ℤ) else 0) -
        ∑ y ∈ B, if e y < e c then (1 : ℤ) else 0 := by
    rw [← e.sum_comp fun x => if x < e c then (twinSummand positive e (insert c B) x).1 else 0,
      ← Finset.univ_inter B, ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [twinSummand_degree he]
    by_cases hy : e y < e c
    · have hyc : y ≠ c := fun h => hy.ne (congrArg e h)
      simp [hy, hyc]
    · simp [hy]
  have hneg : (W.code.numNegative : ℤ) =
      (∑ y, if e y < e c then (if W.code.isPositive y = false then 1 else 0 : ℤ) else 0) +
        ∑ y, if e y < e c then 0 else (if W.code.isPositive y = false then 1 else 0 : ℤ) := by
    rw [numNegative_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by by_cases hy : e y < e c <;> simp [hy]
  have hpair : Even (∑ y ∈ B, ((if y < c ∧ e y < e c then (1 : ℤ) else 0) +
      (if c < y ∧ e c < e y then 1 else 0) + (if y < c then 1 else 0) + 1 -
      if e y < e c then 1 else 0)) := by
    refine Finset.even_sum _ fun y hy => ?_
    have hyc : y ≠ c := fun h => hc (h ▸ hy)
    rcases lt_or_gt_of_ne hyc with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (e.injective.ne hyc) with h₂ | h₂ <;>
        simp [h₁, h₁.not_gt, h₂, h₂.not_gt]
  have hq : ((B.filter fun y => y < c).card : ℤ) = ∑ y ∈ B, if y < c then 1 else 0 :=
    (Finset.sum_boole _ _).symm
  obtain ⟨m, hm⟩ := hpair
  refine ⟨m + capExponent e B - ∑ y, if e y < e c then (0 : ℤ) else 0, ?_⟩
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hm
  rw [capExponent_insert hc, hx, hq, hneg, Finset.card_insert_of_notMem hc, Nat.cast_add,
    Nat.cast_one]
  simp only [ite_self, Finset.sum_const_zero]
  linarith

variable (W positive) in
/-- The brackets of the tangle and of the crossings outside. -/
abbrev pieceBrackets : ∀ i, CochainComplex
    (Mat_ (UndottedCob ℤ ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i))) ℤ :=
  fun i => (W.pieces positive i).bracket ℤ (W.isPlanar_pieces positive i)

namespace MirrorCapping

variable {A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0}
  (M : W.MirrorCapping positive e A)

variable (positive e) in
/-- The mirrored summands over a summand of the tangle. -/
abbrev mirrorSummands (a : Σ r, ((W.code.bracket ℤ W.isPlanar).X r).ι) :
    ∀ i, Σ r, ((W.pieceBrackets positive i).X r).ι :=
  Fin.cases a fun x => twinSummand positive e (summandState a) x

variable (positive e) in
/-- The objects of the mirrored states are those of the mirrored summands. -/
def toSummands (a : Σ r, ((W.code.bracket ℤ W.isPlanar).X r).ι) :
    W.mirrorObjects positive e (summandState a) ⟶
      tensorSummand (W.pieceBrackets positive) (mirrorSummands positive e a) :=
  Fin.cases (𝟙 (⟨stateSmoothing W.isPlanar (summandState a)⟩ : UndottedCob ℤ b)) fun x =>
    𝟙 (⟨stateSmoothing (isPlanar_crossingTangle (positive x))
      (W.twinState positive e (summandState a) x)⟩ : UndottedCob ℤ 4)

/-- The signed capping into the mirrored summands. -/
def unitMap (a : Σ r, ((W.code.bracket ℤ W.isPlanar).X r).ι) :
    (⟨Smoothing.empty⟩ : UndottedCob ℤ 0) ⟶
      (A.cobFunctor ℤ).obj (tensorSummand (W.pieceBrackets positive)
        (mirrorSummands positive e a)) :=
  (capExponent e (summandState a)).negOnePow •
    (M.cap (summandState a) ≫ (A.cobFunctor ℤ).map (toSummands positive e a))

/-- A non-zero term of the differential at mirrored summands changes one crossing. -/
theorem eq_or_tensorFamily_eq_zero (a : Σ r, ((W.code.bracket ℤ W.isPlanar).X r).ι)
    (z : ∀ i, Σ r, ((W.pieceBrackets positive i).X r).ι) (i : Fin (N + 1)) :
    (A.cobFunctor ℤ).map (tensorFamily (W.pieceBrackets positive) i
        (mirrorSummands positive e a) z : _ ⟶ _) = 0 ∨
      ∃ B c, c ∉ B ∧ z = (Fin.cases (stateSummand W.code W.isPlanar (insert c B))
        (twinSummand positive e B) : ∀ i, Σ r, ((W.pieceBrackets positive i).X r).ι) ∧
        (i = 0 ∧ summandState a = B ∨ i = (e c).succ ∧ summandState a = insert c B) := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  have ho : ∀ j ≠ i, mirrorSummands positive e a j = z j := fun j hj => by
    by_contra h
    exact hne ((A.cobFunctor ℤ).map_eq_zero_of_coord j (tensorFamily_of_ne hj h))
  have hd : summandState (mirrorSummands positive e a i) ⋖ summandState (z i) := by
    by_contra h
    refine hne ((A.cobFunctor ℤ).map_eq_zero_of_coord i ?_)
    rw [tensorFamily_self]
    exact (differentialEntry_bracket _ (W.isPlanar_pieces positive) i _ _).trans
      (edgeEntry_of_not_covBy h)
  revert hd ho
  refine Fin.cases (fun ho hd => ?_) (fun x ho hd => ?_) i
  · obtain ⟨c, hc, h⟩ := Finset.covBy_iff_exists_insert.1 hd
    refine ⟨summandState a, c, hc, funext fun j => ?_, .inl ⟨rfl, rfl⟩⟩
    refine Fin.cases ?_ (fun y => ?_) j
    · exact summandState_injective (hT := W.isPlanar) h.symm
    · exact (ho y.succ (Fin.succ_ne_zero y)).symm
  · obtain ⟨hx, huniv⟩ := mem_of_twinState_covBy hd
    refine ⟨(summandState a).erase (e.symm x), e.symm x, Finset.notMem_erase _ _,
      funext fun j => ?_, .inr ⟨by rw [e.apply_symm_apply], (Finset.insert_erase hx).symm⟩⟩
    refine Fin.cases ?_ (fun y => ?_) j
    · refine (ho 0 (Fin.succ_ne_zero x).symm).symm.trans
        (summandState_injective (hT := W.isPlanar) ?_)
      exact (Finset.insert_erase hx).symm
    · refine summandState_injective (hT := isPlanar_crossingTangle (positive y)) ?_
      show summandState (z y.succ) =
        W.twinState positive e ((summandState a).erase (e.symm x)) y
      by_cases hy : y = x
      · subst hy
        rw [twinState, if_neg (Finset.notMem_erase _ _)]
        exact huniv
      · rw [show summandState (z y.succ) = W.twinState positive e (summandState a) y from
          (congrArg summandState (ho y.succ fun h => hy (Fin.succ_injective _ h))).symm]
        exact ite_congr (propext (by simp [hy])) (fun _ => rfl) fun _ => rfl

variable (positive e) in
/-- The target of the two terms that cancel. -/
abbrev stepSummands (B : Finset (Fin W.code.numCrossings)) (c : Fin W.code.numCrossings) :
    ∀ i, Σ r, ((W.pieceBrackets positive i).X r).ι :=
  Fin.cases (stateSummand W.code W.isPlanar (insert c B)) (twinSummand positive e B)

variable (positive e) in
/-- The objects of a step. -/
def toStep (B : Finset (Fin W.code.numCrossings)) (c : Fin W.code.numCrossings) :
    W.besideObjects positive e ⟨stateSmoothing W.isPlanar (insert c B)⟩ B ⟶
      tensorSummand (W.pieceBrackets positive) (stepSummands positive e B c) :=
  Fin.cases (𝟙 (⟨stateSmoothing W.isPlanar (insert c B)⟩ : UndottedCob ℤ b)) fun x =>
    𝟙 (⟨stateSmoothing (isPlanar_crossingTangle (positive x))
      (W.twinState positive e B x)⟩ : UndottedCob ℤ 4)

/-- The two terms at a step cancel. -/
theorem unitMap_step (he : ∀ y, positive (e y) = !W.code.isPositive y)
    {B : Finset (Fin W.code.numCrossings)} {c : Fin W.code.numCrossings} (hc : c ∉ B) :
    M.unitMap (stateSummand W.code W.isPlanar B) ≫ (A.cobFunctor ℤ).map
        (tensorFamily (W.pieceBrackets positive) 0
          (mirrorSummands positive e (stateSummand W.code W.isPlanar B))
          (stepSummands positive e B c) : _ ⟶ _) +
      (∑ j ∈ Finset.Iio (e c).succ,
          (mirrorSummands positive e (stateSummand W.code W.isPlanar (insert c B)) j).1).negOnePow •
        (M.unitMap (stateSummand W.code W.isPlanar (insert c B)) ≫ (A.cobFunctor ℤ).map
          (tensorFamily (W.pieceBrackets positive) (e c).succ
            (mirrorSummands positive e (stateSummand W.code W.isPlanar (insert c B)))
            (stepSummands positive e B c) : _ ⟶ _)) = 0 := by
  set a₀ := stateSummand W.code W.isPlanar B
  set a₁ := stateSummand W.code W.isPlanar (insert c B)
  let sd : (⟨stateSmoothing W.isPlanar B⟩ : UndottedCob ℤ b) ⟶
      ⟨stateSmoothing W.isPlanar (insert c B)⟩ :=
    UndottedCob.ofCobordism (stateSaddle W.isPlanar (Finset.covBy_insert hc))
      (isUndotted_stateSaddle W.isPlanar (Finset.covBy_insert hc))
  have h₀ : toSummands positive e a₀ ≫ (tensorFamily (W.pieceBrackets positive) 0
      (mirrorSummands positive e a₀) (stepSummands positive e B c) : _ ⟶ _) =
      fun i => (if i = 0 then ((-1) ^ (B.filter fun y => y < c).card : ℤ) else 1) •
        (W.besideMap positive e sd ≫ toStep positive e B c) i := by
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · show 𝟙 _ ≫ tensorFamily (W.pieceBrackets positive) 0 (mirrorSummands positive e a₀)
          (stepSummands positive e B c) 0 =
        (if (0 : Fin (N + 1)) = 0 then ((-1) ^ (B.filter fun y => y < c).card : ℤ) else 1) •
          (sd ≫ 𝟙 (⟨stateSmoothing W.isPlanar (insert c B)⟩ : UndottedCob ℤ b))
      rw [Category.id_comp, if_pos rfl, Category.comp_id, tensorFamily_self]
      exact (differentialEntry_bracket _ (W.isPlanar_pieces positive) 0 _ _).trans
        (edgeEntry_eq W.isPlanar (Finset.covBy_insert hc) (Finset.insert_sdiff_cancel hc))
    · show 𝟙 _ ≫ tensorFamily (W.pieceBrackets positive) 0 (mirrorSummands positive e a₀)
          (stepSummands positive e B c) x.succ =
        (if x.succ = 0 then ((-1) ^ (B.filter fun y => y < c).card : ℤ) else 1) •
          (𝟙 _ ≫ 𝟙 (⟨stateSmoothing (isPlanar_crossingTangle (positive x))
            (W.twinState positive e B x)⟩ : UndottedCob ℤ 4))
      rw [if_neg (Fin.succ_ne_zero x), one_smul]
      refine congrArg (𝟙 _ ≫ ·) ?_
      exact (if_neg (Fin.succ_ne_zero x)).trans (identityEntry_self _ _)
  let g : W.mirrorObjects positive e (insert c B) ⟶
      W.besideObjects positive e ⟨stateSmoothing W.isPlanar (insert c B)⟩ B :=
    Fin.cases (𝟙 (⟨stateSmoothing W.isPlanar (insert c B)⟩ : UndottedCob ℤ b)) fun x =>
      tensorFamily (W.pieceBrackets positive) (e c).succ (mirrorSummands positive e a₁)
        (stepSummands positive e B c) x.succ
  have h₁ : toSummands positive e a₁ ≫ (tensorFamily (W.pieceBrackets positive) (e c).succ
      (mirrorSummands positive e a₁) (stepSummands positive e B c) : _ ⟶ _) =
      g ≫ toStep positive e B c := by
    funext i
    refine Fin.cases ?_ (fun x => ?_) i
    · show 𝟙 _ ≫ tensorFamily (W.pieceBrackets positive) (e c).succ (mirrorSummands positive e a₁)
          (stepSummands positive e B c) 0 =
        𝟙 _ ≫ 𝟙 (⟨stateSmoothing W.isPlanar (insert c B)⟩ : UndottedCob ℤ b)
      refine congrArg (𝟙 _ ≫ ·) ?_
      exact (if_neg (Fin.succ_ne_zero (e c)).symm).trans (identityEntry_self _ _)
    · show 𝟙 _ ≫ tensorFamily (W.pieceBrackets positive) (e c).succ (mirrorSummands positive e a₁)
          (stepSummands positive e B c) x.succ =
        tensorFamily (W.pieceBrackets positive) (e c).succ (mirrorSummands positive e a₁)
          (stepSummands positive e B c) x.succ ≫
          𝟙 (⟨stateSmoothing (isPlanar_crossingTangle (positive x))
            (W.twinState positive e B x)⟩ : UndottedCob ℤ 4)
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hdin := M.dinatural B c hc g rfl
    (by
      show tensorFamily _ _ _ _ (e c).succ = _
      rw [tensorFamily_self]
      exact differentialEntry_bracket _ (W.isPlanar_pieces positive) (e c).succ _ _)
    fun x hx h => by
      show tensorFamily _ _ _ _ x.succ = _
      refine (if_neg fun hh => hx (Fin.succ_injective _ hh)).trans ?_
      exact dif_pos (summandState_injective (hT := isPlanar_crossingTangle (positive x)) h)
  let σ₀ : ℤˣ := (capExponent e B).negOnePow
  let σ₁ : ℤˣ := (capExponent e (insert c B)).negOnePow
  let q : ℤˣ := ((B.filter fun y => y < c).card : ℤ).negOnePow
  let common := M.cap B ≫ (A.cobFunctor ℤ).map (W.besideMap positive e sd) ≫
    (A.cobFunctor ℤ).map (toStep positive e B c)
  have hq : ((-1) ^ (B.filter fun y => y < c).card : ℤ) = q := by
    simp only [q, Int.coe_negOnePow_natCast]
  have hm₀ : (A.cobFunctor ℤ).map (toSummands positive e a₀ ≫
      (tensorFamily (W.pieceBrackets positive) 0 (mirrorSummands positive e a₀)
        (stepSummands positive e B c) : _ ⟶ _)) = (q : ℤ) •
      ((A.cobFunctor ℤ).map (W.besideMap positive e sd) ≫
        (A.cobFunctor ℤ).map (toStep positive e B c)) := by
    refine (congrArg _ h₀).trans ((ArcCode.cobFunctor_map_smul _ _ _).trans ?_)
    refine congrArg₂ (· • ·) ?_ (Functor.map_comp _ _ _)
    rw [Finset.prod_ite_eq', if_pos (Finset.mem_univ _), hq]
  have hu : ∀ (a : Σ r, ((W.code.bracket ℤ W.isPlanar).X r).ι)
      {Z : ∀ i, UndottedCob ℤ ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i)}
      (t : tensorSummand (W.pieceBrackets positive) (mirrorSummands positive e a) ⟶ Z),
      M.unitMap a ≫ (A.cobFunctor ℤ).map t =
        (((capExponent e (summandState a)).negOnePow : ℤˣ) : ℤ) •
          (M.cap (summandState a) ≫ (A.cobFunctor ℤ).map (toSummands positive e a ≫ t)) :=
    fun a Z t => (Preadditive.zsmul_comp _ _ _).trans (congrArg _
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)))
  have e₀ : M.unitMap a₀ ≫ (A.cobFunctor ℤ).map
      (tensorFamily (W.pieceBrackets positive) 0 (mirrorSummands positive e a₀)
        (stepSummands positive e B c) : _ ⟶ _) = ((σ₀ : ℤ) * q) • common :=
    (hu a₀ _).trans ((congrArg (_ • ·) ((congrArg (M.cap B ≫ ·) hm₀).trans
      (Preadditive.comp_zsmul _ _ _))).trans (smul_smul _ _ _))
  have e₁ : M.unitMap a₁ ≫ (A.cobFunctor ℤ).map
      (tensorFamily (W.pieceBrackets positive) (e c).succ (mirrorSummands positive e a₁)
        (stepSummands positive e B c) : _ ⟶ _) = (σ₁ : ℤ) • common :=
    (hu a₁ _).trans (congrArg (_ • ·) ((congrArg (fun t => M.cap (insert c B) ≫
      (A.cobFunctor ℤ).map t) h₁).trans ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hdin.symm).trans
          (Category.assoc _ _ _))))))
  rw [e₀, e₁, Units.smul_def, smul_smul, ← add_smul]
  refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
  have hsum : ∑ j ∈ Finset.Iio (e c).succ, (mirrorSummands positive e a₁ j).1 =
      (((insert c B).card : ℤ) - W.code.numNegative) +
        ∑ x, if x < e c then (twinSummand positive e (insert c B) x).1 else 0 := by
    rw [← Finset.univ_inter (Finset.Iio (e c).succ), ← Finset.sum_ite_mem, Fin.sum_univ_succ]
    simp only [Finset.mem_Iio, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
    rfl
  rw [hsum]
  obtain ⟨m, hm⟩ := odd_capExponent he hc
  set u := capExponent e B + ((B.filter fun y => y < c).card : ℤ) with hu'
  set v := (((insert c B).card : ℤ) - W.code.numNegative) +
    ∑ x, if x < e c then (twinSummand positive e (insert c B) x).1 else 0 with hv
  have hodd : Odd (v + capExponent e (insert c B) - u) := ⟨m - u, by omega⟩
  have hneg : (v + capExponent e (insert c B)).negOnePow = -u.negOnePow := by
    rw [← sub_add_cancel (v + capExponent e (insert c B)) u, Int.negOnePow_add,
      Int.negOnePow_odd _ hodd, neg_one_mul]
  show (σ₀ : ℤ) * q + (v.negOnePow : ℤ) * σ₁ = 0
  rw [← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add, ← Int.negOnePow_add, ← hu']
  rw [hneg, Units.val_neg, add_neg_cancel]

variable [Fintype (Σ r, ((W.pieceBrackets positive 0).X r).ι)]

/-- The signed cappings are a cocycle. -/
theorem sum_unitMap_comp_tensorEntry (he : ∀ y, positive (e y) = !W.code.isPositive y)
    (z : ∀ i, Σ r, ((W.pieceBrackets positive i).X r).ι) :
    ∑ a : Σ r, ((W.pieceBrackets positive 0).X r).ι, M.unitMap a ≫ (A.cobFunctor ℤ).tensorEntry
        (W.pieceBrackets positive)
      (mirrorSummands positive e a) z = 0 := by
  classical
  simp only [tensorEntry, Preadditive.comp_sum, Units.smul_def, Preadditive.comp_zsmul]
  rw [← Finset.sum_product']
  by_cases hz : ∃ B c, c ∉ B ∧ z = stepSummands positive e B c
  swap
  · refine Finset.sum_eq_zero fun p _ => ?_
    rcases eq_or_tensorFamily_eq_zero (A := A) p.1 z p.2 with h | ⟨B, c, hc, h, -⟩
    · rw [h, Limits.comp_zero, smul_zero]
    · exact absurd ⟨B, c, hc, h⟩ hz
  obtain ⟨B, c, hc, rfl⟩ := hz
  refine (Finset.sum_eq_add
    ((stateSummand W.code W.isPlanar B, 0) :
      (Σ r, ((W.pieceBrackets positive 0).X r).ι) × Fin (N + 1))
    ((stateSummand W.code W.isPlanar (insert c B), (e c).succ) :
      (Σ r, ((W.pieceBrackets positive 0).X r).ι) × Fin (N + 1))
    (fun h => Fin.succ_ne_zero (e c) (congrArg Prod.snd h).symm) ?_
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  swap
  · refine Eq.trans (congrArg₂ (· + ·) ?_ rfl) (M.unitMap_step he hc)
    refine (congrArg (fun t : Finset (Fin (N + 1)) =>
      ((∑ j ∈ t, (mirrorSummands positive e (stateSummand W.code W.isPlanar B) j).1).negOnePow : ℤ)
        • _) (by ext; simp : Finset.Iio (0 : Fin (N + 1)) = ∅)).trans ?_
    rw [Finset.sum_empty, Int.negOnePow_zero, Units.val_one, one_smul]
  · rintro ⟨a, i⟩ - ⟨hne₀, hne₁⟩
    rcases eq_or_tensorFamily_eq_zero (A := A) a (stepSummands positive e B c) i with
      h | ⟨B', c', hc', h, hi⟩
    · rw [h, Limits.comp_zero, smul_zero]
    · have hB : B = B' := twinState_injective (positive := positive) (e := e)
        (funext fun x => congrArg summandState (congrFun h x.succ))
      subst hB
      have hins : insert c B = insert c' B := congrArg summandState (congrFun h 0)
      obtain rfl : c = c' := ((Finset.mem_insert.1
        (hins ▸ Finset.mem_insert_self c B : c ∈ insert c' B)).resolve_right hc)
      rcases hi with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact (hne₀ (Prod.ext (summandState_injective (hT := W.isPlanar) ha) rfl)).elim
      · exact (hne₁ (Prod.ext (summandState_injective (hT := W.isPlanar) ha) rfl)).elim

variable {W' : DrawnTangle b}

variable (W W' positive) in
/-- The identities of the crossings outside. -/
abbrev outsideMaps : ∀ x : Fin N,
    W.pieceBrackets positive x.succ ⟶ W'.pieceBrackets positive x.succ :=
  fun x => 𝟙 ((crossingTangle (positive x)).bracket ℤ (isPlanar_crossingTangle _))

/-- The cappings as a unit. -/
def unit (he : ∀ y, positive (e y) = !W.code.isPositive y) (W' : DrawnTangle b) :
    (A.cobFunctor ℤ).TensorUnit (outsideMaps W positive W')
      (⟨Smoothing.empty⟩ : UndottedCob ℤ 0) where
  source a x := twinSummand positive e (summandState a) x
  target a x := twinSummand positive e (summandState a) x
  degree_source a := by
    rw [← e.sum_comp, Finset.sum_congr rfl fun y _ => twinSummand_degree he (summandState a) y,
      Finset.sum_sub_distrib, ← numNegative_eq_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_one]
    have := summandState_degree (hT := W.isPlanar) a
    omega
  degree_target _ _ := rfl
  eq_zero_of_ne a a' h := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun hh => h (summandState_injective (hT := W.isPlanar)
      (twinState_injective (positive := positive) (e := e) hh))
    exact ⟨x, (Functor.homEntry_id (K := W.pieceBrackets positive) x.succ _ _).trans
      (identityEntry_of_ne (K := W.pieceBrackets positive) x.succ
        fun hh => hx (congrArg summandState hh))⟩
  exists_target o := by
    obtain ⟨B, hB⟩ := exists_twinState (W := W) (positive := positive) (e := e)
      fun x => summandState (o x)
    refine ⟨stateSummand W.code W.isPlanar B, funext fun x => ?_⟩
    exact summandState_injective (hT := isPlanar_crossingTangle (positive x)) (congrFun hB x)
  unit := M.unitMap
  cocycle := M.sum_unitMap_comp_tensorEntry he

/-- Bending along the signed cappings is bijective. -/
theorem bijective_unit_bend (he : ∀ y, positive (e y) = !W.code.isPositive y)
    (a : Σ r, ((W.pieceBrackets positive 0).X r).ι)
    (b' : Σ r, ((W'.pieceBrackets positive 0).X r).ι) :
    Function.Bijective ((M.unit he W').bend a b') := by
  let X : UndottedCob ℤ b := ⟨stateSmoothing W'.isPlanar (summandState b')⟩
  let B := summandState (T := W.code) (hT := W.isPlanar) a
  let hX : ∀ i, W.besideObjects positive e X B i =
      tensorSummand (W'.pieceBrackets positive) ((M.unit he W').targets a b') i :=
    Fin.cases rfl fun x => rfl
  let τ : W.besideObjects positive e X B ⟶
      tensorSummand (W'.pieceBrackets positive) ((M.unit he W').targets a b') :=
    fun i => eqToHom (hX i)
  let τ' : tensorSummand (W'.pieceBrackets positive) ((M.unit he W').targets a b') ⟶
      W.besideObjects positive e X B := fun i => eqToHom (hX i).symm
  have hτ : τ ≫ τ' = 𝟙 _ := funext fun i => by
    show τ i ≫ τ' i = 𝟙 (W.besideObjects positive e X B i)
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hτ' : τ' ≫ τ = 𝟙 _ := funext fun i => by
    show τ' i ≫ τ i = 𝟙 (tensorSummand (W'.pieceBrackets positive)
      ((M.unit he W').targets a b') i)
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have key : ∀ u, (M.unit he W').bend a b' u = (capExponent e B).negOnePow •
      ((M.cap B ≫ (A.cobFunctor ℤ).map (W.besideMap positive e u)) ≫
        (A.cobFunctor ℤ).map τ) := by
    intro u
    refine (Preadditive.zsmul_comp _ _ _).trans (congrArg _ ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm).trans
      (Eq.trans ?_ (((congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans
        (Category.assoc _ _ _).symm))))
    refine congrArg (fun t => M.cap B ≫ (A.cobFunctor ℤ).map t) (funext fun i => ?_)
    refine Fin.cases ?_ (fun x => ?_) i
    · show 𝟙 _ ≫ u = u ≫ 𝟙 X
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · show 𝟙 _ ≫ HomologicalComplex.homEntry (outsideMaps W positive W' x)
          (twinSummand positive e B x) (twinSummand positive e B x) =
        𝟙 _ ≫ 𝟙 (⟨stateSmoothing (isPlanar_crossingTangle (positive x))
          (W.twinState positive e B x)⟩ : UndottedCob ℤ 4)
      refine congrArg (𝟙 _ ≫ ·) ?_
      exact (Functor.homEntry_id (K := W.pieceBrackets positive) x.succ _ _).trans
        (identityEntry_self _ _)
  rw [show (M.unit he W').bend a b' = _ from funext key]
  refine (MulAction.bijective (capExponent e B).negOnePow).comp ?_
  refine Function.Bijective.comp (g := fun v => v ≫ (A.cobFunctor ℤ).map τ)
    (Function.bijective_iff_has_inverse.2
      ⟨fun v => v ≫ (A.cobFunctor ℤ).map τ', fun v => ?_, fun v => ?_⟩)
    (M.bijective_bend B X)
  · show (v ≫ _) ≫ _ = v
    rw [Category.assoc, ← Functor.map_comp, hτ, CategoryTheory.Functor.map_id, Category.comp_id]
  · show (v ≫ _) ≫ _ = v
    rw [Category.assoc, ← Functor.map_comp, hτ', CategoryTheory.Functor.map_id, Category.comp_id]

omit [Fintype (Σ r, ((W.pieceBrackets positive 0).X r).ι)]

/-- Chain maps whose tensor products with the identities outside are homotopic up to sign are
homotopic up to sign. -/
theorem homotopic_of_map_eq (he : ∀ y, positive (e y) = !W.code.isPositive y)
    {D D' : VirtualTangleDiagram 0} (c : Cut A (W.pieces positive) D)
    (c' : Cut A (W'.pieces positive) D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (f g : W.MapTo W') (M : W.MirrorCapping positive e A)
    (h : (toKobUpToSign ℤ).map (c.map c' hD hD' (f.family positive)) =
      (toKobUpToSign ℤ).map (c.map c' hD hD' (g.family positive))) :
    Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g)) := by
  have := Fintype.ofFinite (Σ r, ((W.pieceBrackets positive 0).X r).ι)
  let U := M.unit he W'
  let Φ : W.MapTo W' →+ ((A.cobFunctor ℤ).tensorComplex (W.pieceBrackets positive) ⟶
      (A.cobFunctor ℤ).tensorComplex (W'.pieceBrackets positive)) := AddMonoidHom.mk'
    (fun φ : W.MapTo W' => (A.cobFunctor ℤ).tensorMap (φ.family positive)) fun φ ψ => by
      have hu : ∀ χ : W.MapTo W', χ.family positive = Function.update
          (MapTo.family (0 : W.MapTo W') positive) (0 : Fin (N + 1)) χ :=
              fun χ => funext fun i => by
        refine Fin.cases ?_ (fun x => ?_) i
        · exact (Function.update_self (f := MapTo.family (0 : W.MapTo W') positive)
            (a := (0 : Fin (N + 1))) (v := χ)).symm
        · exact (Function.update_of_ne (Fin.succ_ne_zero x) ..).symm
      rw [hu (φ + ψ), hu φ, hu ψ]
      exact BarNatan.tensorMap_update_add _ _ _ _ _
  have hzero : ∀ φ : W.MapTo W', Homotopy (Φ φ) 0 → Nonempty (Homotopy φ 0) := fun φ H =>
    U.nonempty_homotopy_zero (fun a b' _ => (M.bijective_unit_bend he a b').1)
      (fun a b' _ => (M.bijective_unit_bend he a b').2) H
  have conv : ∀ φ ψ : W.MapTo W', Homotopy (c.map c' hD hD' (φ.family positive))
      (c.map c' hD hD' (ψ.family positive)) → Nonempty (Homotopy φ ψ) := by
    intro φ ψ H
    have H' : Homotopy (Φ φ) (Φ ψ) :=
      (Homotopy.ofEq (by simp [Cut.map, Φ])).trans
        (((H.compRight (c'.iso (W'.isPlanar_pieces positive) hD' ℤ).inv).compLeft
          (c.iso (W.isPlanar_pieces positive) hD ℤ).hom).trans
            (Homotopy.ofEq (by simp [Cut.map, Φ])))
    obtain ⟨K⟩ := hzero (φ - ψ)
      ((Homotopy.ofEq (map_sub Φ φ ψ)).trans (Homotopy.equivSubZero H'))
    exact ⟨Homotopy.equivSubZero.symm K⟩
  rcases homotopic_of_toKobUpToSign_map_eq h with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact .inl (conv f g H)
  · refine .inr (conv f (-g) (H.trans (Homotopy.ofEq ?_)))
    have hu : ∀ χ : W.MapTo W', χ.family positive =
        Function.update (g.family positive) 0 χ := fun χ => funext fun i => by
      refine Fin.cases ?_ (fun x => ?_) i
      · exact (Function.update_self (f := g.family positive) (a := (0 : Fin (N + 1)))
          (v := χ)).symm
      · exact (Function.update_of_ne (Fin.succ_ne_zero x) ..).symm
    exact ((congrArg (c.map c' hD hD') (hu (-g))).trans ((c.map_update_neg c' hD hD'
      (g.family positive) 0 g).trans (congrArg (fun F => -c.map c' hD hD' F) (hu g).symm))).symm

end MirrorCapping

end Canon.DrawnTangle

end
