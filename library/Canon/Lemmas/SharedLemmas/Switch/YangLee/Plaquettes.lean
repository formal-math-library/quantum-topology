import Canon.Lemmas.SharedLemmas.Switch.YangLee.GroundRank

/-!
# The plaquette operators of a golden string net

The plaquette operators of the string-net model on a honeycomb torus, at a parameter `s` with
`s⁴ = s² + 1`, through the loops of the faces on string nets, the functions of the labellings that
vanish off the admissible ones. All statements are about `YangLee.StringNet.plaquetteOperator`
itself.

* `plaquetteOperator_toState`: on the values of a string net the plaquette operator of a face with
  the loop `B` is `(1 + d B) / (1 + d²)`.
* `isIdempotentElem_plaquetteOperator`, `commute_plaquetteOperator`: commuting idempotents.
* `finrank_fixed_plaquetteOperator`: the states that all of them fix have dimension four.
* `not_isSymmetric_plaquetteOperator`, `not_isSymmetric_neg_sum_plaquetteOperator`: for imaginary
  `s` neither one of them nor their sum is Hermitian.
-/

namespace SharedLemmas.GoldenNet

open YangLeeNet YangLee.StringNet

variable {L : ℕ}

/-- The F-symbols of the model at `s = p.s` are the corner weights. -/
theorem fSymbol_eq (p : Param ℂ) (c l x y x' y' : Bool) :
    fSymbol p.s x' c y l x y' = labelledCorner p c l x y x' y' := by
  have h1 : (p.s ^ 2)⁻¹ = p.s ^ 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination p.s_pow_four)
  have h2 : p.s⁻¹ = p.s ^ 3 - p.s :=
    inv_eq_of_mul_eq_one_right (by linear_combination p.s_pow_four)
  cases c <;> cases l <;> cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [fSymbol, vertexAllowed, labelledCorner, corner, admissible, block,
      Param.d, Param.sInv, div_eq_mul_inv, h1, h2]

/-- The state with the values of a function at the admissible labellings. -/
noncomputable def toState :
    ((Edge L → Bool) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Labelling L) :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val

/-- The amplitude of a state at an admissible labelling is the value of the function. -/
@[simp]
theorem toState_apply (φ : (Edge L → Bool) → ℂ) (c : Labelling L) :
    toState φ c = φ c.1 := rfl

/-- Every state has the values of a string net. -/
theorem exists_toState_eq (v : EuclideanSpace ℂ (Labelling L)) :
    ∃ φ ∈ stringNets L L ℂ, toState φ = v := by
  classical
  refine ⟨fun c => if h : IsAdmissible c then v ⟨c, h⟩ else 0,
    fun c hc => dif_neg fun h => hc ((isAdmissible_unroll_self c).2 h), ?_⟩
  ext c
  exact dif_pos c.2

/-- A string net is determined by its state. -/
theorem toState_inj {φ ψ : (Edge L → Bool) → ℂ} (hφ : φ ∈ stringNets L L ℂ)
    (hψ : ψ ∈ stringNets L L ℂ) : toState φ = toState ψ ↔ φ = ψ := by
  refine ⟨fun h => funext fun c => ?_, fun h => h ▸ rfl⟩
  by_cases hc : IsAdmissible c
  · exact congrArg (fun v : EuclideanSpace ℂ (Labelling L) => v ⟨c, hc⟩) h
  · rw [← isAdmissible_unroll_self] at hc
    rw [hφ c hc, hψ c hc]

variable [NeZero L] (p : Param ℂ) (hL : L ≠ 1)

/-- Two labellings agree off the sides of a hexagon when one is a relabelling of the other. -/
theorem forall_eq_iff_relabel {E : Type*} (h : Hexagon E) (c c' : E → Bool) :
    (∀ e, (∀ k, h.side k ≠ e) → c' e = c e) ↔ h.relabel c' (c ∘ h.side) = c := by
  refine ⟨fun H => funext fun e => ?_, fun H e he => ?_⟩
  · by_cases he : ∃ k, h.side k = e
    · obtain ⟨k, rfl⟩ := he
      simp
    · push Not at he
      rw [h.relabel_of_forall_ne _ _ he, H e he]
  · rw [← H, h.relabel_of_forall_ne _ _ he]

/-- The loops of the model act on the values of a string net by relabelling the sides. -/
theorem loopOperator_toState_apply (a : Bool) (f : ZMod L × ZMod L)
    {φ : (Edge L → Bool) → ℂ} (hφ : φ ∈ stringNets L L ℂ) (c' : Labelling L) :
    loopOperator p.s a f (toState φ) c' =
      ∑ x, labelledWeight p a (c'.1 ∘ (face hL hL f).leg) x (c'.1 ∘ (face hL hL f).side) *
        φ ((face hL hL f).relabel c'.1 x) := by
  classical
  set h := face hL hL f with hh
  have entry : ∀ c : Labelling L,
      (if ∀ e, (∀ k, plaquetteSide f k ≠ e) → c'.1 e = c.1 e then
        ∏ k, fSymbol p.s (c'.1 (plaquetteSide f k)) a
          (c.1 (plaquetteSide f (k + 1))) (c.1 (plaquetteLeg f k))
          (c.1 (plaquetteSide f k)) (c'.1 (plaquetteSide f (k + 1)))
      else 0) * φ c.1 = ∑ x, if h.relabel c'.1 x = c.1 then
        labelledWeight p a (c'.1 ∘ h.leg) x (c'.1 ∘ h.side) * φ c.1 else 0 := by
    intro c
    have agree : (∀ e, (∀ k, plaquetteSide f k ≠ e) → c'.1 e = c.1 e) ↔
        h.relabel c'.1 (c.1 ∘ h.side) = c.1 := forall_eq_iff_relabel h c.1 c'.1
    rw [Finset.sum_eq_single (c.1 ∘ h.side)]
    · by_cases H : h.relabel c'.1 (c.1 ∘ h.side) = c.1
      · have hleg : c'.1 ∘ h.leg = c.1 ∘ h.leg := funext fun k => by
          rw [Function.comp_apply, Function.comp_apply]
          conv_rhs => rw [← H]
          rw [h.relabel_leg]
        rw [if_pos H, if_pos (agree.2 H), hleg]
        simp only [fSymbol_eq]
        rfl
      · rw [if_neg H, if_neg fun e => H (agree.1 e), zero_mul]
    · rintro x - hx
      exact if_neg fun e => hx (by rw [← e]; exact funext fun k => (h.relabel_side _ x k).symm)
    · simp
  have expand : loopOperator p.s a f (toState φ) c' = ∑ c : Labelling L, _ :=
    Finset.sum_congr rfl fun c _ => entry c
  rw [expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsAdmissible (h.relabel c'.1 x)
  · rw [Finset.sum_eq_single ⟨_, hx⟩ (fun c _ hc => if_neg fun e => hc (Subtype.ext e.symm))
      (by simp), if_pos rfl]
  · rw [hφ _ fun H => hx ((isAdmissible_unroll_self _).1 H), mul_zero]
    exact Finset.sum_eq_zero fun c _ => if_neg fun e => hx (by rw [e]; exact c.2)

/-- The weight of the trivial loop is symmetric. -/
theorem labelledWeight_false_comm (l x x' : Fin 6 → Bool) :
    labelledWeight p false l x x' = labelledWeight p false l x' x :=
  Finset.prod_congr rfl fun i _ => by
    generalize x i = u, x (i + 1) = v, x' i = u', x' (i + 1) = v', l i = w
    cases u <;> cases v <;> cases u' <;> cases v' <;> simp [labelledCorner]

/-- The trivial loop of the model is the identity. -/
theorem loopOperator_false (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    loopOperator p.s false f = 1 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_toState_eq v
  ext c'
  rw [loopOperator_toState_apply p hL false f hφ, Module.End.one_apply, toState_apply]
  simp only [labelledWeight_false_comm p _ _ (c'.1 ∘ _)]
  rw [Hexagon.sum_labelledWeight_false, if_pos]
  exact admissibleAt_of_isAdmissible hL hL f ((isAdmissible_unroll_self c'.1).2 c'.2)

/-- The `τ` loop of the model is the loop of the face on string nets. -/
theorem loopOperator_true (f : ZMod L × ZMod L)
    {φ : (Edge L → Bool) → ℂ} (hφ : φ ∈ stringNets L L ℂ) :
    loopOperator p.s true f (toState φ) = toState ((face hL hL f).loop p φ) := by
  ext c'
  rw [loopOperator_toState_apply p hL true f hφ, toState_apply, Hexagon.loop_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [labelledWeight_true, weight_comm, Hexagon.weightAt]

/-- The plaquette operator of the model is `(1 + d B) / (1 + d²)`, with `B` the loop of the
face. -/
theorem plaquetteOperator_toState (f : ZMod L × ZMod L)
    {φ : (Edge L → Bool) → ℂ} (hφ : φ ∈ stringNets L L ℂ) :
    plaquetteOperator p.s f (toState φ) =
      toState ((1 + p.d ^ 2)⁻¹ • fixing p (face hL hL f) φ) := by
  rw [plaquetteOperator, Fintype.sum_bool, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, loopOperator_true p hL f hφ, loopOperator_false p hL,
    Module.End.one_apply, fixing_apply, map_smul, map_add, map_smul]
  simp only [labelDim, if_true, Bool.false_eq_true, if_false, Param.d]
  match_scalars <;> field_simp

/-- The number `1 + d²` is not zero. -/
theorem one_add_d_sq_ne_zero : 1 + p.d ^ 2 ≠ 0 := fun h => by
  have hd : p.d = -2 := by linear_combination h - p.d_sq
  rw [hd] at h
  norm_num at h

/-- A plaquette operator fixes a state exactly when the face fixes its string net. -/
theorem plaquetteOperator_toState_eq_iff (f : ZMod L × ZMod L)
    {φ : (Edge L → Bool) → ℂ} (hφ : φ ∈ stringNets L L ℂ) :
    plaquetteOperator p.s f (toState φ) = toState φ ↔ (face hL hL f).IsFixed p φ := by
  obtain ⟨hmem, hfix⟩ := isFixed_fixing p hL hL f hφ
  rw [plaquetteOperator_toState p hL f hφ, toState_inj (Submodule.smul_mem _ _ hmem) hφ]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Hexagon.IsFixed, ← h, map_smul, hfix, smul_comm]
  · rw [fixing_apply, h, smul_smul, ← sq, ← one_smul ℂ φ, smul_smul, mul_one, ← add_smul,
      smul_smul, inv_mul_cancel₀ (one_add_d_sq_ne_zero p)]

/-- The plaquette operators are idempotent. -/
theorem isIdempotentElem_plaquetteOperator (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    IsIdempotentElem (plaquetteOperator p.s f) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_toState_eq v
  obtain ⟨hmem, hfix⟩ := isFixed_fixing p hL hL f hφ
  rw [Module.End.mul_apply, plaquetteOperator_toState p hL f hφ,
    plaquetteOperator_toState_eq_iff p hL f (Submodule.smul_mem _ _ hmem), Hexagon.IsFixed,
    map_smul, hfix, smul_comm]

/-- The plaquette operators commute. -/
theorem commute_plaquetteOperator (h3 : 3 ≤ L) (f g : ZMod L × ZMod L) :
    Commute (plaquetteOperator p.s f) (plaquetteOperator p.s g) := by
  have hL : L ≠ 1 := by omega
  refine LinearMap.ext fun v => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_toState_eq v
  have hmem := fun f => Submodule.smul_mem _ (1 + p.d ^ 2)⁻¹ (isFixed_fixing p hL hL f hφ).1
  rw [Module.End.mul_apply, Module.End.mul_apply, plaquetteOperator_toState p hL f hφ,
    plaquetteOperator_toState p hL g hφ, plaquetteOperator_toState p hL f (hmem g),
    plaquetteOperator_toState p hL g (hmem f), map_smul, map_smul]
  simp only [fixing_apply, map_add, map_smul, loop_face_comm p h3 h3 f g φ]
  module

/-- At unit coupling the Hamiltonian, less one for each face, is minus the sum of the plaquette
operators. -/
theorem hamiltonian_one_sub (s : ℂ) :
    hamiltonian (L := L) 1 s - ((L : ℂ) ^ 2) • 1 =
      -∑ f : ZMod L × ZMod L, plaquetteOperator s f := by
  rw [hamiltonian, one_smul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  rw [sq]
  abel

/-- The common fixed space of the plaquette operators has dimension four. -/
theorem finrank_fixed_plaquetteOperator (h3 : 3 ≤ L) :
    Module.finrank ℂ (⨅ f : ZMod L × ZMod L, LinearMap.ker (plaquetteOperator p.s f - 1) :
      Submodule ℂ (EuclideanSpace ℂ (Labelling L))) = 4 := by
  have hL : L ≠ 1 := by omega
  rw [← finrank_groundStates p h3 h3]
  have hmap : (⨅ f : ZMod L × ZMod L, LinearMap.ker (plaquetteOperator p.s f - 1)) =
      (groundStates p hL hL).map toState := by
    ext v
    obtain ⟨φ, hφ, rfl⟩ := exists_toState_eq v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      sub_eq_zero, plaquetteOperator_toState_eq_iff p hL _ hφ]
    refine ⟨fun h => ⟨φ, (mem_groundStates p).2 ⟨hφ, h⟩, rfl⟩, ?_⟩
    rintro ⟨ψ, hψ, h⟩
    obtain ⟨hψ1, hψ2⟩ := (mem_groundStates p).1 hψ
    rwa [← (toState_inj hψ1 hφ).1 h]
  rw [hmap, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
  exact Subtype.ext ((toState_inj ((mem_groundStates p).1 hφ).1 ((mem_groundStates p).1 hψ).1).1 h)

/-- All edges labelled `τ`, except three alternate sides of the plaquette `f`. -/
def alternate (f : ZMod L × ZMod L) (e : Edge L) : Bool :=
  !(decide (e = plaquetteSide f 0) || decide (e = plaquetteSide f 2) ||
    decide (e = plaquetteSide f 4))

omit [NeZero L] in
/-- All `τ` but three alternate sides of a plaquette is admissible. -/
theorem isAdmissible_alternate (h1 : (1 : ZMod L) ≠ 0) (f : ZMod L × ZMod L) :
    IsAdmissible (alternate f) := by
  obtain ⟨i, j⟩ := f
  intro i' j'
  simp only [alternate, plaquetteSide, vertexAllowed, Matrix.cons_val_zero,
    Prod.mk.injEq, Fin.reduceEq, false_and, decide_false, Bool.or_false, Bool.false_or, true_and,
    Matrix.cons_val_two, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg,
    add_left_inj]
  constructor
  · by_cases h0 : i' = i <;> by_cases h2 : j' = j <;> simp [h0, h2, h1]
    omega
  · by_cases h0 : i' = i <;> by_cases h2 : j' = j <;> simp [h0, h2, h1]
    omega

omit [NeZero L] in
/-- A plaquette whose sides include three alternate sides of `f` is `f`. -/
theorem eq_of_plaquetteSide (_h1 : (1 : ZMod L) ≠ 0) {f g : ZMod L × ZMod L} {x y z : Fin 6}
    (hx : plaquetteSide g x = plaquetteSide f 0)
    (hy : plaquetteSide g y = plaquetteSide f 2)
    (hz : plaquetteSide g z = plaquetteSide f 4) : g = f := by
  obtain ⟨i, j⟩ := f
  obtain ⟨i', j'⟩ := g
  fin_cases x <;> simp [plaquetteSide, Prod.ext_iff] at hx <;>
    fin_cases y <;> simp [plaquetteSide, Prod.ext_iff] at hy <;>
    fin_cases z <;> simp [plaquetteSide, Prod.ext_iff] at hz <;> grind

/-- The entry of a plaquette operator between two different labellings. -/
theorem plaquetteOperator_single (hL : L ≠ 1) (g : ZMod L × ZMod L) {c c' : Labelling L}
    (hne : c' ≠ c) :
    plaquetteOperator p.s g (EuclideanSpace.single c 1) c' =
      (p.d / (1 + p.d ^ 2)) *
        if ∀ e, (∀ k, plaquetteSide g k ≠ e) → c'.1 e = c.1 e then
          ∏ k, fSymbol p.s (c'.1 (plaquetteSide g k)) true
            (c.1 (plaquetteSide g (k + 1))) (c.1 (plaquetteLeg g k))
            (c.1 (plaquetteSide g k)) (c'.1 (plaquetteSide g (k + 1)))
        else 0 := by
  rw [plaquetteOperator, Fintype.sum_bool, loopOperator_false p hL, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, loopOperator]
  simp [Matrix.toLpLin_apply, hne, labelDim, Param.d, ← pow_mul]

/-- Between all `τ` and all `τ` but three alternate sides of `f`, the plaquette operator of `f` has
the same entry in both directions, a multiple of `s⁻³`, and every other plaquette operator has the
entry zero. -/
theorem exists_plaquetteOperator_single (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    ∃ c c' : Labelling L,
      (plaquetteOperator p.s f (EuclideanSpace.single c 1) c' =
          p.d / (1 + p.d ^ 2) * p.sInv ^ 3 ∧
        plaquetteOperator p.s f (EuclideanSpace.single c' 1) c =
          p.d / (1 + p.d ^ 2) * p.sInv ^ 3) ∧
      ∀ g, g ≠ f → plaquetteOperator p.s g (EuclideanSpace.single c 1) c' = 0 ∧
        plaquetteOperator p.s g (EuclideanSpace.single c' 1) c = 0 := by
  have h1 : (1 : ZMod L) ≠ 0 := fun h =>
    hL (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 L).1 (by simpa using h)))
  have hinj : ∀ x y, plaquetteSide f x = plaquetteSide f y ↔ x = y :=
    fun x y => (faceSide_injective hL hL f).eq_iff
  have hne : ∀ x y, plaquetteLeg f x ≠ plaquetteSide f y :=
    faceLeg_ne_faceSide hL hL f
  let c : Labelling L := ⟨fun _ => true, fun _ _ => ⟨rfl, rfl⟩⟩
  let c' : Labelling L := ⟨alternate f, isAdmissible_alternate h1 f⟩
  have hside : ∀ k, c'.1 (plaquetteSide f k) =
      ![false, true, false, true, false, true] k := by
    intro k
    fin_cases k <;> simp [c', alternate, hinj]
  have hleg : ∀ k, c'.1 (plaquetteLeg f k) = true := by
    intro k
    simp [c', alternate, hne]
  have hout : ∀ e, (∀ k, plaquetteSide f k ≠ e) → c'.1 e = true := fun e he => by
    have he' : ∀ k, ¬ e = plaquetteSide f k := fun k h => he k h.symm
    simp [c', alternate, he']
  have hcc : c' ≠ c := fun h => by
    have := congrFun (congrArg Subtype.val h) (plaquetteSide f 0)
    rw [hside] at this
    exact Bool.false_ne_true this
  refine ⟨c, c', ⟨?_, ?_⟩, fun g hg => ?_⟩
  · rw [plaquetteOperator_single p hL f hcc, if_pos hout]
    refine congrArg _ ?_
    simp only [fSymbol_eq, hside]
    simp [Fin.prod_univ_six, c, labelledCorner, corner, admissible, block]
    ring
  · rw [plaquetteOperator_single p hL f hcc.symm, if_pos fun e he => (hout e he).symm]
    refine congrArg _ ?_
    simp only [fSymbol_eq, hside, hleg]
    simp [Fin.prod_univ_six, c, labelledCorner, corner, admissible, block]
    ring
  · have key : ¬ ∀ e, (∀ k, plaquetteSide g k ≠ e) → c'.1 e = true := by
      intro h
      have hmem : ∀ k, k = 0 ∨ k = 2 ∨ k = 4 →
          ∃ x, plaquetteSide g x = plaquetteSide f k := by
        intro k hk
        by_contra hx
        push Not at hx
        have := h _ hx
        rw [hside] at this
        rcases hk with rfl | rfl | rfl <;> exact absurd this (by decide)
      obtain ⟨x, hx⟩ := hmem 0 (Or.inl rfl)
      obtain ⟨y, hy⟩ := hmem 2 (Or.inr (Or.inl rfl))
      obtain ⟨z, hz⟩ := hmem 4 (Or.inr (Or.inr rfl))
      exact hg (eq_of_plaquetteSide h1 hx hy hz)
    rw [plaquetteOperator_single p hL g hcc, plaquetteOperator_single p hL g hcc.symm, if_neg key,
      if_neg fun h => key fun e he => (h e he).symm, mul_zero]
    exact ⟨rfl, rfl⟩

/-- The entries of a Hermitian operator in the two directions are conjugate. -/
theorem conj_apply_of_isSymmetric {T : Module.End ℂ (EuclideanSpace ℂ (Labelling L))}
    (hT : T.IsSymmetric) (c c' : Labelling L) :
    (starRingEnd ℂ) (T (EuclideanSpace.single c 1) c') = T (EuclideanSpace.single c' 1) c := by
  have := hT (EuclideanSpace.single c 1) (EuclideanSpace.single c' 1)
  rwa [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left, map_one, one_mul,
    one_mul] at this

section Imaginary

variable (hs : (starRingEnd ℂ) p.s = -p.s)
include hs

/-- For imaginary `s` the common entry of a plaquette operator is not real. -/
theorem conj_entry_ne :
    (starRingEnd ℂ) (p.d / (1 + p.d ^ 2) * p.sInv ^ 3) ≠ p.d / (1 + p.d ^ 2) * p.sInv ^ 3 := by
  have h : (starRingEnd ℂ) (p.d / (1 + p.d ^ 2) * p.sInv ^ 3) =
      -(p.d / (1 + p.d ^ 2) * p.sInv ^ 3) := by
    simp only [Param.sInv, Param.d, map_pow, map_sub, map_mul, map_div₀, map_add, map_one, hs]
    ring
  rw [h, ne_eq, CharZero.neg_eq_self_iff]
  exact mul_ne_zero (div_ne_zero p.isUnit_d.ne_zero (one_add_d_sq_ne_zero p))
    (pow_ne_zero 3 fun h0 => by simpa [h0] using p.s_mul_sInv)

/-- A plaquette operator is not Hermitian. -/
theorem not_isSymmetric_plaquetteOperator (hL : L ≠ 1) (f : ZMod L × ZMod L) :
    ¬ (plaquetteOperator p.s f).IsSymmetric := fun h => by
  obtain ⟨c, c', ⟨h1, h2⟩, -⟩ := exists_plaquetteOperator_single p hL f
  have := conj_apply_of_isSymmetric h c c'
  rw [h1, h2] at this
  exact conj_entry_ne p hs this

/-- Minus the sum of the plaquette operators is not Hermitian. -/
theorem not_isSymmetric_neg_sum_plaquetteOperator (hL : L ≠ 1) :
    ¬ (-∑ f : ZMod L × ZMod L, plaquetteOperator p.s f).IsSymmetric := fun h => by
  obtain ⟨c, c', ⟨h1, h2⟩, h3⟩ := exists_plaquetteOperator_single p hL 0
  have := conj_apply_of_isSymmetric h c c'
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, PiLp.neg_apply, WithLp.ofLp_sum,
    Finset.sum_apply, map_neg, neg_inj] at this
  rw [Finset.sum_eq_single 0 (fun g _ hg => (h3 g hg).1) (by simp),
    Finset.sum_eq_single 0 (fun g _ hg => (h3 g hg).2) (by simp), h1, h2] at this
  exact conj_entry_ne p hs this

end Imaginary

end SharedLemmas.GoldenNet
