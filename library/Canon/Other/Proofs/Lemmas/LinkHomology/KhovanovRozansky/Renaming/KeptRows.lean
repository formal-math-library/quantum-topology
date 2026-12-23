import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Points
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The arc that is kept on a circle does not matter

Excluding all marks but one on each edge and circle keeps one arc on each circle. Of two choices
of that arc the projections of a cycle of the factorizations differ by a boundary: a derivation in
the marks of the circle, which sends the difference of the ends of each arc to the difference of
the two choices, gives the chain that bounds it.

## Main results

* `LinkMarking.forgetAlong_sub_mem`: two projections of a cycle differ by a boundary.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

/-- The sign of a factor is kept by an increasing map of the factors. -/
lemma koszulSign_image {R : Type*} [CommRing R] {m m' : ℕ} {g : Fin m → Fin m'}
    (hg : StrictMono g) (S : Finset (Fin m)) (r : Fin m) :
    (koszulSign (S.image g) (g r) : R) = koszulSign S r := by
  unfold koszulSign
  rw [Finset.filter_image, Finset.card_image_of_injective _ hg.injective]
  simp only [hg.lt_iff_lt]

lemma koszulDifferential_apply' {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m → R)
    (f : Finset (Fin m) → R) (S : Finset (Fin m)) :
    koszulDifferential a b f S =
      ∑ i, koszulSign S i * (if i ∈ S then a i else b i) * f (symmDiff S {i}) := by
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  rfl

lemma image_symmDiff_singleton {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (S : Finset α) (i : α) :
    symmDiff (S.image g) {g i} = (symmDiff S {i}).image g := by
  rw [Finset.image_symmDiff _ _ hg, Finset.image_singleton]

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

/-- The rows of the crossings and, on each circle, the arc that `σ` names. -/
def keptAlong (σ : Fin D.numFreeCircles → Fin μ.arcs.length) :
    Fin (KhovanovRozansky.numRows D) → Fin μ.numRows :=
  Fin.append (Fin.castAdd _) fun k => Fin.natAdd _ (σ k)

/-- The projection to the cube with one mark on each edge and circle that keeps the arcs `σ`. -/
def forgetAlong (σ : Fin D.numFreeCircles → Fin μ.arcs.length) : μ.Chain →ₗ[ℚ] CubeChain D where
  toFun v s S := μ.collapse (v s (S.image (μ.keptAlong σ)))
  map_add' v w := by funext s S; simp
  map_smul' q v := by
    funext s S
    exact map_rat_smul μ.collapse.toAddMonoidHom q _

lemma forget_eq_forgetAlong (h : ∀ k, 0 < μ.circleMarks k) :
    μ.forget h = μ.forgetAlong (μ.circleRow h) :=
  rfl

/-- The arc that `σ` names for a circle lies on it. -/
def IsCircleChoice (σ : Fin D.numFreeCircles → Fin μ.arcs.length) : Prop :=
  ∀ k, μ.IsOnCircle (σ k) k

variable {μ} {σ σ' : Fin D.numFreeCircles → Fin μ.arcs.length}

@[simp] lemma keptAlong_castAdd (r : Fin (D.numCrossings * 2)) :
    μ.keptAlong σ (Fin.castAdd _ r) = Fin.castAdd _ r :=
  Fin.append_left _ _ r

@[simp] lemma keptAlong_natAdd (k : Fin D.numFreeCircles) :
    μ.keptAlong σ (Fin.natAdd _ k) = Fin.natAdd _ (σ k) :=
  Fin.append_right _ _ k

lemma IsCircleChoice.strictMono (h : μ.IsCircleChoice σ) : StrictMono (μ.keptAlong σ) := by
  intro a b hab
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      rw [keptAlong_castAdd, keptAlong_castAdd]
      exact hab
    | right b =>
      rw [keptAlong_castAdd, keptAlong_natAdd]
      show (a : ℕ) < D.numCrossings * 2 + (σ b : ℕ)
      omega
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hab
      omega
    | right b =>
      simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] at hab
      simp only [keptAlong_natAdd, Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
      exact (h a).index_lt (h b) hab

variable (μ)

variable (n : ℕ) (s : Finset (Fin D.numCrossings))

lemma collapse_second_natAdd (j : Fin μ.arcs.length) :
    μ.collapse (μ.second s (Fin.natAdd _ j)) = 0 := by
  simp only [Marking.second, Fin.append_right, map_sub, collapse_arc, sub_self]

variable {μ}

lemma collapse_first_keptAlong (hσ : μ.IsCircleChoice σ) (r : Fin (KhovanovRozansky.numRows D)) :
    μ.collapse (μ.first n s (μ.keptAlong σ r)) = resolutionFirst D n s r := by
  induction r using Fin.addCases with
  | left r =>
    rw [keptAlong_castAdd]
    refine (congrArg μ.collapse (Fin.append_left _ _ r)).trans
      (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact Marking.map_crossingFirst μ.collapse n (μ.collapse_cornerVariable _) _
  | right k =>
    rw [keptAlong_natAdd]
    refine (congrArg μ.collapse (Fin.append_right _ _ (σ k))).trans
      (Eq.trans ?_ (Fin.append_right _ _ k).symm)
    obtain ⟨i, e⟩ := (hσ k).exists_eq
    rw [e, map_arcPolynomial, collapse_X, collapse_X]
    rfl

lemma collapse_second_keptAlong (r : Fin (KhovanovRozansky.numRows D)) :
    μ.collapse (μ.second s (μ.keptAlong σ r)) = resolutionSecond D s r := by
  induction r using Fin.addCases with
  | left r =>
    rw [keptAlong_castAdd]
    refine (congrArg μ.collapse (Fin.append_left _ _ r)).trans
      (Eq.trans ?_ (Fin.append_left _ _ r).symm)
    exact Marking.map_crossingSecond μ.collapse (μ.collapse_cornerVariable _) _
  | right k =>
    rw [keptAlong_natAdd, collapse_second_natAdd]
    exact (Fin.append_right _ (fun _ => (0 : MarkRing D)) k).symm

lemma rowDegree_keptAlong (r : Fin (KhovanovRozansky.numRows D)) :
    μ.rowDegree n s (μ.keptAlong σ r) = KhovanovRozansky.rowDegree D n s r := by
  induction r using Fin.addCases with
  | left r =>
    rw [keptAlong_castAdd]
    refine (Fin.append_left _ _ r).trans ?_
    unfold KhovanovRozansky.rowDegree
    rw [Fin.append_left]
    rfl
  | right k =>
    rw [keptAlong_natAdd]
    refine (Fin.append_right _ _ _).trans ?_
    unfold KhovanovRozansky.rowDegree
    rw [Fin.append_right]

/-! ### Derivations in the marks -/

variable (μ) (g : μ.InternalMark → ℚ)

/-- The derivation with values `g` at the marks, followed by setting the marks on each edge and
circle equal. -/
def markDerivation : μ.Ring →+ MarkRing D where
  toFun q := rename μ.toMark (∑ m, C (g m) * pderiv m (μ.plainEquiv q))
  map_zero' := by simp
  map_add' p q := by simp [mul_add, Finset.sum_add_distrib]

lemma markDerivation_mul (p q : μ.Ring) :
    μ.markDerivation g (p * q) =
      μ.markDerivation g p * μ.collapse q + μ.collapse p * μ.markDerivation g q := by
  simp only [markDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk, μ.collapse_eq]
  rw [← map_mul, ← map_mul, ← map_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine congrArg (rename μ.toMark) (Finset.sum_congr rfl fun m _ => ?_)
  rw [map_mul μ.plainEquiv, pderiv_mul]
  ring

lemma markDerivation_X (m : μ.InternalMark) : μ.markDerivation g (X m) = C (g m) := by
  classical
  simp only [markDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    show μ.plainEquiv (X m) = X m by simp [plainEquiv], pderiv_X]
  rw [Finset.sum_eq_single m (fun x _ hx => by rw [Pi.single_eq_of_ne hx.symm, mul_zero])
    (fun h => absurd (Finset.mem_univ m) h), Pi.single_eq_same, mul_one, rename_C]

/-- The polynomials on which the derivation vanishes. -/
def constants : Subring μ.Ring where
  carrier := {q | μ.markDerivation g q = 0}
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [markDerivation_mul, hp, hq, zero_mul, mul_zero, add_zero]
  one_mem' := by simp [markDerivation]
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [map_add, hp, hq, add_zero]
  zero_mem' := map_zero _
  neg_mem' {p} hp := by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [map_neg, hp, neg_zero]

lemma exists_coeff_of_coeff_markDerivation {q : μ.Ring} {a : Mark D →₀ ℕ}
    (h : (μ.markDerivation g q).coeff a ≠ 0) :
    ∃ b : μ.InternalMark →₀ ℕ, ((q.coeff b).coeff 0) ≠ 0 ∧ b.degree = a.degree + 1 := by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ h
  rw [coeff_sum] at hu
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [coeff_C_mul, coeff_pderiv, μ.coeff_plainEquiv] at hm
  exact ⟨u + Finsupp.single m 1, left_ne_zero_of_mul (right_ne_zero_of_mul hm), by
    rw [Finsupp.degree_mapDomain, map_add, Finsupp.degree_single]⟩

/-! ### Changing the arc on one circle -/

/-- The function on the marks of the circle `k` that rises by one along the arc out of the mark
`a` and falls by one along that out of the mark `b`. -/
def stepFunction (k : Fin D.numFreeCircles) (a b : ℕ) : μ.InternalMark → ℚ
  | .inl _ => 0
  | .inr ⟨f, i⟩ =>
    if (f : ℕ) = k then (if a < i.1 then 1 else 0) - (if b < i.1 then 1 else 0) else 0

lemma stepFunction_next {k : Fin D.numFreeCircles} {a b : ℕ} (ha : a < μ.circleMarks k)
    (hb : b < μ.circleMarks k) (i : Fin (μ.circleMarks k)) :
    μ.stepFunction k a b (μ.neighbour (.inr ⟨k, i⟩)) - μ.stepFunction k a b (.inr ⟨k, i⟩) =
      (if i.1 = a then 1 else 0) - (if i.1 = b then 1 else 0) := by
  obtain ⟨v, hv'⟩ : ∃ v, v = (i.1 + 1) % μ.circleMarks k := ⟨_, rfl⟩
  simp only [neighbour, stepFunction, if_true, ← hv']
  by_cases hi : i.1 + 1 < μ.circleMarks k
  · rw [Nat.mod_eq_of_lt hi] at hv'
    split_ifs <;> first | omega | norm_num
  · have hm : i.1 + 1 = μ.circleMarks k := by omega
    rw [hm, Nat.mod_self] at hv'
    split_ifs <;> first | omega | norm_num

lemma slotVariable_mem_constants (k : Fin D.numFreeCircles) (a b : ℕ)
    (y : Fin D.numCrossings × Fin 4) :
    μ.slotVariable y ∈ μ.constants (μ.stepFunction k a b) := by
  obtain ⟨x, i, e⟩ := μ.exists_slotVariable_eq y
  show μ.markDerivation _ (μ.slotVariable y) = 0
  rw [e, markDerivation_X]
  exact C_0

lemma koszulSign_mem_constants (S : Finset (Fin μ.numRows)) (r : Fin μ.numRows) :
    koszulSign S r ∈ μ.constants g :=
  pow_mem (neg_mem (one_mem _)) _

lemma row_mem_constants {k : Fin D.numFreeCircles} {a b : ℕ} (r : Fin μ.numRows)
    (hr : ∀ j, r = Fin.natAdd _ j → ¬ μ.IsOnCircle j k) :
    μ.first n s r ∈ μ.constants (μ.stepFunction k a b) ∧
      μ.second s r ∈ μ.constants (μ.stepFunction k a b) := by
  set Z := μ.constants (μ.stepFunction k a b)
  induction r using Fin.addCases with
  | left r =>
    let x : Fin 4 → Z := fun i =>
      ⟨μ.cornerVariable (finProdFinEquiv.symm r).1 i, μ.slotVariable_mem_constants k a b _⟩
    constructor
    · refine (congrArg (· ∈ Z) ((Fin.append_left _ _ r).trans
        (Marking.map_crossingFirst Z.subtype n (x := x) (fun _ => rfl) _).symm)).mpr ?_
      exact Subtype.coe_prop _
    · refine (congrArg (· ∈ Z) ((Fin.append_left _ _ r).trans
        (Marking.map_crossingSecond Z.subtype (x := x) (fun _ => rfl) _).symm)).mpr ?_
      exact Subtype.coe_prop _
  | right j =>
    obtain ⟨m, l, e, hm, hl⟩ : ∃ m l, μ.arcs.get j = (X m, X l) ∧
        μ.stepFunction k a b m = 0 ∧ μ.stepFunction k a b l = 0 := by
      obtain ⟨⟨x, i⟩ | ⟨f, i⟩, -, e⟩ := μ.mem_arcs.1 (List.get_mem μ.arcs j)
      · exact ⟨_, _, e, rfl, rfl⟩
      · have hf : f ≠ k := fun h => hr j rfl (h ▸ ⟨i, congrArg Prod.snd e⟩)
        have hf' : (f : ℕ) ≠ k := fun h => hf (Fin.ext h)
        exact ⟨_, _, e, if_neg hf', if_neg hf'⟩
    have hmZ : (X m : μ.Ring) ∈ Z := by
      show μ.markDerivation _ (X m) = 0
      rw [markDerivation_X, hm, C_0]
    have hlZ : (X l : μ.Ring) ∈ Z := by
      show μ.markDerivation _ (X l) = 0
      rw [markDerivation_X, hl, C_0]
    simp only [Marking.first, Marking.second, Fin.append_right, e]
    refine ⟨?_, sub_mem hmZ hlZ⟩
    have h := map_arcPolynomial Z.subtype n ⟨_, hmZ⟩ ⟨_, hlZ⟩
    exact (congrArg (· ∈ Z) h).mp (Subtype.coe_prop _)

variable {μ}

lemma markDerivation_second (s : Finset (Fin D.numCrossings)) (n : ℕ) {k : Fin D.numFreeCircles}
    {j₀ j₁ : Fin μ.arcs.length}
    {i₀ i₁ : Fin (μ.circleMarks k)} (h₀ : (μ.arcs.get j₀).2 = X (.inr ⟨k, i₀⟩))
    (h₁ : (μ.arcs.get j₁).2 = X (.inr ⟨k, i₁⟩)) (r : Fin μ.numRows) :
    μ.markDerivation (μ.stepFunction k i₁ i₀) (μ.second s r) =
      (if r = Fin.natAdd _ j₁ then 1 else 0) - (if r = Fin.natAdd _ j₀ then 1 else 0) := by
  classical
  by_cases hr : ∃ j, r = Fin.natAdd _ j ∧ μ.IsOnCircle j k
  · obtain ⟨j, rfl, hj⟩ := hr
    obtain ⟨i, e⟩ := hj.exists_eq
    have key : ∀ (j' : Fin μ.arcs.length) (i' : Fin (μ.circleMarks k)),
        (μ.arcs.get j').2 = X (.inr ⟨k, i'⟩) →
          (Fin.natAdd ((VirtualTangleDiagram.ofLinkDiagram D).numCrossings * 2) j = Fin.natAdd _ j'
            ↔ i.1 = i'.1) := by
      intro j' i' h'
      refine ⟨fun h => ?_, fun h => congrArg _ (μ.arc_ext ?_)⟩
      · rw [← (Fin.natAdd_inj _).1 h, e] at h'
        have := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (X_injective h'))).2
        exact congrArg Fin.val this
      · rw [h', e, Fin.ext h]
    simp only [Marking.second, Fin.append_right, e, map_sub, markDerivation_X]
    refine (C_sub ..).symm.trans ((congrArg C (μ.stepFunction_next i₁.2 i₀.2 i)).trans ?_)
    by_cases h : i.1 = i₁.1 <;> by_cases h' : i.1 = i₀.1
    all_goals
      first
      | rw [if_pos h, if_pos ((key j₁ i₁ h₁).2 h)]
      | rw [if_neg h, if_neg fun e => h ((key j₁ i₁ h₁).1 e)]
      first
      | rw [if_pos h', if_pos ((key j₀ i₀ h₀).2 h')]
      | rw [if_neg h', if_neg fun e => h' ((key j₀ i₀ h₀).1 e)]
      simp
  · have h0 : μ.markDerivation (μ.stepFunction k i₁ i₀) (μ.second s r) = 0 :=
      (μ.row_mem_constants n s r fun j hj hk => hr ⟨j, hj, hk⟩).2
    rw [h0, if_neg fun h => hr ⟨j₁, h, i₁, h₁⟩, if_neg fun h => hr ⟨j₀, h, i₀, h₀⟩, sub_zero]

/-- The chain that bounds the difference of two projections whose arcs differ on one circle. -/
def keptHomotopy (σ : Fin D.numFreeCircles → Fin μ.arcs.length) (g : μ.InternalMark → ℚ)
    (k : Fin D.numFreeCircles) (v : μ.Chain) : CubeChain D := fun s S =>
  if Fin.natAdd _ k ∈ S then
    koszulSign (S.erase (Fin.natAdd _ k)) (Fin.natAdd _ k) *
      μ.markDerivation g (v s ((S.erase (Fin.natAdd _ k)).image (μ.keptAlong σ)))
  else 0

lemma image_keptAlong_update {k : Fin D.numFreeCircles} {j : Fin μ.arcs.length}
    {S : Finset (Fin (KhovanovRozansky.numRows D))} (hk : Fin.natAdd _ k ∉ S) :
    S.image (μ.keptAlong (Function.update σ k j)) = S.image (μ.keptAlong σ) := by
  refine Finset.image_congr fun r hr => ?_
  induction r using Fin.addCases with
  | left r => exact (keptAlong_castAdd r).trans (keptAlong_castAdd r).symm
  | right r => simp [Function.update_of_ne (show r ≠ k from fun h => hk (h ▸ hr))]

/-- Moving the arc kept on one circle changes the projection of a cycle by the boundary of the
chain of the derivation. -/
lemma forgetAlong_update_sub {k : Fin D.numFreeCircles} {j₁ : Fin μ.arcs.length}
    (hσ : μ.IsCircleChoice σ) {i₀ i₁ : Fin (μ.circleMarks k)}
    (h₀ : (μ.arcs.get (σ k)).2 = X (.inr ⟨k, i₀⟩))
    (h₁ : (μ.arcs.get j₁).2 = X (.inr ⟨k, i₁⟩)) {v : μ.Chain}
    (hv : μ.totalDifferential n v = 0) :
    μ.forgetAlong (Function.update σ k j₁) v - μ.forgetAlong σ v =
      factorizationDifferential n D (keptHomotopy σ (μ.stepFunction k i₁ i₀) k v) := by
  classical
  set g := μ.stepFunction k i₁ i₀ with hgdef
  set κ : Fin (KhovanovRozansky.numRows D) := Fin.natAdd _ k with hκ
  set σ' := Function.update σ k j₁ with hσ'def
  have hσ' : μ.IsCircleChoice σ' := fun f => by
    by_cases hf : f = k
    · subst hf
      rw [hσ'def, Function.update_self]
      exact ⟨i₁, h₁⟩
    · rw [hσ'def, Function.update_of_ne hf]
      exact hσ f
  funext s S
  show _ = koszulDifferential (resolutionFirst D n s) (resolutionSecond D s) _ S
  rw [koszulDifferential_apply']
  by_cases hk : κ ∈ S
  · obtain ⟨T, hT, rfl⟩ : ∃ T, κ ∉ T ∧ S = insert κ T :=
      ⟨S.erase κ, Finset.notMem_erase κ S, (Finset.insert_erase hk).symm⟩
    set T' := T.image (μ.keptAlong σ) with hT'
    -- The derivation of the component of the differential at the rows of `T`.
    have hd : ∑ r, koszulSign T' r * (if r ∈ T' then μ.first n s r else μ.second s r) *
        v s (symmDiff T' {r}) = 0 := by
      rw [← koszulDifferential_apply']
      exact congrFun (congrFun hv s) T'
    have hd' := congrArg (μ.markDerivation g) hd
    rw [map_sum, map_zero] at hd'
    have hterm : ∀ r, μ.markDerivation g (koszulSign T' r *
        (if r ∈ T' then μ.first n s r else μ.second s r) * v s (symmDiff T' {r})) =
        koszulSign T' r * μ.markDerivation g (if r ∈ T' then μ.first n s r else μ.second s r) *
            μ.collapse (v s (symmDiff T' {r})) +
          koszulSign T' r * μ.collapse (if r ∈ T' then μ.first n s r else μ.second s r) *
            μ.markDerivation g (v s (symmDiff T' {r})) := fun r => by
      have h0 : μ.markDerivation g (koszulSign T' r) = 0 := μ.koszulSign_mem_constants g T' r
      rw [markDerivation_mul, markDerivation_mul, h0, zero_mul, zero_add, map_mul,
        map_koszulSign]
    simp only [hterm, Finset.sum_add_distrib] at hd'
    have hfirst : ∑ r, koszulSign T' r *
        μ.markDerivation g (if r ∈ T' then μ.first n s r else μ.second s r) *
          μ.collapse (v s (symmDiff T' {r})) =
        koszulSign T κ * (μ.forgetAlong σ' v s (insert κ T) - μ.forgetAlong σ v s
            (insert κ T)) := by
      have hval : ∀ r, μ.markDerivation g (if r ∈ T' then μ.first n s r else μ.second s r) =
          (if r = Fin.natAdd _ j₁ then 1 else 0) - (if r = Fin.natAdd _ (σ k) then 1 else 0) := by
        intro r
        by_cases hr : r ∈ T'
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
          have hoff : ∀ j, μ.keptAlong σ t = Fin.natAdd _ j → ¬ μ.IsOnCircle j k := by
            intro j hj hjk
            induction t using Fin.addCases with
            | left t =>
              rw [keptAlong_castAdd] at hj
              have e : (t : ℕ) = D.numCrossings * 2 + j := congrArg Fin.val hj
              have := t.2
              omega
            | right t =>
              rw [keptAlong_natAdd] at hj
              obtain rfl := (Fin.natAdd_inj _).1 hj
              obtain rfl := (hσ t).eq hjk
              exact hT ht
          rw [if_pos hr, (μ.row_mem_constants n s _ hoff).1, if_neg, if_neg, sub_zero]
          · exact fun h => hoff _ h ⟨i₀, h₀⟩
          · exact fun h => hoff _ h ⟨i₁, h₁⟩
        · rw [if_neg hr, hgdef, markDerivation_second s n h₀ h₁]
      simp only [hval, mul_sub, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hone : ∀ ρ : Fin D.numFreeCircles → Fin μ.arcs.length, μ.IsCircleChoice ρ →
          T.image (μ.keptAlong ρ) = T' →
          koszulSign T' (Fin.natAdd _ (ρ k)) *
              μ.collapse (v s (symmDiff T' {Fin.natAdd _ (ρ k)})) =
            koszulSign T κ * μ.forgetAlong ρ v s (insert κ T) := by
        intro ρ hρ hρT
        rw [← hρT, ← keptAlong_natAdd (σ := ρ), koszulSign_image hρ.strictMono]
        refine congrArg (koszulSign T κ * ·) (congrArg (fun U => μ.collapse (v s U)) ?_)
        rw [image_symmDiff_singleton hρ.strictMono.injective]
        congr 1
        ext r
        by_cases hr : r = κ <;> simp [hr, hT, ← hκ, Finset.mem_symmDiff]
      have e₁ := hone σ' hσ' (image_keptAlong_update hT)
      rw [hσ'def, Function.update_self, ← hσ'def] at e₁
      rw [e₁, hone σ hσ rfl]
    have hsecond : ∑ r, koszulSign T' r *
        μ.collapse (if r ∈ T' then μ.first n s r else μ.second s r) *
          μ.markDerivation g (v s (symmDiff T' {r})) =
        ∑ i, koszulSign T i * (if i ∈ T then resolutionFirst D n s i else resolutionSecond D s i) *
          μ.markDerivation g (v s ((symmDiff T {i}).image (μ.keptAlong σ))) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (μ.keptAlong σ))) ?_,
        Finset.sum_image fun a _ b _ h => hσ.strictMono.injective h]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hT', koszulSign_image hσ.strictMono, image_symmDiff_singleton hσ.strictMono.injective,
          apply_ite μ.collapse, collapse_first_keptAlong n s hσ, collapse_second_keptAlong]
        simp only [hσ.strictMono.injective.mem_finset_image]
      · intro r _ hr
        have hrT : r ∉ T' := fun h => hr (Finset.image_subset_image (Finset.subset_univ T) h)
        obtain ⟨j, rfl⟩ : ∃ j, r = Fin.natAdd _ j := by
          induction r using Fin.addCases with
          | left r => exact absurd (Finset.mem_image.2 ⟨_, Finset.mem_univ _,
              keptAlong_castAdd r⟩) hr
          | right j => exact ⟨j, rfl⟩
        rw [if_neg hrT, collapse_second_natAdd, mul_zero, zero_mul]
    rw [hfirst, hsecond] at hd'
    -- The differential of the bounding chain at the same rows.
    have hR : ∀ i, koszulSign (insert κ T) i *
        (if i ∈ insert κ T then resolutionFirst D n s i else resolutionSecond D s i) *
          keptHomotopy σ g k v s (symmDiff (insert κ T) {i}) =
        -(koszulSign T κ * (koszulSign T i *
          (if i ∈ T then resolutionFirst D n s i else resolutionSecond D s i) *
            μ.markDerivation g (v s ((symmDiff T {i}).image (μ.keptAlong σ))))) := by
      intro i
      by_cases hi : i = κ
      · subst hi
        have h2 : resolutionSecond D s κ = 0 := Fin.append_right _ _ k
        have hmem : κ ∉ symmDiff (insert κ T) {κ} := by simp [Finset.mem_symmDiff]
        rw [keptHomotopy, if_neg hmem, if_neg hT, h2]
        ring
      · have hmem : κ ∈ symmDiff (insert κ T) {i} := by simp [Finset.mem_symmDiff, Ne.symm hi]
        have herase : (symmDiff (insert κ T) {i}).erase κ = symmDiff T {i} := by
          ext r
          by_cases hr : r = κ
          · simp [hr, hT, Finset.mem_symmDiff, Ne.symm hi]
          · simp [hr, Finset.mem_symmDiff]
        have hins : insert κ T = symmDiff T {κ} := by
          ext r
          by_cases hr : r = κ <;> simp [hr, hT, Finset.mem_symmDiff]
        rw [keptHomotopy, if_pos hmem, herase]
        simp only [Finset.mem_insert, hi, false_or]
        rw [hins, koszulSign_symmDiff, koszulSign_symmDiff]
        rcases lt_or_gt_of_ne hi with h | h
        · rw [if_pos h, if_neg (asymm h)]
          ring
        · rw [if_neg (asymm h), if_pos h]
          ring
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => hR i).symm
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    show μ.forgetAlong σ' v s (insert κ T) - μ.forgetAlong σ v s (insert κ T) = _
    linear_combination (koszulSign T κ : MarkRing D) * hd' -
      (μ.forgetAlong σ' v s (insert κ T) - μ.forgetAlong σ v s (insert κ T)) *
        koszulSign_mul_self (R := MarkRing D) T κ
  · have h0 : ∀ i, koszulSign S i * (if i ∈ S then resolutionFirst D n s i
        else resolutionSecond D s i) * keptHomotopy σ g k v s (symmDiff S {i}) = 0 := by
      intro i
      by_cases hi : i = κ
      · rw [if_neg (hi ▸ hk), hi, show resolutionSecond D s κ = 0 from Fin.append_right _ _ k,
          mul_zero, zero_mul]
      · have hmem : κ ∉ symmDiff S {i} := by simp [Finset.mem_symmDiff, hk, Ne.symm hi]
        rw [show keptHomotopy σ g k v s (symmDiff S {i}) = 0 from if_neg hmem, mul_zero]
    refine Eq.trans ?_ (Finset.sum_eq_zero fun i _ => h0 i).symm
    show μ.collapse (v s (S.image _)) - μ.collapse (v s (S.image _)) = 0
    rw [image_keptAlong_update hk, sub_self]

lemma keptHomotopy_mem_cubePart {k : Fin D.numFreeCircles} {p : ZMod 2} {i j : ℤ} {v : μ.Chain}
    (hσ : μ.IsCircleChoice σ) (hv : v ∈ μ.part n p i j) :
    keptHomotopy σ g k v ∈ cubePart n D (p + 1) i (j - (n + 1)) := by
  intro s
  have key : ∀ S a, (keptHomotopy σ g k v s S).coeff a ≠ 0 →
      Fin.natAdd _ k ∈ S ∧ ∃ b, ((v s ((S.erase (Fin.natAdd _ k)).image
        (μ.keptAlong σ))).coeff b).coeff 0 ≠ 0 ∧ b.degree = a.degree + 1 := by
    intro S a h
    unfold keptHomotopy at h
    split at h
    · next hS =>
      refine ⟨hS, μ.exists_coeff_of_coeff_markDerivation g ?_⟩
      unfold koszulSign at h
      rcases neg_one_pow_eq_or (MarkRing D)
        (((S.erase (Fin.natAdd (D.numCrossings * 2) k)).filter
          fun r => Fin.natAdd (D.numCrossings * 2) k < r).card) with e | e <;>
        rw [e] at h <;> simpa using h
    · exact absurd (coeff_zero a) h
  constructor
  · intro hi
    funext S
    ext a
    by_contra h
    obtain ⟨-, b, hb, -⟩ := key S a (by simpa using h)
    exact hi (hv s _ b 0 hb).2.1
  · intro S a h
    obtain ⟨hS, b, hb, hdeg⟩ := key S a h
    obtain ⟨hp, -, hj⟩ := hv s _ b 0 hb
    rw [Finset.card_image_of_injective _ hσ.strictMono.injective] at hp
    rw [Finset.sum_image fun a _ b _ e => hσ.strictMono.injective e,
      Finset.sum_congr rfl fun r _ => rowDegree_keptAlong n s r, hdeg] at hj
    refine ⟨?_, ?_⟩
    · rw [← Finset.card_erase_add_one hS, Nat.cast_add, hp, Nat.cast_one]
    · rw [basisDegree, ← Finset.sum_erase_add _ _ hS,
        show KhovanovRozansky.rowDegree D n s (Fin.natAdd _ k) = 1 - (n : ℤ) from
          Fin.append_right _ _ k]
      push_cast at hj ⊢
      linarith

/-- Two projections of a cycle of the factorizations differ by a boundary. -/
theorem forgetAlong_sub_mem (hσ : μ.IsCircleChoice σ) (hσ' : μ.IsCircleChoice σ') {i j : ℤ}
    {v : μ.Chain} (hpart : v ∈ μ.part n (resolutionParity D) i j)
    (hv : μ.totalDifferential n v = 0) :
    μ.forgetAlong σ' v - μ.forgetAlong σ v ∈ factorizationBoundaries n D i j := by
  classical
  suffices H : ∀ t : Finset (Fin D.numFreeCircles), μ.forgetAlong (t.piecewise σ' σ) v -
      μ.forgetAlong σ v ∈ factorizationBoundaries n D i j by
    simpa using H Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.piecewise_insert, ← sub_add_sub_cancel _ (μ.forgetAlong (t.piecewise σ' σ) v)]
    refine add_mem ?_ ih
    have hch : μ.IsCircleChoice (t.piecewise σ' σ) := fun f => by
      by_cases hf : f ∈ t <;> simp [hf, hσ f, hσ' f]
    obtain ⟨i₀, h₀⟩ := hch k
    obtain ⟨i₁, h₁⟩ := hσ' k
    rw [forgetAlong_update_sub n hch h₀ h₁ hv]
    exact Submodule.mem_map_of_mem (keptHomotopy_mem_cubePart n _ hch hpart)

end LinkMarking

end Canon.LinkHomology.KhovanovRozansky
