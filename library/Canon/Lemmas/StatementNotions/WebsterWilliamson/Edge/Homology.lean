import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Graded
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulModel

/-!
# Triply graded homology from the Koszul complexes of a closed braid

The Koszul homologies of the vertices of the cube of a closed braid, with the maps of the crossings,
form a complex. Its cohomology is the triply graded homology of the Rouquier complex of the braid.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.nonempty_tripleHomology_equiv`: the cohomology of the cube.
-/

universe v

open MvPolynomial Soergel

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {K : Type} [CommRing K] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {T : Finset (Fin w.length)} {a : Fin w.length}

theorem relation_special (T : Finset (Fin w.length)) (a : Fin w.length) :
    relation K w T (special a) = (X (a.castSucc, fst a) - X (a.succ, fst a)) *
      (if IsTriangular T a then 1 else character K a) := by
  rw [special, relation_succ, if_pos rfl]

theorem relation_erase {b : Index w} (hb : b ≠ special a) :
    relation K w (T.erase a) b = relation K w T b := by
  obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  cases r using Fin.cases with
  | zero => rw [relation_zero, relation_zero]
  | succ a' =>
    rw [relation_succ, relation_succ]
    by_cases hq : q = fst a'
    · have h : a' ≠ a := fun h => hb (special_eq_iff.2 ⟨h.symm, hq⟩).symm
      simp only [isTriangular_erase h]
    · rw [if_neg hq, if_neg hq]

theorem isTriangular_self (ha : a ∈ T) :
    (IsTriangular T a ↔ ¬ (w.get a).2) ∧ (IsTriangular (T.erase a) a ↔ (w.get a).2) := by
  rw [IsTriangular, IsTriangular]
  generalize (w.get a).2 = b
  cases b <;> simp [ha]

variable (K a) in
/-- The factor of the map of a crossing at a set of relations. -/
def crossFactor (B : Finset (Index w)) : Poly K w :=
  if (special a ∈ B ↔ (w.get a).2) then 1 else character K a

theorem cross_eq_mul (x : Finset (Index w) → Poly K w) (B : Finset (Index w)) :
    cross K a x B = crossFactor K a B * x B := by
  rw [cross, LinearMap.pi_apply, crossFactor]
  split_ifs
  · exact (one_mul _).symm
  · rfl

theorem relation_mul_crossFactor (ha : a ∈ T) {b : Index w} {B : Finset (Index w)} (hb : b ∉ B) :
    relation K w T b * crossFactor K a (insert b B) =
      crossFactor K a B * relation K w (T.erase a) b := by
  obtain ⟨h₁, h₂⟩ := isTriangular_self ha
  by_cases h : b = special a
  · subst h
    rw [relation_special, relation_special, crossFactor, crossFactor]
    simp only [h₁, h₂]
    generalize (w.get a).2 = c
    cases c <;> simp [hb, mul_comm]
  · have h' : special a ∈ insert b B ↔ special a ∈ B := by simp [Ne.symm h]
    rw [relation_erase h, crossFactor, crossFactor, mul_comm]
    simp only [h']

theorem diff_cross (ha : a ∈ T) (x : Finset (Index w) → Poly K w) :
    diff K w T (cross K a x) = cross K a (diff K w (T.erase a) x) := by
  funext B
  rw [cross_eq_mul, diff_eq_koszulOn, diff_eq_koszulOn, koszulOn_apply, koszulOn_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [cross_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    relation_mul_crossFactor ha (Finset.mem_sdiff.1 hb).2, mul_assoc, mul_smul_comm]

theorem isWeightedHomogeneous_crossFactor (B : Finset (Index w)) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (crossFactor K a B)
      (if (special a ∈ B ↔ (w.get a).2) then 0 else 2) := by
  rw [crossFactor]
  split_ifs
  · exact isWeightedHomogeneous_one K _
  · exact isWeightedHomogeneous_sub _ _

theorem halfWeight_erase (ha : a ∈ T) (B : Finset (Index w)) :
    halfWeight w (T.erase a) B =
      halfWeight w T B + if (special a ∈ B ↔ (w.get a).2) then 0 else 1 := by
  have h (T : Finset (Fin w.length)) : halfWeight w T B = missing w T + B.card +
      (Finset.univ.filter fun a => special a ∈ B ∧ ¬ IsTriangular T a).card := rfl
  obtain ⟨h₁, h₂⟩ := isTriangular_self ha
  have h₃ : ∑ b ∈ Finset.univ.erase a, (if special b ∈ B ∧ ¬ IsTriangular (T.erase a) b then 1
      else 0) = ∑ b ∈ Finset.univ.erase a, if special b ∈ B ∧ ¬ IsTriangular T b then 1 else 0 :=
    Finset.sum_congr rfl fun b hb => by simp only [isTriangular_erase (Finset.ne_of_mem_erase hb)]
  rw [h, h, missing_erase ha, Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    h₃]
  simp only [h₁, h₂]
  generalize (w.get a).2 = c
  by_cases hB : special a ∈ B <;> cases c <;> simp [hB] <;> ring

theorem cross_mem_cycles (ha : a ∈ T) {p : ℕ} {s : ℤ} {x : Finset (Index w) → Poly K w}
    (hx : x ∈ cycles K w (T.erase a) p s) : cross K a x ∈ cycles K w T p s := by
  obtain ⟨hx, hx'⟩ := mem_cycles.1 hx
  refine mem_cycles.2 ⟨mem_chains.2 fun B => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [cross_eq_mul]
    have h₁ := (isWeightedHomogeneous_crossFactor (K := K) (a := a) B).mul ((mem_chains.1 hx B).1 h)
    have h₂ : (if (special a ∈ B ↔ (w.get a).2) then 0 else 2) +
        (s - 2 * halfWeight w (T.erase a) B) = s - 2 * halfWeight w T B := by
      rw [halfWeight_erase ha]
      split_ifs
      · simp
      · push_cast
        ring
    exact h₂ ▸ h₁
  · rw [cross_eq_mul, (mem_chains.1 hx B).2 h, mul_zero]
  · rw [diff_cross ha, hx', map_zero]

theorem residue_cross (x : Finset (Index w) → Poly K w) (I : Finset (Fin n)) :
    residue K T (cross K a x) I = edge K T a (residue K (T.erase a) x I) := by
  have h : special a ∉ I.map (closing w).toEmbedding := fun h => by
    obtain ⟨q, -, h⟩ := Finset.mem_map.1 h
    exact special_ne h.symm
  have h₁ : crossFactor K a (I.map (closing w).toEmbedding) = factor K a := by
    rw [crossFactor, factor]
    simp only [h, false_iff, ite_not]
  exact congrArg (Ideal.Quotient.mk _) ((cross_eq_mul x _).trans (congrArg (· * _) h₁))

section Vertex

variable {σ σ' c : ℤ} {i j : ℕ}

variable (T) in
/-- A family of Koszul chains at a vertex. -/
def atVertex (z : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c) :
    Finset (Fin n) → LetterRing K T :=
  fun I => if h : I.card = j then (z ⟨I, h⟩ : part K w σ c).1 T else 0

theorem atVertex_apply (z : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c)
    (I : {I : Finset (Fin n) // I.card = j}) : atVertex T z I = (z I : part K w σ c).1 T :=
  dif_pos I.2

theorem atVertex_of_ne (z : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c)
    {I : Finset (Fin n)} (h : I.card ≠ j) : atVertex T z I = 0 :=
  dif_neg h

theorem atVertex_zero :
    atVertex T (0 : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c) = 0 := by
  funext I
  by_cases h : I.card = j
  · exact atVertex_apply (T := T) _ ⟨I, h⟩
  · exact atVertex_of_ne _ h

theorem closingDiff_atVertex (hj : i + 1 = j) (h : σ + 2 = σ')
    (z : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c) :
    closingDiff K T (atVertex T z) = atVertex T ((outer K w).koszul hj h c z) := by
  funext J
  refine (koszulOn_apply _ _ _ _).trans ?_
  by_cases hJ : J.card = i
  · refine Eq.trans ?_ (atVertex_apply (T := T) _ ⟨J, hJ⟩).symm
    let ev : (outer K w).X σ' c →ₗ[K] LetterRing K T :=
      LinearMap.proj T ∘ₗ (part K w σ' c).subtype
    refine Eq.trans ?_ (map_sum ev _ _).symm
    rw [Finset.sum_subtype (p := (· ∉ J)) (F := Subtype.fintype _) _ (by simp)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_zsmul, ← indexSign_insert_self]
    refine congrArg _ ?_
    have hq : (insert q.1 J).card = j := by rw [Finset.card_insert_of_notMem q.2, hJ, hj]
    rw [atVertex_apply (T := T) z ⟨_, hq⟩]
    exact sub_smul (X (0, q.1) : Poly K w) (X (Fin.last _, q.1)) _
  · refine (Finset.sum_eq_zero fun q hq => ?_).trans (atVertex_of_ne _ hJ).symm
    rw [atVertex_of_ne, smul_zero, smul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hq).2]
    omega

theorem closingDiff_atVertex_zero (z : {I : Finset (Fin n) // I.card = 0} → (outer K w).X σ c) :
    closingDiff K T (atVertex T z) = 0 := by
  funext J
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [atVertex_of_ne _ (Finset.card_ne_zero_of_mem (Finset.mem_insert_self q J)), smul_zero,
    smul_zero]

theorem atVertex_injective {z z' : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c}
    (h : ∀ T, atVertex T z = atVertex T z') : z = z' :=
  funext fun I => Subtype.ext (funext fun T => by
    rw [← atVertex_apply, ← atVertex_apply, h])

theorem exists_atVertex_eq {p : ℕ} {s : ℤ} (hσ : s - 2 * p = σ)
    (ζ : ∀ T : Finset (Fin w.length), Finset (Fin n) → LetterRing K T)
    (h : ∀ T, (T.card : ℤ) = c + w.countP (·.2) → ζ T ∈ reduced K T p s)
    (h' : ∀ T, (T.card : ℤ) ≠ c + w.countP (·.2) → ζ T = 0) :
    ∃ z : {I : Finset (Fin n) // I.card = p} → (outer K w).X σ c, ∀ T, atVertex T z = ζ T := by
  subst hσ
  refine ⟨fun I => ⟨fun T => ζ T I, mem_part.2 fun T =>
    ⟨fun hT => (mem_reduced.1 (h T hT) I).1 I.2, fun hT => congrFun (h' T hT) I⟩⟩, fun T => ?_⟩
  funext I
  by_cases hI : I.card = p
  · exact atVertex_apply (T := T) _ ⟨I, hI⟩
  · refine (dif_neg hI).trans ?_
    by_cases hT : (T.card : ℤ) = c + w.countP (·.2)
    · exact ((mem_reduced.1 (h T hT) I).2 hI).symm
    · exact (congrFun (h' T hT) I).symm

theorem total_apply (F : Family K w) (T : Finset (Fin w.length)) :
    total K w F T = ∑ a ∈ T, indexSign a T • edge K T a (F (T.erase a)) := by
  rw [total, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem atVertex_d {c' : ℤ} (h : c + 1 = c')
    (y : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c) (I : Finset (Fin n)) :
    atVertex T (fun I => (outer K w).d σ h (y I)) I = (-1 : ℤ) ^ w.countP (·.2) •
      ∑ a ∈ T, indexSign a T • edge K T a (atVertex (T.erase a) y I) := by
  by_cases hI : I.card = j
  · refine (atVertex_apply (T := T) _ ⟨I, hI⟩).trans (congrArg _ ((total_apply _ T).trans ?_))
    exact Finset.sum_congr rfl fun a _ => congrArg (fun x => indexSign a T • edge K T a x)
      (atVertex_apply (T := T.erase a) y ⟨I, hI⟩).symm
  · rw [atVertex_of_ne _ hI, Finset.sum_eq_zero, smul_zero]
    intro a _
    rw [atVertex_of_ne _ hI, map_zero, smul_zero]

theorem atVertex_mem_reduced {p : ℕ} {s : ℤ} (hσ : s - 2 * p = σ)
    (y : {I : Finset (Fin n) // I.card = p} → (outer K w).X σ c)
    (hT : (T.card : ℤ) = c + w.countP (·.2)) : atVertex T y ∈ reduced K T p s := by
  subst hσ
  refine mem_reduced.2 fun I => ⟨fun hI => ?_, atVertex_of_ne y⟩
  rw [atVertex_apply (T := T) y ⟨I, hI⟩]
  exact (mem_part.1 (y ⟨I, hI⟩).2 T).1 hT

theorem atVertex_eq_zero (y : {I : Finset (Fin n) // I.card = j} → (outer K w).X σ c)
    (hT : (T.card : ℤ) ≠ c + w.countP (·.2)) : atVertex T y = 0 := by
  funext I
  by_cases hI : I.card = j
  · rw [atVertex_apply (T := T) y ⟨I, hI⟩]
    exact (mem_part.1 (y ⟨I, hI⟩).2 T).2 hT
  · exact atVertex_of_ne y hI

end Vertex

section Assembly

variable (K w) in
/-- The complex of a word is a model of its Rouquier complex. -/
theorem nonempty_model_outer : Nonempty (OuterComplex.Model (outer K w)
    ((rouquierModel K n (w.map fun x => (x.1, !x.2))).shift (w.length - 2 * w.countP (·.2)) 0)
      (-2 * w.countP (·.2))) := by
  obtain ⟨E⟩ := (wordFamily K n).nonempty_model_rouquierModel w
  exact ⟨E.shift (by ring)⟩

variable {p : ℕ} {s : ℤ}

variable (K w p s) in
/-- The maps of the crossings on the Koszul cycles. -/
def cyclesMap (T : Finset (Fin w.length)) (a : Fin w.length) (ha : a ∈ T) :
    cycles K w (T.erase a) p s →ₗ[K] cycles K w T p s :=
  (cross K a).restrict fun _ => cross_mem_cycles ha

/-- The families of cycles at the vertices in position `c`. -/
abbrev CyclesAt (K : Type) [CommRing K] (w : List (Fin (n - 1) × Bool)) (p : ℕ) (s c : ℤ) : Type :=
  ∀ T : {T : Finset (Fin w.length) // (T.card : ℤ) = c + w.countP (·.2)}, cycles K w T.1 p s

section Residue

variable {c : ℤ}

variable (T) in
/-- The residue of a family of cycles at a vertex. -/
def residueAt : CyclesAt K w p s c →ₗ[K] (Finset (Fin n) → LetterRing K T) :=
  if h : (T.card : ℤ) = c + w.countP (·.2) then
    residue K T ∘ₗ (cycles K w T p s).subtype ∘ₗ LinearMap.proj (R := K) (φ := fun T :
      {T : Finset (Fin w.length) // (T.card : ℤ) = c + w.countP (·.2)} => cycles K w T.1 p s) ⟨T, h⟩
  else 0

theorem residueAt_of_eq (h : (T.card : ℤ) = c + w.countP (·.2)) (x : CyclesAt K w p s c) :
    residueAt T x = residue K T (x ⟨T, h⟩).1 := by
  simp only [residueAt, dif_pos h]
  rfl

theorem residueAt_of_ne (h : (T.card : ℤ) ≠ c + w.countP (·.2)) (x : CyclesAt K w p s c) :
    residueAt T x = 0 := by
  simp only [residueAt, dif_neg h]
  rfl

theorem residueAt_mem_part (x : CyclesAt K w p s c) (I : {I : Finset (Fin n) // I.card = p}) :
    (fun T => residueAt T x I.1) ∈ part K w (s - 2 * p) c :=
  mem_part.2 fun T => ⟨fun h => by
    rw [residueAt_of_eq h]
    exact (mem_reduced.1 (residue_mem_reduced (x ⟨T, h⟩).2.1) I).1 I.2,
      fun h => congrFun (residueAt_of_ne h x) I⟩

variable (K w p s c) in
/-- The families of cycles as Koszul chains of the complex of the word. -/
def cyclesToOuter : CyclesAt K w p s c →ₗ[K]
    ({I : Finset (Fin n) // I.card = p} → (outer K w).X (s - 2 * p) c) where
  toFun x I := ⟨fun T => residueAt T x I.1, residueAt_mem_part x I⟩
  map_add' x y := funext fun I => Subtype.ext (funext fun T =>
    congrFun (map_add (residueAt T) x y) I.1)
  map_smul' r x := funext fun I => Subtype.ext (funext fun T =>
    congrFun (map_smul (residueAt T) r x) I.1)

theorem atVertex_cyclesToOuter (x : CyclesAt K w p s c) :
    atVertex T (cyclesToOuter K w p s c x) = residueAt T x := by
  funext I
  by_cases hI : I.card = p
  · exact atVertex_apply (T := T) _ ⟨I, hI⟩
  · refine (atVertex_of_ne _ hI).trans ?_
    by_cases hT : (T.card : ℤ) = c + w.countP (·.2)
    · rw [residueAt_of_eq hT]
      exact ((mem_reduced.1 (residue_mem_reduced (x ⟨T, hT⟩).2.1) I).2 hI).symm
    · exact (congrFun (residueAt_of_ne hT x) I).symm

theorem exists_cyclesToOuter_eq_iff (y : {I : Finset (Fin n) // I.card = p} →
    (outer K w).X (s - 2 * p) c) : (∃ x, cyclesToOuter K w p s c x = y) ↔
      ∀ i (hi : i + 1 = p), (outer K w).koszul hi rfl c y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ i hi
    refine atVertex_injective fun T => ?_
    rw [← closingDiff_atVertex hi rfl, atVertex_cyclesToOuter, atVertex_zero]
    by_cases hT : (T.card : ℤ) = c + w.countP (·.2)
    · rw [residueAt_of_eq hT, closingDiff_residue, (mem_cycles.1 (x ⟨T, hT⟩).2).2, map_zero]
    · rw [residueAt_of_ne hT, map_zero]
  · intro hy
    have hy' (T : Finset (Fin w.length)) : closingDiff K T (atVertex T y) = 0 := by
      cases p with
      | zero => exact closingDiff_atVertex_zero y
      | succ i => rw [closingDiff_atVertex rfl rfl, hy i rfl, atVertex_zero]
    choose x hx hxy using fun T : {T : Finset (Fin w.length) //
      (T.card : ℤ) = c + w.countP (·.2)} =>
        exists_cycle (atVertex_mem_reduced rfl y T.2) (hy' T.1)
    refine ⟨fun T => ⟨x T, hx T⟩, atVertex_injective fun T => ?_⟩
    rw [atVertex_cyclesToOuter]
    by_cases hT : (T.card : ℤ) = c + w.countP (·.2)
    · exact (residueAt_of_eq hT _).trans (hxy ⟨T, hT⟩)
    · rw [residueAt_of_ne hT, atVertex_eq_zero y hT]

theorem exists_koszul_eq_iff (x : CyclesAt K w p s c) :
    (∃ y, (outer K w).koszul (j := p + 1) rfl (sub_add_cancel (s - 2 * p) 2) c y =
      cyclesToOuter K w p s c x) ↔ ∀ T, (x T).1 ∈ boundaries K w T.1 p s := by
  constructor
  · rintro ⟨y, hy⟩ T
    exact mem_boundaries (x T).2 (z := atVertex T.1 y) (by
      rw [closingDiff_atVertex rfl (sub_add_cancel _ 2), hy, atVertex_cyclesToOuter,
        residueAt_of_eq T.2])
  · intro h
    choose b hb hb' using h
    obtain ⟨y, hy⟩ := exists_atVertex_eq (c := c) (p := p + 1) (s := s) (σ := s - 2 * p - 2)
      (by push_cast; ring) (fun T => if hT : (T.card : ℤ) = c + w.countP (·.2) then
        residue K T (b ⟨T, hT⟩) else 0)
      (fun T hT => by rw [dif_pos hT]; exact residue_mem_reduced (hb ⟨T, hT⟩))
      fun T hT => dif_neg hT
    refine ⟨y, atVertex_injective fun T => ?_⟩
    rw [← closingDiff_atVertex rfl, hy, atVertex_cyclesToOuter]
    by_cases hT : (T.card : ℤ) = c + w.countP (·.2)
    · rw [dif_pos hT, closingDiff_residue, hb' ⟨T, hT⟩, residueAt_of_eq hT]
    · rw [dif_neg hT, map_zero, residueAt_of_ne hT]

end Residue

variable {G : Finset (Fin w.length) → Type v} [∀ T, AddCommGroup (G T)] [∀ T, Module K (G T)]

theorem cubeDiff_apply (D : ∀ T, ∀ a ∈ T, G (T.erase a) →ₗ[K] G T) {c c' : ℤ} (h : c + 1 = c')
    (x : ∀ T : {T : Finset (Fin w.length) // (T.card : ℤ) = c}, G T.1)
    (T : {T : Finset (Fin w.length) // (T.card : ℤ) = c'}) :
    cubeDiff D h x T = ∑ a : {a // a ∈ T.1}, indexSign a.1 T.1 • D T.1 a.1 a.2 (x ⟨T.1.erase a.1, by
      have := Finset.card_erase_add_one a.2
      have := T.2
      omega⟩) := by
  rw [cubeDiff, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

/-- A map of cubes is a map of their complexes. -/
theorem cubeDiff_map {G' : Finset (Fin w.length) → Type*} [∀ T, AddCommGroup (G' T)]
    [∀ T, Module K (G' T)] {D : ∀ T, ∀ a ∈ T, G (T.erase a) →ₗ[K] G T}
    {D' : ∀ T, ∀ a ∈ T, G' (T.erase a) →ₗ[K] G' T} (z : ∀ T, G' T →ₗ[K] G T)
    (hz : ∀ T a ha x, D T a ha (z (T.erase a) x) = z T (D' T a ha x)) {c c' : ℤ} (h : c + 1 = c')
    (x : ∀ T : {T : Finset (Fin w.length) // (T.card : ℤ) = c}, G' T.1)
    (T : {T : Finset (Fin w.length) // (T.card : ℤ) = c'}) :
    cubeDiff D h (fun T => z T.1 (x T)) T = z T.1 (cubeDiff D' h x T) := by
  rw [cubeDiff_apply, cubeDiff_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [hz, map_zsmul]

/-- The families of cycles in all positions form a complex over that of the word. -/
theorem cyclesToOuter_cubeDiff {c c' : ℤ} (h : c + 1 = c')
    (h' : c + w.countP (·.2) + 1 = c' + w.countP (·.2)) (x : CyclesAt K w p s c) :
    cyclesToOuter K w p s c' ((-1 : ℤ) ^ w.countP (·.2) • cubeDiff (G := fun T => cycles K w T p s)
      (cyclesMap K w p s) h' x) =
        fun I => (outer K w).d (s - 2 * p) h (cyclesToOuter K w p s c x I) := by
  refine atVertex_injective fun T => funext fun I => Eq.trans ?_
    (atVertex_d h (cyclesToOuter K w p s c x) I).symm
  rw [atVertex_cyclesToOuter]
  have hcard {a : Fin w.length} (ha : a ∈ T) := Finset.card_erase_add_one ha
  by_cases hT : (T.card : ℤ) = c' + w.countP (·.2)
  · rw [residueAt_of_eq hT]
    let R : cycles K w T p s →ₗ[K] LetterRing K T :=
      LinearMap.proj I ∘ₗ residue K T ∘ₗ (cycles K w T p s).subtype
    refine (map_zsmul R _ _).trans (congrArg _ ?_)
    rw [cubeDiff_apply (G := fun T => cycles K w T p s), map_sum R]
    refine Eq.trans ?_ (Finset.sum_coe_sort T fun a =>
      indexSign a T • edge K T a (atVertex (T.erase a) (cyclesToOuter K w p s c x) I))
    refine Finset.sum_congr rfl fun a _ => ?_
    refine (map_zsmul R _ _).trans (congrArg _ ?_)
    rw [atVertex_cyclesToOuter, residueAt_of_eq (by have := hcard a.2; omega), ← residue_cross]
    rfl
  · have h₁ (a) (ha : a ∈ T) : indexSign a T •
        edge K T a (atVertex (T.erase a) (cyclesToOuter K w p s c x) I) = 0 := by
      rw [atVertex_cyclesToOuter, residueAt_of_ne (by have := hcard ha; omega), Pi.zero_apply,
        map_zero, smul_zero]
    rw [residueAt_of_ne hT, Finset.sum_eq_zero h₁, smul_zero]
    rfl

theorem nonempty_quotient_equiv {M : Type*} [AddCommGroup M] [Module K M]
    {A A' B B' : Submodule K M} (h : A = A') (h' : B = B') :
    Nonempty ((A ⧸ B.submoduleOf A) ≃ₗ[K] (A' ⧸ B'.submoduleOf A')) := by
  subst h h'
  exact ⟨.refl K _⟩

/-- The cohomology of the complex of a cube does not depend on the signs of its differentials. -/
theorem nonempty_cubeHomology_equiv (D : ∀ T, ∀ a ∈ T, G (T.erase a) →ₗ[K] G T) {a b c : ℤ} (e : ℕ)
    (h : a + 1 = b) (h' : b + 1 = c) :
    Nonempty (CubeHomology D b ≃ₗ[K] LinearMap.ker ((-1 : ℤ) ^ e • cubeDiff D h') ⧸
      (LinearMap.range ((-1 : ℤ) ^ e • cubeDiff D h)).submoduleOf
        (LinearMap.ker ((-1 : ℤ) ^ e • cubeDiff D h'))) := by
  subst h'
  obtain rfl : a = b - 1 := by omega
  rcases neg_one_pow_eq_or ℤ e with h | h
  · rw [h, one_smul, one_smul]
    exact ⟨.refl K _⟩
  · rw [h, neg_one_smul, neg_one_smul]
    exact nonempty_quotient_equiv (LinearMap.ker_neg _).symm (LinearMap.range_neg _).symm

/-- **Triply graded homology from the cube.** -/
theorem nonempty_tripleHomology_equiv (p : ℕ) (s : ℤ) (D : ∀ T, ∀ a ∈ T, G (T.erase a) →ₗ[K] G T)
    (z : ∀ T, cycles K w T p s →ₗ[K] G T) (hz : ∀ T, Function.Surjective (z T))
    (hz' : ∀ T x, z T x = 0 ↔ x.1 ∈ boundaries K w T p s)
    (hD : ∀ (T : Finset (Fin w.length)) (a : Fin w.length) (ha : a ∈ T)
      (x : cycles K w (T.erase a) p s) (y : cycles K w T p s),
      y.1 = cross K a x.1 → D T a ha (z (T.erase a) x) = z T y) (c : ℤ) :
    Nonempty (CubeHomology D c ≃ₗ[K] tripleHomology (rouquierEK K n w) p
      (s - 2 * p - 2 * w.countP (·.2)) (c - w.countP (·.2))) := by
  obtain ⟨c, rfl⟩ : ∃ c' : ℤ, c = c' + w.countP (·.2) := ⟨c - w.countP (·.2), by ring⟩
  obtain ⟨E⟩ := nonempty_model_outer K w
  have h := E.nonempty_tripleHomology_equiv p (s - 2 * p)
    (G := fun c => ∀ T : {T : Finset (Fin w.length) // (T.card : ℤ) = c + w.countP (·.2)}, G T.1)
    (fun {c c'} h => (-1 : ℤ) ^ w.countP (·.2) • cubeDiff D (by omega))
    (P := CyclesAt K w p s)
    (fun {c c'} h => (-1 : ℤ) ^ w.countP (·.2) • cubeDiff (G := fun T => cycles K w T p s)
      (cyclesMap K w p s) (by omega))
    (fun c => LinearMap.pi fun T => z T.1 ∘ₗ LinearMap.proj T) (cyclesToOuter K w p s)
    (fun c y => ?_) (fun {c c'} h x => ?_) (fun {c c'} h x => cyclesToOuter_cubeDiff h _ x)
    (fun c => exists_cyclesToOuter_eq_iff) (fun c x => ?_) c
  · obtain ⟨h⟩ := h
    obtain ⟨h₁⟩ := nonempty_cubeHomology_equiv D (w.countP (·.2)) (a := c - 1 + w.countP (·.2))
      (b := c + w.countP (·.2)) (c := c + 1 + w.countP (·.2)) (by ring) (by ring)
    obtain ⟨h₂⟩ := BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
      (htpyEquiv_rouquierEK_shift_rouquierModel (k := K) w).homotopyEquivalent p
        (s - 2 * p + -2 * w.countP (·.2)) c
    rw [add_sub_cancel_right, sub_eq_add_neg (s - 2 * p), ← neg_mul]
    exact ⟨h₁.trans (h.trans h₂.symm)⟩
  · choose x hx using fun T : {T : Finset (Fin w.length) // (T.card : ℤ) = c + w.countP (·.2)} =>
      hz T.1 (y T)
    exact ⟨x, funext hx⟩
  · refine funext fun T => Eq.trans ?_ (map_zsmul (z T.1) _ _).symm
    exact congrArg _ (cubeDiff_map z (fun T a ha x => hD T a ha x _ rfl) _ x T)
  · rw [exists_koszul_eq_iff]
    exact funext_iff.trans (forall_congr' fun T => hz' T.1 (x T))

end Assembly

end StatementNotions.WebsterWilliamson.Edge
