/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingExactness
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# Forms of the middle copy among forms of three copies

A form on a stable subset `F` of the fibre of a convolution with a crossing is a sum of monomials
in the roots of the outer copies times forms in those of the middle copy, and the part of the
Chevalley–Eilenberg differential of the middle copy acts on the latter up to a sign. So twisted
cocycles of positive degree in the middle copy are boundaries.

## Main definitions

* `OblomkovRozansky.middleSlice`: the coefficient of an outer monomial.
* `OblomkovRozansky.IsMiddleTwisted`: twisted by a character of the middle torus.

## Main results

* `OblomkovRozansky.middleSlice_ceOn`.
* `OblomkovRozansky.exists_ceOn_middle_eq`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

theorem filter_copy_middle :
    (Finset.univ.filter fun a : Root n 3 => a.copy ∈ ({1} : Finset (Fin 3))) =
      Finset.univ.map (Root.inner (n := n) (1 : Fin 3)) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_map]
  refine ⟨fun ha => ?_, fun ⟨b, hb⟩ => hb ▸ rfl⟩
  obtain ⟨b, rfl⟩ | h := Root.exists_outer_or_inner (1 : Fin 3) a
  · exact absurd ha (Fin.succAbove_ne 1 b.copy)
  · exact h

theorem inner_notMem_map_outer (U : Finset (Root n 2)) (a : Root n 1) :
    Root.inner (1 : Fin 3) a ∉ U.map (Root.outer (1 : Fin 3)) := fun h => by
  obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
  exact Root.outer_ne_inner 1 b a hb

variable {Z : Type*}

/-- The coefficient of the monomial `ξ^U` of the outer copies, as a form in the middle copy. -/
def middleSlice (U : Finset (Root n 2)) :
    (Finset (Root n 3) → Z → ℂ) →ₗ[ℂ] Finset (Root n 1) → Z → ℂ where
  toFun m := fun A z => Root.joinSign (1 : Fin 3) U A * m (Root.join 1 U A) z
  map_add' _ _ := funext fun _ => funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => mul_left_comm _ _ _

theorem middleSlice_apply (U : Finset (Root n 2)) (m : Finset (Root n 3) → Z → ℂ)
    (A : Finset (Root n 1)) (z : Z) :
    middleSlice U m A z = Root.joinSign (1 : Fin 3) U A * m (Root.join 1 U A) z :=
  rfl

theorem join_erase_inner (U : Finset (Root n 2)) (a : Root n 1) (A : Finset (Root n 1)) :
    (Root.join (1 : Fin 3) U A).erase (Root.inner 1 a) = Root.join 1 U (A.erase a) := by
  rw [Root.join, Root.join, Finset.erase_union_distrib,
    Finset.erase_eq_of_notMem (inner_notMem_map_outer U a), Finset.map_erase]

theorem insert_join_inner (U : Finset (Root n 2)) (a : Root n 1) (A : Finset (Root n 1)) :
    insert (Root.inner (1 : Fin 3) a) (Root.join 1 U A) = Root.join 1 U (insert a A) := by
  rw [Root.join, Root.join, Finset.map_insert, Finset.union_insert]

/-- The sign of a generator of the middle copy passing the outer monomial. -/
theorem shuffle_inner_join (U : Finset (Root n 2)) {a : Root n 1} {A : Finset (Root n 1)}
    (ha : a ∉ A) :
    Root.joinSign (1 : Fin 3) U (insert a A) *
        Forms.shuffle {Root.inner 1 a} (Root.join 1 U A) =
      (-1) ^ U.card * (Forms.shuffle {a} A * Root.joinSign 1 U A) := by
  have hcomm := Forms.shuffle_comm (A := {Root.inner (1 : Fin 3) a})
    (B := U.map (Root.outer 1)) (Finset.disjoint_singleton_left.2 (inner_notMem_map_outer U a))
  rw [Finset.card_singleton, one_mul, Finset.card_map] at hcomm
  rw [Root.joinSign, Root.joinSign, Root.join, Finset.map_insert, Finset.insert_eq,
    Forms.shuffle_union_right _ (Finset.disjoint_singleton_left.2 (by simpa using ha)),
    Forms.shuffle_union_right _ (Root.disjoint_outer_inner 1 U A), hcomm,
    ← Forms.shuffle_map (Root.mapCopy_strictMono (innerCopy (1 : Fin 3))) {a} A,
    Finset.map_singleton]
  linear_combination ((-1 : ℂ) ^ U.card * Forms.shuffle (U.map (Root.outer 1)) (A.map (Root.inner 1)) *
    Forms.shuffle {Root.inner (1 : Fin 3) a} (A.map (Root.inner 1))) *
    Forms.shuffle_mul_self {Root.inner (1 : Fin 3) a} (U.map (Root.outer 1))

/-- A generator of the middle copy passes the outer monomial with its sign. -/
theorem middleSlice_ext (U : Finset (Root n 2)) (a : Root n 1)
    (m : Finset (Root n 3) → Z → ℂ) :
    middleSlice U (Forms.ext (Root.inner (1 : Fin 3) a) m) =
      (-1 : ℂ) ^ U.card • Forms.ext a (middleSlice U m) := by
  funext A z
  rw [Pi.smul_apply, Pi.smul_apply, middleSlice_apply, Forms.ext_apply, Forms.ext_apply]
  by_cases ha : a ∈ A
  · obtain ⟨B, hB, rfl⟩ : ∃ B, a ∉ B ∧ A = insert a B :=
      ⟨A.erase a, Finset.notMem_erase a A, (Finset.insert_erase ha).symm⟩
    rw [if_pos ((Root.inner_mem_join 1).2 ha), if_pos ha, join_erase_inner, middleSlice_apply,
      Finset.erase_insert hB]
    simp only [smul_eq_mul]
    linear_combination m (Root.join 1 U B) z * shuffle_inner_join U hB
  · rw [if_neg fun h => ha ((Root.inner_mem_join 1).1 h), if_neg ha, smul_zero, mul_zero]

/-- Removing a generator of the middle copy passes the outer monomial with its sign. -/
theorem middleSlice_int (U : Finset (Root n 2)) (a : Root n 1)
    (m : Finset (Root n 3) → Z → ℂ) :
    middleSlice U (Forms.int (Root.inner (1 : Fin 3) a) m) =
      (-1 : ℂ) ^ U.card • Forms.int a (middleSlice U m) := by
  funext A z
  rw [Pi.smul_apply, Pi.smul_apply, middleSlice_apply, Forms.int, Forms.int]
  by_cases ha : a ∈ A
  · rw [if_pos ((Root.inner_mem_join 1).2 ha), if_pos ha, smul_zero, mul_zero]
  · rw [if_neg fun h => ha ((Root.inner_mem_join 1).1 h), if_neg ha, middleSlice_apply,
      insert_join_inner]
    simp only [smul_eq_mul]
    have h := shuffle_inner_join U ha
    have h1 : ((-1 : ℂ) ^ U.card) * (-1) ^ U.card = 1 := by simp [← mul_pow]
    have h2 := Root.joinSign_mul_self (1 : Fin 3) U (insert a A)
    have h3 := Root.joinSign_mul_self (1 : Fin 3) U A
    linear_combination (Root.joinSign 1 U A * Root.joinSign 1 U (insert a A) *
        m (Root.join 1 U (insert a A)) z) * h -
      (Root.joinSign 1 U A * Forms.shuffle {Root.inner (1 : Fin 3) a} (Root.join 1 U A) *
        m (Root.join 1 U (insert a A)) z) * h2 +
      ((-1) ^ U.card * Forms.shuffle {a} A * Root.joinSign 1 U (insert a A) *
        m (Root.join 1 U (insert a A)) z) * h3

variable {j : Fin (n - 1)}
  {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
  [Fact ((configurationSpace n 3).IsClosedLocus F)] (hF : F ≤ fibreAmbient j)

/-- The infinitesimal action of the middle copy, seen on `F`. -/
theorem lie_middle_chartSpace {f : (configurationSpace n 3).Point → ℂ}
    (hf : f ∈ (configurationSpace n 3).ring) (a : Root n 1) (z : (chartSpace hF ∅).Point) :
    (configurationSpace n 3).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ)
        (Root.inner (1 : Fin 3) a) f z.1 =
      (chartSpace hF ∅).lie (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) a
        (fun w => f w.1) z := by
  refine congrFun (Eq.symm (Eq.trans ?_ (curveDeriv_linearMap
    (LinearMap.funLeft ℂ ℂ fun w : (chartSpace hF ∅).Point => w.1)
    (BorelSpace.curve_mem isRationalRep_trivial (Root.inner (1 : Fin 3) a)
      (regularMaps_complex.2 hf))))) z
  rw [BorelSpace.lie]
  refine congrArg curveDeriv (funext fun t => funext fun w => ?_)
  have h : middleHom n (rootSubgroup (G := Unit) a t) =
      rootSubgroup (G := GL (Fin n) ℂ) (Root.inner (1 : Fin 3) a) t := by
    rw [middleHom_apply, show (0 : Fin 1) = a.copy from Subsingleton.elim _ _]
    simp only [middleBorel, rootSubgroup, Function.update_self]
    rfl
  simp only [BorelSpace.mapRep_apply, LinearMap.funLeft_apply, ← h, ← map_inv]
  rfl

/-- The differential of the middle copy on the slices. -/
theorem middleSlice_ceOn (U : Finset (Root n 2))
    {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : ∀ T, m T ∈ (configurationSpace n 3).leftInvariants) (A : Finset (Root n 1))
    (z : (chartSpace hF ∅).Point) :
    middleSlice U ((configurationSpace n 3).ceOn
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m) A z.1 =
      (-1 : ℂ) ^ U.card * (chartSpace hF ∅).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ)
        (fun B w => middleSlice U m B w.1) A z := by
  have hlie : ∀ a B (w : (chartSpace hF ∅).Point),
      middleSlice U ((configurationSpace n 3).lieForm 1 (Root.inner (1 : Fin 3) a) m) B w.1 =
        (chartSpace hF ∅).lieForm (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) a
          (fun B w => middleSlice U m B w.1) B w := fun a B w => by
    show _ * (configurationSpace n 3).lie _ _ (m _) w.1 = (chartSpace hF ∅).lie _ a _ w
    rw [lie_middle_chartSpace hF (BorelSpace.mem_leftInvariants.1 (hm _)).1]
    exact (congrFun (BorelSpace.lie_smul isRationalRep_trivial a (Root.joinSign (1 : Fin 3) U B)
      (regularMaps_complex.2 (chartRestrict hF ∅ ⟨_, hm (Root.join 1 U B)⟩).2)) w).symm
  have hneg : ((-1 : ℂ) ^ U.card) ^ 3 = (-1) ^ U.card := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [BorelSpace.ceOn, filter_copy_middle, Finset.sum_map, map_sum, BorelSpace.ce, BorelSpace.ceOn]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sub, middleSlice_ext]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Forms.ext_apply, hlie]
  congr 1
  simp only [BorelSpace.bracketForm, map_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show middleSlice U (Forms.ext (Root.inner (1 : Fin 3) (Root.mk a.copy a.row k k.2.1))
    (Forms.ext (Root.inner 1 (Root.mk a.copy k a.col k.2.2))
      (Forms.int (Root.inner 1 a) m))) A z.1 = _
  rw [middleSlice_ext, middleSlice_ext, middleSlice_int]
  simp only [Forms.ext_smul, smul_smul, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, show (-1 : ℂ) ^ U.card * ((-1) ^ U.card * (-1) ^ U.card) = (-1) ^ U.card by
    rw [← pow_three, hneg]]
  simp only [Forms.ext_apply, Forms.int, smul_eq_mul]

/-- The torus of the middle copy acts on the form as the character twists it, on `F`. -/
def IsMiddleTwisted (c : Fin n → ℤ)
    (F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point)
    (m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ) : Prop :=
  ∀ T (t : Fin n → ℂˣ), ∀ z ∈ F,
    (monomialWeight (GL (Fin n) ℂ) T ((1 : GL (Fin n) ℂ), copyTorusHom n (1 : Fin 3) t) : ℂ) *
        m T ((middleBorel (borelDiag t))⁻¹ • z) =
      ((borelCharacter c (borelDiag t))⁻¹ : ℂˣ) * m T z

/-- The middle torus weighs a monomial by its roots in the middle copy. -/
theorem monomialWeight_join (U : Finset (Root n 2)) (A : Finset (Root n 1)) (t : Fin n → ℂˣ) :
    monomialWeight (GL (Fin n) ℂ) (Root.join (1 : Fin 3) U A)
        ((1 : GL (Fin n) ℂ), copyTorusHom n (1 : Fin 3) t) =
      monomialWeight Unit A ((1 : Unit), singleTorus n t) := by
  simp only [monomialWeight, MonoidHom.finsetProd_apply, Root.join]
  rw [Finset.prod_union (Root.disjoint_outer_inner 1 U A), Finset.prod_map, Finset.prod_map,
    Finset.prod_eq_one fun a _ => ?_, one_mul]
  · exact Finset.prod_congr rfl fun a _ => by
      simp [rootWeight, copyTorusHom, singleTorus]
      rfl
  · simp [rootWeight, copyTorusHom,
      Pi.mulSingle_eq_of_ne (show (Root.outer (1 : Fin 3) a).copy ≠ 1 from Fin.succAbove_ne 1 a.copy)]

/-- The slices of a twisted form are twisted. -/
theorem IsMiddleTwisted.isTwisted_middleSlice {c : Fin n → ℤ}
    {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ} (hm : IsMiddleTwisted c F m)
    (U : Finset (Root n 2)) :
    IsTwisted c (S := chartSpace hF ∅) fun B w => middleSlice U m B w.1 := fun B t z => by
  have h := hm (Root.join 1 U B) t z.1 z.2.1
  rw [monomialWeight_join] at h
  have he : ((((), fun _ => borelDiag t, 1) : EquivGroup Unit n 1)⁻¹ • z).1 =
      (middleBorel (borelDiag t))⁻¹ • z.1 := by
    show middleHom n _ • z.1 = _
    rw [map_inv, middleHom_apply]
  show (monomialWeight Unit B ((1 : Unit), singleTorus n t) : ℂ) * middleSlice U m B _ =
    ((borelCharacter c (borelDiag t))⁻¹ : ℂˣ) * middleSlice U m B z.1
  rw [middleSlice_apply, middleSlice_apply, he]
  linear_combination Root.joinSign (1 : Fin 3) U B * h

include hF in
/-- **Twisted cocycles of positive degree in the middle copy are boundaries** on `F`. -/
theorem exists_ceOn_middle_eq (c : Fin n → ℤ) (hc : -1 ≤ twistDegree j c)
    {m : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ}
    (hm : ∀ T, m T ∈ (configurationSpace n 3).leftInvariants)
    (h0 : ∀ T, Root.innerPart 1 T = ∅ → ∀ z ∈ F, m T z = 0) (hmc : IsMiddleTwisted c F m)
    (hce : ∀ T, ∀ z ∈ F, (configurationSpace n 3).ceOn
      (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} m T z = 0) :
    ∃ y : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ,
      (∀ T, y T ∈ (configurationSpace n 3).leftInvariants) ∧ IsMiddleTwisted c F y ∧
      ∀ T, ∀ z ∈ F, (configurationSpace n 3).ceOn
        (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} y T z = m T z := by
  classical
  have hslice : ∀ U : Finset (Root n 2),
      ∃ y : Finset (Root n 1) → (chartSpace hF ∅).Point → ℂ,
        (∀ A, y A ∈ (chartSpace hF ∅).ring) ∧ IsTwisted c y ∧
        (chartSpace hF ∅).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) y =
          fun A w => middleSlice U m A w.1 := fun U =>
    exists_ce_eq_fibre hF c hc
      (fun A => Subalgebra.smul_mem _ (chartRestrict hF ∅ ⟨_, hm _⟩).2 _)
      (funext fun w => by
        show Root.joinSign (1 : Fin 3) U ∅ * m (Root.join 1 U ∅) w.1 = 0
        rw [h0 _ (Root.innerPart_join 1 U ∅) w.1 w.2.1, mul_zero])
      (hmc.isTwisted_middleSlice hF U)
      (funext fun A => funext fun w => by
        have h := middleSlice_ceOn hF U hm A w
        rw [middleSlice_apply, hce _ w.1 w.2.1, mul_zero] at h
        exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (by norm_num)))
  choose y hy hyc hyce using hslice
  -- the regular functions on the slices extend
  have hext : ∀ U A, ∃ G : (configurationSpace n 3).leftInvariants,
      ∀ w : (chartSpace hF ∅).Point, G.1 w.1 = y U A w := fun U A => by
    obtain ⟨N, G, hG⟩ := hy U A
    exact ⟨G, fun w => by simpa [chartProduct] using (hG w).symm⟩
  choose G hG using hext
  let Y : Finset (Root n 3) → (configurationSpace n 3).Point → ℂ := fun T z =>
    Root.joinSign 1 (Root.outerPart 1 T) (Root.innerPart 1 T) *
      (-1) ^ (Root.outerPart 1 T).card * (G (Root.outerPart 1 T) (Root.innerPart 1 T)).1 z
  have hY : ∀ U A (w : (chartSpace hF ∅).Point),
      middleSlice U Y A w.1 = (-1) ^ U.card * y U A w := fun U A w => by
    simp only [middleSlice_apply, Y, Root.innerPart_join, Root.outerPart_join]
    rw [hG, ← mul_assoc, ← mul_assoc, Root.joinSign_mul_self, one_mul]
  have hYmem : ∀ T, Y T ∈ (configurationSpace n 3).leftInvariants := fun T =>
    Subalgebra.smul_mem _ (G (Root.outerPart 1 T) (Root.innerPart 1 T)).2 _
  refine ⟨Y, hYmem, fun T t z hz => ?_, fun T z hz => ?_⟩
  · obtain ⟨g, w, hw⟩ := exists_chartPoint hF hz
    let w' : (chartSpace hF ∅).Point := (((), fun _ => borelDiag t, 1) : EquivGroup Unit n 1)⁻¹ • w
    have he : w'.1 = ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) •
        (middleBorel (borelDiag t))⁻¹ • z := by
      show middleHom n _ • w.1 = _
      rw [map_inv, middleHom_apply, hw, ← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul]
      congr 1
      simp [middleBorel]
    set U := Root.outerPart (1 : Fin 3) T
    set A := Root.innerPart (1 : Fin 3) T
    have h := hyc U A t w
    rw [← Root.join_parts (1 : Fin 3) T, monomialWeight_join, Root.join_parts,
      ← (hYmem T).2 g z, ← (hYmem T).2 g ((middleBorel (borelDiag t))⁻¹ • z), ← hw, ← he]
    show _ * (Root.joinSign 1 U A * (-1) ^ U.card * (G U A).1 w'.1) =
      _ * (Root.joinSign 1 U A * (-1) ^ U.card * (G U A).1 w.1)
    rw [hG, hG]
    linear_combination (Root.joinSign (1 : Fin 3) U A * (-1) ^ U.card) * h
  · set U := Root.outerPart (1 : Fin 3) T
    set A := Root.innerPart (1 : Fin 3) T
    obtain ⟨g, w, hw⟩ := exists_chartPoint hF hz
    have hi := (BorelSpace.mem_invariantCochains.1 (BorelSpace.ceOn_mem_invariantCochains
      (isRationalRep_trivial (R₀ := LinearAlgebraicGroup.regularFunctions (Fin n) ℂ))
      (fun _ _ => rfl) {1} fun U => regularMaps_complex.2 (hYmem U))).2 g T z
    rw [← hi, ← (hm T).2 g z, ← hw]
    have hfun : (fun B v => middleSlice U Y B v.1) = ((-1 : ℂ) ^ U.card) • y U :=
      funext fun B => funext fun v => hY U B v
    have h := middleSlice_ceOn hF U hYmem A w
    rw [hfun, BorelSpace.ce, BorelSpace.ceOn_smul isRationalRep_trivial _
      (fun B => regularMaps_complex.2 (hy U B)), ← BorelSpace.ce, hyce, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul, middleSlice_apply, middleSlice_apply, Root.join_parts] at h
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (Root.joinSign_mul_self _ _ _)) h

end OblomkovRozansky
