/-
The exceptional list of Seifert manifolds is read off any fibration.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Classification
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Normal
import Canon.Manifold3.ExceptionalList.Proofs.OnList

/-!
# The fibrations of exceptional manifolds

A closed manifold is on the exceptional list when one of its fibrations has normalised invariants on
the list of symbols.  Then all its fibrations have: the fundamental group tells the symbols on the
list from the others.  Over a finite orbifold group the squares in the group of a symbol on the list
commute, and the group is finite or commutative.  Off the list this fails for the spherical
triangles and for the sum of two projective spaces, and the other orbifold groups are infinite.

## Main results

* `FurtherTheory.isSymbol_of_mulEquiv`: the symbols on the list are told by their groups.
* `FurtherTheory.isExceptionalManifold_iff_isSymbol`: any fibration of a closed manifold tells
  whether the manifold is on the list.
* `FurtherTheory.isExceptional_of_isExceptionalManifold`: the invariants of the fibrations of an
  exceptional manifold are of one of six kinds.
-/

open Manifold3 NormalSurfaces.SeifertClass LowDimensionalTopology.ClosedFibred Finset
open Subgroup hiding subset_closure
open scoped Manifold

universe u

namespace FurtherTheory

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- Elements over the powers of one element commute when a lift of it commutes with the fibre. -/
theorem commute_of_toOrbifold_mem_zpowers {u x y : SeifertGroup ε g α β b}
    (hu : Commute u (PresentedGroup.of none))
    (hx : toOrbifold ε g α β b x ∈ zpowers (toOrbifold ε g α β b u))
    (hy : toOrbifold ε g α β b y ∈ zpowers (toOrbifold ε g α β b u)) : Commute x y := by
  have key : ∀ z : SeifertGroup ε g α β b,
      toOrbifold ε g α β b z ∈ zpowers (toOrbifold ε g α β b u) →
      ∃ m n : ℤ, z = u ^ m * PresentedGroup.of none ^ n := fun z hz => by
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hz
    have : (u ^ m)⁻¹ * z ∈ (toOrbifold ε g α β b).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hm, inv_mul_cancel]
    rw [ker_toOrbifold] at this
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 this
    exact ⟨m, n, by rw [hn, mul_inv_cancel_left]⟩
  obtain ⟨m, n, rfl⟩ := key x hx
  obtain ⟨m', n', rfl⟩ := key y hy
  exact (((Commute.refl u).zpow_zpow m m').mul_right (hu.zpow_zpow m n')).mul_left
    ((hu.symm.zpow_zpow n m').mul_right ((Commute.refl _).zpow_zpow n n'))

/-- The squares commute when those of the orbifold group are powers of one element with a lift that
commutes with the fibre. -/
theorem commute_mul_self_of_toOrbifold {u : SeifertGroup ε g α β b}
    (hu : Commute u (PresentedGroup.of none))
    (h : ∀ q : OrbifoldGroup ε g α, q * q ∈ zpowers (toOrbifold ε g α β b u))
    (x y : SeifertGroup ε g α β b) : Commute (x * x) (y * y) :=
  commute_of_toOrbifold_mem_zpowers hu (by rw [map_mul]; exact h _) (by rw [map_mul]; exact h _)

/-- Powers of one element that has the generators among them are all elements. -/
theorem mem_zpowers_of_generators {X : Type*} {R : Set (FreeGroup X)} {z : PresentedGroup R}
    (h : ∀ a, PresentedGroup.of a ∈ zpowers z) (q : PresentedGroup R) : q ∈ zpowers z := by
  have : zpowers z = ⊤ := by
    rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
    rintro _ ⟨a, rfl⟩
    exact h a
  exact this ▸ mem_top q

/-- In a group that two involutions generate the squares are powers of their product. -/
theorem mul_self_mem_zpowers_of_involutions {Q : Type*} [Group Q] {x y : Q}
    (hgen : closure {x, y} = ⊤) (hx : x * x = 1) (hy : y * y = 1) (q : Q) :
    q * q ∈ zpowers (x * y) := by
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have hN : (zpowers (x * y)).Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hgen, closure_le]
    have h : ∀ z, z * (x * y) * z⁻¹ = (x * y)⁻¹ → z ∈ normalizer (zpowers (x * y) : Set Q) := by
      intro z hz
      rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
      exact (congrArg zpowers hz).trans zpowers_inv
    rintro z (rfl | rfl)
    · exact h _ (by simp [hxi, hyi, ← mul_assoc, hx])
    · exact h _ (by simp [hxi, hyi, mul_assoc, hy])
  let f := QuotientGroup.mk' (zpowers (x * y))
  have hxy : f x = f y := by
    have h : f (x * y) = 1 := (QuotientGroup.eq_one_iff _).2 (mem_zpowers _)
    rw [map_mul] at h
    rw [eq_inv_of_mul_eq_one_left h, ← map_inv, hyi]
  have hle : closure {x, y} ≤ (zpowers (f x)).comap f := by
    rw [closure_le]
    rintro z (rfl | rfl)
    · exact mem_zpowers _
    · exact mem_zpowers_iff.2 ⟨1, by rw [zpow_one, hxy]⟩
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hle (hgen ▸ mem_top q))
  rw [← QuotientGroup.ker_mk' (zpowers (x * y)), MonoidHom.mem_ker]
  show f (q * q) = 1
  rw [map_mul, ← hk, ← (Commute.refl (f x)).mul_zpow, ← map_mul, hx, map_one, one_zpow]

/-- Over a finite orbifold group the group is finite when the fibre has finite order. -/
theorem finite_of_isOfFinOrder [Finite (OrbifoldGroup ε g α)]
    (h : IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b)) :
    Finite (SeifertGroup ε g α β b) := by
  have : Finite (toOrbifold ε g α β b).ker := by
    rw [ker_toOrbifold]
    exact h.finite_zpowers
  have : Finite (SeifertGroup ε g α β b ⧸ (toOrbifold ε g α β b).ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (toOrbifold ε g α β b)).symm.toEquiv
  exact Finite.of_equiv _
    (groupEquivQuotientProdSubgroup (s := (toOrbifold ε g α β b).ker)).symm

/-- **Over the sphere with at most two cones the group is commutative.** -/
theorem commute_of_card_le_two (hr : r ≤ 2) (x y : SeifertGroup true 0 α β b) : Commute x y := by
  have hrel := orbifold_base_rel (ε := true) (g := 0) (α := α)
  simp only [surfaceWord, List.finRange_zero, List.map_nil, List.prod_nil, map_one,
    mul_one] at hrel
  obtain ⟨u, hu, h⟩ : ∃ u : SeifertGroup true 0 α β b, Commute u (PresentedGroup.of none) ∧
      ∀ a, PresentedGroup.of a ∈ zpowers (toOrbifold true 0 α β b u) := by
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · exact ⟨1, Commute.one_left _, fun a => by rcases a with i | ⟨i, -⟩ <;> exact i.elim0⟩
    · refine ⟨_, commute_cone_fibre 0, ?_⟩
      rw [toOrbifold_of]
      rintro (i | ⟨i, -⟩)
      · rw [Subsingleton.elim i 0]
        exact mem_zpowers _
      · exact i.elim0
    · refine ⟨_, commute_cone_fibre 0, ?_⟩
      rw [toOrbifold_of]
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Fin.succ_zero_eq_one] at hrel
      rintro (i | ⟨i, -⟩)
      · fin_cases i
        · exact mem_zpowers _
        · exact mem_zpowers_iff.2 ⟨-1, by simpa using inv_eq_of_mul_eq_one_right hrel⟩
      · exact i.elim0
  exact commute_of_toOrbifold_mem_zpowers hu (mem_zpowers_of_generators h _)
    (mem_zpowers_of_generators h _)

/-- **The groups of prism manifolds** over the sphere. -/
theorem finite_and_commute_mul_self_sphere {α : Fin 3 → ℕ} {β : Fin 3 → ℤ}
    (h : ∀ i, 0 < β i ∧ β i < α i) (k : Fin 3) (hk : ∀ i ≠ k, α i = 2) :
    Finite (OrbifoldGroup true 0 α) ∧ Finite (SeifertGroup true 0 α β b) ∧
      ∀ x y : SeifertGroup true 0 α β b, Commute (x * x) (y * y) := by
  have hrel := orbifold_base_rel (ε := true) (g := 0) (α := α)
  simp only [surfaceWord, List.finRange_zero, List.map_nil, List.prod_nil, map_one, mul_one,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, Fin.succ_zero_eq_one, ← mul_assoc] at hrel
  have hβ : ∀ i ≠ k, β i = 1 := fun i hi => by
    have := h i
    have := hk i hi
    omega
  have key : ∀ i j, (∀ t, t = i ∨ t = j ∨ t = k) → i ≠ k → j ≠ k →
      (PresentedGroup.of (cone i) : OrbifoldGroup true 0 α) * PresentedGroup.of (cone j) *
        PresentedGroup.of (cone k) = 1 →
      sphereNumber α β b = 4 * (β k + (b + 1) * α k) →
      Finite (OrbifoldGroup true 0 α) ∧ Finite (SeifertGroup true 0 α β b) ∧
      ∀ x y : SeifertGroup true 0 α β b, Commute (x * x) (y * y) := by
    intro i j hcov hi hj hrel hN
    have hc : ∀ t ≠ k, (PresentedGroup.of (cone t) : OrbifoldGroup true 0 α) *
        PresentedGroup.of (cone t) = 1 := fun t ht => by
      rw [← pow_two]
      exact hk t ht ▸ orbifold_cone_rel t
    have hgen : closure {(PresentedGroup.of (cone i) : OrbifoldGroup true 0 α),
        PresentedGroup.of (cone j)} = ⊤ := by
      rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
      rintro _ ⟨t | ⟨t, -⟩, rfl⟩
      · rcases hcov t with rfl | rfl | rfl
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
        · show PresentedGroup.of (cone t) ∈ Subgroup.closure _
          rw [eq_inv_of_mul_eq_one_right hrel]
          exact inv_mem (mul_mem (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp)))
      · exact t.elim0
    have hfin : Finite (OrbifoldGroup true 0 α) :=
      finite_of_involutions hgen (hc i hi) (hc j hj) <| eq_inv_of_mul_eq_one_left hrel ▸
        (isOfFinOrder_cone (fun i => by have := h i; omega) k).inv
    refine ⟨hfin, finite_seifertGroup fun h0 => ?_, commute_mul_self_of_toOrbifold
      ((commute_cone_fibre i).mul_left (commute_cone_fibre j)) ?_⟩
    · obtain ⟨h1, h2⟩ := h k
      have := Int.le_of_dvd h1 (show (α k : ℤ) ∣ β k from ⟨-(b + 1),
        by linear_combination (mul_eq_zero.1 (hN.symm.trans h0)).resolve_left four_ne_zero⟩)
      omega
    · rw [map_mul, toOrbifold_of, toOrbifold_of]
      exact mul_self_mem_zpowers_of_involutions hgen (hc i hi) (hc j hj)
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · refine key 1 2 (by decide) (by decide) (by decide) ?_ ?_
    · rwa [mul_assoc, mul_eq_one_comm] at hrel
    · rw [sphereNumber, hk 1 (by decide), hk 2 (by decide), hβ 1 (by decide), hβ 2 (by decide)]
      push_cast
      ring
  · refine key 2 0 (by decide) (by decide) (by decide) ?_ ?_
    · rwa [mul_eq_one_comm, ← mul_assoc] at hrel
    · rw [sphereNumber, hk 0 (by decide), hk 2 (by decide), hβ 0 (by decide), hβ 2 (by decide)]
      push_cast
      ring
  · refine key 0 1 (by decide) (by decide) (by decide) hrel ?_
    rw [sphereNumber, hk 0 (by decide), hk 1 (by decide), hβ 0 (by decide), hβ 1 (by decide)]
    push_cast
    ring

/-- **Over the projective plane with at most one cone the squares commute.** -/
theorem commute_mul_self_projective (hr : r ≤ 1) (x y : SeifertGroup false 1 α β b) :
    Commute (x * x) (y * y) := by
  have F := isSeifertFamily_of (ε := false) (g := 1) (α := α) (β := β) (b := b)
  let a : SeifertGroup false 1 α β b := PresentedGroup.of (some (Sum.inr ((0 : Fin 1), ())))
  let k : SeifertGroup false 1 α β b := PresentedGroup.of none
  have hk : a * k * a⁻¹ = k⁻¹ := by simpa [baseSign] using F.conj (Sum.inr ((0 : Fin 1), ()))
  have hcomm : Commute (a * a) k := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    calc a * a * k * (a * a)⁻¹ = a * (a * k * a⁻¹) * a⁻¹ := by group
      _ = k := by rw [hk, ← inv_inj, conj_inv, inv_inv, hk]
  have hcone : ∀ i : Fin r, (PresentedGroup.of (cone i) : OrbifoldGroup false 1 α) ∈
      zpowers (toOrbifold false 1 α β b a) := fun i => by
    obtain rfl : r = 1 := by have := i.2; omega
    have h := orbifold_base_rel (ε := false) (g := 1) (α := α)
    rw [show PresentedGroup.mk (orbifoldRels false 1 α) (surfaceWord false 1 1) =
      toOrbifold false 1 α β b a ^ 2 by
        rw [toOrbifold_of]; simp [surfaceWord, List.finRange_succ, PresentedGroup.of]] at h
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
    rw [Subsingleton.elim i 0, eq_inv_of_mul_eq_one_left h]
    exact inv_mem (pow_mem (mem_zpowers _) 2)
  refine commute_mul_self_of_toOrbifold hcomm (fun q => ?_) x y
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 <|
    mem_zpowers_of_generators (z := toOrbifold false 1 α β b a) (by
      rintro (i | ⟨i, ⟨⟩⟩)
      · exact hcone i
      · rw [Subsingleton.elim i 0, toOrbifold_of]
        exact mem_zpowers _) q
  rw [← (Commute.refl _).mul_zpow, ← map_mul]
  exact zpow_mem (mem_zpowers _) m

/-- **The squares do not commute in the orbifold groups over spherical triangles.** -/
theorem exists_not_commute_mul_self_triangle {α : Fin 3 → ℕ} {n : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5)
    (hα : univ.val.map α = {2, 3, n}) :
    ∃ x y : OrbifoldGroup true 0 α, ¬ Commute (x * x) (y * y) := by
  by_contra! hsq
  let c : Fin 3 → OrbifoldGroup true 0 α := fun i => PresentedGroup.of (cone i)
  have hpow : ∀ i, c i ^ α i = 1 := orbifold_cone_rel
  have hrel : c 0 * c 1 * c 2 = 1 := by
    have h := orbifold_base_rel (ε := true) (g := 0) (α := α)
    simp only [surfaceWord, List.finRange_zero, List.map_nil, List.prod_nil, map_one, mul_one,
      List.ofFn_succ, List.ofFn_zero, List.prod_cons, Fin.succ_zero_eq_one] at h
    rw [mul_assoc]
    exact h
  have h2 : ∀ i, 2 ≤ α i := fun i => by
    have : α i ∈ univ.val.map α := Multiset.mem_map_of_mem α (mem_univ_val i)
    rw [hα] at this
    simp at this
    omega
  have key : ∀ i j k : Fin 3, (∀ t, t = i ∨ t = j ∨ t = k) →
      (c i * c j * c k = 1 ∨ c j * c i * c k = 1) → α i = 2 → α j = 3 → α k = n → False := by
    intro i j k hcov hijk hi hj hk
    have hi2 : c i * c i = 1 := by rw [← pow_two, ← hi, hpow]
    have hj3 : c j * c j * c j = 1 := by
      rw [← pow_three']
      simpa [hj] using hpow j
    have hcomm : Commute (c j) (c i * c j * c i) := by
      have h := hsq (c j * c j) (c i * (c j * c j) * c i)
      have e : c j * c j * (c j * c j) = c j := by rw [← mul_assoc, hj3, one_mul]
      rwa [e, show ∀ x y : OrbifoldGroup true 0 α, x * (y * y) * x * (x * (y * y) * x) =
        x * (y * y) * (x * x) * (y * y) * x from fun x y => by simp only [mul_assoc], hi2, mul_one,
        mul_assoc (c i), e] at h
    obtain ⟨z, hz⟩ : ∃ z, z = c j * (c i * c j * c i) := ⟨_, rfl⟩
    have hz1 : z = c j * c i * (c j * c i) := by rw [hz]; simp only [mul_assoc]
    have hz2 : z = c i * c j * (c i * c j) := by rw [hz, hcomm.eq]; simp only [mul_assoc]
    have hi' : Commute z (c i) := by
      show z * c i = c i * z
      nth_rw 1 [hz1]
      rw [hz2, mul_assoc, mul_assoc (c j) (c i) (c i), hi2, mul_one, ← mul_assoc (c i) (c i * c j),
        ← mul_assoc (c i) (c i), hi2, one_mul, mul_assoc]
    have hj' : Commute z (c j) := by
      rw [hz]
      exact (Commute.refl _).mul_left hcomm.symm
    have hk' : c k * c k = z⁻¹ := by
      rcases hijk with h | h <;> rw [eq_inv_of_mul_eq_one_right h]
      · rw [hz2]
        exact (mul_inv_rev _ _).symm
      · rw [hz1]
        exact (mul_inv_rev _ _).symm
    have hc : ∀ t, Commute z (c t) := fun t => by
      rcases hcov t with rfl | rfl | rfl
      · exact hi'
      · exact hj'
      · rcases hijk with h | h <;> rw [eq_inv_of_mul_eq_one_right h]
        exacts [(hi'.mul_right hj').inv_right, (hj'.mul_right hi').inv_right]
    have hcen : z = 1 := by
      refine (sphericalTriangle_facts hn hα).2.2 z (mem_center_iff.2 fun q => ?_)
      have hle : closure (Set.range (PresentedGroup.of (rels := orbifoldRels true 0 α))) ≤
          centralizer {z} := by
        rw [closure_le]
        rintro _ ⟨t | t, rfl⟩
        · exact mem_centralizer_singleton_iff.2 (hc t).eq.symm
        · exact t.1.elim0
      rw [PresentedGroup.closure_range_of] at hle
      exact mem_centralizer_singleton_iff.1 (hle (mem_top q))
    have := orderOf_dvd_of_pow_eq_one (x := c k) (n := 2) (by rw [pow_two, hk', hcen, inv_one])
    rw [orderOf_orbifold_cone (ε := true) (g := 0) h2 (by simp) fun _ _ => le_rfl, hk] at this
    have := Nat.le_of_dvd two_pos this
    omega
  have hp : [α 0, α 1, α 2].Perm [2, 3, n] := Multiset.coe_eq_coe.1 hα
  rw [← List.mem_permutations] at hp
  simp [List.permutations, List.permutationsAux, List.permutationsAux.rec,
    List.permutationsAux2] at hp
  have h1 : c 1 * c 2 * c 0 = 1 := by rwa [mul_assoc, mul_eq_one_comm] at hrel
  have h2 : c 2 * c 0 * c 1 = 1 := by rwa [mul_assoc, mul_eq_one_comm] at h1
  rcases hp with h | h | h | h | h | h <;> obtain ⟨e0, e1, e2⟩ := h
  all_goals first
    | exact key 0 1 2 (by decide) (Or.inl hrel) e0 e1 e2
    | exact key 0 2 1 (by decide) (Or.inr h2) e0 e2 e1
    | exact key 1 2 0 (by decide) (Or.inl h1) e1 e2 e0
    | exact key 1 0 2 (by decide) (Or.inr hrel) e1 e0 e2
    | exact key 2 0 1 (by decide) (Or.inl h2) e2 e0 e1
    | exact key 2 1 0 (by decide) (Or.inr h1) e2 e1 e0

/-- **The groups of symbols on the exceptional list**: over a finite orbifold group the squares
commute, and the group is finite or commutative; the other symbols are the two of the flat
manifold. -/
theorem group_cases_of_isSymbol {I : SeifertSymbol} (hI : I.IsNormalised)
    (hX : IsExceptionalManifold.IsSymbol I) (hp : I.pairs = univ.val.map fun i => (α i, β i)) :
    (Finite (OrbifoldGroup I.orientableBase I.genus α) ∧
      (∀ x y : SeifertGroup I.orientableBase I.genus α β I.b, Commute (x * x) (y * y)) ∧
      (Finite (SeifertGroup I.orientableBase I.genus α β I.b) ∨
        ∀ x y : SeifertGroup I.orientableBase I.genus α β I.b, Commute x y)) ∨
    I = ⟨0, false, 2, 0⟩ ∨ I = ⟨-2, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ := by
  have h2 := two_le_of_pairs hI hp
  have hβ : ∀ i, 0 < β i ∧ β i < α i := fun i => by
    obtain ⟨h0, h1, -⟩ := hI (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (mem_univ_val i))
    exact ⟨h0, h1⟩
  have hr : Multiset.card I.pairs = r := by simp [hp]
  obtain ⟨b, ε, g, p⟩ := I
  dsimp only at *
  rcases hX with ⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, hne⟩ | h
  · simp only at ho hg hc
    subst ho hg
    exact Or.inl ⟨finite_orbifold_sphere h2 (by omega) fun h => by omega,
      fun x y => commute_of_card_le_two (by omega) _ _,
      Or.inr (commute_of_card_le_two (by omega))⟩
  · simp only at ho hg hx
    subst ho hg
    obtain rfl : r = 3 := by simpa [hx] using hr.symm
    obtain ⟨k, hk⟩ : ∃ k, ∀ i ≠ k, α i = 2 := by
      obtain ⟨e, he⟩ := Multiset.exists_equiv_of_map_univ_eq (f := ![(2, 1), (2, 1), x])
        (g := fun i => (α i, β i)) (by
          rw [← hp, hx]
          simp [Fin.univ_val_map, List.ofFn_succ]
          rfl)
      refine ⟨e 2, fun i hi => ?_⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      fin_cases j
      exacts [congrArg Prod.fst (he 0), congrArg Prod.fst (he 1), absurd rfl hi]
    obtain ⟨h₁, h₂, h₃⟩ := finite_and_commute_mul_self_sphere (b := b) hβ k hk
    exact Or.inl ⟨h₁, h₃, Or.inl h₂⟩
  · simp only at ho hg hc hne
    subst ho hg
    refine Or.inl ⟨finite_orbifold_projective h2 (by omega),
      commute_mul_self_projective (by omega), Or.inl (finite_seifertGroup_projective (by omega)
        (fun i => by have := h2 i; omega) fun h0 => ?_)⟩
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · exact hne.elim (fun h => h (by simpa using h0)) fun h => h (Multiset.card_eq_zero.1 hr)
    · obtain ⟨h1, h2⟩ := hβ 0
      have := Int.le_of_dvd h1 (show (α 0 : ℤ) ∣ β 0 from ⟨-b, by
        simp only [univ_unique, prod_singleton, sum_singleton, Fin.default_eq_zero] at h0
        linear_combination h0⟩)
      omega
  · exact Or.inr h

/-- **Over a finite orbifold group homomorphisms to the integers are trivial** when the fibre is
sent to zero. -/
theorem hom_int_eq_one_of_finite [Finite (OrbifoldGroup ε g α)]
    (f : SeifertGroup ε g α β b →* Multiplicative ℤ) (hf : f (PresentedGroup.of none) = 1)
    (x : SeifertGroup ε g α β b) : f x = 1 := by
  have hx : x ^ Nat.card (OrbifoldGroup ε g α) ∈ (toOrbifold ε g α β b).ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_card_eq_one']
  rw [ker_toOrbifold] at hx
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hx
  have h : f x ^ Nat.card (OrbifoldGroup ε g α) = 1 := by
    rw [← map_pow, ← hn, map_zpow, hf, one_zpow]
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_one, smul_eq_zero] at h'
  exact Multiplicative.toAdd.injective (h'.resolve_left Nat.card_pos.ne')

/-- The orbifold group of a symbol off the list is infinite when its group is that of the flat
manifold on the list. -/
theorem infinite_orbifoldGroup_of_hom {I : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (hX : ¬ IsExceptionalManifold.IsSymbol I)
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    (f : SeifertGroup I.orientableBase I.genus α β I.b →* Multiplicative ℤ)
    {x : SeifertGroup I.orientableBase I.genus α β I.b} (hx : f x ≠ 1) :
    Infinite (OrbifoldGroup I.orientableBase I.genus α) := by
  refine not_finite_iff_infinite.1 fun hQ => hx (hom_int_eq_one_of_finite f ?_ x)
  rcases group_cases hI hg hX hp with ⟨-, ⟨-, hQ'⟩ | ⟨-, hF⟩ | ⟨e, -, -⟩⟩ | ⟨hA, -⟩
  · exact absurd hQ (not_finite_iff_infinite.2 hQ')
  · obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1
      (f.isOfFinOrder (isOfFinOrder_of_finite (PresentedGroup.of none)))
    have e' := congrArg Multiplicative.toAdd e
    rw [toAdd_pow, toAdd_one, smul_eq_zero] at e'
    exact Multiplicative.toAdd.injective (e'.resolve_left hn.ne')
  · subst e
    have h := congrArg (fun z => Multiplicative.toAdd (f z))
      ((isSeifertFamily_of (ε := false) (g := 1) (α := α) (β := β) (b := 0)).conj (Sum.inr (0, ())))
    simp [baseSign] at h
    exact Multiplicative.toAdd.injective (by simp only [toAdd_one]; omega)
  · exact absurd hA not_hasTwoAxes_of_finite

/-- **The list is read off the group.**  A symbol with the group of a symbol on the exceptional list
is on the list. -/
theorem isSymbol_of_mulEquiv {I I' : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (hI' : I'.IsNormalised)
    (hg' : I'.orientableBase = false → I'.genus ≠ 0)
    (hp : I.pairs = univ.val.map fun i => (α i, β i)) {r' : ℕ} {α' : Fin r' → ℕ} {β' : Fin r' → ℤ}
    (hp' : I'.pairs = univ.val.map fun i => (α' i, β' i))
    (φ : SeifertGroup I.orientableBase I.genus α β I.b ≃*
      SeifertGroup I'.orientableBase I'.genus α' β' I'.b)
    (hX' : IsExceptionalManifold.IsSymbol I') : IsExceptionalManifold.IsSymbol I := by
  by_contra hX
  rcases group_cases_of_isSymbol hI' hX' hp' with ⟨hQ', hsq, hfc⟩ | hflat
  · rcases group_cases hI hg hX hp with ⟨-, ⟨hR, hQ⟩ | ⟨⟨hE, hpos⟩, hF⟩ | ⟨e, hQ, hG⟩⟩ | ⟨hA, -⟩
    · exact not_finite_iff_infinite.2 (infinite_orbifoldGroup_of_mulEquiv hR hp φ.symm) hQ'
    · obtain ⟨ho, hg0, n, hn, hpn⟩ := exists_triple_of_baseChar_pos hI hE hg hpos
      obtain ⟨b, ε, g, p⟩ := I
      simp only at ho hg0 hp hpn φ
      subst ho hg0
      rw [hp, Multiset.map_map] at hpn
      change univ.val.map α = _ at hpn
      obtain rfl : r = 3 := by simpa using congrArg Multiset.card hpn
      obtain ⟨x, y, hxy⟩ := exists_not_commute_mul_self_triangle hn hpn
      obtain ⟨x, rfl⟩ := toOrbifold_surjective (β := β) (b := b) x
      obtain ⟨y, rfl⟩ := toOrbifold_surjective (β := β) (b := b) y
      refine hxy ?_
      have h := ((hsq (φ x) (φ y)).map φ.symm).map (toOrbifold true 0 α β b)
      simpa using h
    · subst e
      refine not_finite_iff_infinite.2 hG ?_
      rcases hfc with hF' | hC'
      · exact Finite.of_equiv _ φ.symm.toEquiv
      · refine finite_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)
        have h := (isSeifertFamily_of (ε := false) (g := 1) (α := α) (β := β) (b := 0)).conj
          (Sum.inr (0, ()))
        have hc := (hC' (φ (PresentedGroup.of (some (Sum.inr (0, ())))))
          (φ (PresentedGroup.of none))).map φ.symm
        simp only [MulEquiv.symm_apply_apply] at hc
        rw [hc.eq, mul_inv_cancel_right] at h
        simp only [baseSign, cond_false, Units.val_neg, Units.val_one, zpow_neg, zpow_one] at h
        rw [pow_two]
        exact eq_inv_iff_mul_eq_one.1 h
    · exact not_hasTwoAxes_of_finite (hA.of_mulEquiv φ)
  · obtain ⟨⟨f, x, hx⟩, hN', hJ⟩ : (∃ (f : SeifertGroup I'.orientableBase I'.genus α' β' I'.b →*
        Multiplicative ℤ) (x : _), f x ≠ 1) ∧
        IsAdmissible I'.orientableBase I'.genus α' β' ∧
        (Invariants.IsFlatKlein ⟨I'.orientableBase, I'.genus, r', α', β', I'.b⟩ ∨
          Invariants.IsFlatPillow ⟨I'.orientableBase, I'.genus, r', α', β', I'.b⟩) := by
      rcases hflat with rfl | rfl
      · obtain rfl : r' = 0 := by simpa using (congrArg Multiset.card hp').symm
        exact ⟨exists_hom_klein, ⟨fun i => i.elim0, hg', by simp [genCount]⟩,
          Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · obtain rfl : r' = 4 := by simpa using (congrArg Multiset.card hp').symm
        obtain ⟨rfl, rfl⟩ := eq_two_one_of_pairs hI' hp' (by simp)
        exact ⟨exists_hom_pillow (fun _ => rfl) fun _ => rfl,
          ⟨fun i => by norm_num, hg', by norm_num [genCount]⟩,
          Or.inr ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
    have hQ := infinite_orbifoldGroup_of_hom hI hg hX hp (f.comp φ.toMonoidHom)
      (x := φ.symm x) (by simpa using hx)
    have hβ : ∀ i, 0 < β i ∧ β i < α i := fun i => by
      obtain ⟨h0, h1, -⟩ := hI (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (mem_univ_val i))
      exact ⟨h0, h1⟩
    have hN : IsAdmissible I.orientableBase I.genus α β := ⟨hβ, hg, not_lt.1 fun hlt =>
      not_finite_iff_infinite.2 hQ (finite_orbifold_of_char_pos (two_le_of_pairs hI hp) hg hlt)⟩
    have hrel := Invariants.related_of_mulEquiv (I := ⟨_, _, r, α, β, I.b⟩)
      (J := ⟨_, _, r', α', β', I'.b⟩) hN hN' φ
    have hI₀ : Invariants.IsFlatKlein ⟨I.orientableBase, I.genus, r, α, β, I.b⟩ ∨
        Invariants.IsFlatPillow ⟨I.orientableBase, I.genus, r, α, β, I.b⟩ := by
      rcases hrel with ⟨e₁, e₂, σ, hσ, hb⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · have hr : r = r' := by simpa using Fintype.card_congr σ
        dsimp only at e₁ e₂ σ hσ hb
        refine hJ.imp (fun ⟨j₁, j₂, j₃, j₄⟩ => ⟨e₁.trans j₁, e₂.trans j₂, hr.trans j₃, ?_⟩)
          fun ⟨j₁, j₂, j₃, j₄, j₅⟩ => ⟨e₁.trans j₁, e₂.trans j₂, hr.trans j₃, ?_, fun i => ?_⟩
        · dsimp only at *
          omega
        · dsimp only at *
          omega
        · have h := j₅ (σ i)
          have h₁ := hσ i
          dsimp only at *
          refine ⟨h₁.symm.trans h.1, ?_⟩
          rcases hb with ⟨h₂, -⟩ | ⟨h₂, -⟩ <;> have := h₂ i <;> omega
      · exact Or.inl h
      · exact Or.inr h
    refine hX (Or.inr (Or.inr (Or.inr ?_)))
    refine hI₀.imp (fun ⟨h₁, h₂, h₃, h₄⟩ => SeifertSymbol.ext h₄ h₁ h₂ ?_)
      fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => SeifertSymbol.ext h₄ h₁ h₂ ?_
    · obtain rfl : r = 0 := h₃
      exact hp
    · obtain rfl : r = 4 := h₃
      rw [hp, show (fun i => (α i, β i)) = fun _ => (2, 1) from
        funext fun i => Prod.ext (h₅ i).1 (h₅ i).2]
      rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- **The exceptional list is read off any fibration.**  A closed oriented manifold is on the
exceptional list if and only if the normalised invariants of its fibration are, whichever fibration
is chosen. -/
theorem isExceptionalManifold_iff_isSymbol {I : SeifertSymbol} (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) :
    IsExceptionalManifold M ↔ IsExceptionalManifold.IsSymbol I := by
  refine ⟨fun h => ?_, fun h => Or.inr (Or.inr ⟨inferInstance, inferInstance, o, S, I, hI, hS, h⟩)⟩
  have hg := genus_ne_zero_of_hasInvariants hS
  obtain ⟨r, α, β, hp, x, ⟨p⟩⟩ : ∃ (r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ),
      I.pairs = univ.val.map (fun i => (α i, β i)) ∧ ∃ x : M, Nonempty
        (SeifertGroup I.orientableBase I.genus α β I.b ≃* FundamentalGroup M x) := by
    obtain ⟨r, α, β, hp, ⟨P⟩⟩ := exists_markedPresentation hS
    exact ⟨r, α, β, hp, _, ⟨P.presentation⟩⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := S.t2Space
  obtain ⟨_, _, o', S', I', hI', hS', hX'⟩ := exists_isSymbol h
  obtain ⟨r', α', β', hp', ⟨P'⟩⟩ := exists_markedPresentation hS'
  exact isSymbol_of_mulEquiv hI hg hI' (genus_ne_zero_of_hasInvariants hS') hp hp' (p.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (P'.basePoint : M)).trans
      P'.presentation.symm)) hX'

/-- **The six kinds.**  Every fibration of an exceptional closed manifold has invariants of one of
the six kinds that its base determines. -/
theorem isExceptional_of_isExceptionalManifold {I : SeifertSymbol} (hI : I.IsNormalised)
    (hS : S.HasInvariants o I) (h : IsExceptionalManifold M) : I.IsExceptional := by
  rcases (isExceptionalManifold_iff_isSymbol hI hS).1 h with ⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ |
    ⟨ho, hg, hc, -⟩ | rfl | rfl
  · exact Or.inl ⟨ho, hg, hc⟩
  · exact Or.inr (Or.inl ⟨ho, hg, by simp [hx], by simp [hx]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ho, hg, hc⟩))
  all_goals simp [SeifertSymbol.IsExceptional]

end FurtherTheory
