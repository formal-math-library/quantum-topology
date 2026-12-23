/-
The pairing of cocycles on the classes of a listed surface.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Components

/-!
# The pairing by classes

Sums of a cocycle along walks behave as values of a homomorphism.  Two cocycles with the same sums
along all closed walks differ by a coboundary, so the pairing depends only on those sums.  It is
the sum of the pairings of the parts of the cocycles on the classes of the labels.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.IsMemberCocycle`, `classPart`.
* `LowDimensionalTopology.ListedGroup.walkSum_append`, `walkSum_gauge`.
* `LowDimensionalTopology.ListedGroup.pairing_congr_of_walkSum`, `pairing_eq_sum_classPart`.
-/

open NormalSurfaces.Conjugacy (walkVal wordGroup)

noncomputable section

namespace LowDimensionalTopology.ListedGroup

variable {d : ℕ × List (List ℕ)} {T U : List (List ℕ)} {s : List Bool} {x y z : ℕ}
  {l l' : List ℕ}

/-- A value of pairs that is a cocycle on the labels of each member. -/
def IsMemberCocycle (d : ℕ × List (List ℕ)) (c : ℕ → ℕ → ℤ) : Prop :=
  ∀ m ∈ d.2, ∀ a ∈ m, ∀ b ∈ m, ∀ e ∈ m, a ≤ d.1 → b ≤ d.1 → e ≤ d.1 → c a b + c b e = c a e

/-- A cocycle of the members is a homomorphism of the pairs. -/
theorem exists_wordHom {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle d c) :
    ∃ F : wordGroup (faceWords d) →* Multiplicative ℤ,
      ∀ x y, F (stepVal d x y) = Multiplicative.ofAdd (c x y) := by
  refine ⟨PresentedGroup.toGroup
    (f := fun k => Multiplicative.ofAdd (c k.unpair.1 k.unpair.2)) fun r hr => ?_, fun x y =>
      (PresentedGroup.toGroup.of _).trans (by rw [Nat.unpair_pair])⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
  obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hw
  simp only [faceWord, FreeGroup.lift_mk, List.map_cons, List.map_nil, cond_true, cond_false,
    List.prod_cons, List.prod_nil, mul_one, Nat.unpair_pair]
  rw [← hc m hm a ha b hb e he h1 h2 h3, ofAdd_add]
  group

/-- The sum along a walk is the value of the homomorphism. -/
theorem map_walkVal_eq_walkSum {c : ℕ → ℕ → ℤ} {F : wordGroup (faceWords d) →* Multiplicative ℤ}
    (hF : ∀ x y, F (stepVal d x y) = Multiplicative.ofAdd (c x y)) (l : List ℕ) :
    F (walkVal (stepVal d) l) = Multiplicative.ofAdd (walkSum c l) := by
  rw [map_walkVal, ofAdd_walkSum]
  exact congrArg (walkVal · l) (funext fun x => funext fun y => hF x y)

/-- The sum along a composite. -/
theorem walkSum_append {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle d c) (hl : isWalk d x y l)
    (hl' : isWalk d y z l') : walkSum c (l ++ l'.tail) = walkSum c l + walkSum c l' := by
  obtain ⟨F, hF⟩ := exists_wordHom hc
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_add, ← map_walkVal_eq_walkSum hF, ← map_walkVal_eq_walkSum hF,
    ← map_walkVal_eq_walkSum hF, (isWalk_append hl hl').2, map_mul]

/-- The sum along a walk with one step more. -/
theorem walkSum_concat {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle d c) (hl : isWalk d x y l)
    (hyz : SameMember d y z) : walkSum c (l ++ [z]) = walkSum c l + c y z := by
  obtain ⟨F, hF⟩ := exists_wordHom hc
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_add, ← map_walkVal_eq_walkSum hF, ← map_walkVal_eq_walkSum hF,
    (isWalk_concat hl hyz).2, map_mul, hF]

/-- The sum along a reversed walk. -/
theorem walkSum_reverse {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle d c) (hl : isWalk d x y l) :
    walkSum c l.reverse = -walkSum c l := by
  obtain ⟨F, hF⟩ := exists_wordHom hc
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_neg, ← map_walkVal_eq_walkSum hF, ← map_walkVal_eq_walkSum hF,
    (isWalk_reverse hl).2, map_inv]

/-- Along a walk a change by a function of the labels telescopes. -/
theorem walkSum_gauge {c c' : ℕ → ℕ → ℤ} (f : ℕ → ℤ) (hl : isWalk d x z l)
    (h : ∀ a b, SameMember d a b → (∃ m, isWalk d x a m) → c' a b = f a + c a b - f b) :
    walkSum c' l = f x + walkSum c l - f z := by
  induction hl using walk_induction with
  | base hb => simp [walkSum]
  | step a b r hw hab hr ih =>
    have h1 := h a b hab ⟨[a], isWalk_singleton.2 ⟨rfl, rfl, hab.left⟩⟩
    have h2 := ih fun p q hpq ⟨m, hm⟩ => h p q hpq ⟨a :: m, by
      obtain ⟨m', rfl⟩ : ∃ m', m = b :: m' := ⟨_, eq_cons_of_isWalk hm⟩
      exact isWalk_cons_cons.2 ⟨rfl, hab, hm⟩⟩
    simp only [walkSum, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons] at h2 ⊢
    rw [h1]
    linarith

/-- Values equal at the pairs that a walk can reach have equal sums. -/
theorem walkSum_congr {c c' : ℕ → ℕ → ℤ} (hl : isWalk d x z l)
    (h : ∀ a b, SameMember d a b → (∃ m, isWalk d x a m) → c' a b = c a b) :
    walkSum c' l = walkSum c l := by
  simpa using walkSum_gauge (c := c) (c' := c') (fun _ => 0) hl fun a b hab hm => by
    simpa using h a b hab hm

/-- The pairing sees only the pairs of the triangles. -/
theorem pairing_congr {c c' e e' : ℕ → ℕ → ℤ}
    (hc : ∀ u ∈ U, c (u.getD 0 0) (u.getD 1 0) = c' (u.getD 0 0) (u.getD 1 0))
    (he : ∀ u ∈ U, e (u.getD 1 0) (u.getD 2 0) = e' (u.getD 1 0) (u.getD 2 0)) :
    pairing T s U c e = pairing T s U c' e' := by
  refine congrArg (chainEval (signedFaces T s)) (funext fun u => ?_)
  cases hU : U.any fun v => decide (v = u)
  · rfl
  · obtain ⟨v, hv, hvu⟩ := List.any_eq_true.1 hU
    obtain rfl : v = u := of_decide_eq_true hvu
    simp only [cond_true, cupValue, hc v hv, he v hv]

/-- Labels of a triangle are labels of one member. -/
theorem sameMember_getD {n : ℕ} (hU : ∀ u ∈ U, u.length = 3 ∧ ∀ w ∈ u, w ≤ n) {u : List ℕ}
    (hu : u ∈ U) {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    SameMember (n, U) (u.getD i 0) (u.getD j 0) := by
  obtain ⟨h3, hle⟩ := hU u hu
  have hmem : ∀ k, k < 3 → u.getD k 0 ∈ u := fun k hk => by
    rw [List.getD_eq_getElem _ _ (h3 ▸ hk)]
    exact List.getElem_mem _
  exact ⟨hle _ (hmem i hi), hle _ (hmem j hj), u, hu, hmem i hi, hmem j hj⟩

/-- A cocycle of the members has no coboundary on the triangles. -/
theorem coboundary_eq_zero {n : ℕ} (hU : ∀ u ∈ U, u.length = 3 ∧ ∀ w ∈ u, w ≤ n)
    {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle (n, U) c) {u : List ℕ} (hu : u ∈ U) :
    coboundary c u = 0 := by
  obtain ⟨h3, hle⟩ := hU u hu
  have hmem : ∀ k, k < 3 → u.getD k 0 ∈ u := fun k hk => by
    rw [List.getD_eq_getElem _ _ (h3 ▸ hk)]
    exact List.getElem_mem _
  have := hc u hu _ (hmem 0 (by omega)) _ (hmem 1 (by omega)) _ (hmem 2 (by omega))
    (hle _ (hmem 0 (by omega))) (hle _ (hmem 1 (by omega))) (hle _ (hmem 2 (by omega)))
  rw [coboundary]
  linarith

/-- Two cocycles with equal sums along the closed walks differ by a coboundary. -/
theorem exists_gauge {c c' : ℕ → ℕ → ℤ} (hc : IsMemberCocycle d c) (hc' : IsMemberCocycle d c')
    (h : ∀ v l, isWalk d v v l → walkSum c' l = walkSum c l) :
    ∃ f : ℕ → ℤ, ∀ a b, SameMember d a b → c' a b = c a b + (f b - f a) := by
  classical
  let r : Setoid {v // SameMember d v v} :=
    { r := fun v w => ∃ l, isWalk d v.1 w.1 l
      iseqv := ⟨fun v => ⟨[v.1], isWalk_singleton.2 ⟨rfl, rfl, v.2⟩⟩,
        fun ⟨_, h⟩ => ⟨_, (isWalk_reverse h).1⟩,
        fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, (isWalk_append h h').1⟩⟩ }
  have hroot : ∀ v : {v // SameMember d v v}, ∃ l, isWalk d (⟦v⟧ : Quotient r).out.1 v.1 l :=
    fun v => Quotient.mk_out (s := r) v
  choose m hm using hroot
  let f : ℕ → ℤ := fun v => if hv : SameMember d v v then
    walkSum c' (m ⟨v, hv⟩) - walkSum c (m ⟨v, hv⟩) else 0
  refine ⟨f, fun a b hab => ?_⟩
  simp only [f, dif_pos hab.left, dif_pos hab.right]
  have hrel : (⟦⟨a, hab.left⟩⟧ : Quotient r) = ⟦⟨b, hab.right⟩⟧ :=
    Quotient.sound (s := r) ⟨[a] ++ [b], (isWalk_concat
      (isWalk_singleton.2 ⟨rfl, rfl, hab.left⟩) hab).1⟩
  have ha := hm ⟨a, hab.left⟩
  rw [hrel] at ha
  have hb := (isWalk_reverse (hm ⟨b, hab.right⟩)).1
  have h₁ := (isWalk_concat ha hab).1
  have hloop := h _ _ (isWalk_append h₁ hb).1
  rw [walkSum_append hc' h₁ hb, walkSum_append hc h₁ hb, walkSum_concat hc' ha hab,
    walkSum_concat hc ha hab, walkSum_reverse hc' (hm _), walkSum_reverse hc (hm _)] at hloop
  linarith

/-- **The pairing depends only on the sums along closed walks.** -/
theorem pairing_congr_of_walkSum {n : ℕ} (hU : ∀ u ∈ U, u.length = 3 ∧ ∀ w ∈ u, w ≤ n)
    (hb : boundsTest T s U = true) {c c' e e' : ℕ → ℕ → ℤ} (hc : IsMemberCocycle (n, U) c)
    (hc' : IsMemberCocycle (n, U) c') (he : IsMemberCocycle (n, U) e)
    (he' : IsMemberCocycle (n, U) e')
    (hcs : ∀ v l, isWalk (n, U) v v l → walkSum c' l = walkSum c l)
    (hes : ∀ v l, isWalk (n, U) v v l → walkSum e' l = walkSum e l) :
    pairing T s U c' e' = pairing T s U c e := by
  obtain ⟨f, hf⟩ := exists_gauge hc hc' hcs
  obtain ⟨g, hg⟩ := exists_gauge he he' hes
  rw [pairing_congr (c' := fun a b => c a b + (f b - f a)) (e' := fun a b => e a b + (g b - g a))
    (fun u hu => hf _ _ (sameMember_getD hU hu (by omega) (by omega)))
    fun u hu => hg _ _ (sameMember_getD hU hu (by omega) (by omega))]
  have he₀ : ∀ u ∈ U, coboundary (fun a b => e a b + (g b - g a)) u = 0 := fun u hu => by
    have := coboundary_eq_zero hU he hu
    simp only [coboundary] at this ⊢
    linarith
  rw [pairing_add_left, pairing_coboundary_left hb f he₀, add_zero, pairing_add_right,
    pairing_coboundary_right hb g fun u hu => coboundary_eq_zero hU hc hu, add_zero]

open scoped Classical in
/-- The part of a value of pairs on the class of a label. -/
def classPart (d : ℕ × List (List ℕ)) (v : ℕ) (c : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  if SameMember d a b ∧ ∃ l, isWalk d v a l then c a b else 0

/-- A part of a cocycle is one. -/
theorem IsMemberCocycle.classPart {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle d c) (v : ℕ) :
    IsMemberCocycle d (classPart d v c) := fun m hm a ha b hb e he h1 h2 h3 => by
  classical
  have hab : SameMember d a b := ⟨h1, h2, m, hm, ha, hb⟩
  have hbe : SameMember d b e := ⟨h2, h3, m, hm, hb, he⟩
  have hae : SameMember d a e := ⟨h1, h3, m, hm, ha, he⟩
  by_cases hr : ∃ l, isWalk d v a l
  · have hr' : ∃ l, isWalk d v b l := hr.elim fun l hl => ⟨_, (isWalk_concat hl hab).1⟩
    simp [ListedGroup.classPart, hab, hbe, hae, hr, hr', hc m hm a ha b hb e he h1 h2 h3]
  · have hr' : ¬ ∃ l, isWalk d v b l :=
      fun ⟨_, hl⟩ => hr ⟨_, (isWalk_concat hl hab.symm).1⟩
    simp [ListedGroup.classPart, hr, hr']

/-- **The pairing is the sum over the classes.** -/
theorem pairing_eq_sum_classPart {n : ℕ} (hU : ∀ u ∈ U, u.length = 3 ∧ ∀ w ∈ u, w ≤ n)
    {ι : Type*} [Fintype ι] (rep : ι → ℕ)
    (hrep : ∀ v, SameMember (n, U) v v → ∃! j, ∃ l, isWalk (n, U) (rep j) v l)
    (c e : ℕ → ℕ → ℤ) :
    pairing T s U c e =
      ∑ j, pairing T s U (classPart (n, U) (rep j) c) (classPart (n, U) (rep j) e) := by
  classical
  have hsum : ∀ (S : Finset ι) (g : ι → List ℕ → ℤ),
      chainEval (signedFaces T s) (fun u => ∑ j ∈ S, g j u) =
        ∑ j ∈ S, chainEval (signedFaces T s) (g j) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp [chainEval]
    | insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      rw [chainEval_add, ih]
  rw [pairing]
  refine Eq.trans ?_ (hsum Finset.univ _)
  refine congrArg _ (funext fun u => ?_)
  cases hu : U.any fun v => decide (v = u)
  · simp
  obtain ⟨v, hv, hvu⟩ := List.any_eq_true.1 hu
  obtain rfl : v = u := of_decide_eq_true hvu
  have h01 := sameMember_getD hU hv (i := 0) (j := 1) (by omega) (by omega)
  have h12 := sameMember_getD hU hv (i := 1) (j := 2) (by omega) (by omega)
  obtain ⟨j, ⟨l, hl⟩, huniq⟩ := hrep _ h01.left
  simp only [cond_true]
  rw [Finset.sum_eq_single j]
  · rw [cupValue, cupValue, classPart, classPart, if_pos ⟨h01, l, hl⟩,
      if_pos ⟨h12, _, (isWalk_concat hl h01).1⟩]
  · intro k _ hk
    rw [cupValue, classPart, if_neg (fun hw => hk (huniq k hw.2)), zero_mul]
  · exact fun h => absurd (Finset.mem_univ j) h

end LowDimensionalTopology.ListedGroup

end
