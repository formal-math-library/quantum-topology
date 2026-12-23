/-
A vertex with all its edges carried round.
-/
import Canon.Lemmas.PlaneMaps.Deform.Marks
import Canon.Lemmas.PlaneMaps.VertexTurn

/-!
# A full turn of a vertex

A vertex read from another first end has its vector moved by the cyclic isomorphism. Once all the
ends have been the first one, the vector is the same again.

## Main results

* `GraphMarks.iterate_turnStar`: a full turn of a vertex.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} (K : Empty → SignedCoupon obj)

/-- The vector of a vertex with its first ends moved to the end is the turned vector. -/
theorem exists_iterate_turnStar : ∀ (U W : List (L × Bool)) {a a' : List (L × Bool)}
    (h : a = U ++ W) (h' : a' = W ++ U) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)),
    ∃ ψ : 𝟙_ C ⟶ rowObj (endRow obj a'), (turnStar K)^[U.length] ⟨a, φ⟩ = ⟨a', ψ⟩ ∧
      StringNet.turnList (signedEnd obj) U W h h' (φ ≫ (wordIso obj a).inv) =
        ψ ≫ (wordIso obj a').inv
  | [], W, a, a', h, h', φ => by
    obtain rfl : a' = a := by simp [h, h']
    exact ⟨φ, rfl, StringNet.turnList_nil _ _ _ _ _⟩
  | (x, b) :: U, W, a, a', h, h', φ => by
    subst h
    obtain ⟨ψ, h₁, h₂⟩ := exists_iterate_turnStar U (W ++ [(x, b)]) (a := (U ++ W) ++ [(x, b)])
      (a' := a') (by simp) (by simp [h']) ((denote K).map (bendVertex K x b (U ++ W) φ))
    refine ⟨ψ, h₁, Eq.trans ?_ h₂⟩
    exact (StringNet.turnList_trans (signedEnd obj) [(x, b)] U W rfl rfl (by simp)
      (by simp [h']) rfl h' _).symm.trans (congrArg _ (turnList_bendVertex K x b (U ++ W) φ))

/-- **A full turn of a vertex is the identity.** -/
theorem iterate_turnStar (v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) :
    (turnStar K)^[v.1.length] v = v := by
  obtain ⟨a, φ⟩ := v
  obtain ⟨ψ, h₁, h₂⟩ := exists_iterate_turnStar K a [] (List.append_nil a).symm rfl φ
  have h₃ := StringNet.turnList_turnList (signedEnd obj) [] a rfl (List.append_nil a).symm
    (φ ≫ (wordIso obj a).inv)
  rw [StringNet.turnList_nil] at h₃
  rw [h₁, (cancel_mono _).1 (h₃.symm.trans h₂)]
  rfl

/-- The marks of a vertex do not depend on its first end. -/
theorem starMarks_turn (z : OnePoint ℂ) (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) {γ γ' : ℕ → ℝ → OnePoint ℂ} {s : ℝ}
    (h : ∀ j < l.length, map (γ' j) (𝓝[>] s) = map (γ (j + 1)) (𝓝[>] s))
    (h' : map (γ' l.length) (𝓝[>] s) = map (γ 0) (𝓝[>] s)) :
    starMarks K z ⟨l ++ [(x, b)], (denote K).map (bendVertex K x b l φ)⟩ γ' s =
      starMarks K z ⟨(x, b) :: l, φ⟩ γ s := by
  have h₁ : ((l ++ [(x, b)]).mapIdx fun j _ => map (γ' j) (𝓝[>] s)) =
      (((x, b) :: l).mapIdx fun j _ => map (γ j) (𝓝[>] s)).rotate 1 := by
    rw [List.mapIdx_append, List.mapIdx_cons (l := l), List.rotate_cons_succ, List.rotate_zero]
    refine congrArg₂ (· ++ ·) (List.ext_getElem (by simp) fun j hj _ => ?_) ?_
    · simpa using h j (by simpa using hj)
    · simpa using h'
  have h₂ : ∀ n : ℕ, (Sum.inr (z, (turnStar K)^[n] ⟨l ++ [(x, b)], (denote K).map
      (bendVertex K x b l φ)⟩, ((l ++ [(x, b)]).mapIdx fun j _ => map (γ' j) (𝓝[>] s)).rotate n) :
        Mark obj) = .inr (z, (turnStar K)^[n + 1] ⟨(x, b) :: l, φ⟩,
          (((x, b) :: l).mapIdx fun j _ => map (γ j) (𝓝[>] s)).rotate (n + 1)) := fun n => by
    rw [h₁, List.rotate_rotate, add_comm 1 n]
    rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, (h₂ n).symm⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨n + l.length, (h₂ _).trans ?_⟩
    have h₃ : (turnStar K)^[n + l.length + 1] ⟨(x, b) :: l, φ⟩ =
        (turnStar K)^[n] ⟨(x, b) :: l, φ⟩ := by
      rw [add_assoc, Function.iterate_add_apply]
      exact congrArg _ (iterate_turnStar K ⟨(x, b) :: l, φ⟩)
    have h₄ : (((x, b) :: l).mapIdx fun j _ => map (γ j) (𝓝[>] s)).rotate (n + l.length + 1) =
        (((x, b) :: l).mapIdx fun j _ => map (γ j) (𝓝[>] s)).rotate n := by
      have h₅ := List.rotate_length (((x, b) :: l).mapIdx fun j _ => map (γ j) (𝓝[>] s))
      rw [List.length_mapIdx, List.length_cons] at h₅
      rw [add_assoc, add_comm n, ← List.rotate_rotate, h₅]
    rw [h₃, h₄]

end CategoryTheory.PivotalCategoryB.GraphMarks
