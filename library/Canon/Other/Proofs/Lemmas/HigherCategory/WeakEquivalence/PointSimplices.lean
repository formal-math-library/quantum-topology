import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Simplicial sets of tuples of points

The simplices of `pointSimplices X` are the tuples of points of `X`. For real functions on a set
of points with the intermediate value property along segments, the tuples which lie, for each of
the functions, in an interval of length two around an integer form a weakly contractible
subcomplex.

## Main results

* `Canon.pointSimplices.isContractible_slabs`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set

universe u

namespace Canon

/-- The simplicial set whose simplices are the tuples of points of a type. -/
def pointSimplices (X : Type) : SSet.{u} where
  obj L := ULift.{u} (Fin (L.unop.len + 1) → X)
  map α := ↾fun y ↦ ⟨fun k ↦ y.down (α.unop.toOrderHom k)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A simplicial set is weakly contractible. -/
abbrev IsContractibleSSet (K : SSet.{u}) : Prop :=
  IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.{u}.from K)

theorem isWeakEquivalence_of_isContractibleSSet {A B : SSet.{u}} (f : A ⟶ B)
    (hA : IsContractibleSSet A) (hB : IsContractibleSSet B) : IsWeakEquivalence f :=
  (IsWeakEquivalence.comp_iff_left hB).1
    (SSet.stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (SSet.stdSimplex.isTerminalObj₀.from A) ▸ hA)

theorem IsContractibleSSet.of_isWeakEquivalence {A B : SSet.{u}} (f : A ⟶ B)
    (hf : IsWeakEquivalence f) (hA : IsContractibleSSet A) : IsContractibleSSet B :=
  (IsWeakEquivalence.comp_iff_right hf).1
    (SSet.stdSimplex.isTerminalObj₀.hom_ext (f ≫ SSet.stdSimplex.isTerminalObj₀.from B)
      (SSet.stdSimplex.isTerminalObj₀.from A) ▸ hA)

/-- The inclusion of a subcomplex into a union is a weak equivalence when the intersection
includes in the other part as one. -/
theorem isWeakEquivalence_homOfLE_sup {Z : SSet.{u}} (A B : Z.Subcomplex)
    (h : IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))) :
    IsWeakEquivalence (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) :=
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  h.of_isPushout sq.isPushout.flip

/-- A union of weakly contractible subcomplexes with weakly contractible intersection is weakly
contractible. -/
theorem IsContractibleSSet.sup {Z : SSet.{u}} {A B : Z.Subcomplex} (hA : IsContractibleSSet A)
    (hB : IsContractibleSSet B) (hAB : IsContractibleSSet (A ⊓ B : Z.Subcomplex)) :
    IsContractibleSSet (A ⊔ B : Z.Subcomplex) :=
  .of_isWeakEquivalence _
    (isWeakEquivalence_homOfLE_sup A B (isWeakEquivalence_of_isContractibleSSet _ hAB hA)) hB

namespace pointSimplices

variable {X : Type}

/-- The tuples which lie in a set and, for each function of a list, in the open interval of
length two around some integer. -/
def slabs (l : List (X → ℝ)) (Y : Set X) : (pointSimplices.{u} X).Subcomplex where
  obj _ := {y | (∀ k, y.down k ∈ Y) ∧ ∀ f ∈ l, ∃ j : ℤ, ∀ k, |f (y.down k) - j| < 1}
  map _ _ hy := ⟨fun _ ↦ hy.1 _, fun f hf ↦ (hy.2 f hf).imp fun _ hj _ ↦ hj _⟩

/-- The tuples in a non-empty set contract to one of its points. -/
theorem isContractible_slabs_nil {Y : Set X} {c : X} (hc : c ∈ Y) :
    IsContractibleSSet (slabs.{u} [] Y : SSet.{u}) := by
  classical
  let K : SSet.{u} := (slabs.{u} [] Y : SSet.{u})
  let p : (Δ[0] : SSet.{u}) ⟶ K :=
    { app := fun L ↦ ↾fun _ ↦ ⟨⟨fun _ ↦ c⟩, fun _ ↦ hc, fun f hf ↦ (List.not_mem_nil hf).elim⟩
      naturality := fun _ _ _ ↦ rfl }
  refine .of_homotopy_inverse _ p
    { h :=
        { app := fun L ↦ ↾fun z ↦ ⟨⟨fun k ↦
            if SSet.stdSimplex.asOrderHom z.2 k = 0 then c else z.1.1.down k⟩,
              fun k ↦ by dsimp; split <;> [exact hc; exact z.1.2.1 k],
              fun f hf ↦ (List.not_mem_nil hf).elim⟩
          naturality := fun _ _ _ ↦ rfl }
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := SSet.stdSimplex.isTerminalObj₀.from _
      h₀ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  · refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Subtype.ext (congrArg ULift.up (funext fun k ↦ if_pos rfl))
  · refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Subtype.ext (congrArg ULift.up (funext fun k ↦ if_neg (by decide : ¬ (1 : Fin 2) = 0)))

/-- The tuples which lie in slabs are weakly contractible, when the functions have the
intermediate value property along segments of the set and are bounded on it. -/
theorem isContractible_slabs (l : List (X → ℝ)) :
    ∀ (Y : Set X), Y.Nonempty →
      (∀ a ∈ Y, ∀ b ∈ Y, ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ z ∈ Y, ∀ f ∈ l, f z = (1 - t) * f a + t * f b) →
      (∀ f ∈ l, ∃ C, ∀ y ∈ Y, |f y| ≤ C) → IsContractibleSSet (slabs.{u} l Y : SSet.{u}) := by
  induction l with
  | nil => exact fun Y ⟨c, hc⟩ _ _ ↦ isContractible_slabs_nil hc
  | cons g l ih =>
    intro Y hne hY hC
    -- the values of `g` fill the interval between any two of them
    have hg : ∀ a ∈ Y, ∀ b ∈ Y, ∀ v : ℝ, g a < v → v < g b → ∃ z ∈ Y, g z = v := by
      intro a ha b hb v h₁ h₂
      have hpos : 0 < g b - g a := by linarith
      obtain ⟨z, hz, hz'⟩ := hY a ha b hb ((v - g a) / (g b - g a))
        ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
      refine ⟨z, hz, (hz' g (List.mem_cons_self ..)).trans ?_⟩
      field_simp
      ring
    let piece (j : ℤ) : Set X := {y ∈ Y | |g y - j| < 1}
    -- slabs of `l` over a convex part
    have hpiece : ∀ s : Set X, (∀ a ∈ Y, ∀ b ∈ Y, ∀ z ∈ Y, a ∈ s → b ∈ s →
        (∃ t ∈ Icc (0 : ℝ) 1, g z = (1 - t) * g a + t * g b) → z ∈ s) →
        (Y ∩ s).Nonempty → IsContractibleSSet (slabs.{u} l (Y ∩ s) : SSet.{u}) := by
      intro s hs hne
      refine ih _ hne (fun a ha b hb t ht ↦ ?_) fun f hf ↦
        (hC f (List.mem_cons_of_mem _ hf)).imp fun C h y hy ↦ h y hy.1
      obtain ⟨z, hz, hz'⟩ := hY a ha.1 b hb.1 t ht
      exact ⟨z, ⟨hz, hs a ha.1 b hb.1 z hz ha.2 hb.2 ⟨t, ht, hz' g (List.mem_cons_self ..)⟩⟩,
        fun f hf ↦ hz' f (List.mem_cons_of_mem _ hf)⟩
    have hband : ∀ (j : ℤ) (a b z t : ℝ), t ∈ Icc (0 : ℝ) 1 → z = (1 - t) * a + t * b →
        |a - j| < 1 → |b - j| < 1 → |z - j| < 1 := by
      intro j a b z t ht hz ha hb
      have := (convex_Ioo ((j : ℝ) - 1) (j + 1)) (x := a) (by
        rw [abs_lt] at ha; constructor <;> linarith)
        (y := b) (by rw [abs_lt] at hb; constructor <;> linarith)
        (sub_nonneg.2 ht.2) ht.1 (by ring)
      simp only [smul_eq_mul, ← hz, mem_Ioo] at this
      rw [abs_lt]
      constructor <;> linarith [this.1, this.2]
    let S (j : ℤ) := slabs.{u} l (Y ∩ {y | |g y - j| < 1})
    have hS : ∀ j, (piece j).Nonempty → IsContractibleSSet (S j : SSet.{u}) := fun j hj ↦
      hpiece _ (fun a _ b _ z _ ha hb ⟨t, ht, hz⟩ ↦ hband j _ _ _ t ht hz ha hb) hj
    let U (a : ℤ) (d : ℕ) : (pointSimplices.{u} X).Subcomplex :=
      { obj := fun L ↦ {y | ∃ j : ℤ, a ≤ j ∧ j ≤ a + d ∧ y ∈ (S j).obj L}
        map := fun α y ↦ fun ⟨j, h₁, h₂, h⟩ ↦ ⟨j, h₁, h₂, (S j).map α h⟩ }
    have hU : ∀ (a : ℤ) (d : ℕ), (∀ j : ℤ, a ≤ j → j ≤ a + (d : ℤ) → (piece j).Nonempty) →
        IsContractibleSSet (U a d : SSet.{u}) := by
      intro a d
      induction d with
      | zero =>
        intro hne
        have : U a 0 = S a := by
          ext L y
          exact ⟨fun ⟨j, h₁, h₂, h⟩ ↦ (show j = a by omega) ▸ h,
            fun h ↦ ⟨a, le_rfl, by simp, h⟩⟩
        exact this ▸ hS a (hne a le_rfl (by simp))
      | succ d ihd =>
        intro hne
        have hj₁ := hne (a + (d : ℤ)) (by omega) (by omega)
        have hj₂ := hne (a + d + 1) (by omega) (by omega)
        have : U a (d + 1) = U a d ⊔ S (a + d + 1) := by
          ext L y
          refine ⟨fun ⟨j, h₁, h₂, h⟩ ↦ ?_, ?_⟩
          · by_cases hj : j ≤ a + d
            · exact Or.inl ⟨j, h₁, hj, h⟩
            · exact Or.inr ((show j = a + d + 1 by push_cast at h₂; omega) ▸ h)
          · rintro (⟨j, h₁, h₂, h⟩ | h)
            · exact ⟨j, h₁, by push_cast; omega, h⟩
            · exact ⟨_, by omega, by push_cast; omega, h⟩
        rw [this]
        refine .sup (ihd fun j h₁ h₂ ↦ hne j h₁ (by push_cast; omega)) (hS _ hj₂) ?_
        have : U a d ⊓ S (a + d + 1) = slabs.{u} l
            (Y ∩ {y | |g y - ((a + d : ℤ) : ℝ)| < 1 ∧ |g y - ((a + d + 1 : ℤ) : ℝ)| < 1}) := by
          ext L y
          constructor
          · rintro ⟨⟨j, -, h₂, h⟩, h'⟩
            refine ⟨fun k ↦ ⟨(h.1 k).1, ?_, (h'.1 k).2⟩, h.2⟩
            have e : j = a + d := by
              have e₁ : |g (y.down k) - j| < 1 := (h.1 k).2
              have e₂ : |g (y.down k) - (a + d + 1 : ℤ)| < 1 := (h'.1 k).2
              rw [abs_lt] at e₁ e₂
              have e₃ : ((a + d + 1 : ℤ) : ℝ) < ((j + 2 : ℤ) : ℝ) := by
                push_cast; push_cast at e₂; linarith
              have := Int.cast_lt.1 e₃
              omega
            exact e ▸ (h.1 k).2
          · exact fun h ↦ ⟨⟨a + d, by omega, le_rfl, fun k ↦ ⟨(h.1 k).1, (h.1 k).2.1⟩, h.2⟩,
              fun k ↦ ⟨(h.1 k).1, (h.1 k).2.2⟩, h.2⟩
        rw [this]
        refine hpiece _ (fun p _ q _ z _ hp hq ⟨t, ht, hz⟩ ↦
          ⟨hband _ _ _ _ t ht hz hp.1 hq.1, hband _ _ _ _ t ht hz hp.2 hq.2⟩) ?_
        obtain ⟨p, hp, hp'⟩ := hj₁
        obtain ⟨q, hq, hq'⟩ := hj₂
        rw [abs_lt] at hp' hq'
        push_cast at hp' hq' ⊢
        by_cases h₁ : (a : ℝ) + d < g p
        · exact ⟨p, hp, abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        by_cases h₂ : g q < a + d + 1
        · exact ⟨q, hq, abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        obtain ⟨z, hz, hz'⟩ := hg p hp q hq (a + d + 1 / 2) (by linarith) (by linarith)
        refine ⟨z, hz, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith
    -- the range of slabs that meet the set
    obtain ⟨C, hC'⟩ := hC g (List.mem_cons_self ..)
    obtain ⟨N, hN⟩ := exists_nat_gt (C + 1)
    classical
    let J := (Finset.Icc (-(N : ℤ)) N).filter fun j ↦ (piece j).Nonempty
    have hJ : ∀ j, (piece j).Nonempty → j ∈ J := fun j hj ↦ by
      obtain ⟨y, hy, hy'⟩ := hj
      have := abs_le.1 (hC' y hy)
      rw [abs_lt] at hy'
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, y, hy, abs_lt.2 hy'⟩
      · exact (Int.cast_le (R := ℝ)).1 (by push_cast; linarith)
      · exact (Int.cast_le (R := ℝ)).1 (by push_cast; linarith)
    obtain ⟨c, hc⟩ := hne
    have hJne : J.Nonempty := ⟨_, hJ ⌊g c⌋ ⟨c, hc, abs_lt.2
      ⟨by linarith [Int.floor_le (g c)], by linarith [Int.lt_floor_add_one (g c)]⟩⟩⟩
    let a := J.min' hJne
    let b := J.max' hJne
    have hab : a ≤ b := J.min'_le _ (J.max'_mem hJne)
    have : U a (b - a).toNat = slabs.{u} (g :: l) Y := by
      ext L y
      constructor
      · rintro ⟨j, -, -, h⟩
        exact ⟨fun k ↦ (h.1 k).1, List.forall_mem_cons.2 ⟨⟨j, fun k ↦ (h.1 k).2⟩, h.2⟩⟩
      · intro h
        obtain ⟨⟨j, hj⟩, hl⟩ := List.forall_mem_cons.1 h.2
        have hj' : j ∈ J := hJ j ⟨y.down 0, h.1 0, hj 0⟩
        exact ⟨j, J.min'_le _ hj', by have := J.le_max' _ hj'; omega,
          fun k ↦ ⟨h.1 k, hj k⟩, hl⟩
    rw [← this]
    refine hU a _ fun j h₁ h₂ ↦ ?_
    obtain ⟨p, hp, hp'⟩ := (Finset.mem_filter.1 (J.min'_mem hJne)).2
    obtain ⟨q, hq, hq'⟩ := (Finset.mem_filter.1 (J.max'_mem hJne)).2
    rcases h₁.eq_or_lt with rfl | h₁
    · exact ⟨p, hp, hp'⟩
    rcases (show j ≤ b by omega).eq_or_lt with rfl | h₂
    · exact ⟨q, hq, hq'⟩
    rw [abs_lt] at hp' hq'
    have e₁ : ((a + 1 : ℤ) : ℝ) ≤ j := Int.cast_le.2 h₁
    have e₂ : ((j + 1 : ℤ) : ℝ) ≤ b := Int.cast_le.2 h₂
    push_cast at e₁ e₂
    obtain ⟨z, hz, hz'⟩ := hg p hp q hq j (by linarith) (by linarith)
    exact ⟨z, hz, by simp [hz']⟩

end pointSimplices

end Canon
