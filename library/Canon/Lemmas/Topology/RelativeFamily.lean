/-
Families of homeomorphisms that treat the members of a finite disjoint family of sets one after
the other.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Treating the sets of a finite disjoint family one after the other

Let `p` and `q` be two properties of closed subsets of a normed group `E`, and suppose that every
set `A` with `p` is carried to a set with `q` by the end of a jointly continuous family of
homeomorphisms of `E`, starting at the identity and with bounded support, which can be chosen so
as to fix every point of a given closed set disjoint from `A`.  Then finitely many pairwise
disjoint sets with `p` are carried to sets with `q` by the end of one such family: the sets are
treated one after the other, the sets already treated and the sets still to treat being fixed.

* `Homeomorph.exists_family_forall_image_of_relative`: the family for finitely many sets.
-/

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E]

/-- The form of `Homeomorph.exists_family_forall_image_of_relative` in which a closed set `F`
disjoint from all the sets is fixed by the family: the statement that is proved by induction on
the number of sets. -/
theorem exists_family_forall_image_of_relative_of_isClosed (p q : Set E → Prop)
    (hp : ∀ A, p A → IsClosed A) (hq : ∀ B, q B → IsClosed B)
    (step : ∀ A, p A → ∀ F : Set E, IsClosed F → Disjoint F A →
      ∃ Ψ : unitInterval → E ≃ₜ E, Continuous (fun x : unitInterval × E => Ψ x.1 x.2) ∧
        Ψ 0 = Homeomorph.refl E ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
        (∀ t, ∀ x ∈ F, Ψ t x = x) ∧ q (Ψ 1 '' A))
    {l : ℕ} (A : Fin l → Set E) (hA : ∀ i, p (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (F : Set E) (hF : IsClosed F)
    (hFA : ∀ i, Disjoint F (A i)) :
    ∃ Ψ : unitInterval → E ≃ₜ E, Continuous (fun x : unitInterval × E => Ψ x.1 x.2) ∧
      Ψ 0 = Homeomorph.refl E ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
      (∀ t, ∀ x ∈ F, Ψ t x = x) ∧ ∀ i, q (Ψ 1 '' A i) := by
  induction l generalizing F with
  | zero =>
    exact ⟨fun _ => Homeomorph.refl E, continuous_snd, rfl, ⟨0, fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun i => i.elim0⟩
  | succ l ih =>
    -- the last set is fixed while the others are treated
    have hlast : ∀ i : Fin l, Disjoint (A (Fin.last l)) (A i.castSucc) := fun i =>
      hdisj (Fin.castSucc_lt_last i).ne'
    obtain ⟨Ψ, hΨc, hΨ0, ⟨R, hR⟩, hΨF, hΨq⟩ :=
      ih (fun i => A i.castSucc) (fun i => hA i.castSucc)
        (fun i j hij => hdisj (fun h => hij (Fin.castSucc_injective l h)))
        (F ∪ A (Fin.last l)) (hF.union (hp _ (hA _)))
        (fun i => Set.disjoint_union_left.2 ⟨hFA i.castSucc, hlast i⟩)
    -- the sets already treated are fixed while the last one is treated
    have hcl : IsClosed (F ∪ ⋃ i : Fin l, Ψ 1 '' A i.castSucc) :=
      hF.union (isClosed_iUnion_of_finite fun i => hq _ (hΨq i))
    have hd : Disjoint (F ∪ ⋃ i : Fin l, Ψ 1 '' A i.castSucc) (A (Fin.last l)) := by
      refine Set.disjoint_union_left.2 ⟨hFA _, Set.disjoint_iUnion_left.2 fun i => ?_⟩
      refine Set.disjoint_left.2 ?_
      rintro y ⟨x, hx, rfl⟩ hy
      have hfix : Ψ 1 (Ψ 1 x) = Ψ 1 x := hΨF 1 _ (Or.inr hy)
      have hxy : Ψ 1 x = x := (Ψ 1).injective hfix
      rw [hxy] at hy
      exact Set.disjoint_left.1 (hlast i) hy hx
    obtain ⟨Ψ', hΨ'c, hΨ'0, ⟨R', hR'⟩, hΨ'F, hΨ'q⟩ := step _ (hA (Fin.last l)) _ hcl hd
    refine ⟨fun t => (Ψ t).trans (Ψ' t), ?_, ?_, ⟨max R R', fun t x hx => ?_⟩,
      fun t x hx => ?_, ?_⟩
    · exact hΨ'c.comp (continuous_fst.prodMk hΨc)
    · ext x
      simp [hΨ0, hΨ'0]
    · change Ψ' t (Ψ t x) = x
      rw [hR t x ((le_max_left _ _).trans hx), hR' t x ((le_max_right _ _).trans hx)]
    · change Ψ' t (Ψ t x) = x
      rw [hΨF t x (Or.inl hx), hΨ'F t x (Or.inl hx)]
    · intro i
      have himg : ((Ψ 1).trans (Ψ' 1)) '' A i = Ψ' 1 '' (Ψ 1 '' A i) := by
        rw [Set.image_image]
        rfl
      rw [himg]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have h1 : Ψ 1 '' A (Fin.last l) = A (Fin.last l) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [hΨF 1 x (Or.inr hx)]
          · intro hy
            exact ⟨y, hy, hΨF 1 y (Or.inr hy)⟩
        rw [h1]
        exact hΨ'q
      · have h2 : Ψ' 1 '' (Ψ 1 '' A j.castSucc) = Ψ 1 '' A j.castSucc := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [hΨ'F 1 x (Or.inr (Set.mem_iUnion.2 ⟨j, hx⟩))]
          · intro hy
            exact ⟨y, hy, hΨ'F 1 y (Or.inr (Set.mem_iUnion.2 ⟨j, hy⟩))⟩
        rw [h2]
        exact hΨq j

/-- Let `p`, `q` be properties of subsets of a normed group `E` that only closed sets have, and
suppose that for every set `A` with `p` and every closed set `F` disjoint from `A` there is a
jointly continuous family `Ψ t`, `0 ≤ t ≤ 1`, of homeomorphisms of `E`, with `Ψ 0` the identity,
none moving a point of large norm or a point of `F`, such that `Ψ 1 '' A` has `q`.  Then for
finitely many pairwise disjoint sets `A i` with `p` there is one such family with
`q (Ψ 1 '' A i)` for all `i`. -/
theorem exists_family_forall_image_of_relative (p q : Set E → Prop)
    (hp : ∀ A, p A → IsClosed A) (hq : ∀ B, q B → IsClosed B)
    (step : ∀ A, p A → ∀ F : Set E, IsClosed F → Disjoint F A →
      ∃ Ψ : unitInterval → E ≃ₜ E, Continuous (fun x : unitInterval × E => Ψ x.1 x.2) ∧
        Ψ 0 = Homeomorph.refl E ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
        (∀ t, ∀ x ∈ F, Ψ t x = x) ∧ q (Ψ 1 '' A))
    {l : ℕ} (A : Fin l → Set E) (hA : ∀ i, p (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    ∃ Ψ : unitInterval → E ≃ₜ E, Continuous (fun x : unitInterval × E => Ψ x.1 x.2) ∧
      Ψ 0 = Homeomorph.refl E ∧ (∃ R : ℝ, ∀ t x, R ≤ ‖x‖ → Ψ t x = x) ∧
      ∀ i, q (Ψ 1 '' A i) := by
  obtain ⟨Ψ, hc, h0, hR, -, hq'⟩ :=
    exists_family_forall_image_of_relative_of_isClosed p q hp hq step A hA hdisj ∅
      isClosed_empty (fun _ => Set.empty_disjoint _)
  exact ⟨Ψ, hc, h0, hR, hq'⟩

end Homeomorph
