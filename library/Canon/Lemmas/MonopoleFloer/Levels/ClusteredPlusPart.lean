/-
Clusters of generators that belong to a Heegaard diagram.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Close
import Canon.Lemmas.MonopoleFloer.Levels.ClusterComplex
import Canon.Lemmas.MonopoleFloer.Levels.HomotopicPlusPart
import Canon.Lemmas.MonopoleFloer.Levels.ShiftMap
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Clusters that belong to a Heegaard diagram

Let the generators of a monopole complex of bounded levels form clusters, one for each pair of a
generator of a Heegaard diagram and a number, and let each cluster have the homology of one
generator.  Then the complex is close to one that contains the part of the plus complex of the
diagram of bounded action.

## Main results

* `MonopoleFloer.LevelComplex.IsClustered.isCounterpart_reducedComplex`: the differential.
* `MonopoleFloer.LevelComplex.IsClustered.exists_isPlusPart`: the differential and the action.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {S : Set ℤ} {a η : ℝ} {K : LevelComplex N R}
  {σ : ZMod N → Rˣ}

/-- The smaller complex has one generator for each cluster, and the matrix of its differential. -/
theorem IsClustered.isCounterpart_reducedComplex {Λ : Type} {A : Λ → ℝ} {d : Λ → ZMod N}
    {lab : K.Generator → Λ} {deg : K.Generator → ℤ} (hK : IsClustered A d S a η K lab deg)
    (hη : 0 ≤ η) {D I P H} (hr : IsReduction A a d K lab D I P H) (hσ : Function.Periodic σ 2)
    {n : Λ → Λ → R} {ε : Λ → Rˣ} {w : Λ → ReducedGenerator A a lab}
    (hw : ∀ l (hl : A l ≤ a), w l = .inl ⟨l, hl⟩)
    (hn : ∀ l m : {l // A l ≤ a}, σ (d l) * D (single (.inl l) 1) (.inl m) = ε l * ε m * n l m) :
    IsCounterpart A n d S a η ((reducedComplex hr).twist hσ) w ε where
  injOn l hl m hm h := by
    rw [hw l hl, hw m hm] at h
    exact congrArg Subtype.val (Sum.inl_injective h)
  degree_eq {l} hl := by
    rw [hw l hl]
    rfl
  abs_level_sub_le {l} hl k _ _ := by
    rw [hw l hl]
    change |A l - A l| ≤ η
    rwa [sub_self, abs_zero]
  exists_eq {k} hk q hq h := by
    obtain l | x := q
    · exact ⟨l, l.2, hw l l.2⟩
    · have h1 := hK.lt_level x.2 hk hq
      change K.level x k ≤ a - η at h
      linarith
  differential_apply {l m} hl hm := by
    rw [hw l hl, hw m hm, twist_differential_single]
    exact hn ⟨l, hl⟩ ⟨m, hm⟩
  differential_eq_zero {l} hl q hq := by
    rw [hw l hl]
    refine (twist_differential_single hσ _ _).trans
      (mul_eq_zero_of_right _ (by_contra fun h => ?_))
    obtain ⟨m, -, rfl⟩ := hr.differential_inl ⟨l, hl⟩ (mem_support_iff.2 h)
    exact hq m m.2 (hw m m.2)

/-- **A clustered complex is close to one that contains a part of the plus complex**, if its
clusters belong to the pairs `(x, n)`, with the action `A x + n`, if the differential leads from the
chain of one cluster to those of the others as in the plus complex, and if for each `x` the action
is homotopic to a map which does so between the clusters of the pairs `(x, n)`. -/
theorem IsClustered.exists_isPlusPart [IsDomain R] [Fact (∀ u : Rˣ, u * u = 1)] {G : Type}
    [Finite G] {A : G → ℝ} {c : G → G → ℤ → R} {d : G × ℕ → ZMod N} {lab : K.Generator → G × ℕ}
    {deg : K.Generator → ℤ} {i : G × ℕ → K.Generator →₀ R}
    {p : G × ℕ → (K.Generator →₀ R) →ₗ[R] R}
    {h : G × ℕ → Module.End R (K.Generator →₀ R)}
    (hK : IsClustered (fun m : G × ℕ => A m.1 + m.2) d S (a + 1) η K lab deg) (hη : 0 ≤ η)
    (hp : ∀ l : G × ℕ, A l.1 + l.2 ≤ a + 1 →
      IsClusterContraction lab deg K.differential l (i l) (p l) (h l))
    (hσ : Function.Periodic σ 2) {ε : G × ℕ → Rˣ}
    (hδ : ∀ l m : G × ℕ, A l.1 + l.2 ≤ a + 1 → A m.1 + m.2 ≤ a + 1 →
      σ (d l) * p m (K.differential (i l)) = ε l * ε m * c l.1 m.1 (l.2 - m.2))
    (hd : ∀ x n, d (x, n + 1) = d (x, n) + 2) {V W : G → Module.End R (K.Generator →₀ R)}
    (hVW : ∀ x g, A (lab g).1 + (lab g).2 ≤ a + 1 → K.action (single g 1) - V x (single g 1) =
      K.differential (W x (single g 1)) + W x (K.differential (single g 1)))
    (hV : ∀ x, IsShiftMap A (a + 1) lab deg (V x))
    (hVx : ∀ x (n : ℕ), A x + n ≤ a → p (x, n) (V x (i (x, n + 1))) = ε (x, n + 1) * ε (x, n))
    (hW : ∀ x, IsFilteredMap (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab lab (W x))
    (ha : ∃ x, A x ≤ a) :
    ∃ K', (∀ q, IsClose S q η K K') ∧ ∃ w, IsPlusPart A c d S a η (K'.twist hσ) w ε := by
  classical
  obtain ⟨x₀, hx₀⟩ := id ha
  have hfin : {l : G × ℕ | A l.1 + l.2 ≤ a + 1}.Finite := by
    obtain ⟨b, hb⟩ := (Set.finite_range A).bddBelow
    obtain ⟨n, hn⟩ := exists_nat_ge (a + 1 - b)
    refine (Set.finite_univ.prod (Set.finite_Iic n)).subset fun l hl => ⟨trivial, ?_⟩
    have h1 := hb ⟨l.1, rfl⟩
    have hl : A l.1 + l.2 ≤ a + 1 := hl
    exact Nat.cast_le.1 ((by linarith : (l.2 : ℝ) ≤ a + 1 - b).trans hn)
  obtain ⟨D, I, P, H, hr, hD⟩ := hK.exists_isReduction hfin hp
  let w (m : G × ℕ) : ReducedGenerator (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab :=
    if hm : A m.1 + m.2 ≤ a + 1 then .inl ⟨m, hm⟩
    else .inl ⟨(x₀, 0), show A x₀ + (0 : ℕ) ≤ a + 1 by rw [Nat.cast_zero]; linarith⟩
  have hw (m : G × ℕ) (hm : A m.1 + m.2 ≤ a + 1) : w m = .inl ⟨m, hm⟩ := dif_pos hm
  have hK' : IsCounterpart (fun m : G × ℕ => A m.1 + m.2) (fun l m => c l.1 m.1 (l.2 - m.2)) d S
      (a + 1) η ((reducedComplex hr).twist hσ) w ε :=
    hK.isCounterpart_reducedComplex hη hr hσ hw fun l m => by
      rw [(hD l m).1, hδ l m l.2 m.2]
  -- the maps of the smaller complex
  have hX {X} (hX : IsFilteredMap (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab lab X) {l : G × ℕ}
      (hl : A l.1 + l.2 ≤ a + 1) {r} (h : P (X (I (single (w l) 1))) r ≠ 0) :
      ∃ m : G × ℕ, A m.1 + m.2 ≤ A l.1 + l.2 ∧ w m = r := by
    rw [hw l hl] at h
    obtain ⟨m, hm, rfl⟩ := hr.projection_mem_of_le hl (map_mem_supported
      (fun g hg g' hg' => (hX g (le_trans hg hl) g' (mem_support_iff.1 hg')).trans hg)
      (supported_mono (fun g hg => hg.2) (hr.inclusion_inl ⟨l, hl⟩))) (mem_support_iff.2 h)
    exact ⟨m, hm, hw m m.2⟩
  have hVD (x : G) {l m : G × ℕ} (hl : A l.1 + l.2 ≤ a + 1) (hm : A m.1 + m.2 ≤ a + 1) :
      P (V x (I (single (w l) 1))) (w m) = p m (V x (i l)) := by
    rw [hw l hl, hw m hm]
    exact (hD ⟨l, hl⟩ ⟨m, hm⟩).2 _ fun g hg g' h => ((hV x).lt_and_le hg h).imp_left le_of_lt
  obtain ⟨K', hcl, hK'⟩ := hK'.exists_isPlusPart hσ (fun l m hl hm hlm => by
      have hl' : A l.1 + l.2 ≤ a + 1 := by linarith
      rw [hw l hl', hw m hm] at hlm
      obtain ⟨m', hm', h1⟩ := hr.differential_inl ⟨l, hl'⟩ (mem_support_iff.2 hlm)
      obtain rfl := Sum.inl_injective h1
      exact le_trans hm' hl) hd (V := fun x => P ∘ₗ V x ∘ₗ I) (W := fun x => P ∘ₗ W x ∘ₗ I)
    (fun x l hl => by
      rw [hw l hl]
      have h1 := congrArg P (eqOn_supported (f := K.action - V x)
        (g := K.differential ∘ₗ W x + W x ∘ₗ K.differential) (hVW x)
        (supported_mono (fun g hg => le_trans hg.2 hl) (hr.inclusion_inl ⟨l, hl⟩)))
      have h2 := congr($hr.differential_comp_inclusion (single (.inl ⟨l, hl⟩) 1))
      have h3 (v) := congr($hr.projection_comp_differential v)
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub,
        map_add] at h1 h2 h3 ⊢
      rw [h1, h2, h3])
    (fun x l hl r h1 => by
      obtain ⟨m, hm, rfl⟩ := hX (fun g hg g' h => ((hV x).lt_and_le hg h).1.le) hl h1
      exact ⟨m, rfl, (hV x).eq_of_functional_ne_zero (hp l hl) (hp m (hm.trans hl)) hl
        (by rwa [← hVD x hl (hm.trans hl)])⟩)
    (fun x n hx => (hVD x (l := (x, n + 1)) (m := (x, n)) (by push_cast; linarith)
      (by linarith)).trans (hVx x n hx))
    (fun x l hl r h1 => by
      obtain ⟨m, hm, rfl⟩ := hX (hW x) (hl.trans (by linarith)) h1
      exact ⟨m, hm.trans hl, rfl⟩) ha
  refine ⟨K', fun q => ?_, hK'⟩
  simpa using IsClose.trans hη le_rfl (hK.isClose_reducedComplex hr hη q) (hcl q)

end MonopoleFloer.LevelComplex
