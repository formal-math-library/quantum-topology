/-
Bijective restrictions and germwise acyclicity of restrictions in cohomological systems.
-/
import Canon.Lemmas.MicrolocalSheaf.CohomologicalSystem
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Separation.Hausdorff

/-!
# Restrictions in cohomological systems

The form in which the micro-support estimates use a cohomological system: restriction maps that
are bijective in every degree, their behaviour under Mayer-Vietoris and under increasing unions,
and germwise bijectivity of restriction to an open set.

## Main definitions

* `TopCat.CohomologicalSystem.ResBijective`.
* `TopCat.CohomologicalSystem.RestrictionAcyclicWithin`, `RestrictionAcyclicAt`.
* `TopCat.CohomologicalSystem.IsDeformationInvariant`, `IsContinuous`.
-/

universe w u

open TopologicalSpace Function

namespace TopCat.CohomologicalSystem

variable {X : Type u} [TopologicalSpace X] (A : CohomologicalSystem.{w} X)

/-- Restriction along `h` is bijective in every degree. -/
def ResBijective {V W : Opens X} (h : V ≤ W) : Prop :=
  ∀ i, Bijective (A.res i h)

/-- Near `x` restriction from the traces on `U` to the traces on `U ⊓ Ω` is bijective on germs in
every degree. -/
def RestrictionAcyclicWithin (U Ω : Opens X) (x : X) : Prop :=
  ∀ (i : ℤ) (V : Opens X), x ∈ V →
    (∀ a : A.H i (V ⊓ U), A.res i (inf_le_left : V ⊓ U ⊓ Ω ≤ V ⊓ U) a = 0 →
      ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ A.res i (inf_le_inf_right U h) a = 0) ∧
    ∀ b : A.H i (V ⊓ U ⊓ Ω), ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧ ∃ a : A.H i (W ⊓ U),
      A.res i (inf_le_left : W ⊓ U ⊓ Ω ≤ W ⊓ U) a =
        A.res i (inf_le_inf_right Ω (inf_le_inf_right U h)) b

/-- Near `x` restriction to `Ω` is bijective on germs in every degree. -/
def RestrictionAcyclicAt (Ω : Opens X) (x : X) : Prop :=
  A.RestrictionAcyclicWithin ⊤ Ω x

/-- The non-characteristic deformation lemma for the system: restriction between two members of a
left continuous increasing family with compact growth is bijective when restriction to the later
members is acyclic at the limit points outside them. -/
def IsDeformationInvariant : Prop :=
  ∀ (U : ℝ → Opens X) (hU : Monotone U), (∀ t, U t ≤ ⨆ s : Set.Iio t, U s) →
    (∀ s t, s ≤ t → IsCompact (closure ((U t : Set X) \ U s))) →
    (∀ s t, s ≤ t → ∀ x : X, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → x ∉ U t →
      A.RestrictionAcyclicAt (U t) x) →
    ∀ (s t : ℝ) (h : s ≤ t), A.ResBijective (hU h)

/-- Compatible classes on an increasing sequence come from its union, uniquely if restriction
between consecutive terms is surjective one degree lower. -/
structure IsContinuous : Prop where
  /-- Existence of a class on the union. -/
  exists_class : ∀ (i : ℤ) (V : ℕ → Opens X) (hV : Monotone V) (a : ∀ n, A.H i (V n)),
    (∀ n : ℕ, A.res i (hV n.le_succ) (a (n + 1)) = a n) →
      ∃ c : A.H i (⨆ n, V n), ∀ n, A.res i (le_iSup V n) c = a n
  /-- Uniqueness of the class on the union. -/
  eq_zero : ∀ (i : ℤ) (V : ℕ → Opens X) (hV : Monotone V),
    (∀ n : ℕ, Surjective (A.res (i - 1) (hV n.le_succ))) →
      ∀ c : A.H i (⨆ n, V n), (∀ n, A.res i (le_iSup V n) c = 0) → c = 0

variable {A} {U V W : Opens X}

/-- Two restrictions with bijective composite and bijective second map have bijective first. -/
theorem ResBijective.of_trans {h : U ≤ V} {h' : V ≤ W} (h₁ : A.ResBijective (h.trans h'))
    (h₂ : A.ResBijective h) : A.ResBijective h' := fun i => by
  have hc : ⇑(A.res i h) ∘ ⇑(A.res i h') = A.res i (h.trans h') := funext (A.res_res i h h')
  exact (Bijective.of_comp_iff' (h₂ i) _).1 (hc ▸ h₁ i)

/-- Bijective restrictions on two open sets and on their intersection give one on the union. -/
theorem ResBijective.sup {V₀ W₀ : Opens X} {hV : V₀ ≤ V} {hW : W₀ ≤ W} (h₁ : A.ResBijective hV)
    (h₂ : A.ResBijective hW) (h₃ : A.ResBijective (inf_le_inf hV hW)) :
    A.ResBijective (sup_le_sup hV hW) := by
  intro k
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    have hl : A.res (i + 1) le_sup_left c = (0 : A.H _ V) := (h₁ _).injective <| by
      rw [A.res_res, map_zero, ← A.res_res _ le_sup_left (sup_le_sup hV hW), hc, map_zero]
    have hr : A.res (i + 1) le_sup_right c = (0 : A.H _ W) := (h₂ _).injective <| by
      rw [A.res_res, map_zero, ← A.res_res _ le_sup_right (sup_le_sup hV hW), hc, map_zero]
    obtain ⟨a, rfl⟩ := A.exists_δ_eq i V W c hl hr
    rw [A.δ_res i hV hW, A.δ_eq_zero_iff] at hc
    obtain ⟨b₀, c₀, hbc⟩ := hc
    obtain ⟨b, rfl⟩ := (h₁ i).surjective b₀
    obtain ⟨c, rfl⟩ := (h₂ i).surjective c₀
    refine (A.δ_eq_zero_iff i V W a).2 ⟨b, c, (h₃ i).injective ?_⟩
    rw [map_sub, A.res_res, A.res_res, ← hbc, A.res_res, A.res_res]
  · intro c₀
    obtain ⟨a, ha⟩ := (h₁ (i + 1)).surjective (A.res _ le_sup_left c₀)
    obtain ⟨b, hb⟩ := (h₂ (i + 1)).surjective (A.res _ le_sup_right c₀)
    obtain ⟨c, hcl, hcr⟩ := A.exists_glue (i + 1) V W a b ((h₃ (i + 1)).injective <| by
      rw [A.res_res, A.res_res, ← A.res_res _ inf_le_left hV, ha, A.res_res,
        ← A.res_res _ inf_le_right hW, hb, A.res_res])
    obtain ⟨e₀, he₀⟩ := A.exists_δ_eq i V₀ W₀ (c₀ - A.res _ (sup_le_sup hV hW) c)
      (by rw [map_sub, A.res_res, ← A.res_res _ hV le_sup_left, hcl, ha, sub_self])
      (by rw [map_sub, A.res_res, ← A.res_res _ hW le_sup_right, hcr, hb, sub_self])
    obtain ⟨e, rfl⟩ := (h₃ i).surjective e₀
    exact ⟨c + A.δ i V W e, by rw [map_add, A.δ_res i hV hW, he₀, add_sub_cancel]⟩

/-- Bijective restrictions from the terms of an increasing sequence to one open set give one from
the union. -/
theorem IsContinuous.resBijective_iSup (hA : A.IsContinuous) {V : ℕ → Opens X} (hV : Monotone V)
    {V₀ : Opens X} (hle : ∀ n, V₀ ≤ V n) (h : ∀ n, A.ResBijective (hle n)) :
    A.ResBijective ((hle 0).trans (le_iSup V 0)) := by
  have hstep : ∀ i (n : ℕ), Bijective (A.res i (hV n.le_succ)) := fun i n =>
    (ResBijective.of_trans (h := hle n) (h' := hV n.le_succ) (h (n + 1)) (h n)) i
  intro i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    refine hA.eq_zero i V hV (fun n => (hstep _ n).surjective) c fun n => (h n i).injective ?_
    rw [A.res_res, map_zero]
    exact hc
  · intro c₀
    choose a ha using fun n => (h n i).surjective c₀
    obtain ⟨c, hc⟩ := hA.exists_class i V hV a fun n => (h n i).injective <| by
      rw [A.res_res, ha (n + 1), ha n]
    exact ⟨c, by rw [← A.res_res _ (hle 0) (le_iSup V 0), hc, ha]⟩

end TopCat.CohomologicalSystem
