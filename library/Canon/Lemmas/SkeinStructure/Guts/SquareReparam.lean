/-
Squares reparametrised to have given vertical sides.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Squares with given vertical sides

A square is slid along its vertical lines so that its two vertical sides get given
parametrisations, up to reversal; the horizontal sides stay.

## Main results

* `SkeinStructure.Guts.exists_increasing_reparam`, `SkeinStructure.Guts.exists_square_reparam`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A one to one map of the interval that keeps the ends increases from `0` to `1`. -/
theorem strictMono_of_injective {f : C(I, I)} (hf : Function.Injective f) (h0 : f 0 = 0)
    (h1 : f 1 = 1) : StrictMono f := by
  refine (f.continuous.strictMono_of_inj hf).resolve_right fun h => ?_
  have := h (zero_lt_one : (0 : I) < 1)
  rw [h0, h1] at this
  exact this.not_gt zero_lt_one

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- An arc with the ends of another with the same points is that one or its reverse, slid along
itself with the ends fixed. -/
theorem exists_increasing_reparam {α β : C(I, X)} (hαi : Function.Injective α)
    (hβi : Function.Injective β) (hr : range β = range α)
    (he : ∀ u : I, u = 0 ∨ u = 1 → ∃ v : I, (v = 0 ∨ v = 1) ∧ β u = α v) :
    ∃ ψ : C(I, I), Function.Injective ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ((∀ u, α (ψ u) = β u) ∨ ∀ u, α (ψ u) = β (unitInterval.symm u)) := by
  have hαE : IsEmbedding α := (α.continuous.isClosedEmbedding hαi).isEmbedding
  have hb : ∀ u, ∃ v, α v = β u := fun u => hr.subset (mem_range_self u)
  choose g hg using hb
  have hgc : Continuous g := hαE.continuous_iff.2 (by
    rw [show ⇑α ∘ g = ⇑β from funext hg]
    exact β.continuous)
  have hgi : Function.Injective g := fun u v h => hβi (by rw [← hg, ← hg, h])
  have hge : ∀ u : I, u = 0 ∨ u = 1 → g u = 0 ∨ g u = 1 := fun u hu => by
    obtain ⟨v, hv, e⟩ := he u hu
    rwa [hαi ((hg u).trans e)]
  rcases hge 0 (Or.inl rfl) with h0 | h0
  · refine ⟨⟨g, hgc⟩, hgi, h0, (hge 1 (Or.inr rfl)).resolve_left fun h => ?_, Or.inl hg⟩
    exact one_ne_zero (hgi (h.trans h0.symm))
  · refine ⟨⟨g ∘ unitInterval.symm, hgc.comp unitInterval.continuous_symm⟩,
      hgi.comp unitInterval.symm_bijective.injective, ?_, ?_, Or.inr fun u => hg _⟩
    · show g (unitInterval.symm 0) = 0
      rw [unitInterval.symm_zero]
      exact (hge 1 (Or.inr rfl)).resolve_right fun h => one_ne_zero (hgi (h.trans h0.symm))
    · show g (unitInterval.symm 1) = 1
      rwa [unitInterval.symm_one]

/-- **A square gets given vertical sides by sliding along its vertical lines.** -/
theorem exists_square_reparam {c : C(I × I, X)} (hc : IsEmbedding c) (ψ : Bool → C(I, I))
    (hψ : ∀ b, Function.Injective (ψ b)) (h0 : ∀ b, ψ b 0 = 0) (h1 : ∀ b, ψ b 1 = 1) :
    ∃ c' : C(I × I, X), IsEmbedding c' ∧ range c' = range c ∧
      (∀ a u, ∃ v : I, c' (a, u) = c (a, v) ∧ (v = 0 ↔ u = 0) ∧ (v = 1 ↔ u = 1)) ∧
      (∀ u, c' (0, u) = c (0, ψ false u)) ∧ ∀ u, c' (1, u) = c (1, ψ true u) := by
  have hmem : ∀ a u : I, (1 - (a : ℝ)) * ψ false u + a * ψ true u ∈ I := fun a u => by
    constructor <;>
      nlinarith [a.2.1, a.2.2, (ψ false u).2.1, (ψ false u).2.2, (ψ true u).2.1, (ψ true u).2.2]
  let f : I × I → I := fun p => ⟨_, hmem p.1 p.2⟩
  have hfc : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hm : ∀ a, StrictMono fun u => f (a, u) := fun a u v huv => by
    have e0 : (ψ false u : ℝ) < ψ false v := strictMono_of_injective (hψ _) (h0 _) (h1 _) huv
    have e1 : (ψ true u : ℝ) < ψ true v := strictMono_of_injective (hψ _) (h0 _) (h1 _) huv
    show (1 - (a : ℝ)) * ψ false u + a * ψ true u < (1 - (a : ℝ)) * ψ false v + a * ψ true v
    rcases a.2.1.lt_or_eq with h | h
    · nlinarith [mul_pos h (sub_pos.2 e1), mul_nonneg (sub_nonneg.2 a.2.2) (sub_pos.2 e0).le]
    · rw [← h]
      linarith
  have hf0 : ∀ a, f (a, 0) = 0 := fun a => Subtype.ext (by simp [f, h0])
  have hf1 : ∀ a, f (a, 1) = 1 := fun a => Subtype.ext (by simp [f, h1])
  let c' : C(I × I, X) := c.comp ⟨fun p => (p.1, f p), continuous_fst.prodMk hfc⟩
  have hinj : Function.Injective c' := by
    rintro ⟨a, u⟩ ⟨a', u'⟩ h
    obtain ⟨rfl, h2⟩ :=
      Prod.mk.inj (hc.injective (show c (a, f (a, u)) = c (a', f (a', u')) from h))
    rw [(hm a).injective h2]
  refine ⟨c', (c'.continuous.isClosedEmbedding hinj).isEmbedding, ?_, fun a u => ?_, fun u => ?_,
    fun u => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => mem_range_self _) ?_
    rintro _ ⟨⟨a, v⟩, rfl⟩
    obtain ⟨u, hu⟩ := intermediate_value_univ (0 : I) 1 (hfc.comp (Continuous.prodMk_right a))
      (show v ∈ Icc (f (a, 0)) (f (a, 1)) by rw [hf0, hf1]; exact ⟨v.2.1, v.2.2⟩)
    exact ⟨(a, u), congrArg (fun w => c (a, w)) hu⟩
  · refine ⟨f (a, u), rfl, ⟨fun h => ?_, fun h => h ▸ hf0 a⟩, ⟨fun h => ?_, fun h => h ▸ hf1 a⟩⟩
    · exact (hm a).injective (h.trans (hf0 a).symm)
    · exact (hm a).injective (h.trans (hf1 a).symm)
  · exact congrArg (fun w => c (0, w)) (Subtype.ext (by simp [f]))
  · exact congrArg (fun w => c (1, w)) (Subtype.ext (by simp [f]))

end SkeinStructure.Guts

end
