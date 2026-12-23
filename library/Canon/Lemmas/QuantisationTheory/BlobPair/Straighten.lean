/-
Normal forms of chains of signed tuples.
-/
import Canon.BlobComplex.SignedComplex

/-!
# Normal forms of chains of signed tuples

One order is chosen for every set of entries.  When only tuples without repeats carry labels,
moving each labelled tuple to the chosen order, with the sign, splits the quotient of the
diagrams by reordering.

## Main results

* `QuantisationTheory.BlobPair.mkQ_comp_straighten`: the chains are a direct summand of the
  diagrams.
* `QuantisationTheory.BlobPair.straighten_gen`: the normal form of a generator.
-/

open Function Set DirectSum BlobComplex.SignedComplex

universe u v w

noncomputable section

namespace QuantisationTheory.BlobPair

open Classical

variable {k : Type w} [CommRing k] {β : Type u} {L : Type v} [AddCommGroup L] [Module k L]

/-- The chosen order of the entries of a tuple; it depends on their set only. -/
def rep {m : ℕ} (B : Fin m → β) : Fin m → β :=
  @Classical.epsilon _ ⟨B⟩ fun C => range C = range B

theorem range_rep {m : ℕ} (B : Fin m → β) : range (rep B) = range B :=
  Classical.epsilon_spec (p := fun C : Fin m → β => range C = range B) ⟨B, rfl⟩

theorem rep_congr {m : ℕ} {B C : Fin m → β} (h : range B = range C) : rep B = rep C := by
  have e : (fun D : Fin m → β => range D = range B) = fun D => range D = range C :=
    funext fun D => by rw [h]
  exact congrArg (fun p => @Classical.epsilon _ ⟨B⟩ p) e

theorem rep_rep {m : ℕ} (B : Fin m → β) : rep (rep B) = rep B :=
  rep_congr (range_rep B)

/-- Two tuples without repeats with the same entries differ by a permutation. -/
theorem exists_perm {m : ℕ} {B C : Fin m → β} (hB : Injective B) (h : range B = range C) :
    ∃ σ : Equiv.Perm (Fin m), C ∘ σ = B := by
  choose σ hσ using fun i => h.subset (mem_range_self i)
  have hi : Injective σ := fun a b e => hB (by rw [← hσ a, ← hσ b, e])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hi), funext hσ⟩

theorem injective_rep {m : ℕ} {B : Fin m → β} (hB : Injective B) : Injective (rep B) := by
  obtain ⟨σ, hσ⟩ := exists_perm hB (range_rep B).symm
  have : rep B = B ∘ ⇑σ.symm := funext fun i =>
    ((congrFun hσ (σ.symm i)).symm.trans (congrArg (rep B) (σ.apply_symm_apply i))).symm
  rw [this]
  exact hB.comp σ.symm.injective

/-- The permutation that brings the chosen order to `B`. -/
def order {m : ℕ} (B : Fin m → β) : Equiv.Perm (Fin m) :=
  if hB : Injective B then (exists_perm hB (range_rep B).symm).choose else 1

theorem order_eq {m : ℕ} {B : Fin m → β} (hB : Injective B) {σ : Equiv.Perm (Fin m)}
    (h : rep B ∘ σ = B) : order B = σ :=
  Equiv.ext fun i => injective_rep hB <| by
    rw [order, dif_pos hB]
    exact (congrFun (exists_perm hB (range_rep B).symm).choose_spec i).trans (congrFun h i).symm

theorem rep_comp_order {m : ℕ} {B : Fin m → β} (hB : Injective B) : rep B ∘ order B = B := by
  rw [order, dif_pos hB]
  exact (exists_perm hB (range_rep B).symm).choose_spec

variable (V : ∀ m, (Fin m → β) → Submodule k L)
  (hperm : ∀ {m} (B : Fin m → β) (σ : Equiv.Perm (Fin m)), V m (B ∘ σ) = V m B)

local instance (m : ℕ) : AddCommGroup (Diagrams V m) :=
  @DirectSum.instAddCommGroup (Fin m → β) (fun B => ↥(V m B)) fun B => (V m B).addCommGroup

theorem single_congr {m : ℕ} {B C : Fin m → β} (h : B = C) {x : L} (hx : x ∈ V m B)
    (hy : x ∈ V m C) : single V B ⟨x, hx⟩ = single V C ⟨x, hy⟩ := by
  subst h
  rfl

include hperm in
theorem le_rep {m : ℕ} {B : Fin m → β} (hB : Injective B) : V m B ≤ V m (rep B) := by
  conv_lhs => rw [← rep_comp_order hB, hperm]

/-- A labelled tuple moved to the chosen order, with the sign. -/
def straightenPre (m : ℕ) : Diagrams V m →ₗ[k] Diagrams V m :=
  DirectSum.toModule k _ _ fun B =>
    if hB : Injective B then
      (Equiv.Perm.sign (order B) : ℤ) •
        (DirectSum.lof k _ (fun B => ↥(V m B)) (rep B) ∘ₗ Submodule.inclusion (le_rep V hperm hB))
    else 0

theorem straightenPre_single {m : ℕ} {B : Fin m → β} (hB : Injective B) (x : ↥(V m B)) :
    straightenPre V hperm m (single V B x) =
      (Equiv.Perm.sign (order B) : ℤ) • single V (rep B) ⟨x.1, le_rep V hperm hB x.2⟩ := by
  rw [straightenPre, single, DirectSum.toModule_lof, dif_pos hB]
  rfl

theorem orderRelations_le_ker_straightenPre (m : ℕ) :
    orderRelations V hperm m ≤ LinearMap.ker (straightenPre V hperm m) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨B, σ, x⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul]
  by_cases hB : Injective B
  · have hBσ : Injective (B ∘ σ) := hB.comp σ.injective
    have hr : rep (B ∘ σ) = rep B := rep_congr (by rw [EquivLike.range_comp])
    have ho : order (B ∘ σ) = order B * σ := order_eq hBσ (by
      rw [hr, Equiv.Perm.coe_mul, ← Function.comp_assoc, rep_comp_order hB])
    rw [straightenPre_single V hperm hBσ, straightenPre_single V hperm hB, ho, map_mul,
      Units.val_mul, mul_comm, mul_smul, sub_eq_zero]
    exact congrArg (fun d => (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign (order B) : ℤ) • d)
      (single_congr V hr _ _)
  · have hBσ : ¬Injective (B ∘ σ) := fun h => hB (by
      simpa [Function.comp_assoc] using h.comp σ.symm.injective)
    rw [straightenPre, single, single, DirectSum.toModule_lof, DirectSum.toModule_lof,
      dif_neg hB, dif_neg hBσ]
    simp

/-- The normal form of a chain. -/
def straighten (m : ℕ) : Chains V hperm m →ₗ[k] Diagrams V m :=
  (orderRelations V hperm m).liftQ (straightenPre V hperm m)
    (orderRelations_le_ker_straightenPre V hperm m)

/-- The normal form of a generator. -/
theorem straighten_gen {m : ℕ} {B : Fin m → β} (hB : Injective B) {x : L} (hx : x ∈ V m B) :
    straighten V hperm m (gen V hperm B x) =
      (Equiv.Perm.sign (order B) : ℤ) • single V (rep B) ⟨x, le_rep V hperm hB hx⟩ := by
  rw [show gen V hperm B x = _ from gen_eq V hperm B ⟨x, hx⟩, straighten, Submodule.liftQ_apply]
  exact straightenPre_single V hperm hB ⟨x, hx⟩

/-- The coefficient of the chosen order of another set of entries is zero. -/
theorem component_straighten_of_ne {m : ℕ} {B C : Fin m → β} (hB : Injective B) {x : L}
    (hx : x ∈ V m B) (h : rep B ≠ C) :
    DirectSum.component k _ (fun B => ↥(V m B)) C (straighten V hperm m (gen V hperm B x)) =
      0 := by
  rw [straighten_gen V hperm hB hx, map_zsmul, single, DirectSum.component.of, dif_neg h,
    smul_zero]

/-- If only tuples without repeats carry labels, the chains are a direct summand of the
diagrams. -/
theorem mkQ_comp_straighten (m : ℕ) (hinj : ∀ B : Fin m → β, ¬Injective B → V m B = ⊥) :
    (orderRelations V hperm m).mkQ ∘ₗ straighten V hperm m = LinearMap.id := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun B => LinearMap.ext fun x => ?_)
  show Submodule.Quotient.mk (straighten V hperm m (Submodule.Quotient.mk (single V B x))) =
    Submodule.Quotient.mk (single V B x)
  rw [← gen_eq V hperm B x]
  by_cases hB : Injective B
  · rw [straighten_gen V hperm hB x.2, Submodule.Quotient.mk_smul,
      ← gen_eq V hperm (rep B) ⟨x.1, le_rep V hperm hB x.2⟩]
    refine (gen_comp_perm V hperm (rep B) (order B) x.1).symm.trans ?_
    rw [rep_comp_order hB]
  · obtain rfl : x = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 (hinj B hB) x.1 x.2)
    rw [show gen V hperm B ((0 : ↥(V m B)) : L) = _ from gen_eq V hperm B 0]
    simp [single]

end QuantisationTheory.BlobPair

end
