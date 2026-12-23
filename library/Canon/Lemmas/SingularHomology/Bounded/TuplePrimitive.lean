/-
Primitives of bounded invariant cocycles on tuples, by averaging cones.
-/
import Canon.Lemmas.GroupCohomology.TuplePrism
import Canon.Lemmas.SingularHomology.Bounded.GroupMean
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Primitives of bounded invariant cocycles on tuples

A group acts on a set `P`.  A system of amenable sheets is an invariant family of disjoint
subsets, the stabiliser of each non-empty one having an invariant mean.  A bounded invariant
function on tuples that is a cocycle on the tuples lying in one sheet has a bounded invariant
primitive there: in each sheet, the mean over the stabiliser of the cones from the translates of
one point.  If the cocycle vanishes on the tuples with two related entries, so does the primitive.

## Main definitions

* `SingularSubdivision.IsBoundedInvariant`: bounded, invariant, zero on related entries.
* `SingularSubdivision.IsInSheet`: a tuple lies in one member of a family.
* `SingularSubdivision.IsAmenableSheets`: the systems of sheets.

## Main results

* `SingularSubdivision.IsAmenableSheets.inter`: common refinements.
* `SingularSubdivision.IsAmenableSheets.exists_primitive`: the primitive.
-/

noncomputable section

open groupCohomology MulAction
open scoped Pointwise

namespace SingularSubdivision

variable (Γ : Type*) {P : Type*} [Group Γ] [MulAction Γ P]

/-- A function on tuples is bounded, invariant under the group, and zero on the tuples with two
entries related by `R`. -/
structure IsBoundedInvariant (R : P → P → Prop) {n : ℕ} (F : (Fin n → P) → ℝ) : Prop where
  isBoundedFun : IsBoundedFun F
  map_smul : ∀ (g : Γ) (x : Fin n → P), F (g • x) = F x
  eq_zero : ∀ x : Fin n → P, (∃ i j, i ≠ j ∧ R (x i) (x j)) → F x = 0

/-- A tuple lies in one member of a family of sets. -/
def IsInSheet (𝒮 : Set (Set P)) {n : ℕ} (x : Fin n → P) : Prop := ∃ s ∈ 𝒮, ∀ i, x i ∈ s

/-- An invariant family of disjoint sets with amenable stabilisers. -/
structure IsAmenableSheets (𝒮 : Set (Set P)) : Prop where
  smul_mem : ∀ (g : Γ), ∀ s ∈ 𝒮, g • s ∈ 𝒮
  eq_of_mem : ∀ s ∈ 𝒮, ∀ t ∈ 𝒮, ∀ x ∈ s, x ∈ t → s = t
  hasInvariantMean : ∀ s ∈ 𝒮, s.Nonempty → HasInvariantMean ↥(stabilizer Γ s)

variable {Γ}

theorem IsBoundedInvariant.zero (R : P → P → Prop) {n : ℕ} :
    IsBoundedInvariant Γ R (fun _ : Fin n → P => (0 : ℝ)) :=
  ⟨⟨0, fun _ => by simp⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsBoundedInvariant.sub {R : P → P → Prop} {n : ℕ} {F F' : (Fin n → P) → ℝ}
    (h : IsBoundedInvariant Γ R F) (h' : IsBoundedInvariant Γ R F') :
    IsBoundedInvariant Γ R fun x => F x - F' x :=
  ⟨by simpa only [sub_eq_add_neg] using h.isBoundedFun.add h'.isBoundedFun.neg,
    fun g x => by rw [h.map_smul, h'.map_smul],
    fun x hx => by rw [h.eq_zero x hx, h'.eq_zero x hx, sub_zero]⟩

theorem IsBoundedInvariant.add {R : P → P → Prop} {n : ℕ} {F F' : (Fin n → P) → ℝ}
    (h : IsBoundedInvariant Γ R F) (h' : IsBoundedInvariant Γ R F') :
    IsBoundedInvariant Γ R fun x => F x + F' x :=
  ⟨h.isBoundedFun.add h'.isBoundedFun,
    fun g x => by rw [h.map_smul, h'.map_smul],
    fun x hx => by rw [h.eq_zero x hx, h'.eq_zero x hx, add_zero]⟩

/-- The coboundary of an invariant function is invariant. -/
theorem tupleCoboundary_smul {n : ℕ} {F : (Fin (n + 1) → P) → ℝ}
    (hF : ∀ (g : Γ) x, F (g • x) = F x) (g : Γ) (z : Fin (n + 2) → P) :
    tupleCoboundary F (g • z) = tupleCoboundary F z :=
  Finset.sum_congr rfl fun j _ => congrArg _ (hF g (z ∘ j.succAbove))

theorem IsInSheet.smul {𝒮 : Set (Set P)} (h : IsAmenableSheets Γ 𝒮) {n : ℕ} {x : Fin n → P}
    (hx : IsInSheet 𝒮 x) (g : Γ) : IsInSheet 𝒮 (g • x) := by
  obtain ⟨s, hs, hxs⟩ := hx
  exact ⟨g • s, h.smul_mem g s hs, fun i => Set.smul_mem_smul_set (hxs i)⟩

theorem IsInSheet.smul_iff {𝒮 : Set (Set P)} (h : IsAmenableSheets Γ 𝒮) {n : ℕ} {x : Fin n → P}
    (g : Γ) : IsInSheet 𝒮 (g • x) ↔ IsInSheet 𝒮 x :=
  ⟨fun hx => by simpa only [inv_smul_smul] using hx.smul h g⁻¹, fun hx => hx.smul h g⟩

/-- The pairwise intersections of two systems of sheets form a system of sheets. -/
theorem IsAmenableSheets.inter {𝒮 𝒯 : Set (Set P)} (hS : IsAmenableSheets Γ 𝒮)
    (hT : IsAmenableSheets Γ 𝒯) : IsAmenableSheets Γ (Set.image2 (· ∩ ·) 𝒮 𝒯) where
  smul_mem := by
    rintro g _ ⟨s, hs, t, ht, rfl⟩
    exact ⟨g • s, hS.smul_mem g s hs, g • t, hT.smul_mem g t ht, Set.smul_set_inter.symm⟩
  eq_of_mem := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩ x ⟨hxs, hxt⟩ ⟨hxs', hxt'⟩
    rw [hS.eq_of_mem s hs s' hs' x hxs hxs', hT.eq_of_mem t ht t' ht' x hxt hxt']
  hasInvariantMean := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ ⟨x, hx⟩
    have hle : stabilizer Γ (s ∩ t) ≤ stabilizer Γ s := by
      intro g hg
      refine mem_stabilizer_iff.2 (hS.eq_of_mem _ (hS.smul_mem g s hs) s hs (g • x)
        (Set.smul_mem_smul_set hx.1) ?_)
      have := Set.smul_mem_smul_set (a := g) hx
      rw [mem_stabilizer_iff.1 hg] at this
      exact this.1
    have hm := ((hS.hasInvariantMean s hs ⟨x, hx.1⟩).subgroup
      ((stabilizer Γ (s ∩ t)).subgroupOf (stabilizer Γ s)))
    obtain ⟨L, hb, hc, hadd, hinv⟩ := hm
    let e := Subgroup.subgroupOfEquivOfLe hle
    exact ⟨fun f => L fun a => f (e a), fun f C hC => hb _ C fun a => hC _, hc,
      fun f f' hf hf' => hadd _ _ (hf.comp _) (hf'.comp _),
      fun g f hf => by simpa [map_mul] using hinv (e.symm g) _ (hf.comp e)⟩

/-- **Bounded invariant cocycles on amenable sheets have bounded invariant primitives.** -/
theorem IsAmenableSheets.exists_primitive {R : P → P → Prop} {𝒮 : Set (Set P)}
    (h𝒮 : IsAmenableSheets Γ 𝒮) {n : ℕ} {F : (Fin (n + 2) → P) → ℝ}
    (hF : IsBoundedInvariant Γ R F) (hcyc : ∀ x, IsInSheet 𝒮 x → tupleCoboundary F x = 0) :
    ∃ K : (Fin (n + 1) → P) → ℝ, IsBoundedInvariant Γ R K ∧
      (∀ x, ¬ IsInSheet 𝒮 x → K x = 0) ∧ ∀ x, IsInSheet 𝒮 x → tupleCoboundary K x = F x := by
  classical
  obtain ⟨C, hC⟩ := hF.isBoundedFun
  -- a representative of each orbit of sheets and the translation to it
  let rep : Set P → Set P := fun s => (Quotient.mk (orbitRel Γ (Set P)) s).out
  have hrep : ∀ s, ∃ g : Γ, g • rep s = s := fun s => by
    have h : orbitRel Γ (Set P) s (rep s) := Quotient.exact (Quotient.out_eq _).symm
    exact h
  choose tr htr using hrep
  have hrep_smul : ∀ (g : Γ) (s : Set P), rep (g • s) = rep s := fun g s =>
    congrArg Quotient.out (Quotient.sound (show orbitRel Γ (Set P) (g • s) s from ⟨g, rfl⟩))
  have hrep_mem : ∀ s ∈ 𝒮, rep s ∈ 𝒮 := fun s hs => by
    have := h𝒮.smul_mem (tr s)⁻¹ s hs
    rwa [show (tr s)⁻¹ • s = rep s from inv_smul_eq_iff.2 (htr s).symm] at this
  have hrep_ne : ∀ s : Set P, s.Nonempty → (rep s).Nonempty := fun s hne => by
    rw [← htr s] at hne
    exact Set.smul_set_nonempty.1 hne
  -- the means and the base points, chosen for the representatives
  have hdata : ∀ r : Set P, ∃ (L : (↥(stabilizer Γ r) → ℝ) → ℝ),
      r ∈ 𝒮 → r.Nonempty → (∀ (f : ↥(stabilizer Γ r) → ℝ) (C : ℝ), (∀ a, |f a| ≤ C) → |L f| ≤ C) ∧
      (∀ c : ℝ, L (fun _ => c) = c) ∧
      (∀ {k : ℕ} (f : Fin k → ↥(stabilizer Γ r) → ℝ), (∀ j, IsBoundedFun (f j)) →
        L (fun a => ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) • f j a) =
          ∑ j : Fin k, (-1 : ℤ) ^ (j : ℕ) • L (f j)) ∧
      ∀ (g : ↥(stabilizer Γ r)) (f : ↥(stabilizer Γ r) → ℝ), IsBoundedFun f →
        L (fun a => f (g * a)) = L f := fun r => by
    by_cases hr : r ∈ 𝒮 ∧ r.Nonempty
    · obtain ⟨L, h1, h2, h3, h4⟩ := (h𝒮.hasInvariantMean r hr.1 hr.2).exists_mean_sum
      exact ⟨L, fun _ _ => ⟨h1, h2, @h3, h4⟩⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hr⟩
  choose L hL using hdata
  -- the cone from the translates of a point of a sheet, averaged
  let base : Set P → P → P := fun r x => if hr : r.Nonempty then hr.some else x
  let K₀ : Set P → (Fin (n + 1) → P) → ℝ := fun s x =>
    L (rep s) fun c => F (Fin.cons ((tr s * (c : Γ)) • base (rep s) (x 0)) x)
  have hK₀ : ∀ (g : Γ) (s : Set P), s ∈ 𝒮 → s.Nonempty → ∀ x, K₀ (g • s) (g • x) = K₀ s x := by
    intro g s hs hne x
    have hbase : ∀ y, base (rep s) y = (hrep_ne s hne).some := fun y => dif_pos (hrep_ne s hne)
    have hbase' : ∀ y, base (rep (g • s)) y = (hrep_ne s hne).some := fun y => by
      rw [hrep_smul]
      exact hbase y
    -- the translation of the translated sheet differs by an element of the stabiliser
    have hc₀ : (tr s)⁻¹ * g⁻¹ * tr (g • s) ∈ stabilizer Γ (rep s) := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul]
      conv_lhs => rw [← hrep_smul g s]
      rw [htr (g • s), inv_smul_smul, inv_smul_eq_iff, htr s]
    obtain ⟨-, -, -, hinv⟩ := hL (rep s) (hrep_mem s hs) (hrep_ne s hne)
    simp only [K₀, hbase, hbase']
    rw [← hinv ⟨_, hc₀⟩ (fun c => F (Fin.cons ((tr s * (c : Γ)) • (hrep_ne s hne).some) x))
      ⟨C, fun _ => hC _⟩]
    rw [show rep (g • s) = rep s from hrep_smul g s]
    refine congrArg (L (rep s)) (funext fun c => ?_)
    rw [← hF.map_smul g⁻¹]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Pi.smul_apply, Fin.cons_zero, smul_smul, Subgroup.coe_mul]
      congr 1
      group
    · simp
  let K : (Fin (n + 1) → P) → ℝ := fun x => if h : IsInSheet 𝒮 x then K₀ h.choose x else 0
  have hK : ∀ (s : Set P), s ∈ 𝒮 → ∀ x : Fin (n + 1) → P, (∀ i, x i ∈ s) → K x = K₀ s x := by
    intro s hs x hx
    have h : IsInSheet 𝒮 x := ⟨s, hs, hx⟩
    simp only [K, dif_pos h]
    rw [h𝒮.eq_of_mem _ h.choose_spec.1 s hs _ (h.choose_spec.2 0) (hx 0)]
  refine ⟨K, ⟨⟨C, fun x => ?_⟩, fun g x => ?_, fun x hR => ?_⟩, fun x hx => dif_neg hx, ?_⟩
  · by_cases hx : IsInSheet 𝒮 x
    · obtain ⟨s, hs, hxs⟩ := hx
      rw [hK s hs x hxs]
      exact (hL _ (hrep_mem s hs) (hrep_ne s ⟨_, hxs 0⟩)).1 _ C fun _ => hC _
    · simp only [K, dif_neg hx, abs_zero]
      exact (abs_nonneg _).trans (hC (Fin.cons (x 0) x))
  · by_cases hx : IsInSheet 𝒮 x
    · obtain ⟨s, hs, hxs⟩ := hx
      rw [hK s hs x hxs, hK (g • s) (h𝒮.smul_mem g s hs) (g • x)
        fun i => Set.smul_mem_smul_set (hxs i), hK₀ g s hs ⟨_, hxs 0⟩]
    · simp only [K, dif_neg hx, dif_neg fun h => hx ((IsInSheet.smul_iff h𝒮 g).1 h)]
  · by_cases hx : IsInSheet 𝒮 x
    · obtain ⟨s, hs, hxs⟩ := hx
      obtain ⟨i, j, hij, hij'⟩ := hR
      obtain ⟨-, hconst, -, -⟩ := hL (rep s) (hrep_mem s hs) (hrep_ne s ⟨_, hxs 0⟩)
      rw [hK s hs x hxs]
      refine Eq.trans (congrArg (L (rep s)) (funext fun c => ?_)) (hconst 0)
      exact hF.eq_zero _ ⟨i.succ, j.succ, fun h => hij (Fin.succ_inj.1 h), by simpa using hij'⟩
    · exact dif_neg hx
  rintro x ⟨s, hs, hxs⟩
  have hne : s.Nonempty := ⟨_, hxs 0⟩
  obtain ⟨-, hconst, hsum, -⟩ := hL (rep s) (hrep_mem s hs) (hrep_ne s hne)
  have hbase : ∀ y, base (rep s) y = (hrep_ne s hne).some := fun y => dif_pos (hrep_ne s hne)
  let pc : ↥(stabilizer Γ (rep s)) → P := fun c => (tr s * (c : Γ)) • (hrep_ne s hne).some
  have hcone : ∀ c, pc c ∈ s := fun c => by
    have h : (tr s * (c : Γ)) • rep s = s := by rw [mul_smul, mem_stabilizer_iff.1 c.2, htr s]
    have h' : pc c ∈ (tr s * (c : Γ)) • rep s :=
      Set.smul_mem_smul_set (hrep_ne s hne).some_mem
    rwa [h] at h'
  calc tupleCoboundary K x
      = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
          L (rep s) (fun c => F (Fin.cons (pc c) (x ∘ j.succAbove))) :=
        Finset.sum_congr rfl fun j _ => by
          rw [hK s hs (x ∘ j.succAbove) fun i => hxs _]
          simp only [K₀, hbase, pc]
    _ = L (rep s) (fun c => tupleCoboundary (fun w => F (Fin.cons (pc c) w)) x) :=
        (hsum _ fun j => ⟨C, fun _ => hC _⟩).symm
    _ = L (rep s) (fun _ => F x) := congrArg _ (funext fun c => by
        have h := tupleCoboundary_cons_add F (pc c) x
        rwa [hcyc (Fin.cons (pc c) x) ⟨s, hs, fun i => Fin.cases (by simpa using hcone c)
          (fun i => by simpa using hxs i) i⟩, add_zero] at h)
    _ = F x := hconst _

end SingularSubdivision
