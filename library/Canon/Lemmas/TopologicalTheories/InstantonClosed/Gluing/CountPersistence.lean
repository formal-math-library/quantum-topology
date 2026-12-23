/-
Signed counts of isolated solutions persist in a family.
-/
import Canon.InstantonFloer.Closed.Complex
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Persistence of counts

Near a parameter let each of finitely many solutions continue to exactly one nearby solution, and
let every sequence of solutions at parameters tending to it come near one of them frequently.
Then the solutions at nearby parameters correspond one to one to the given ones, so that counts
with signs which do not change are the same.

* `FarTopology.InstantonClosed.eventually_equiv_of_persistence`: the correspondence.
* `FarTopology.InstantonClosed.eventually_signedSum_eq`: the counts.
-/

open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {X ι U : Type*} {l : Filter X} [l.IsCountablyGenerated] [Finite ι]
  {Sol : X → Set U} {Near : ι → X → U → Prop}

/-- **The correspondence.** -/
theorem eventually_equiv_of_persistence (hexist : ∀ j, ∀ᶠ x in l, ∃ u ∈ Sol x, Near j x u)
    (huniq : ∀ j, ∀ᶠ x in l, ∀ u ∈ Sol x, ∀ u' ∈ Sol x, Near j x u → Near j x u' → u = u')
    (hsep : ∀ j k, j ≠ k → ∀ᶠ x in l, ∀ u ∈ Sol x, Near j x u → ¬Near k x u)
    (hlim : ∀ (x : ℕ → X) (u : ℕ → U), Tendsto x atTop l → (∀ n, u n ∈ Sol (x n)) →
      ∃ j, ∃ᶠ n in atTop, Near j (x n) (u n)) :
    ∀ᶠ x in l, ∃ e : ι ≃ Sol x, ∀ j, Near j x (e j) := by
  have hcover : ∀ᶠ x in l, ∀ u ∈ Sol x, ∃ j, Near j x u := by
    by_contra h
    obtain ⟨x, hx, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
    push Not at hbad
    choose u hu hfar using hbad
    obtain ⟨j, hj⟩ := hlim x u hx hu
    obtain ⟨n, hn⟩ := hj.exists
    exact hfar n j hn
  have hsep' : ∀ᶠ x in l, ∀ j k, j ≠ k → ∀ u ∈ Sol x, Near j x u → ¬Near k x u :=
    eventually_all.2 fun j => eventually_all.2 fun k => by
      rcases eq_or_ne j k with h | h
      · exact Eventually.of_forall fun _ hne => absurd h hne
      · exact (hsep j k h).mono fun _ hx _ => hx
  filter_upwards [hcover, hsep', eventually_all.2 hexist, eventually_all.2 huniq]
    with x hcov hs hex hun
  choose f hf hfn using hex
  refine ⟨Equiv.ofBijective (fun j => ⟨f j, hf j⟩) ⟨fun j k hjk => ?_, fun u => ?_⟩, hfn⟩
  · by_contra hne
    have h : f j = f k := congrArg Subtype.val hjk
    exact hs j k hne _ (hf j) (hfn j) (h ▸ hfn k)
  · obtain ⟨j, hj⟩ := hcov u.1 u.2
    exact ⟨j, Subtype.ext (hun j _ (hf j) _ u.2 (hfn j) hj)⟩

/-- **The counts.**  If moreover the signs near each given solution are its signs, nearby counts
are the count of the given ones. -/
theorem eventually_signedSum_eq (hexist : ∀ j, ∀ᶠ x in l, ∃ u ∈ Sol x, Near j x u)
    (huniq : ∀ j, ∀ᶠ x in l, ∀ u ∈ Sol x, ∀ u' ∈ Sol x, Near j x u → Near j x u' → u = u')
    (hsep : ∀ j k, j ≠ k → ∀ᶠ x in l, ∀ u ∈ Sol x, Near j x u → ¬Near k x u)
    (hlim : ∀ (x : ℕ → X) (u : ℕ → U), Tendsto x atTop l → (∀ n, u n ∈ Sol (x n)) →
      ∃ j, ∃ᶠ n in atTop, Near j (x n) (u n))
    {R : X → U → ℤ → Prop} {s : ι → ℤ}
    (hsign : ∀ j, ∀ᶠ x in l, ∀ u ∈ Sol x, Near j x u → ∀ σ, R x u σ ↔ σ = s j) :
    ∀ᶠ x in l, (Sol x).Finite ∧ signedSum (Sol x) (R x) = ∑ᶠ j, s j := by
  classical
  filter_upwards [eventually_equiv_of_persistence hexist huniq hsep hlim,
    eventually_all.2 hsign] with x ⟨e, he⟩ hx
  have : Finite (Sol x) := Finite.of_equiv ι e
  refine ⟨toFinite _, ?_⟩
  rw [signedSum, ← finsum_set_coe_eq_finsum_mem, ← finsum_comp_equiv e]
  refine finsum_congr fun j => ?_
  have hiff := hx j _ (e j).2 (he j)
  have hu : ∃! σ, R x (e j) σ := ⟨s j, (hiff _).2 rfl, fun σ => (hiff σ).1⟩
  rw [dif_pos hu]
  exact (hiff _).1 hu.choose_spec.1

end FarTopology.InstantonClosed

end
