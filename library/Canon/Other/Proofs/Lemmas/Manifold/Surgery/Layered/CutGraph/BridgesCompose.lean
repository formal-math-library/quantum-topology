import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Bridge

/-!
# Three curves whose bridges compose

For three curves the question is whether a bridge from the first to the second and one from the
second to the third compose to the bridge from the first to the third. It does not depend on the
order of the curves, and may be decided at a fourth curve bridged to all three.

## Main definitions

* `CutVertex.BridgesCompose n K a b c`

## Main results

* `CutVertex.BridgesCompose.swap`, `.rotate`, `.cone`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {K : Set (Set F)} {a b c d : Set F}

variable (n) in
/-- Bridges from the first curve to the second and on to the third compose to bridges from the
first to the third. -/
def BridgesCompose (K : Set (Set F)) (a b c : Set F) : Prop :=
  ∀ ⦃x y z : CutVertex n F⦄ (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z),
    IsBridge K a b f → IsBridge K b c g → IsBridge K a c h → f ≫ g = h

namespace BridgesCompose

/-- The first two curves may change places. -/
theorem swap (H : BridgesCompose n K a b c) : BridgesCompose n K b a c :=
    fun x y z f g h hf hg hh => by
  rw [← H (Groupoid.inv f) h g hf.symm hh hg, ← Category.assoc, Groupoid.comp_inv,
    Category.id_comp]

/-- The curves may be permuted cyclically. -/
theorem rotate (H : BridgesCompose n K a b c) : BridgesCompose n K b c a :=
  fun x y z f g h hf hg hh => by
    have e := H (Groupoid.inv h) f (Groupoid.inv g) hh.symm hf hg.symm
    calc f ≫ g = h ≫ (Groupoid.inv h ≫ f) ≫ g := by simp
      _ = h := by rw [e]; simp

/-- The question may be decided at a fourth curve bridged to all three. -/
theorem cone {w : CutVertex n F}
    (ha : ∀ x : CutVertex n F, insert a K ⊆ x.ranges → ∃ f : x ⟶ w, IsBridge K a d f)
    (hb : ∀ x : CutVertex n F, insert b K ⊆ x.ranges → ∃ f : x ⟶ w, IsBridge K b d f)
    (hc : ∀ x : CutVertex n F, insert c K ⊆ x.ranges → ∃ f : x ⟶ w, IsBridge K c d f)
    (Hab : BridgesCompose n K a b d) (Hbc : BridgesCompose n K b c d)
    (Hac : BridgesCompose n K a d c) : BridgesCompose n K a b c := by
  intro x y z f g h hf hg hh
  obtain ⟨k, hk⟩ := ha x hf.subset_ranges.1
  obtain ⟨p, hp⟩ := hb y hf.subset_ranges.2
  obtain ⟨r, hr⟩ := hc z hg.subset_ranges.2
  calc f ≫ g = (f ≫ g ≫ r) ≫ Groupoid.inv r := by simp
    _ = k ≫ Groupoid.inv r := by rw [Hbc g r p hg hr hp, Hab f p k hf hp hk]
    _ = h := Hac k _ h hk hr.symm hh

end BridgesCompose

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A curve repeated changes nothing. -/
theorem bridgesCompose_self (o : ManifoldOrientation (𝓡 2) F)
    (hthin : ∀ c ∉ K, IsThin n (insert c K)) (ha : a ∉ K) (hb : b ∉ K) :
    BridgesCompose n K a a b :=
  fun _ _ _ _ _ _ hf hg hh => (hg.comp_left hf.isExactIn).unique o hthin ha hb hh

end Canon.CutVertex
