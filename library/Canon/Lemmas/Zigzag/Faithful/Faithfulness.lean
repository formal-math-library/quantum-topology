/-
Faithfulness of the twist action of the zigzag algebra.
-/
import Canon.Lemmas.Braid.Anchor.Criterion
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.Zigzag.Faithful.Anchors

/-!
# Faithfulness of the braid group action by twists

If the composites of twists along two words of the same braid are isomorphic, the anchors of the
images of the sum of the simple modules obey the rules of `Anchor.System`. As every braid is a
fraction of positive braids, a word that acts as the identity is then the trivial braid.

## Main results

* `ZigzagAlgebra.mk_eq_one_of_wordFunctor_iso`: a word acting as the identity is trivial.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace ZigzagAlgebra

/-- A concatenation of words acts by the composite. -/
theorem nonempty_wordFunctor_append {C : Type v} [Category.{w} C] {n : ℕ}
    (E : Fin n → (C ≌ C)) (p q : List (Fin n × Bool)) :
    Nonempty (wordFunctor E (p ++ q) ≅ wordFunctor E q ⋙ wordFunctor E p) := by
  induction p with
  | nil => exact ⟨(Functor.rightUnitor _).symm⟩
  | cons x p ih =>
    obtain ⟨α⟩ := ih
    exact ⟨Functor.isoWhiskerRight α _ ≪≫ Functor.associator _ _ _⟩

variable {k : Type u} [Field k] {m : ℕ}
  {E : Fin m → (BoundedDerived k m ≌ BoundedDerived k m)}

/-- A braid that acts as the identity, when composites of twists along words of the same braid
are isomorphic, is trivial. -/
theorem mk_eq_one_of_wordFunctor_iso (hm : 1 ≤ m)
    (hE : ∀ i, Nonempty ((E i).functor ≅ twist i))
    (hwd : ∀ p q, Braid.BraidGroup.mk (m + 1) (FreeGroup.mk p) =
        Braid.BraidGroup.mk (m + 1) (FreeGroup.mk q) →
      Nonempty (wordFunctor E p ≅ wordFunctor E q))
    (p : List (Fin m × Bool)) (hp : Nonempty (wordFunctor E p ≅ 𝟭 (BoundedDerived k m))) :
    Braid.BraidGroup.mk (m + 1) (FreeGroup.mk p) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let X₀ : BoundedDerived k m := ⟨simpleObject k m, bounded_simpleObject⟩
  let β : List (Fin m × Bool) → Braid.BraidGroup (m + 1) := fun q =>
    Braid.BraidGroup.mk (m + 1) (FreeGroup.mk q)
  let s : Fin m → Braid.BraidGroup (m + 1) := fun i => Braid.BraidGroup.σ i
  let L : List (Fin m × Bool) → Fin m → ℤ → Prop := fun q v κ =>
    HasLevel v κ ((wordFunctor E q).obj X₀).obj
  have hβ : ∀ q q' : List (Fin m × Bool), β (q ++ q') = β q * β q' := fun q q' =>
    (congrArg (Braid.BraidGroup.mk (m + 1)) FreeGroup.mul_mk.symm).trans (map_mul _ _ _)
  have hsurj : ∀ g, ∃ q, β q = g := fun g => by
    obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective (m + 1) g
    obtain ⟨q, rfl⟩ := Quot.exists_rep x
    exact ⟨q, rfl⟩
  let A : Braid.BraidGroup (m + 1) → Fin m → ℤ → Prop := fun g v κ => ∃ q, β q = g ∧ L q v κ
  have hA : ∀ q v κ, A (β q) v κ ↔ L q v κ := fun q v κ => by
    refine ⟨fun ⟨q', hq, h⟩ => ?_, fun h => ⟨q, rfl, h⟩⟩
    obtain ⟨α⟩ := hwd q' q hq
    exact h.of_iso ((DerivedCategory.Bounded.ι).mapIso (α.app X₀))
  have hcons : ∀ i q, β ((i, true) :: q) = s i * β q := fun i q => hβ [(i, true)] q
  have hstep : ∀ i q v κ, L ((i, true) :: q) v κ ↔
      HasLevel v κ ((twistDerived i).obj ((wordFunctor E q).obj X₀).obj) := fun i q v κ => by
    obtain ⟨α⟩ := hE i
    let f : ((wordFunctor E ((i, true) :: q)).obj X₀).obj ≅
        (twistDerived i).obj ((wordFunctor E q).obj X₀).obj :=
      (DerivedCategory.Bounded.ι).mapIso (α.app ((wordFunctor E q).obj X₀))
    exact ⟨fun h => h.of_iso f, fun h => h.of_iso f.symm⟩
  have hmul : ∀ i q v κ, A (s i * β q) v κ ↔
      HasLevel v κ ((twistDerived i).obj ((wordFunctor E q).obj X₀).obj) := fun i q v κ => by
    rw [← hcons, hA, hstep]
  have hone : β [] = 1 := map_one _
  have hsys := Anchor.System.of_simplyLaced
    (adj := fun i j : Fin m => (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) (s := s) (A := A)
    (fun i j hne hadj => by
      have h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
        have := fun h => hne (Fin.ext h)
        omega
      rcases h with h | h
      · exact Braid.BraidGroup.σ_comm h
      · exact Braid.BraidGroup.σ_comm' h)
    (fun i j _ hadj => by
      rcases hadj with h | h
      · exact Braid.BraidGroup.σ_braid h
      · exact (Braid.BraidGroup.σ_braid h).symm)
    (fun v => hone ▸ (hA [] v 0).2 ((hasLevel_simpleObject_iff v 0).2 rfl))
    (fun v κ h => le_of_eq ((hasLevel_simpleObject_iff v κ).1 ((hA [] v κ).1 (hone ▸ h))))
    (fun g v κ => by
      obtain ⟨q, rfl⟩ := hsurj g
      rw [hmul, hA]
      exact hasLevel_twist_self _ v κ)
    (fun g i v κ hne h => by
      obtain ⟨q, rfl⟩ := hsurj g
      rw [hA, hA]
      exact hasLevel_of_twist _ hne ((hmul i q v κ).1 h))
    (fun g i v κ hne h => by
      obtain ⟨q, rfl⟩ := hsurj g
      rw [hmul, hmul]
      exact hasLevel_twist_of_hasLevel _ hne ((hA q v κ).1 h))
    (fun g i v κ hne hadj h => by
      obtain ⟨q, rfl⟩ := hsurj g
      rw [hA]
      rw [mul_assoc, ← hcons v] at h
      have h' := (hmul i _ v κ).1 h
      obtain ⟨α⟩ := hE v
      exact hasLevel_of_twist_twist _ hne hadj.symm (h'.of_iso ((twistDerived i).mapIso
        ((DerivedCategory.Bounded.ι).mapIso (α.app ((wordFunctor E q).obj X₀))))))
  have hfix : ∀ g, A (g * β p) = A g := fun g => by
    obtain ⟨q, rfl⟩ := hsurj g
    funext v κ
    obtain ⟨α⟩ := nonempty_wordFunctor_append E q p
    obtain ⟨γ⟩ := hp
    let f : ((wordFunctor E (q ++ p)).obj X₀).obj ≅ ((wordFunctor E q).obj X₀).obj :=
      (DerivedCategory.Bounded.ι).mapIso
        (α.app X₀ ≪≫ (wordFunctor E q).mapIso (γ.app X₀))
    rw [← hβ, eq_iff_iff, hA, hA]
    exact ⟨fun h => h.of_iso f, fun h => h.of_iso f.symm⟩
  obtain ⟨n, hn⟩ := Braid.exists_garside_pow_mul_mem (β p)
  obtain ⟨b, hb⟩ := Braid.mem_positiveSubmonoid_iff_exists_list.1 hn
  obtain ⟨a, ha⟩ := Braid.mem_positiveSubmonoid_iff_exists_list.1
    (Submonoid.pow_mem _ (Braid.garside_mem_positiveSubmonoid (m + 1)) n)
  refine hsys.eq_one_of_fraction hfix a b ?_
  change β p = (a.map Braid.BraidGroup.σ).prod⁻¹ * (b.map Braid.BraidGroup.σ).prod
  rw [← ha, ← hb, inv_mul_cancel_left]

end ZigzagAlgebra
