import Canon.Lemmas.MainEquivalence.DegreeParts.CofanRestrict
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadParts

/-!
# Functions as the sum of their parts

Let sheaves on `Y` split into weights along `p : Y ⟶ D`.  Then the pushforward of the functions
along a map `f : Y' ⟶ Y` is the sum of their parts, where the weights without functions can be left
out.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.nonempty_isColimit_of_isDegreePart`: the functions are the sum of their parts.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y' Y D B : Prestack k} {f : Y' ⟶ Y} {p : Y ⟶ D}
  {q : Y ⟶ B} {L L' : Type u} {ℓ : L → SheafClasses Y}

/-- **The functions are the sum of their parts**, where the weights without functions are left
out. -/
theorem nonempty_isColimit_of_isDegreePart (hℓ : HasWeightsAlong p ℓ)
    (hd : ∀ l, ℓ l ∈ dualisableClasses Y) (hB : IsPerfectArtinStack B)
    (h : IsPointwiseEquivalence (prod.lift q p)) {b : qcohHo.obj (op Y)}
    {β : (sheafPullback f).obj b ⟶ Tori.unitSheaf Y'}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback f).map x ≫ β) {ν : L' → L}
    (hν : Function.Injective ν)
    (h₀ : ∀ l, l ∉ Set.range ν → ∀ N, Subsingleton ((sheafPullback f).obj
      ((sheafPullback p ⋙ tensorClass (ℓ l)).obj N) ⟶ Tori.unitSheaf Y'))
    {e : L' → qcohHo.obj (op Y)} {w : ∀ x, (sheafPullback f).obj (e x) ⟶ Tori.unitSheaf Y'}
    (hw : ∀ x, IsDegreePart f p (ℓ (ν x)) (w x)) {a : ∀ x, e x ⟶ b}
    (ha : ∀ x, (sheafPullback f).map (a x) ≫ β = w x) : Nonempty (IsColimit (Cofan.mk b a)) := by
  obtain ⟨_, ⟨adj⟩, -⟩ := exists_pushforward_of_perfect hB h
  have key (l : L) : ∃ (M : _) (m : (sheafPullback p ⋙ tensorClass (ℓ l)).obj M ⟶ b),
      (∀ N, Function.Bijective fun x : N ⟶ M => (sheafPullback p ⋙ tensorClass (ℓ l)).map x ≫ m) ∧
        ∀ x (hx : ν x = l), ∃ j : e x ≅ (sheafPullback p ⋙ tensorClass (ℓ l)).obj M,
          j.hom ≫ m = a x := by
    by_cases hl : l ∈ Set.range ν
    · obtain ⟨x, rfl⟩ := hl
      obtain ⟨M, i, hi⟩ := hw x
      refine ⟨M, i.hom ≫ a x, fun N => ?_, fun y hy => ?_⟩
      · refine (Function.Bijective.of_comp_iff' (hβ _) _).1 (Eq.mp
          (congrArg Function.Bijective (funext fun y => ?_)) (hi N))
        simp [← ha]
      · obtain rfl := hν hy
        exact ⟨i.symm, by simp⟩
    · obtain ⟨_, ⟨adj'⟩⟩ := exists_adjunction_tensorClass (hd l)
      let A := adj.comp adj'
      refine ⟨_, A.counit.app b, fun N => Eq.mp (congrArg Function.Bijective
        (funext fun y => A.homEquiv_counit ..)) (A.homEquiv N b).symm.bijective,
          fun x hx => (hl ⟨x, hx⟩).elim⟩
  choose M m hm j hj using key
  refine nonempty_isColimit_of_injective hν (nonempty_isColimit_of_weights hℓ hd hB h m hm).some
    (fun l hl => ?_) (fun x => j _ x rfl) fun x => hj _ x rfl
  obtain ⟨_, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨_, ⟨adj'⟩⟩ := exists_adjunction_tensorClass (hd l)
  have := (adj.comp adj').isLeftAdjoint
  have : Subsingleton (M l ⟶ M l) := ⟨fun x y => (hm l _).1 ((hβ _).1 ((h₀ l hl _).elim _ _))⟩
  exact ⟨IsInitial.isInitialObj (sheafPullback p ⋙ tensorClass (ℓ l)) _
    ((IsZero.iff_id_eq_zero _).2 (Subsingleton.elim _ _)).isInitial⟩

end MainEquivalence
