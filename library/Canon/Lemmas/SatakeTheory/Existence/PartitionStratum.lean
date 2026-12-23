import Canon.Lemmas.SatakeTheory.Existence.StratumMaps

/-!
# The stratum of a partition of the labels of a colour

A partition of the labels of a colour that is finer than its clusters gives a restriction to a
stratum: the labels are the parts, and all other positions are forgotten.

## Main results

* `SatakeTheory.exists_stratumMap`
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace SatakeTheory

/-- **The stratum of a partition** of the labels of a colour finer than its clusters. -/
theorem exists_stratumMap (Y : FactorisationOperad.{w}) (r : Fin Y.index.card)
    {R : Setoid (Y.colour r).Label} (hR : ∀ i j, R i j → (Y.colour r).cluster i j) :
    ∃ (W : FactorisationOperad.{w}) (f : Y ⟶ W) (s : Fin W.index.card) (h : f.index r = some s),
      IsStratumMap f ∧ ∀ i j, f.label r s h i = f.label r s h j ↔ R i j := by
  classical
  obtain ⟨l, π, ι, hπ, hι, hπι⟩ := exists_surjective_injective
    fun i : (Y.colour r).Label => (Quotient.mk R i).out
  have hπR : ∀ i j, π i = π j ↔ R i j := fun i j => by
    rw [← hι.eq_iff, hπι, hπι]
    exact Quotient.out_inj.trans Quotient.eq
  let W : FactorisationOperad.{w} :=
    { index := FinPtd.of 1
      colour := fun _ => ⟨l, ⊥, (Y.colour r).isHecke⟩ }
  let s : Fin Y.index.card → Option (Fin 1) := fun a => if a = r then some 0 else none
  have hs : ∀ {a b}, s a = some b → a = r := fun {a b} h =>
    Classical.byContradiction fun hne => Option.some_ne_none b (h.symm.trans (if_neg hne))
  have hsr : s r = some 0 := if_pos rfl
  let f : Y ⟶ W :=
    { index := s
      label := fun a b ha i => π (Fin.cast (by rw [hs ha]) i)
      reflects := fun a b ha i i' hi => by
        obtain rfl := hs ha
        exact hR i i' ((hπR i i').1 hi)
      isHecke_eq_false := fun a b ha hk => by
        obtain rfl := hs ha
        exact hk
      exists_eq_label := fun b hk j => by
        obtain rfl := Subsingleton.elim 0 b
        obtain ⟨i, hi⟩ := hπ j
        exact ⟨r, hsr, i, hk, hi⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j a a' ha ha' hne =>
        absurd ((hs ha.2.choose).trans (hs ha'.2.choose).symm) hne }
  refine ⟨W, f, 0, hsr, ⟨⟨fun b => ⟨r, ?_, fun a ha => hs ha⟩, fun a b ha j => ?_,
    fun a b ha => ?_⟩, 0, fun _ => Subsingleton.elim _ _, rfl⟩, hπR⟩
  · obtain rfl := Subsingleton.elim 0 b
    exact hsr
  · obtain rfl := hs ha
    exact hπ j
  · obtain rfl := hs ha
    rfl

end SatakeTheory
