import Canon.Lemmas.SatakeTheory.Existence.StratumMaps

/-!
# Restrictions of one colour

A tuple of colours restricts to one of its colours, to a diagonal where labels of it agree, and to
the locus where labels in different parts of a finer partition are disjoint.  A restriction factors
through another one when it identifies more labels and keeps more of them disjoint.

## Main definitions and results

* `SatakeTheory.RestrictsTo f a R C`: the restriction `f` of the colour at `a`.
* `SatakeTheory.exists_restrictsTo`: the restrictions exist.
* `SatakeTheory.RestrictsTo.exists_factor`: the factorisation.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement

namespace SatakeTheory

variable {X Y Z : FactorisationOperad.{w}}

/-- A map restricts a tuple to its colour at `a`, to the locus where labels in one class of `R`
agree and labels in different classes of `C` are disjoint. -/
structure RestrictsTo (f : X ⟶ Y) (a : Fin X.index.card) (R C : Setoid (X.colour a).Label) : Prop
    extends IsUnaryMap f where
  exists_label : ∃ (s : Fin Y.index.card) (h : f.index a = some s), (∀ s', s' = s) ∧
    (∀ i j, f.label a s h i = f.label a s h j ↔ R i j) ∧
      ∀ i j, (Y.colour s).cluster (f.label a s h i) (f.label a s h j) ↔ C i j

/-- **The restrictions of a tuple to loci of one of its colours.** -/
theorem exists_restrictsTo (X : FactorisationOperad.{w}) (a : Fin X.index.card)
    {R C : Setoid (X.colour a).Label} (hRC : R ≤ C) (hC : C ≤ (X.colour a).cluster) :
    ∃ (Y : FactorisationOperad.{w}) (f : X ⟶ Y), RestrictsTo f a R C := by
  classical
  obtain ⟨l, π, ι, hπ, hι, hπι⟩ := exists_surjective_injective
    fun i : (X.colour a).Label => (Quotient.mk R i).out
  have hout : ∀ i, C (ι (π i)) i := fun i => hRC (hπι i ▸ Quotient.mk_out i)
  have hπR : ∀ i j, π i = π j ↔ R i j := fun i j => by
    rw [← hι.eq_iff, hπι, hπι]
    exact Quotient.out_inj.trans Quotient.eq
  have hπC : ∀ i j, C (ι (π i)) (ι (π j)) ↔ C i j := fun i j =>
    ⟨fun h => C.trans (C.symm (hout i)) (C.trans h (hout j)),
      fun h => C.trans (hout i) (C.trans h (C.symm (hout j)))⟩
  let Y : FactorisationOperad.{w} :=
    { index := FinPtd.of 1
      colour := fun _ => ⟨l, C.comap ι, (X.colour a).isHecke⟩ }
  let s : Fin X.index.card → Option (Fin 1) := fun b => if b = a then some 0 else none
  have hs : ∀ {b c}, s b = some c → b = a := fun {b c} h =>
    Classical.byContradiction fun hne => Option.some_ne_none c (h.symm.trans (if_neg hne))
  have hsa : s a = some 0 := if_pos rfl
  let f : X ⟶ Y :=
    { index := s
      label := fun b c hb i => π (Fin.cast (by rw [hs hb]) i)
      reflects := fun b c hb i i' hi => by
        obtain rfl := hs hb
        exact hC ((hπC i i').1 hi)
      isHecke_eq_false := fun b c hb hk => by
        obtain rfl := hs hb
        exact hk
      exists_eq_label := fun c hk j => by
        obtain rfl := Subsingleton.elim 0 c
        obtain ⟨i, hi⟩ := hπ j
        exact ⟨a, hsa, i, hk, hi⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ _ _ hb hb' hne =>
        absurd ((hs hb.2.choose).trans (hs hb'.2.choose).symm) hne }
  refine ⟨Y, f, ⟨fun c => ⟨a, ?_, fun b hb => hs hb⟩, fun b c hb j => ?_, fun b c hb => ?_⟩,
    0, hsa, fun _ => Subsingleton.elim _ _, hπR, hπC⟩
  · obtain rfl := Subsingleton.elim 0 c
    exact hsa
  · obtain rfl := hs hb
    exact hπ j
  · obtain rfl := hs hb
    rfl

/-- A restriction of the end of a restriction of a colour. -/
theorem RestrictsTo.comp {a : Fin X.index.card} {R C R' C' : Setoid (X.colour a).Label}
    {f : X ⟶ Y} (hf : RestrictsTo f a R C) {s : Fin Y.index.card} (hs : f.index a = some s)
    {D D' : Setoid (Y.colour s).Label} {g : Y ⟶ Z} (hg : RestrictsTo g s D D')
    (hD : ∀ i j, D (f.label a s hs i) (f.label a s hs j) ↔ R' i j)
    (hD' : ∀ i j, D' (f.label a s hs i) (f.label a s hs j) ↔ C' i j) :
    RestrictsTo (f ≫ g) a R' C' := by
  obtain ⟨t, hst, ht, hR, hC⟩ := hg.exists_label
  have hl := FactorisationOperad.Hom.comp_label f g hs hst
  refine ⟨hf.toIsUnaryMap.comp hg.toIsUnaryMap, t, FactorisationOperad.comp_eq_some hs hst, ht,
    fun i j => ?_, fun i j => ?_⟩
  · rw [← hD, ← hR, ← hl, ← hl]
    rfl
  · rw [← hD', ← hC, ← hl, ← hl]
    rfl

/-- A map out of the end of a restriction of a colour, by its composite. -/
theorem RestrictsTo.of_comp {a : Fin X.index.card} {R C R' C' : Setoid (X.colour a).Label}
    {f : X ⟶ Y} (hf : RestrictsTo f a R C) {g : Y ⟶ Z} (hg : IsUnaryMap g)
    (hfg : RestrictsTo (f ≫ g) a R' C') {s : Fin Y.index.card} (hs : f.index a = some s)
    {D D' : Setoid (Y.colour s).Label}
    (hD : ∀ i j, D (f.label a s hs i) (f.label a s hs j) ↔ R' i j)
    (hD' : ∀ i j, D' (f.label a s hs i) (f.label a s hs j) ↔ C' i j) : RestrictsTo g s D D' := by
  obtain ⟨t, hta, ht, hR, hC⟩ := hfg.exists_label
  obtain ⟨s', hs', hst⟩ := FactorisationOperad.exists_of_comp_eq_some hta
  obtain rfl := Option.some_injective _ (hs'.symm.trans hs)
  have hl := FactorisationOperad.Hom.comp_label f g hs hst
  refine ⟨hg, t, hst, ht, fun i j => ?_, fun i j => ?_⟩ <;>
    obtain ⟨i, rfl⟩ := hf.surjective a s' hs i <;> obtain ⟨j, rfl⟩ := hf.surjective a s' hs j
  · rw [hD, ← hR, ← hl, ← hl]
    rfl
  · rw [hD', ← hC, ← hl, ← hl]
    rfl

/-- No position comes before another along a family of restrictions. -/
theorem IsUnaryMap.not_before {f : X ⟶ Y} (hf : IsUnaryMap f) (b : Fin Y.index.card)
    (j : (Y.colour b).Label) (a a' : Fin X.index.card) : ¬ f.before b j a a' := fun h => by
  obtain ⟨⟨-, ha, -⟩, -, ha', -⟩ := f.meets_of_before b j a a' h
  obtain rfl := (hf.existsUnique b).unique ha ha'
  exact f.before_irrefl b j a h

/-- A family of restrictions to one colour restricts one colour to a locus. -/
theorem IsUnaryMap.exists_restrictsTo {f : X ⟶ Y} (hf : IsUnaryMap f) {s : Fin Y.index.card}
    (hs : ∀ s', s' = s) : ∃ (a : Fin X.index.card) (R C : Setoid (X.colour a).Label),
      RestrictsTo f a R C ∧ R ≤ C ∧ C ≤ (X.colour a).cluster := by
  obtain ⟨a, ha, -⟩ := hf.existsUnique s
  exact ⟨a, Setoid.ker (f.label a s ha), (Y.colour s).cluster.comap (f.label a s ha),
    ⟨hf, s, ha, hs, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    fun {i j} h => (congrArg (fun l => (Y.colour s).cluster (f.label a s ha i) l) h).mp
      ((Y.colour s).cluster.refl _), fun {i j} h => f.reflects a s ha i j h⟩

open FactorisationOperad in
/-- **A restriction factors through another one** of the same colour when it identifies more labels
and keeps more of them disjoint. -/
theorem RestrictsTo.exists_factor {a : Fin X.index.card} {R C R' C' : Setoid (X.colour a).Label}
    {f : X ⟶ Y} (hf : RestrictsTo f a R C) {g : X ⟶ Z} (hg : RestrictsTo g a R' C')
    (hR : R ≤ R') (hC : C' ≤ C) : ∃ r : Y ⟶ Z, IsUnaryMap r ∧ f ≫ r = g := by
  obtain ⟨s, hfa, hs, hfR, hfC⟩ := hf.exists_label
  obtain ⟨t, hga, ht, hgR, hgC⟩ := hg.exists_label
  have hkind : (Z.colour t).isHecke = (Y.colour s).isHecke :=
    (hg.isHecke_eq a t hga).trans (hf.isHecke_eq a s hfa).symm
  choose σ hσ using hf.surjective a s hfa
  let l : ∀ (b : Fin Y.index.card) (c : Fin Z.index.card), some t = some c → (Y.colour b).Label →
      (Z.colour c).Label := fun b c hc j => Fin.cast (by rw [Option.some_injective _ hc])
    (g.label a t hga (σ (Fin.cast (by rw [hs b]) j)))
  have hl : ∀ (hc : some t = some t) i, l s t hc (f.label a s hfa i) = g.label a t hga i :=
    fun _ i => (hgR _ _).2 (hR ((hfR _ _).1 (hσ _)))
  let r : Y ⟶ Z :=
    { index := fun _ => some t
      label := l
      reflects := fun b c hbc j j' hj => by
        obtain rfl := hs b
        obtain rfl := ht c
        obtain ⟨i, rfl⟩ := hf.surjective a b hfa j
        obtain ⟨i', rfl⟩ := hf.surjective a b hfa j'
        exact (hfC i i').2 (hC ((hgC i i').1 (by rwa [hl hbc, hl hbc] at hj)))
      isHecke_eq_false := fun b c _ hk => by
        obtain rfl := hs b
        obtain rfl := ht c
        exact hkind ▸ hk
      exists_eq_label := fun c hk j => by
        obtain rfl := ht c
        obtain ⟨i, rfl⟩ := hg.surjective a c hga j
        exact ⟨s, rfl, f.label a s hfa i, hkind ▸ hk, hl rfl i⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun _ _ b b' _ _ hne => absurd ((hs b).trans (hs b').symm) hne }
  refine ⟨r, ⟨fun c => ⟨s, congrArg some (ht c).symm, fun b _ => hs b⟩, fun b c hbc j => ?_,
    fun b c _ => ?_⟩, Hom.ext_of (funext fun a' => ?_) (fun a' c hc hc' i => ?_)
      fun c j b b' => ⟨?_, fun hb => (hg.not_before c j b b' hb).elim⟩⟩
  · obtain rfl := hs b
    obtain rfl := ht c
    obtain ⟨i, rfl⟩ := hg.surjective a c hga j
    exact ⟨f.label a b hfa i, hl hbc i⟩
  · obtain rfl := hs b
    obtain rfl := ht c
    exact hkind
  · change (f.index a').bind (fun _ => some t) = g.index a'
    rcases hb : f.index a' with _ | b
    · rcases hgc : g.index a' with _ | c
      · rfl
      · obtain rfl := ht c
        obtain rfl := (hg.existsUnique c).unique hgc hga
        cases hb.symm.trans hfa
    · obtain rfl := hs b
      obtain rfl := (hf.existsUnique b).unique hb hfa
      exact hga.symm
  · obtain ⟨b, hb, hbc⟩ := exists_of_comp_eq_some hc
    obtain rfl := hs b
    obtain rfl := ht c
    obtain rfl := (hf.existsUnique b).unique hb hfa
    exact (Hom.comp_label f r hb hbc i).trans (hl hbc i)
  · rintro ⟨-, -, ⟨d, -, i, -, -, -, h'⟩ | ⟨e, e', -, -, h'⟩⟩
    · exact (hf.not_before d i b b' h').elim
    · exact h'.elim

end SatakeTheory
