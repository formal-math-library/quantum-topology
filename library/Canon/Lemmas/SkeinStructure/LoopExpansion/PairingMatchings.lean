import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Rings
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairingMatchings.Site

/-!
# The pairing over the rings as a sum over pairings of legs

Gluing `n i` struts at every ring to the class of a diagram is zero unless the ring `i` has
`2 n i` legs. Otherwise it is `∏ i, 2 ^ n i * (n i)!` times the sum, over the pairings of the legs
at the rings that pair legs of one ring, of the contracted graph, circles counting zero, as an
open diagram at the distinguished colour.

## Main definitions

* `SkeinStructure.LoopExpansion.ringPairings col l`: the pairings of the legs at the rings of a
  list.
* `SkeinStructure.LoopExpansion.numberSites`: the sites read as numbered colours.

## Main results

* `SkeinStructure.LoopExpansion.pairRings_of_eq_zero`: the vanishing.
* `SkeinStructure.LoopExpansion.pairRings_of_eq_sum`: the sum over the pairings.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.Diagram Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.GaussianParts

variable {k : Type*} [Field k] [CharZero k] {m : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- The pairings that move exactly the legs at the rings of the list `l` and pair legs of one
ring. -/
def ringPairings (col : L → Option (Fin m)) (l : List (Fin m)) : Finset (LegPairs L) :=
  Finset.univ.filter fun p =>
    (∀ x, p.1 x ≠ x ↔ ∃ i ∈ l, col x = some i) ∧ ∀ x, col (p.1 x) = col x

/-- Membership in the pairings at the rings of a list. -/
theorem mem_ringPairings {col : L → Option (Fin m)} {l : List (Fin m)} {p : LegPairs L} :
    p ∈ ringPairings col l ↔
      (∀ x, p.1 x ≠ x ↔ ∃ i ∈ l, col x = some i) ∧ ∀ x, col (p.1 x) = col x := by
  simp [ringPairings]

/-- The pairings at the rings of a list leave the other rings. -/
theorem ringPairings_fixed {col : L → Option (Fin m)} {l : List (Fin m)} {p : LegPairs L}
    (hp : p ∈ ringPairings col l) {i : Fin m} (hi : i ∉ l) {x : L} (hx : col x = some i) :
    p.1 x = x := by
  by_contra hne
  obtain ⟨j, hj, hxj⟩ := ((mem_ringPairings.1 hp).1 x).1 hne
  exact hi (Option.some_injective _ (hx.symm.trans hxj) ▸ hj)

section stages

variable {i : Fin m} {l : List (Fin m)} (hi : i ∉ l) {col : L → Option (Fin m)}

include hi in
/-- A pairing at the rings of a list followed by one at another ring. -/
theorem joinPairs_mem_ringPairings {p : LegPairs L} (hp : p ∈ ringPairings col l)
    (p' : LegPairs {x : L // p.1 x = x}) (hp' : ∀ x, p'.1 x ≠ x ↔ col x.1 = some i) :
    joinPairs p p' ∈ ringPairings col (i :: l) := by
  obtain ⟨hmove, hsite⟩ := mem_ringPairings.1 hp
  refine mem_ringPairings.2 ⟨fun x => ?_, fun x => ?_⟩
  · by_cases hx : p.1 x = x
    · have h := hp' ⟨x, hx⟩
      rw [joinPairs_of_fixed p p' ⟨x, hx⟩]
      constructor
      · exact fun hne => ⟨i, List.mem_cons_self, h.1 fun e => hne (congrArg Subtype.val e)⟩
      · rintro ⟨j, hj, hxj⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact fun e => h.2 hxj (Subtype.ext e)
        · exact absurd hx ((hmove x).2 ⟨j, hj, hxj⟩)
    · rw [joinPairs_of_ne p p' hx]
      obtain ⟨j, hj, hxj⟩ := (hmove x).1 hx
      exact iff_of_true hx ⟨j, List.mem_cons_of_mem i hj, hxj⟩
  · by_cases hx : p.1 x = x
    · rw [joinPairs_of_fixed p p' ⟨x, hx⟩]
      by_cases h : p'.1 ⟨x, hx⟩ = ⟨x, hx⟩
      · rw [h]
      · rw [(hp' ⟨x, hx⟩).1 h, (hp' (p'.1 ⟨x, hx⟩)).1 fun e => h (by rwa [p'.2, eq_comm] at e)]
    · rw [joinPairs_of_ne p p' hx, hsite]

/-- A sum over the pairings in two stages is a sum over the pairings at once. -/
theorem sum_ringPairings_cons (hi : i ∉ l) {M : Type*} [AddCommMonoid M] (F : LegPairs L → M) :
    (∑ p ∈ ringPairings col l, ∑ p' ∈ Finset.univ.filter
        (fun p' : LegPairs {x : L // p.1 x = x} => ∀ x, p'.1 x ≠ x ↔ col x.1 = some i),
        F (joinPairs p p')) = ∑ u ∈ ringPairings col (i :: l), F u := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ => joinPairs a.1 a.2) (fun a ha => ?_) (fun a ha b hb e => ?_)
    (fun u hu => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 ha
    exact joinPairs_mem_ringPairings hi h1 a.2 (Finset.mem_filter.1 h2).2
  · obtain ⟨p, p'⟩ := a
    obtain ⟨r, r'⟩ := b
    obtain ⟨hp, hp'⟩ := Finset.mem_sigma.1 ha
    obtain ⟨hr, hr'⟩ := Finset.mem_sigma.1 hb
    have key : ∀ (p : LegPairs L) (p' : LegPairs {x : L // p.1 x = x}),
        p ∈ ringPairings col l → (∀ x, p'.1 x ≠ x ↔ col x.1 = some i) →
        ∀ x, p.1 x = if col x = some i then x else (joinPairs p p').1 x := by
      intro p p' hp hp' x
      split_ifs with hx
      · exact ringPairings_fixed hp hi hx
      · by_cases hfix : p.1 x = x
        · rw [joinPairs_of_fixed p p' ⟨x, hfix⟩, hfix]
          exact (congrArg Subtype.val (not_not.1 (mt (hp' ⟨x, hfix⟩).1 hx))).symm
        · exact (joinPairs_of_ne p p' hfix).symm
    simp only at e
    obtain rfl : p = r := Subtype.ext (funext fun x => by
      rw [key p p' hp (Finset.mem_filter.1 hp').2, key r r' hr (Finset.mem_filter.1 hr').2, e])
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun x => Subtype.ext ?_)))
    have := congrArg (fun u : LegPairs L => u.1 x.1) e
    simpa only [joinPairs_of_fixed] using this
  · obtain ⟨hmove, hsite⟩ := mem_ringPairings.1 hu
    let p : LegPairs L := ⟨fun x => if col x = some i then x else u.1 x, fun x => by
      by_cases hx : col x = some i
      · simp [hx]
      · simp [hx, hsite, u.2]⟩
    have hp_i : ∀ {x}, col x = some i → p.1 x = x := fun h => if_pos h
    have hp_ne : ∀ {x}, col x ≠ some i → p.1 x = u.1 x := fun h => if_neg h
    have hpu : ∀ x, p.1 x = x → p.1 (u.1 x) = u.1 x := by
      intro x hx
      by_cases h : col x = some i
      · exact hp_i ((hsite x).trans h)
      · rw [hp_ne h] at hx
        rw [hx, hp_ne h, hx]
    let p' : LegPairs {x : L // p.1 x = x} :=
      ⟨fun x => ⟨u.1 x.1, hpu x.1 x.2⟩, fun x => Subtype.ext (u.2 x.1)⟩
    have hp : p ∈ ringPairings col l := by
      refine mem_ringPairings.2 ⟨fun x => ?_, fun x => ?_⟩
      · by_cases h : col x = some i
        · refine iff_of_false (not_not.2 (hp_i h)) ?_
          rintro ⟨j, hj, hxj⟩
          exact hi (Option.some_injective _ (h.symm.trans hxj) ▸ hj)
        · rw [hp_ne h, hmove]
          simp [List.mem_cons, h]
      · by_cases h : col x = some i
        · rw [hp_i h]
        · rw [hp_ne h, hsite]
    have hp' : ∀ x, p'.1 x ≠ x ↔ col x.1 = some i := by
      intro x
      have he : p'.1 x = x ↔ u.1 x.1 = x.1 := Subtype.ext_iff
      rw [Ne, he]
      refine ⟨fun h => ?_, fun h => (hmove x.1).2 ⟨i, List.mem_cons_self, h⟩⟩
      by_contra hx
      exact h ((hp_ne hx).symm.trans x.2)
    refine ⟨⟨p, p'⟩, Finset.mem_sigma.2 ⟨hp, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'⟩⟩,
      Subtype.ext (funext fun x => ?_)⟩
    by_cases hx : p.1 x = x
    · exact joinPairs_of_fixed p p' ⟨x, hx⟩
    · rw [joinPairs_of_ne p p' hx]
      exact hp_ne fun h => hx (hp_i h)

variable {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  (G : Diagram V L) (c : L → Colour q)

/-- The classes of a contraction in two stages and of one at once. -/
theorem openClass_contract_joinPairs (p : LegPairs L) (p' : LegPairs {x : L // p.1 x = x}) :
    openClass R (fun x : {x // p'.1 x = x} => c x.1.1)
        (Space.contract R 0 p'.1 p'.2 (Space.contract R 0 p.1 p.2 (G.cls R))) =
      openClass R (fun x : {x // (joinPairs p p').1 x = x} => c x.1)
        (Space.contract R 0 (joinPairs p p').1 (joinPairs p p').2 (G.cls R)) := by
  have hsub : ∀ x, p.1 x = x ∨ p.1 x = (joinPairs p p').1 x := fun x => by
    by_cases hx : p.1 x = x
    · exact Or.inl hx
    · exact Or.inr (joinPairs_of_ne p p' hx).symm
  let e : {x // p'.1 x = x} ≃ {x : L // (joinPairs p p').1 x = x} :=
    { toFun := fun x => ⟨x.1.1, by rw [joinPairs_of_fixed p p' x.1, x.2]⟩
      invFun := fun y =>
        have h : p.1 y.1 = y.1 := (hsub y.1).elim id fun h => h.trans y.2
        ⟨⟨y.1, h⟩, Subtype.ext ((joinPairs_of_fixed p p' ⟨y.1, h⟩).symm.trans y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← contract_two_stage G (joinPairs p p').2 p.2 p'.2 hsub
    (fun x => (joinPairs_of_fixed p p' x).symm) e fun _ => rfl]
  exact (openClass_relabelLegs (k := R) e (fun x => c x.1.1) (fun x => c x.1) (fun _ => rfl)
    (Space.contract R 0 p'.1 p'.2 (Space.contract R 0 p.1 p.2 (G.cls R)))).symm

/-- Contraction along no pair changes nothing. -/
theorem openClass_contract_of_fixed (p : LegPairs L) (hp : ∀ x, p.1 x = x) :
    openClass R (fun x : {x : L // p.1 x = x} => c x.1)
        (Space.contract R 0 p.1 p.2 (G.cls R)) = openClass R c (G.cls R) := by
  have hP : G.GlueProper p.1 :=
    (glueProper_iff_reach _ p.2).2 fun x => ⟨Sum.inr x, congrArg Sum.inr (hp x), Reach.refl _ _ _⟩
  let e : {x : L // p.1 x = x} ≃ L := Equiv.subtypeUnivEquiv hp
  have hmap : G = (G.glue p.1 (G.glueValid_of_involutive p.2)).map
      (halfEdgeEquiv (Equiv.refl _) e) := by
    refine Diagram.ext fun z => ?_
    have hincl : ∀ y : HalfEdge V {x : L // p.1 x = x},
        halfEdgeEquiv (Equiv.refl _) e y = glueIncl p.1 y := by
      rintro (⟨v, i⟩ | y) <;> rfl
    obtain ⟨y, rfl⟩ := (halfEdgeEquiv (Equiv.refl V) e).surjective z
    rw [map_pair_apply, hincl, hincl, glueIncl_glue_pair, glueEnd, chase_of_fixed]
    rcases G.pair (glueIncl p.1 y) with _ | x
    · rfl
    · exact congrArg Sum.inr (hp x)
  rw [contract_zero_of_glueProper G p.2 hP, openClass_cls, openClass_cls]
  conv_rhs => rw [hmap]
  exact (openValue_map (G.glue p.1 (G.glueValid_of_involutive p.2)) (Equiv.refl V) e
    (fun x : {x : L // p.1 x = x} => c x.1) c fun _ => rfl).symm

end stages

/-- The first colour, as an injection of one site. -/
theorem injective_zero (q : ℕ) : Function.Injective fun _ : Unit => (0 : Colour (q + 1)) :=
  fun _ _ _ => rfl

/-- The number of a site, the distinguished one first. -/
def siteNumber (s : Option (Fin m)) : Colour (m + 1) :=
  (finSuccEquiv m).symm s

/-- The number of a ring. -/
theorem siteNumber_eq_succ_iff (s : Option (Fin m)) (i : Fin m) :
    siteNumber s = i.succ ↔ s = some i := by
  rw [siteNumber, Equiv.symm_apply_eq, finSuccEquiv_succ]

/-- The sites of a presentation join to numbered colours. -/
theorem isColouredJoining_siteNumber (m : ℕ) :
    IsColouredJoining (ringKinds m SiteKind.asterisk SiteKind.asterisk) (colourKinds (m + 1))
      fun s => [finSuccEquiv m s] :=
  isColouredJoining_finSuccEquiv m

variable (k) in
/-- The sites of a presentation read as numbered colours. -/
def numberSites : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk) →ₗ[k]
    TangleSpace k (colourKinds (m + 1)) :=
  joinColours k (isColouredJoining_siteNumber m)

omit [CharZero k] in
/-- The sites numbered, a diagram is the class of its graph. -/
theorem numberSites_of (D : TangleDiagram (Option (Fin m))) :
    numberSites k (of k (ringKinds m SiteKind.asterisk SiteKind.asterisk) D) =
      openClass k (fun x => siteNumber (D.site x)) (D.graph.cls k) := by
  rw [numberSites, joinColours_of]
  refine (of_eq_openClass _).trans
    (congrArg (fun c => openClass k c (D.graph.cls k)) (funext fun x => site_eq_of_mem _ ?_))
  refine List.mem_flatMap.2 ⟨D.site x, ?_, D.mem_legs_site x⟩
  simp [siteNumber]

/-- **Pairing at the rings of a list**, the sites numbered. -/
theorem numberSites_strutPairingOver (n : Fin m → ℕ) (D : TangleDiagram (Option (Fin m))) :
    ∀ l : List (Fin m), l.Nodup →
    numberSites k
        (strutPairingOver SiteKind.asterisk (Or.inl rfl) n l (of k _ D)) =
      if ∀ i ∈ l, (Finset.univ.filter fun x => D.site x = some i).card = 2 * n i then
        (l.map fun i => (2 : k) ^ n i * ((n i).factorial : k)).prod •
          ∑ p ∈ ringPairings D.site l,
            openClass k (fun x : {x : D.L // p.1 x = x} => siteNumber (D.site x.1))
              (Space.contract k 0 p.1 p.2 (D.graph.cls k))
      else 0
  | [], _ => by
    let p₀ : LegPairs D.L := ⟨id, fun _ => rfl⟩
    have h : ringPairings D.site [] = {p₀} := by
      ext p
      simp only [mem_ringPairings, List.not_mem_nil, false_and, exists_false, iff_false, not_not,
        Finset.mem_singleton, Subtype.ext_iff, funext_iff, p₀, id_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, fun x => by rw [h]⟩⟩
    rw [if_pos (by simp), List.map_nil, List.prod_nil, one_smul, h, Finset.sum_singleton,
      strutPairingOver, LinearMap.id_apply, numberSites_of]
    exact (openClass_contract_of_fixed D.graph (fun x => siteNumber (D.site x)) p₀ fun _ =>
        rfl).symm
  | i :: l, hnd => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hnd
    have hJ := isColouredJoining_siteNumber m
    have hs : (fun s => [finSuccEquiv m s]) i.succ = [some i] := by simp
    have hstep : ∀ f : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk),
        numberSites k (strutPairing _ (some i) (Or.inl rfl) (n i) f) =
          strutPairing (colourKinds (m + 1)) i.succ (Or.inl rfl) (n i) (numberSites k f) :=
      fun f => (joinColours_legFree k hJ hs rfl rfl _).trans
        (congrArg _ (joinColours_diffOp k hJ hs rfl rfl _ _))
    rw [strutPairingOver, LinearMap.comp_apply, hstep, numberSites_strutPairingOver n D l hl]
    by_cases hc : ∀ j ∈ l, (Finset.univ.filter fun x => D.site x = some j).card = 2 * n j
    swap
    · rw [if_neg hc, map_zero, if_neg fun h => hc fun j hj => h j (List.mem_cons_of_mem i hj)]
    rw [if_pos hc, map_smul, map_sum]
    simp only [strutPairing_openClass, siteNumber_eq_succ_iff]
    have hcard : ∀ p ∈ ringPairings D.site l,
        (Finset.univ.filter fun x : {x : D.L // p.1 x = x} => D.site x.1 = some i).card =
          (Finset.univ.filter fun x => D.site x = some i).card := fun p hp => by
      refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun x hx => ?_
      · simpa using hx
      · exact ⟨⟨x, ringPairings_fixed hp hi (Finset.mem_filter.1 hx).2⟩, by simpa using hx, rfl⟩
    by_cases hn : (Finset.univ.filter fun x => D.site x = some i).card = 2 * n i
    · rw [Finset.sum_congr rfl fun p hp => if_pos ((hcard p hp).trans hn),
        if_pos (fun j hj => (List.mem_cons.1 hj).elim (fun e => e ▸ hn) (hc j)), ← Finset.smul_sum,
            smul_smul, List.map_cons,
        List.prod_cons, mul_comm, ← sum_ringPairings_cons hi]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
        openClass_contract_joinPairs D.graph (fun x => siteNumber (D.site x)) p p')
    · rw [Finset.sum_eq_zero fun p hp => if_neg fun h => hn ((hcard p hp).symm.trans h),
        smul_zero, if_neg fun h => hn (h i List.mem_cons_self)]

/-- Restriction to the distinguished site, the sites numbered. -/
theorem restrictSites_eq_numberSites
    (f : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :
    restrictSites k (fun _ : Unit => SiteKind.asterisk)
        (ringKinds m SiteKind.asterisk SiteKind.asterisk)
        (e := fun _ : Unit => (none : Option (Fin m))) injective_none (ringKinds_none _ _) f =
      restrictSites k (fun _ : Unit => SiteKind.asterisk) (colourKinds (m + 1))
        (e := fun _ : Unit => (0 : Colour (m + 1))) (injective_zero m) (fun _ => colourKinds_eq _ _)
        (numberSites k f) := by
  have hJ := isColouredJoining_siteNumber m
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have h0 : (D.join _ hJ.toIsCutting).legs 0 = D.legs none :=
      join_legs_singleton D hJ.toIsCutting (by simp)
    rw [numberSites, joinColours_of]
    refine (restrictSites_of ..).trans ((Eq.trans ?_ (restrictSites_of ..).symm))
    by_cases h : ∀ x, ∃ t : Unit, x ∈ D.legs ((fun _ => none) t)
    · rw [dif_pos h]
      refine Eq.trans ?_ (dif_pos fun x => (h x).imp fun _ hx => h0.symm ▸ hx).symm
      exact congrArg (of k _) (mk_legs_congr _ (funext fun _ => h0.symm) ..)
    · rw [dif_neg h]
      refine Eq.symm (dif_neg ?_)
      exact fun h' => h fun x => (h' x).imp fun _ hx => h0 ▸ hx
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

omit [CharZero k] in
/-- A class with all legs at the first colour, restricted to it. -/
theorem restrictSites_openClass {q : ℕ} (c : L → Colour (q + 1)) (hc : ∀ x, c x = 0)
    (y : Space k L) :
    restrictSites k (fun _ : Unit => SiteKind.asterisk) (colourKinds (q + 1))
        (e := fun _ : Unit => (0 : Colour (q + 1))) (injective_zero q) (fun _ => colourKinds_eq _ _)
        (openClass k c y) =
      colouredOpenAlgebra.toOpenLinear k (openClass k (fun _ => (0 : Colour 1)) y) := by
  induction y using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof i D =>
    rw [← Diagram.cls_fin, openClass_cls, openClass_cls]
    by_cases h : AllLinked D
    · have hD : ∀ x, ∃ _t : Unit, x ∈ (colouredTangle D c h).legs 0 := fun x =>
        ⟨(), (mem_colouredTangle_legs D c h 0 x).2 (hc x)⟩
      rw [openValue_of_linked c h, openValue_of_linked _ h, restrictSites_of, dif_pos hD,
        colouredOpenAlgebra.toOpenLinear_of]
      refine congrArg (of k _) (mk_legs_congr _ (funext fun t => ?_) ..)
      change ((Finset.univ.filter fun x => c x = 0)).toList =
        (Finset.univ.filter fun _ : L => (0 : Colour 1) = 0).toList
      simp [hc]
    · rw [openValue_of_not_linked c h, openValue_of_not_linked _ h, map_zero, map_zero]

/-- The legs at a site are the legs that have it as their site. -/
theorem numLegs_eq_card_site (D : TangleDiagram (Option (Fin m))) (s : Option (Fin m)) :
    D.numLegs s = (Finset.univ.filter fun x => D.site x = s).card := by
  rw [TangleDiagram.numLegs, ← List.toFinset_card_of_nodup (D.legs_nodup s)]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => D.site_eq_of_mem h, fun h => h ▸ D.mem_legs_site x⟩

/-- **The pairing over the rings vanishes** unless the ring `i` has `2 n i` legs. -/
theorem pairRings_of_eq_zero (n : Fin m → ℕ) (D : TangleDiagram (Option (Fin m)))
    (h : ¬ ∀ i, D.numLegs (some i) = 2 * n i) :
    pairRings SiteKind.asterisk (Or.inl rfl) n
      (of k (ringKinds m SiteKind.asterisk SiteKind.asterisk) D) = 0 := by
  rw [pairRings, LinearMap.comp_apply, restrictSites_eq_numberSites,
    numberSites_strutPairingOver n D _ (List.nodup_finRange m),
    if_neg fun h' => h fun i => (numLegs_eq_card_site D _).trans (h' i (List.mem_finRange i)),
    map_zero]

/-- **The pairing over the rings is a sum over the pairings of the legs at the rings.** -/
theorem pairRings_of_eq_sum (n : Fin m → ℕ) (D : TangleDiagram (Option (Fin m)))
    (h : ∀ i, D.numLegs (some i) = 2 * n i) :
    pairRings SiteKind.asterisk (Or.inl rfl) n
        (of k (ringKinds m SiteKind.asterisk SiteKind.asterisk) D) =
      (∏ i, ((2 : k) ^ n i * ((n i).factorial : k))) •
        ∑ p ∈ Finset.univ.filter (fun p : LegPairs D.L =>
            (∀ x, p.1 x = x ↔ D.site x = none) ∧ ∀ x, D.site (p.1 x) = D.site x),
          colouredOpenAlgebra.toOpenLinear k (openClass k (fun _ => (0 : Colour 1))
            (Space.contract k 0 p.1 p.2 (D.graph.cls k))) := by
  rw [pairRings, LinearMap.comp_apply, restrictSites_eq_numberSites,
    numberSites_strutPairingOver n D _ (List.nodup_finRange m),
    if_pos fun i _ => (numLegs_eq_card_site D _).symm.trans (h i), map_smul, map_sum,
    ← List.prod_toFinset _ (List.nodup_finRange m)]
  have hfilter : ringPairings D.site (List.finRange m) = Finset.univ.filter
      fun p : LegPairs D.L =>
        (∀ x, p.1 x = x ↔ D.site x = none) ∧ ∀ x, D.site (p.1 x) = D.site x := by
    refine Finset.filter_congr fun p _ => and_congr_left fun _ => forall_congr' fun x => ?_
    cases D.site x <;> simp
  refine congrArg₂ _ (by simp) ?_
  rw [hfilter]
  refine Finset.sum_congr rfl fun p hp => restrictSites_openClass _ (fun x => ?_) _
  rw [((Finset.mem_filter.1 hp).2.1 x.1).1 x.2]
  rfl

end SkeinStructure.LoopExpansion

end
