/-
Adding and removing one arc of a polygonal system.
-/
import Canon.Lemmas.StableMappingClass.Chord.Corners
import Canon.Lemmas.StableMappingClass.Chord.Crossing
import Canon.Lemmas.StableMappingClass.Chord.Region
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Moves between polygonal systems

An arc inside a face may be added to a polygonal system: the result is polygonal and has one face
and one arc more.  An arc with two different faces at its sides may be removed.

## Main definitions

* `insertChord`: a system with the translates of one more chord.
* `arcSum`: the sum over the arcs of a function of chords.

## Main results

* `IsPolygonal.insertChord`, `faceCount_insertChord`, `IsPolygonal.of_insertChord`.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E E' : Set (Sym2 P)} {a b p q x y z : P}

/-- A system with all translates of one more chord. -/
def insertChord (H : Subgroup π) (E : Set (Sym2 P)) (c : Sym2 P) : Set (Sym2 P) :=
  E ∪ {d | ∃ g ∈ H, translate g c = d}

omit [LinearOrder P] in
/-- The old chords remain. -/
theorem subset_insertChord (c : Sym2 P) : E ⊆ insertChord H E c :=
  Set.subset_union_left

omit [LinearOrder P] in
/-- The new chord is there. -/
theorem mem_insertChord_self (c : Sym2 P) : c ∈ insertChord H E c :=
  Or.inr ⟨1, H.one_mem, translate_one c⟩

omit [LinearOrder P] in
/-- Inserting a chord that is already there changes nothing. -/
theorem insertChord_eq_self {c : Sym2 P} (hE : ∀ g ∈ H, ∀ d ∈ E, translate g d ∈ E) (h : c ∈ E) :
    insertChord H E c = E :=
  Set.union_eq_left.mpr fun _ ⟨g, hg, e⟩ => e ▸ hE g hg c h

/-- An element sending a point of a finite invariant set into it is trivial. -/
theorem IsActing.eq_one_of_mapsTo (hA : IsActing H Q) {U : Set P} (hU : U.Finite) {g : π}
    (hg : g ∈ H) (hx : x ∈ U) (hxQ : x ∈ Q) (h : ∀ z ∈ U, g • z ∈ U) : g = 1 := by
  have hmem : ∀ n : ℕ, g ^ n • x ∈ U := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_smul]; exact h _ ih
  have : Finite U := hU
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (⟨_, hmem n⟩ : U)
  have e' : g ^ i = g ^ j :=
    hA.eq_of_smul_eq (H.pow_mem hg i) (H.pow_mem hg j) hxQ (congrArg Subtype.val e)
  rcases lt_or_gt_of_ne hij with h' | h'
  · refine hA.eq_one_of_pow_eq_one g hg (j - i) (by omega) ?_
    exact mul_left_cancel (a := g ^ i) (by rw [← pow_add, Nat.add_sub_cancel' h'.le, mul_one, e'])
  · refine hA.eq_one_of_pow_eq_one g hg (i - j) (by omega) ?_
    exact mul_left_cancel (a := g ^ j) (by rw [← pow_add, Nat.add_sub_cancel' h'.le, mul_one, e'])

/-- A point is unseparated from finitely many points, for a polygonal system. -/
theorem IsPolygonal.finite_unseparated (hA : IsActing H Q) (hE : IsPolygonal H Q E) (hx : x ∈ Q) :
    {z ∈ Q | Unseparated E x z}.Finite := by
  have hN := hE.finite_setOf_mem hA x
  let K := {q | IsCorner Q E (x, q)}
  have hK : K.Finite := hN.subset fun q hq => hq.1
  refine (((hN.union (hK.biUnion fun q hq => (hE.finite_cycle hq).image Prod.fst))).insert
    x).subset fun z ⟨hz, hu⟩ => ?_
  rcases eq_or_ne z x with rfl | hne
  · exact Or.inl rfl
  by_cases hnot : s(x, z) ∈ E
  · exact Or.inr (Or.inl hnot)
  obtain ⟨q, hq, hgap⟩ := exists_inGap hA hE.toIsSystem hE.hasBoundary hx hz hne hnot
  obtain ⟨d, hd, rfl, -⟩ := exists_walk hA hE.toIsSystem hE.hasBoundary hq (hE.finite_cycle hq)
    hgap hu hz
  exact Or.inr (Or.inr (Set.mem_biUnion hq ⟨d, hd, rfl⟩))

/-- A system in which every point is unseparated from finitely many has finite faces. -/
theorem finite_face_of_finite_unseparated (hE : IsSystem H Q E)
    (h : ∀ x ∈ Q, {z ∈ Q | Unseparated E x z}.Finite) (hxy : s(x, y) ∈ E) :
    (face Q E x y).Finite :=
  (h x (hE.mem x y hxy)).subset fun _ hz =>
    ⟨hz.1, unseparated_of_mem_face hz fun _ _ huv => hE.not_linked huv hxy⟩

/-- Two systems with no crossings between them form a system. -/
theorem IsSystem.union {S : Set (Sym2 P)} (hE : IsSystem H Q E) (hS : IsSystem H Q S)
    (h : ∀ c ∈ E, ∀ d ∈ S, ¬Crosses c d) : IsSystem H Q (E ∪ S) where
  mem x y hc := hc.elim (hE.mem x y) (hS.mem x y)
  ne x y hc := hc.elim (hE.ne x y) (hS.ne x y)
  not_crosses c hc d hd := by
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact hE.not_crosses c hc d hd
    · exact h c hc d hd
    · exact fun k => h d hd c hc (crosses_comm.mp k)
    · exact hS.not_crosses c hc d hd
  translate_mem g hg c hc := hc.imp (hE.translate_mem g hg c) (hS.translate_mem g hg c)
  finite_orbits := by
    classical
    obtain ⟨F, hF⟩ := hE.finite_orbits
    obtain ⟨G, hG⟩ := hS.finite_orbits
    refine ⟨F ∪ G, fun c hc => ?_⟩
    rcases hc with hc | hc
    · obtain ⟨g, hg, d, hd, e⟩ := hF c hc
      exact ⟨g, hg, d, Finset.mem_union_left _ hd, e⟩
    · obtain ⟨g, hg, d, hd, e⟩ := hG c hc
      exact ⟨g, hg, d, Finset.mem_union_right _ hd, e⟩

/-- A larger system of a polygonal one is polygonal. -/
theorem IsPolygonal.mono (hQ : IsSurface H Q) (hE : IsPolygonal H Q E) (hE' : IsSystem H Q E')
    (h : E ⊆ E') : IsPolygonal H Q E' :=
  { hE' with
    exists_next := (hE.hasBoundary.mono h).exists_next
    exists_prev := (hE.hasBoundary.mono h).exists_prev
    finite_crosses := fun _ hx _ hy => hE'.finite_setOf_crosses hQ hx hy
    finite_face := fun _ _ => finite_face_of_finite_unseparated hE' fun _ hx =>
      (hE.finite_unseparated hQ.toIsActing hx).subset fun _ hz =>
        ⟨hz.1, fun c hc => hz.2 c (h hc)⟩ }

/-- No other translate of an unseparated pair that is no chord lies in its face. -/
theorem IsPolygonal.eq_one_of_unseparated_translate (hA : IsActing H Q) (hE : IsPolygonal H Q E)
    (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) (hu : Unseparated E x y) (hxy : s(x, y) ∉ E) {g : π}
    (hg : g ∈ H)
    (h4 : ∀ u ∈ ({x, y} : Set P), ∀ v ∈ ({g • x, g • y} : Set P), Unseparated E u v) : g = 1 := by
  have hnot : s(g • x, g • y) ∉ E := fun h =>
    hxy (by simpa using hE.translate_mem _ (H.inv_mem hg) _ h)
  let U : Set P := {z | z ∈ Q ∧ Unseparated E x z ∧ Unseparated E y z}
  have hUfin : U.Finite := (hE.finite_unseparated hA hx).subset fun z hz => ⟨hz.1, hz.2.1⟩
  refine hA.eq_one_of_mapsTo hUfin hg ⟨hx, Unseparated.refl E x, hu.symm⟩ hx fun z hz => ?_
  have k1 : Unseparated E (g • x) (g • z) := hz.2.1.smul hA hE.toIsSystem hg hx hz.1
  have k2 : Unseparated E (g • y) (g • z) := hz.2.2.smul hA hE.toIsSystem hg hy hz.1
  exact ⟨hA.smul_mem g hg z hz.1,
    unseparated_of_common (fun e => hne (smul_left_cancel g e)) (h4 x (by simp) _ (by simp))
      (h4 x (by simp) _ (by simp)) k1.symm k2.symm fun h => absurd h hnot,
    unseparated_of_common (fun e => hne (smul_left_cancel g e)) (h4 y (by simp) _ (by simp))
      (h4 y (by simp) _ (by simp)) k1.symm k2.symm fun h => absurd h hnot⟩

/-- The translates of an unseparated pair that is no chord form a system with the chords. -/
theorem IsPolygonal.isSystem_insertChord (hA : IsActing H Q) (hE : IsPolygonal H Q E)
    (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) (hu : Unseparated E x y) :
    IsSystem H Q (insertChord H E s(x, y)) := by
  by_cases hxy : s(x, y) ∈ E
  · rw [insertChord_eq_self hE.translate_mem hxy]
    exact hE.toIsSystem
  have huQ : ∀ {g : π}, g ∈ H → Unseparated E (g • x) (g • y) := fun hg =>
    hu.smul hA hE.toIsSystem hg hx hy
  have hnot : ∀ {g : π}, g ∈ H → s(g • x, g • y) ∉ E := fun hg h =>
    hxy (by simpa using hE.translate_mem _ (H.inv_mem hg) _ h)
  have hnl : ∀ g ∈ H, ¬Linked x y (g • x) (g • y) := by
    intro g hg hl
    have h4 : ∀ u ∈ ({x, y} : Set P), ∀ v ∈ ({g • x, g • y} : Set P), Unseparated E u v := by
      intro u hu' v hv c hc hcr
      induction c using Sym2.ind with
      | h r s =>
        have h1 := hu.not_linked hc
        have h2 := (huQ hg).not_linked hc
        have h3 := crosses_mk.mp hcr
        clear hnot huQ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' hv
        grind (splits := 30) [Linked, Between]
    have := hE.eq_one_of_unseparated_translate hA hx hy hne hu hxy hg h4
    subst this
    simp only [one_smul] at hl
    grind [Linked, Between]
  refine hE.toIsSystem.union ⟨?_, ?_, ?_, ?_, ⟨{s(x, y)}, fun c ⟨g, hg, e⟩ =>
    ⟨g, hg, _, Finset.mem_singleton_self _, e⟩⟩⟩ ?_
  · rintro u v ⟨g, hg, e⟩
    rw [translate_mk, Sym2.eq_iff] at e
    rcases e with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [← e] <;> first
      | exact hA.smul_mem g hg x hx
      | exact hA.smul_mem g hg y hy
  · rintro u v ⟨g, hg, e⟩ rfl
    rw [translate_mk, Sym2.eq_iff] at e
    exact hne (smul_left_cancel g
      (e.elim (fun h => h.1.trans h.2.symm) fun h => h.1.trans h.2.symm))
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨k, hk, rfl⟩ hc
    rw [translate_mk, translate_mk, crosses_mk, ← smul_inv_smul g (k • x),
      ← smul_inv_smul g (k • y), hA.linked_smul_iff hg hx hy
        (hA.smul_mem _ (H.inv_mem hg) _ (hA.smul_mem k hk x hx))
        (hA.smul_mem _ (H.inv_mem hg) _ (hA.smul_mem k hk y hy)), ← mul_smul, ← mul_smul] at hc
    exact hnl _ (H.mul_mem (H.inv_mem hg) hk) hc
  · rintro g hg _ ⟨k, hk, rfl⟩
    exact ⟨g * k, H.mul_mem hg hk, translate_mul g k _⟩
  · rintro c hc _ ⟨g, hg, rfl⟩
    exact huQ hg c hc

/-- An unseparated pair may be added to a polygonal system as a chord. -/
theorem IsPolygonal.insertChord (hQ : IsSurface H Q) (hE : IsPolygonal H Q E)
    (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) (hu : Unseparated E x y) :
    IsPolygonal H Q (insertChord H E s(x, y)) :=
  hE.mono hQ (hE.isSystem_insertChord hQ.toIsActing hx hy hne hu) (subset_insertChord _)

section Sum

/-- The sum of a function of chords over the arcs of a system, one for each orbit. -/
noncomputable def arcSum (H : Subgroup π) (Q : Set P) (E : Set (Sym2 P)) (f : Sym2 P → ℕ) : ℕ :=
  ∑ᶠ o : ArcOrbit H Q E, f o.out.1

/-- The arcs are counted by the sum of ones. -/
theorem arcSum_one (hA : IsActing H Q) (hE : IsSystem H Q E) :
    arcSum H Q E (fun _ => 1) = arcCount H Q E := by
  have := finite_arcOrbit hA hE
  have := Fintype.ofFinite (ArcOrbit H Q E)
  rw [arcSum, finsum_eq_sum_of_fintype, Finset.sum_const, smul_eq_mul, mul_one, arcCount,
    Nat.card_eq_fintype_card, Finset.card_univ]

/-- A translate of an essential chord is essential. -/
theorem IsEssential.smul (hA : IsActing H Q) (hxQ : x ∈ Q) (hyQ : y ∈ Q)
    (h : IsEssential Q s(x, y)) {g : π} (hg : g ∈ H) : IsEssential Q s(g • x, g • y) := by
  intro u v e
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨z, hz, hb⟩ := h x y rfl
    exact ⟨g • z, hA.smul_mem g hg z hz, hA.between_smul g hg x hxQ z hz y hyQ hb⟩
  · obtain ⟨z, hz, hb⟩ := h y x Sym2.eq_swap
    exact ⟨g • z, hA.smul_mem g hg z hz, hA.between_smul g hg y hyQ z hz x hxQ hb⟩

/-- The sum grows by the value at a new arc. -/
theorem arcSum_insertChord (hA : IsActing H Q) (hE : IsSystem H Q E)
    (hes : IsEssential Q s(x, y)) (hnot : s(x, y) ∉ E)
    (hE' : IsSystem H Q (insertChord H E s(x, y))) {f : Sym2 P → ℕ}
    (hf : ∀ g ∈ H, ∀ c ∈ insertChord H E s(x, y), f (translate g c) = f c) :
    arcSum H Q (insertChord H E s(x, y)) f = arcSum H Q E f + f s(x, y) := by
  have := finite_arcOrbit hA hE
  have := finite_arcOrbit hA hE'
  have := Fintype.ofFinite (ArcOrbit H Q E)
  have := Fintype.ofFinite (ArcOrbit H Q (insertChord H E s(x, y)))
  let ι : Option (ArcOrbit H Q E) → ArcOrbit H Q (insertChord H E s(x, y)) := fun o => o.elim
    (Quot.mk _ ⟨s(x, y), mem_insertChord_self _, hes⟩)
    (Quot.map (fun c => ⟨c.1, subset_insertChord _ c.2.1, c.2.2⟩) fun _ _ h => h)
  have hbij : Function.Bijective ι := by
    constructor
    · have hnone : ∀ c : {c : Sym2 P // c ∈ E ∧ IsEssential Q c},
          ι none ≠ ι (some (Quot.mk _ c)) := fun c h => by
        obtain ⟨g, hg, e⟩ := (arcOrbit_mk_eq_iff (c := ⟨_, mem_insertChord_self _, hes⟩)
          (d := ⟨c.1, subset_insertChord _ c.2.1, c.2.2⟩)).mp h
        refine hnot ?_
        have := hE.translate_mem _ (H.inv_mem hg) _ c.2.1
        rwa [← e, translate_inv_translate] at this
      rintro (_ | ⟨⟨c⟩⟩) (_ | ⟨⟨d⟩⟩) h
      · rfl
      · exact absurd h (hnone d)
      · exact absurd h.symm (hnone c)
      · exact congrArg some (Quot.sound ((arcOrbit_mk_eq_iff (E := insertChord H E s(x, y))
          (c := ⟨c.1, subset_insertChord _ c.2.1, c.2.2⟩)
          (d := ⟨d.1, subset_insertChord _ d.2.1, d.2.2⟩)).mp h))
    · rintro ⟨⟨c, hc | ⟨g, hg, rfl⟩, hce⟩⟩
      · exact ⟨some (Quot.mk _ ⟨c, hc, hce⟩), rfl⟩
      · exact ⟨none, Quot.sound ⟨g, hg, rfl⟩⟩
  have hval : ∀ (F : Set (Sym2 P)), F ⊆ insertChord H E s(x, y) →
      ∀ c : {c : Sym2 P // c ∈ F ∧ IsEssential Q c},
        f (Quot.mk (ChordRel H Q F) c).out.1 = f c.1 := fun F hF c => by
    obtain ⟨g, hg, e⟩ := arcOrbit_mk_eq_iff.mp ((Quot.mk (ChordRel H Q F) c).out_eq)
    rw [← e, hf g hg _ (hF (Quot.mk (ChordRel H Q F) c).out.2.1)]
  rw [arcSum, arcSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← (Equiv.ofBijective ι hbij).sum_comp, Fintype.sum_option, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun o _ => ?_)
    (hval _ subset_rfl ⟨_, mem_insertChord_self _, hes⟩)
  induction o using Quot.ind with
  | mk c =>
    exact (hval _ subset_rfl ⟨c.1, subset_insertChord _ c.2.1, c.2.2⟩).trans
      (hval _ (subset_insertChord _) c).symm

end Sum

/-- Adding an arc to a polygonal system adds one face and one arc. -/
theorem faceCount_insertChord (hQ : IsSurface H Q) (hE : IsPolygonal H Q E) (hx : x ∈ Q)
    (hy : y ∈ Q) (hne : x ≠ y) (hu : Unseparated E x y) (hnot : s(x, y) ∉ E)
    (hes : IsEssential Q s(x, y)) :
    faceCount H Q (Chord.insertChord H E s(x, y)) = faceCount H Q E + 1 ∧
      arcCount H Q (Chord.insertChord H E s(x, y)) = arcCount H Q E + 1 := by
  have hA := hQ.toIsActing
  have hE' := hE.insertChord hQ hx hy hne hu
  have hsub : E ⊆ Chord.insertChord H E s(x, y) := subset_insertChord _
  have hk : arcCount H Q (Chord.insertChord H E s(x, y)) = arcCount H Q E + 1 := by
    rw [← arcSum_one hA hE'.toIsSystem, ← arcSum_one hA hE.toIsSystem,
      arcSum_insertChord hA hE.toIsSystem hes hnot hE'.toIsSystem fun _ _ _ _ => rfl]
  refine ⟨?_, hk⟩
  have h1 := faceCount_le_add hA hE.toIsSystem hE'.toIsSystem hE.hasBoundary hsub
  obtain ⟨m, hm⟩ := faceCount_parity hA hE.toIsSystem hE'.toIsSystem hE.hasBoundary hsub
  suffices faceCount H Q E ≤ faceCount H Q (Chord.insertChord H E s(x, y)) by omega
  have := finite_cornerOrbit hA hE'.toIsSystem
  choose f hf hf' using fun c : {c : P × P // IsCorner Q (Chord.insertChord H E s(x, y)) c} =>
    exists_coarsens hA hE.toIsSystem hE'.toIsSystem hE.hasBoundary c.2
  let v : CornerOrbit H Q (Chord.insertChord H E s(x, y)) → Quot (FaceStep H Q E) :=
    Quot.lift (fun c => Quot.mk _ (Quot.mk _ ⟨f c, hf' c⟩)) (by
      rintro c d ⟨g, hg, h⟩
      have := (hf c).smul hA hE.toIsSystem hE'.toIsSystem hg c.2
      rw [h] at this
      exact congrArg (Quot.mk _) (Quot.sound ⟨g, hg, this.unique (hf d)⟩))
  have hstep : ∀ p q, FaceStep H Q (Chord.insertChord H E s(x, y)) p q → v p = v q := by
    rintro _ _ ⟨c, d, rfl, rfl, ht⟩
    change Quot.mk (FaceStep H Q E) _ = Quot.mk _ _
    rcases turn_cases hsub ht (hf c) with ⟨h, hco⟩ | ⟨h, htu⟩
    · obtain ⟨he, hE1, hor⟩ := hco
      simp only at he hE1 hor
      rcases hor with hor | ⟨-, hb, hmin⟩
      · exact absurd (hor ▸ hE1) h
      obtain ⟨w, hw⟩ := exists_isBefore hA hE.toIsSystem hE.hasBoundary (hf' c)
      have hu' : Unseparated E c.1.1 d.1.1 := fun e' he' =>
        hE'.not_crosses e' (hsub he') _ ht.2.1
      have hgap : InGap E (f c) d.1.1 := by
        refine ⟨w, hw, ?_⟩
        have hwd : w ≠ d.1.1 := fun e => h (e ▸ he ▸ hw.1)
        have hwE : s(c.1.1, w) ∈ E := he ▸ hw.1
        have := hmin w hwE
        have hwb : Between c.1.1 w (f c).2 := he ▸ hw.2.2.1
        grind [Between]
      obtain ⟨e', he1, he2, he3⟩ := exists_walk hA hE.toIsSystem hE.hasBoundary (hf' c)
        (hE.finite_cycle (hf' c)) hgap (by rw [he]; exact hu') (hE'.mem _ _ d.2.1)
      have hco' : Coarsens E d.1 e' := by
        obtain ⟨w', hw', hgap'⟩ := he3 (he ▸ h)
        rw [he] at hgap'
        refine ⟨he2, he2 ▸ hw'.2.1, Or.inr ⟨?_, ?_, fun z hz => ?_⟩⟩
        · rwa [ht.1, Sym2.eq_swap]
        · have hb' : Between e'.1 w' e'.2 := hw'.2.2.1
          rw [ht.1]
          rw [he2] at hb'
          grind [Between]
        · have := hw'.2.2.2 z (he2.symm ▸ hz)
          rw [ht.1]
          grind [Between]
      have : f d = e' := (hf d).unique hco'
      have hwalk : ∀ e'' : P × P, Relation.ReflTransGen (Turn E) (f c) e'' →
          ∀ he'' : IsCorner Q E e'', Quot.mk (FaceStep H Q E) (Quot.mk _ ⟨f c, hf' c⟩) =
            Quot.mk _ (Quot.mk _ ⟨e'', he''⟩) := by
        intro e'' hr
        induction hr with
        | refl => exact fun _ => rfl
        | tail _ ht' ih =>
          exact fun he'' => (ih (ht'.isCorner_left hE.toIsSystem)).trans
            (Quot.sound ⟨_, _, rfl, rfl, ht'⟩)
      refine (hwalk e' he1 (this ▸ hf' d)).trans ?_
      simp [this]
    · have hfd : f d = d.1 :=
        (hf d).unique ⟨rfl, (htu.isCorner hE.toIsSystem).1, Or.inl rfl⟩
      refine Quot.sound ⟨⟨f c, hf' c⟩, ⟨d.1, htu.isCorner hE.toIsSystem⟩, rfl, ?_, htu⟩
      exact congrArg (Quot.mk _) (Subtype.ext hfd.symm)
  refine Nat.card_le_card_of_surjective (Quot.lift v hstep) ?_
  rintro ⟨⟨c⟩⟩
  refine ⟨Quot.mk _ (Quot.mk _ ⟨c.1, (coarsens_self hsub c.2).1⟩), ?_⟩
  exact congrArg (Quot.mk _) (congrArg (Quot.mk _) (Subtype.ext
    ((hf _).unique (coarsens_self hsub c.2).2)))

/-- In a finite cycle of turns one gets back. -/
theorem reflTransGen_turn_back (hA : IsActing H Q) (hE : IsSystem H Q E) (hB : HasBoundary Q E)
    {c d : P × P} (h : Turn E c d) (hfin : {e | Relation.ReflTransGen (Turn E) d e}.Finite) :
    Relation.ReflTransGen (Turn E) d c := by
  have hc := h.isCorner_left hE
  let S := {e | Relation.ReflTransGen (Turn E) d e}
  have hS : ∀ e : S, IsCorner Q E e.1 := by
    rintro ⟨e, he⟩
    induction he with
    | refl => exact h.isCorner hE
    | tail _ ht _ => exact ht.isCorner hE
  choose f hf using fun e : S => exists_turn hA hE hB (hS e)
  let F : S → S := fun e => ⟨f e, e.2.tail (hf e)⟩
  have : Finite S := hfin
  have hinj : Function.Injective F := fun e e' hee => Subtype.ext <| (hf e).left_unique <| by
    rw [show f e = f e' from congrArg Subtype.val hee]
    exact hf e'
  obtain ⟨e, he⟩ := Finite.injective_iff_surjective.mp hinj ⟨d, .refl⟩
  have hfe : f e = d := congrArg Subtype.val he
  have he' := hf e
  rw [hfe] at he'
  exact he'.left_unique h ▸ e.2

/-- A face through the start of a chord reaches an unseparated chord across it. -/
theorem reflTransGen_of_unseparated (hA : IsActing H Q) (hE : IsPolygonal H Q E)
    (hab : IsCorner Q E (a, b)) (hqp : s(q, p) ∈ E) (hq : Between a q b)
    (hp : p = a ∨ Between a p q) (haq : Unseparated E a q) (hbq : Unseparated E b q)
    (hap : Unseparated E a p) (hbp : Unseparated E b p) :
    Relation.ReflTransGen (Turn E) (a, b) (q, p) := by
  obtain ⟨w, hw⟩ := exists_isBefore hA hE.toIsSystem hE.hasBoundary hab
  simp only at hw
  obtain ⟨d, hd, hd1⟩ : ∃ d, Relation.ReflTransGen (Turn E) (a, b) d ∧ d.1 = q := by
    rcases eq_or_ne w q with rfl | hne
    · exact ⟨(w, a), .single ⟨rfl, hw⟩, rfl⟩
    have hgap : InGap E (a, b) q := by
      refine ⟨w, hw, ?_⟩
      have := hbq.not_linked hw.1
      have := hw.2.2.1
      grind [Linked, Between]
    obtain ⟨d, hd, hd1, -⟩ := exists_walk hA hE.toIsSystem hE.hasBoundary hab
      (hE.finite_cycle hab) hgap haq (hE.mem q p hqp)
    exact ⟨d, hd, hd1⟩
  obtain ⟨d₁, u⟩ := d
  simp only at hd1
  subst hd1
  rcases walk_mem_face hE.toIsSystem hab.1 hd with e | ⟨-, -, hord⟩
  · simp only [Prod.mk.injEq] at e
    exact absurd e.1 hq.ne_left.symm
  simp only at hord
  rcases hd.cases_tail with e | ⟨c', hc', hturn⟩
  · simp only [Prod.mk.injEq] at e
    exact absurd e.1 hq.ne_left.symm
  suffices u = p by exact this ▸ hd
  obtain ⟨e', hbef⟩ := hturn
  simp only at e' hbef
  subst e'
  have huq : s(d₁, c'.1) ∈ E := Sym2.eq_swap ▸ hbef.1
  have h1 := hap.not_linked huq
  have h2 := hbp.not_linked huq
  have hcorner : IsCorner Q E (d₁, c'.1) :=
    Turn.isCorner hE.toIsSystem (c := c') ⟨rfl, hbef⟩
  obtain ⟨w', hw'⟩ := exists_isBefore hA hE.toIsSystem hE.hasBoundary hcorner
  simp only at hw'
  have h8 := walk_mem_face hE.toIsSystem hab.1 (hd.tail (c := (w', d₁)) ⟨rfl, hw'⟩)
  simp only [Prod.mk.injEq] at h8
  have h9 : w' = a ∧ d₁ = b ∨ Between a d₁ w' := h8.imp id fun h =>
    h.2.2.resolve_left fun e => hq.ne_left e.1.symm
  have h10 : w' = b ∨ Between a w' b := by
    rcases h8 with ⟨-, e⟩ | ⟨h, -, -⟩
    · exact absurd e hq.ne_right
    · exact h.imp id fun h => h.2.1
  have h3 := hw'.2.2.2 p hqp
  have h4 := haq.not_linked hw'.1
  have h5 := hbq.not_linked hw'.1
  have h6 := hw'.2.2.1
  have h7 := hE.ne _ _ hqp
  clear hd hc' hbef hw' hw hcorner h8
  grind (splits := 30) [Linked, Between]

section Separation

omit [Group π] [MulAction π P]

variable {a' c d₁ d₂ g₁ g₂ m₁ m₂ n₁ n₂ k₁ k₂ u : P}

/-- A chord separating a point from an end of a second separates it from what is beyond. -/
theorem linked_of_nested (h : Linked m₁ m₂ a c) (hd : ¬Linked d₁ d₂ m₁ m₂)
    (h' : Linked d₁ d₂ a m₁ ∨ Linked d₁ d₂ a m₂) : Linked d₁ d₂ a c := by
  grind (splits := 30) [Linked, Between]

/-- Separation passes to the other end of a chord that does not cross. -/
theorem linked_of_side (h : Linked m₁ m₂ a c) (hm : ¬Linked m₁ m₂ a a') (h₁ : a' ≠ m₁)
    (h₂ : a' ≠ m₂) : Linked m₁ m₂ a' c := by
  grind (splits := 30) [Linked, Between]

/-- A chord between two chords that separate two points separates them. -/
theorem linked_of_two (h : Linked m₁ m₂ u z) (h' : Linked n₁ n₂ u z)
    (hm : ¬Linked d₁ d₂ m₁ m₂) (hn : ¬Linked d₁ d₂ n₁ n₂) (he : Linked d₁ d₂ m₁ n₁) :
    Linked d₁ d₂ u z := by
  grind (splits := 40) [Linked, Between]

/-- A chord separating ends of a chord and of a middle one separates ends of the outer two. -/
theorem linked_of_middle
    (hcr : Linked m₁ m₂ g₁ k₁ ∨ Linked m₁ m₂ g₁ k₂ ∨ Linked m₁ m₂ g₂ k₁ ∨ Linked m₁ m₂ g₂ k₂)
    (hg : ¬Linked m₁ m₂ g₁ g₂) (hd : ¬Linked d₁ d₂ m₁ m₂)
    (h : Linked d₁ d₂ g₁ m₁ ∨ Linked d₁ d₂ g₁ m₂ ∨ Linked d₁ d₂ g₂ m₁ ∨ Linked d₁ d₂ g₂ m₂) :
    Linked d₁ d₂ g₁ k₁ ∨ Linked d₁ d₂ g₁ k₂ ∨ Linked d₁ d₂ g₂ k₁ ∨ Linked d₁ d₂ g₂ k₂ := by
  have key : ∀ a, (a = g₁ ∨ a = g₂) → (Linked d₁ d₂ a m₁ ∨ Linked d₁ d₂ a m₂) →
      Linked d₁ d₂ a k₁ ∨ Linked d₁ d₂ a k₂ := by
    intro a ha hda
    have h₁ : a ≠ m₁ := by
      rintro rfl
      rcases hda with k | k
      · clear * - k
        grind [Linked, Between]
      · exact hd k
    have h₂ : a ≠ m₂ := by
      rintro rfl
      rcases hda with k | k
      · exact hd (linked_swap_right.mp k)
      · clear * - k
        grind [Linked, Between]
    have hg' : ¬Linked m₁ m₂ g₂ g₁ := fun k => hg (linked_swap_right.mp k)
    obtain ⟨c, hc, hk⟩ : ∃ c, (c = k₁ ∨ c = k₂) ∧ Linked m₁ m₂ a c := by
      rcases ha with rfl | rfl <;> rcases hcr with k | k | k | k
      exacts [⟨_, Or.inl rfl, k⟩, ⟨_, Or.inr rfl, k⟩,
        ⟨_, Or.inl rfl, linked_of_side k hg' h₁ h₂⟩, ⟨_, Or.inr rfl, linked_of_side k hg' h₁ h₂⟩,
        ⟨_, Or.inl rfl, linked_of_side k hg h₁ h₂⟩, ⟨_, Or.inr rfl, linked_of_side k hg h₁ h₂⟩,
        ⟨_, Or.inl rfl, k⟩, ⟨_, Or.inr rfl, k⟩]
    rcases hc with rfl | rfl
    exacts [Or.inl (linked_of_nested hk hd hda), Or.inr (linked_of_nested hk hd hda)]
  rcases h with k | k | k | k
  · exact (key _ (Or.inl rfl) (Or.inl k)).elim Or.inl fun e => Or.inr (Or.inl e)
  · exact (key _ (Or.inl rfl) (Or.inr k)).elim Or.inl fun e => Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (key _ (Or.inr rfl) (Or.inl k)))
  · exact Or.inr (Or.inr (key _ (Or.inr rfl) (Or.inr k)))

end Separation

/-- With different faces at their sides, no two translates of an arc bound one face. -/
theorem not_unseparated_translates (hA : IsActing H Q) (hE' : IsPolygonal H Q E') (hx : x ∈ Q)
    (hy : y ∈ Q) (hxy : IsCorner Q E' (x, y)) (hyx : IsCorner Q E' (y, x))
    (hsides : ∀ g ∈ H, ¬Relation.ReflTransGen (Turn E') (x, y) (g • y, g • x))
    {g k : π} (hg : g ∈ H) (hk : k ∈ H) (hne : g ≠ k)
    (h₁ : Unseparated E' (g • x) (k • x)) (h₂ : Unseparated E' (g • x) (k • y))
    (h₃ : Unseparated E' (g • y) (k • x)) (h₄ : Unseparated E' (g • y) (k • y)) : False := by
  let R := Relation.ReflTransGen (Turn E')
  have hcor : ∀ {m : π}, m ∈ H →
      IsCorner Q E' (m • x, m • y) ∧ IsCorner Q E' (m • y, m • x) := fun hm =>
    ⟨isCorner_smul hA hE'.toIsSystem hm hxy, isCorner_smul hA hE'.toIsSystem hm hyx⟩
  have hRsymm : ∀ {c d : P × P}, R c d → R d c := by
    intro c d hcd
    induction hcd with
    | refl => exact .refl
    | @tail e f _ hef ih =>
      exact (reflTransGen_turn_back hA hE'.toIsSystem hE'.hasBoundary hef
        (hE'.finite_cycle (hef.isCorner hE'.toIsSystem))).trans ih
  have main : ∀ a b p q : P, IsCorner Q E' (a, b) → IsCorner Q E' (q, p) →
      s(a, b) ≠ s(q, p) → (p = a ∨ p = b ∨ Between a p b) → (q = a ∨ q = b ∨ Between a q b) →
      (p = a ∨ q = b ∨ Between a p q) → Unseparated E' a q → Unseparated E' b q →
      Unseparated E' a p → Unseparated E' b p → R (a, b) (q, p) := by
    intro a b p q hab hqp hne hp hq ho uaq ubq uap ubp
    have hpq := hE'.ne _ _ hqp.1
    have hab' := hE'.ne _ _ hab.1
    by_cases hqb : q = b
    · subst hqb
      have hpab : Between a p q := by
        have h2 : p ≠ a := fun e => hne (e ▸ Sym2.eq_swap)
        clear * - hp h2 hpq
        grind [Between]
      exact hRsymm (reflTransGen_of_unseparated hA hE' hqp hab.1 hpab.rotate.rotate
        (Or.inl rfl) uaq.symm uap.symm (Unseparated.refl _ q) ubp.symm)
    · refine reflTransGen_of_unseparated hA hE' hab hqp.1 ?_ ?_ uaq ubq uap ubp
      · clear * - hq ho hqb hab' hpq hp
        grind [Between]
      · clear * - ho hqb
        grind [Between]
  have hgk : s(g • x, g • y) ≠ s(k • x, k • y) := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨e, -⟩ | ⟨e1, e2⟩
    · exact hne (hA.eq_of_smul_eq hg hk hx e)
    · have e3 : (k⁻¹ * g) • x = y := by rw [mul_smul, e1, inv_smul_smul]
      have e4 : (k⁻¹ * g) • y = x := by rw [mul_smul, e2, inv_smul_smul]
      have h2 := hA.eq_one_of_pow_eq_one _ (H.mul_mem (H.inv_mem hk) hg) 2 two_ne_zero
        (hA.eq_one_of_smul_eq _ (H.pow_mem (H.mul_mem (H.inv_mem hk) hg) 2) x hx
          (by rw [pow_two, mul_smul, e3, e4]))
      exact hne (inv_mul_eq_one.mp h2).symm
  have key : R (g • x, g • y) (k • x, k • y) ∨ R (g • x, g • y) (k • y, k • x) ∨
      R (g • y, g • x) (k • x, k • y) ∨ R (g • y, g • x) (k • y, k • x) := by
    have hnl := hE'.not_linked (hcor hg).1.1 (hcor hk).1.1
    have hgne := hE'.ne _ _ (hcor hg).1.1
    have hkne := hE'.ne _ _ (hcor hk).1.1
    obtain ⟨a, b, p, q, hab, hpq, k1, k2, k3⟩ :
        ∃ a b p q, ((a = g • x ∧ b = g • y) ∨ (a = g • y ∧ b = g • x)) ∧
          ((p = k • x ∧ q = k • y) ∨ (p = k • y ∧ q = k • x)) ∧
          (p = a ∨ p = b ∨ Between a p b) ∧ (q = a ∨ q = b ∨ Between a q b) ∧
          (p = a ∨ q = b ∨ Between a p q) := by
      clear * - hnl hgne hkne
      grind (splits := 40) [Linked, Between]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (main _ _ _ _ (hcor hg).1 (hcor hk).2
        (by rwa [Sym2.eq_swap (a := k • y)]) k1 k2 k3 h₂ h₄ h₁ h₃))
    · exact Or.inl (main _ _ _ _ (hcor hg).1 (hcor hk).1 hgk k1 k2 k3 h₁ h₃ h₂ h₄)
    · exact Or.inr (Or.inr (Or.inr (main _ _ _ _ (hcor hg).2 (hcor hk).2
        (by rwa [Sym2.eq_swap, Sym2.eq_swap (a := k • y)]) k1 k2 k3 h₄ h₂ h₃ h₁)))
    · exact Or.inr (Or.inr (Or.inl (main _ _ _ _ (hcor hg).2 (hcor hk).1
        (by rwa [Sym2.eq_swap]) k1 k2 k3 h₃ h₁ h₄ h₂)))
  have hback : ∀ {c d : P × P} (m : π), m ∈ H → R c d →
      R (m • c.1, m • c.2) (m • d.1, m • d.2) := fun m hm h => by
    induction h with
    | refl => exact .refl
    | tail _ ht ih => exact ih.tail (ht.smul hA hE'.toIsSystem hm)
  have hsame : ∀ u v : P, u ∈ Q → IsCorner Q E' (u, v) →
      R (g • u, g • v) (k • u, k • v) → False := by
    intro u v hu huv h
    have hm : g⁻¹ * k ∈ H := H.mul_mem (H.inv_mem hg) hk
    have h' : R (u, v) ((g⁻¹ * k) • u, (g⁻¹ * k) • v) := by
      simpa [mul_smul] using hback g⁻¹ (H.inv_mem hg) h
    refine hne (inv_mul_eq_one.mp (hA.eq_one_of_mapsTo
      ((hE'.finite_cycle huv).image Prod.fst) hm ⟨(u, v), .refl, rfl⟩ hu ?_))
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, h'.trans (hback _ hm hd), rfl⟩
  rcases key with h | h | h | h
  · exact hsame x y hx hxy h
  · exact hsides (g⁻¹ * k) (H.mul_mem (H.inv_mem hg) hk)
      (by simpa [mul_smul] using hback g⁻¹ (H.inv_mem hg) h)
  · exact hsides (k⁻¹ * g) (H.mul_mem (H.inv_mem hk) hg)
      (by simpa [mul_smul] using hback k⁻¹ (H.inv_mem hk) (hRsymm h))
  · exact hsame y x hy hyx h

/-- With different faces at their sides, the ends of two translates of an arc are separated. -/
theorem not_unseparated_pairs (hA : IsActing H Q) (hx : x ∈ Q) (hy : y ∈ Q)
    (hE' : IsPolygonal H Q (Chord.insertChord H E s(x, y)))
    (hxy : IsCorner Q (Chord.insertChord H E s(x, y)) (x, y))
    (hyx : IsCorner Q (Chord.insertChord H E s(x, y)) (y, x))
    (hsides : ∀ g ∈ H, ¬Relation.ReflTransGen (Turn (Chord.insertChord H E s(x, y))) (x, y)
      (g • y, g • x))
    {g k : π} (hg : g ∈ H) (hk : k ∈ H) (hne : g ≠ k)
    (h₁ : Unseparated E (g • x) (k • x)) (h₂ : Unseparated E (g • x) (k • y))
    (h₃ : Unseparated E (g • y) (k • x)) (h₄ : Unseparated E (g • y) (k • y)) : False := by
  let N : π → Set (Sym2 P) := fun k =>
    {c ∈ Chord.insertChord H E s(x, y) | Crosses c s(g • x, k • x) ∨ Crosses c s(g • x, k • y) ∨
      Crosses c s(g • y, k • x) ∨ Crosses c s(g • y, k • y)}
  obtain ⟨n, hn⟩ : ∃ n, (N k).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    subst hn
    by_cases hN : (N k).Nonempty
    · obtain ⟨c, hc, hcr⟩ := hN
      rcases hc with hcE | ⟨m, hm, rfl⟩
      · rcases hcr with h | h | h | h
        exacts [h₁ c hcE h, h₂ c hcE h, h₃ c hcE h, h₄ c hcE h]
      simp only [translate_mk, crosses_mk] at hcr
      have hc' : s(m • x, m • y) ∈ Chord.insertChord H E s(x, y) := Or.inr ⟨m, hm, rfl⟩
      have hk' : s(k • x, k • y) ∈ Chord.insertChord H E s(x, y) := Or.inr ⟨k, hk, rfl⟩
      have hg' : s(g • x, g • y) ∈ Chord.insertChord H E s(x, y) := Or.inr ⟨g, hg, rfl⟩
      have hnl1 := hE'.not_linked hc' hg'
      have hnl2 := hE'.not_linked hc' hk'
      have hgm : g ≠ m := by
        rintro rfl
        clear * - hcr
        grind [Linked, Between]
      have hsub : N m ⊆ N k := by
        rintro d ⟨hd, h⟩
        refine ⟨hd, ?_⟩
        induction d using Sym2.ind with
        | h r s =>
          have hn0 := hE'.not_linked hd hc'
          simp only [crosses_mk] at h ⊢
          exact linked_of_middle hcr hnl1 hn0 h
      have hfin : (N k).Finite :=
        ((((hE'.finite_crosses _ (hA.smul_mem g hg x hx) _ (hA.smul_mem k hk x hx)).union
          (hE'.finite_crosses _ (hA.smul_mem g hg x hx) _ (hA.smul_mem k hk y hy))).union
          (hE'.finite_crosses _ (hA.smul_mem g hg y hy) _ (hA.smul_mem k hk x hx))).union
          (hE'.finite_crosses _ (hA.smul_mem g hg y hy) _ (hA.smul_mem k hk y hy))).subset
          fun c ⟨hc, h⟩ => by rcases h with h | h | h | h <;> simp [hc, h]
      have hlt : (N m).ncard < (N k).ncard := by
        refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨hsub, s(m • x, m • y),
          ⟨hc', by simpa [crosses_mk] using hcr⟩, ?_⟩) hfin
        rintro ⟨-, h⟩
        simp only [crosses_mk] at h
        clear * - h
        grind [Linked, Between]
      have hM : ∀ d₁ d₂, s(d₁, d₂) ∈ E →
          ¬(Linked d₁ d₂ (g • x) (m • x) ∨ Linked d₁ d₂ (g • x) (m • y) ∨
            Linked d₁ d₂ (g • y) (m • x) ∨ Linked d₁ d₂ (g • y) (m • y)) := fun d₁ d₂ hd h => by
        rcases linked_of_middle hcr hnl1 (hE'.not_linked (subset_insertChord _ hd) hc') h with
          k | k | k | k
        exacts [h₁.not_linked hd k, h₂.not_linked hd k, h₃.not_linked hd k, h₄.not_linked hd k]
      refine ih _ hlt hm hgm ?_ ?_ ?_ ?_ rfl <;> intro d hd hdc <;> induction d using Sym2.ind with
      | h r s =>
        rw [crosses_mk] at hdc
        exact hM r s hd (by simp [hdc])
    · rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hN
      exact not_unseparated_translates hA hE' hx hy hxy hyx hsides hg hk hne
        (fun c hc h => hN c ⟨hc, Or.inl h⟩) (fun c hc h => hN c ⟨hc, Or.inr (Or.inl h)⟩)
        (fun c hc h => hN c ⟨hc, Or.inr (Or.inr (Or.inl h))⟩)
        (fun c hc h => hN c ⟨hc, Or.inr (Or.inr (Or.inr h))⟩)

/-- An arc between two different faces may be removed from a polygonal system. -/
theorem IsPolygonal.of_insertChord (hA : IsActing H Q) (hE : IsSystem H Q E) (hx : x ∈ Q)
    (hy : y ∈ Q) (hes : IsEssential Q s(x, y))
    (hE' : IsPolygonal H Q (Chord.insertChord H E s(x, y)))
    (hsides : ∀ g ∈ H, ¬Relation.ReflTransGen (Turn (Chord.insertChord H E s(x, y))) (x, y)
      (g • y, g • x)) :
    IsPolygonal H Q E := by
  have hxy' : s(x, y) ∈ Chord.insertChord H E s(x, y) := mem_insertChord_self _
  have hcor : ∀ u v : P, s(u, v) = s(x, y) →
      IsCorner Q (Chord.insertChord H E s(x, y)) (u, v) := fun u v e => by
    refine ⟨e ▸ hxy', fun h => ?_⟩
    obtain ⟨z, hz, hb⟩ := hes u v e.symm
    exact h.2.2.2 z hz hb
  have hno := fun {g k : π} => not_unseparated_pairs (g := g) (k := k) hA hx hy hE'
    (hcor x y rfl) (hcor y x Sym2.eq_swap) hsides
  have hbd : ∀ u v, IsNext Q u v → s(u, v) ∈ Chord.insertChord H E s(x, y) → s(u, v) ∈ E := by
    rintro u v huv (h | ⟨g, hg, e⟩)
    · exact h
    · rw [translate_mk] at e
      obtain ⟨z, hz, hb⟩ := hes.smul hA hx hy hg u v e
      exact absurd hb (huv.2.2.2 z hz)
  refine { hE with
    exists_next := fun u hu z hz hne => ?_
    exists_prev := fun u hu z hz hne => ?_
    finite_crosses := fun u hu v hv => (hE'.finite_crosses u hu v hv).subset
      fun c hc => ⟨subset_insertChord _ hc.1, hc.2⟩
    finite_face := fun _ _ => finite_face_of_finite_unseparated hE fun u hu => ?_ }
  · obtain ⟨v, hv, hm⟩ := hE'.exists_next u hu z hz hne
    exact ⟨v, hv, hbd u v hv hm⟩
  · obtain ⟨v, hv, hm⟩ := hE'.exists_prev u hu z hz hne
    exact ⟨v, hv, hbd v u hv hm⟩
  have hW := hE'.finite_unseparated hA hu
  refine (hW.union (hW.biUnion fun w _ => ((hE'.finite_setOf_mem hA w).biUnion fun w' hw' =>
    (hE'.finite_unseparated hA (hE'.mem_right hw'))))).subset fun z hz => ?_
  obtain ⟨hzQ, huz⟩ := hz
  by_cases h' : Unseparated (Chord.insertChord H E s(x, y)) u z
  · exact Or.inl ⟨hzQ, h'⟩
  simp only [Unseparated, not_forall, not_not] at h'
  obtain ⟨c, hc, hcr⟩ := h'
  obtain hcE | ⟨g, hg, rfl⟩ := hc
  · exact absurd hcr (huz c hcE)
  have hg' : s(g • x, g • y) ∈ Chord.insertChord H E s(x, y) := Or.inr ⟨g, hg, rfl⟩
  simp only [translate_mk] at hcr
  rw [crosses_mk] at hcr
  have hone : ∀ d ∈ Chord.insertChord H E s(x, y), Crosses d s(u, z) → d = s(g • x, g • y) := by
    rintro d hd hdr
    obtain hdE | ⟨k, hk, rfl⟩ := hd
    · exact absurd hdr (huz d hdE)
    have hk' : s(k • x, k • y) ∈ Chord.insertChord H E s(x, y) := Or.inr ⟨k, hk, rfl⟩
    rw [translate_mk, crosses_mk] at hdr
    by_contra hne
    refine hno hg hk (fun e => hne (by rw [e]; rfl)) ?_ ?_ ?_ ?_ <;>
      intro e he hcre <;> induction e using Sym2.ind with
      | h r s =>
        have e0 := hE'.not_linked (subset_insertChord _ he) hg'
        have e1 := hE'.not_linked (subset_insertChord _ he) hk'
        have e2 := huz.not_linked he
        rw [crosses_mk] at hcre
        first
          | exact e2 (linked_of_two hcr hdr e0 e1 hcre)
          | exact e2 (linked_of_two (linked_swap_left.mpr hcr) hdr (mt linked_swap_right.mp e0)
              e1 hcre)
          | exact e2 (linked_of_two hcr (linked_swap_left.mpr hdr) e0
              (mt linked_swap_right.mp e1) hcre)
          | exact e2 (linked_of_two (linked_swap_left.mpr hcr) (linked_swap_left.mpr hdr)
              (mt linked_swap_right.mp e0) (mt linked_swap_right.mp e1) hcre)
  have hsep : ∀ r s, s(r, s) ∈ Chord.insertChord H E s(x, y) →
      ¬Linked r s u (g • x) ∧ ¬Linked r s z (g • y) := fun r s hd => by
    have h1 := hE'.not_linked hd hg'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hone _ hd (crosses_mk.mpr (linked_of_nested hcr h1 (Or.inl h)))
      rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (clear * - h; grind [Linked, Between])
    · have := hone _ hd (crosses_mk.mpr (linked_swap_right.mp
        (linked_of_nested (linked_swap_right.mp hcr) h1 (Or.inr h))))
      rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (clear * - h; grind [Linked, Between])
  refine Or.inr (Set.mem_biUnion (x := g • x) ⟨hA.smul_mem g hg x hx, fun d hd hdr => ?_⟩
    (Set.mem_biUnion (x := g • y) hg' ⟨hzQ, fun d hd hdr => ?_⟩)) <;>
    induction d using Sym2.ind with
    | h r s =>
      rw [crosses_mk] at hdr
      first
        | exact (hsep r s hd).1 hdr
        | exact (hsep r s hd).2 (linked_swap_right.mp hdr)

end StableMappingClass.Chord
