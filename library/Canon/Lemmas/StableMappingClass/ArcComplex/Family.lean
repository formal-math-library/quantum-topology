/-
Acyclicity of arc complexes of chord families closed under surgery.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Flow
import Canon.Lemmas.StableMappingClass.ArcComplex.Loops

/-!
# Chord families closed under surgery

Fix a chord `ab` in a family of simple chords with finite crossings.  Suppose a rule singles out
one of the two ends `x` of the chord nearest to `a` along `ab`, and the chord `xa` is again in the
family.  Then the complex of systems in the family is acyclic: surgery is a flow towards the star
of the arc of `ab`.

## Main definitions

* `IsChordFamily`: the hypotheses on the family.

## Main results

* `IsChordFamily.acyclic`
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {Ok : Set (Sym2 P)}

/-- A family of simple chords between points of the surface, with finite crossings. -/
structure IsChordFamily (H : Subgroup π) (Q : Set P) (Ok : Set (Sym2 P)) : Prop
    extends IsActing H Q where
  /-- The ends of the chords are points. -/
  mem_left : ∀ p q, s(p, q) ∈ Ok → p ∈ Q
  /-- The ends of a chord differ. -/
  ne : ∀ p q, s(p, q) ∈ Ok → p ≠ q
  /-- The chords are simple. -/
  isSimple : ∀ c ∈ Ok, IsSimple H c
  /-- Finitely many translates of a chord cross another. -/
  finite_linked : ∀ p q r s, s(p, q) ∈ Ok → s(r, s) ∈ Ok →
    {g : π | g ∈ H ∧ Linked p q (g • r) (g • s)}.Finite

namespace IsChordFamily

variable (hF : IsChordFamily H Q Ok)

include hF

/-- The second ends of the chords are points. -/
theorem mem_right {p q : P} (h : s(p, q) ∈ Ok) : q ∈ Q :=
  hF.mem_left q p (Sym2.eq_swap ▸ h)

/-- A chord of the family crosses none of its translates. -/
theorem not_linked_smul {p q : P} (h : s(p, q) ∈ Ok) :
    ∀ g ∈ H, ¬Linked p q (g • p) (g • q) := fun g hg hl =>
  hF.isSimple _ h g hg (crosses_mk.mpr hl)

/-- The chords of a face form a system. -/
theorem isSystem_chordUnion {σ : Finset (Set (Sym2 P))} (hσ : σ ∈ loopFaces H Ok) :
    IsSystem H Q (chordUnion σ) where
  mem p q h := by
    obtain ⟨A, hA, hpA⟩ := h
    obtain ⟨c, hc, rfl⟩ := hσ.1 A hA
    obtain ⟨g, hg, hgc⟩ := hpA
    induction c using Sym2.ind with
    | h r t =>
      rcases Sym2.eq_iff.mp hgc with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [← e]
      · exact hF.smul_mem g hg r (hF.mem_left r t hc)
      · exact hF.smul_mem g hg t (hF.mem_right hc)
  ne p q h e := by
    obtain ⟨A, hA, hpA⟩ := h
    obtain ⟨c, hc, rfl⟩ := hσ.1 A hA
    obtain ⟨g, hg, hgc⟩ := hpA
    induction c using Sym2.ind with
    | h r t =>
      subst e
      refine hF.ne r t hc ?_
      rcases Sym2.eq_iff.mp hgc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simpa using congrArg (g⁻¹ • ·) (e1.trans e2.symm)
  not_crosses := fun c ⟨A, hA, hc⟩ d ⟨B, hB, hd⟩ => hσ.2 A hA B hB c hc d hd
  translate_mem g hg c := fun ⟨A, hA, hc⟩ => by
    obtain ⟨e, -, rfl⟩ := hσ.1 A hA
    exact ⟨_, hA, translate_mem_chordOrbit hc hg⟩
  finite_orbits := by
    classical
    choose r _ hr using fun A : σ => hσ.1 A A.2
    refine ⟨σ.attach.image r, fun c ⟨A, hA, hc⟩ => ?_⟩
    rw [show A = chordOrbit H (r ⟨A, hA⟩) from hr ⟨A, hA⟩] at hc
    obtain ⟨g, hg, hgc⟩ := hc
    exact ⟨g, hg, _, Finset.mem_image_of_mem r (Finset.mem_attach _ _), hgc⟩

/-- Finitely many chords of a face cross a fixed chord of the family. -/
theorem finite_crosses {a b : P} (hab : s(a, b) ∈ Ok) {σ : Finset (Set (Sym2 P))}
    (hσ : σ ∈ loopFaces H Ok) : {c ∈ chordUnion σ | Crosses c s(a, b)}.Finite := by
  classical
  choose r hr hrA using fun A : σ => hσ.1 A A.2
  refine (Set.finite_iUnion fun A : σ => ?_ :
    (⋃ A : σ, (fun g => translate g (r A)) ''
      {g | g ∈ H ∧ Crosses (translate g (r A)) s(a, b)}).Finite).subset
    fun c ⟨⟨A, hA, hc⟩, hcr⟩ => ?_
  · refine Set.Finite.image _ ?_
    have hok := hr A
    generalize r A = c at hok
    induction c using Sym2.ind with
    | h p q =>
      exact (hF.finite_linked a b p q hab hok).subset fun g ⟨hg, hl⟩ =>
        ⟨hg, linked_comm.mp (crosses_mk.mp hl)⟩
  · rw [show A = chordOrbit H (r ⟨A, hA⟩) from hrA ⟨A, hA⟩] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, g, ⟨hg, hcr⟩, rfl⟩

/-- A new arc that crosses neither itself nor a face may be added to it. -/
theorem insert_mem [DecidableEq (Set (Sym2 P))] {σ : Finset (Set (Sym2 P))}
    (hσ : σ ∈ loopFaces H Ok) {p q : P} (hpq : s(p, q) ∈ Ok)
    (hold : ∀ d ∈ chordUnion σ, ¬Crosses s(p, q) d) :
    insert (chordOrbit H s(p, q)) σ ∈ loopFaces H Ok := by
  have hS := hF.isSystem_chordUnion hσ
  have hp := hF.mem_left p q hpq
  have hq := hF.mem_right hpq
  have old : ∀ g ∈ H, ∀ d ∈ chordUnion σ, ¬Crosses (translate g s(p, q)) d := fun g hg d hd hc => by
    induction d using Sym2.ind with
    | h r t =>
      have hk := H.inv_mem hg
      refine hold _ (hS.translate_mem _ hk _ hd) ?_
      rw [← translate_inv_translate g s(p, q)]
      exact (hF.toIsActing.crosses_translate_iff hk (hF.smul_mem g hg p hp)
        (hF.smul_mem g hg q hq) (hS.mem r t hd) (hS.mem_right hd)).mpr hc
  refine ⟨fun A hA => ?_, fun A hA B hB c hc d hd => ?_⟩
  · rcases Finset.mem_insert.mp hA with rfl | hA
    exacts [⟨_, hpq, rfl⟩, hσ.1 A hA]
  rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
  · obtain ⟨g, hg, rfl⟩ := hc
    obtain ⟨k, hk, rfl⟩ := hd
    rw [← mul_inv_cancel_left g k, translate_mul]
    have hgk := H.mul_mem (H.inv_mem hg) hk
    rw [translate_mk (g⁻¹ * k), hF.toIsActing.crosses_translate_iff hg hp hq
      (hF.smul_mem _ hgk p hp) (hF.smul_mem _ hgk q hq)]
    exact hF.isSimple _ hpq _ hgk
  · obtain ⟨g, hg, rfl⟩ := hc
    exact old g hg d ⟨B, hB, hd⟩
  · obtain ⟨g, hg, rfl⟩ := hd
    rw [crosses_comm]
    exact old g hg c ⟨A, hA, hc⟩
  · exact hσ.2 A hA B hB c hc d hd

/-- If `Good` singles out one end of every nearest chord, and the surgered chord at that end is
in the family, then the complex of systems in the family is acyclic in all degrees. -/
theorem acyclic [DecidableEq (Set (Sym2 P))] {a b : P} (hab : s(a, b) ∈ Ok) (Good : P → P → Prop)
    (good_iff : ∀ σ ∈ loopFaces H Ok, ∀ x y, IsNearest (chordUnion σ) a b x y →
      (Good x y ↔ ¬Good y x))
    (good_mem : ∀ σ ∈ loopFaces H Ok, ∀ x y, IsNearest (chordUnion σ) a b x y → Good x y →
      s(x, a) ∈ Ok)
    (m : ℕ) : StableMappingClass.Acyclic (loopFaces H Ok) m := by
  have ha := hF.mem_left a b hab
  have hb := hF.mem_right hab
  have hs := hF.not_linked_smul hab
  let S : Finset (Set (Sym2 P)) → Set (Sym2 P) → Set (Sym2 P) → Prop := fun σ v u =>
    σ ∈ loopFaces H Ok ∧ ∃ x y, IsNearest (chordUnion σ) a b x y ∧ Good x y ∧
      v = chordOrbit H s(x, y) ∧ u = chordOrbit H s(x, a)
  have hins : ∀ σ v u, S σ v u → insert u σ ∈ loopFaces H Ok := by
    rintro σ _ _ ⟨hσ, x, y, hn, hg, -, rfl⟩
    exact hF.insert_mem hσ (good_mem σ hσ x y hn hg)
      fun d hd => hn.not_crosses_of_mem (hF.isSystem_chordUnion hσ) hd
  refine Acyclic.of_flow (isLowerSet_loopFaces H Ok) (weight H a b) S ?_ ?_ ?_ ?_ ?_
    (a := chordOrbit H s(a, b)) (fun σ hσ hz => ?_) m
  · intro σ hσ A hA hw
    obtain ⟨c, hc, rfl⟩ := hσ.1 A hA
    induction c using Sym2.ind with
    | h p q =>
      rw [IsLoopFamily.weight_chordOrbit] at hw
      obtain ⟨g, hg, hl⟩ := Set.nonempty_of_ncard_ne_zero hw
      obtain ⟨x, y, hn, -⟩ := exists_isNearest (hF.isSystem_chordUnion hσ)
        (hF.finite_crosses hab hσ) (p := g • p) (q := g • q) ⟨_, hA, g, hg, rfl⟩ hl
      by_cases hgood : Good x y
      · exact ⟨_, _, hσ, x, y, hn, hgood, rfl, rfl⟩
      · exact ⟨_, _, hσ, y, x, hn.symm,
          not_not.mp (mt (good_iff σ hσ x y hn).mpr hgood), rfl, rfl⟩
  · rintro σ - v u v' u' ⟨hσ, x, y, hn, hg, rfl, rfl⟩ ⟨-, x', y', hn', hg', rfl, rfl⟩
    rcases Sym2.eq_iff.mp (hn.unique hn') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hg' ((good_iff σ hσ x y hn).mp hg)
  · intro σ hσ v u h
    refine ⟨?_, ?_, hins σ v u h⟩ <;> obtain ⟨-, x, y, hn, -, rfl, rfl⟩ := h
    · exact IsLoopFamily.chordOrbit_mem hσ hn.1
    rw [IsLoopFamily.weight_chordOrbit, IsLoopFamily.weight_chordOrbit]
    refine Set.ncard_lt_ncard (hn.crossers_ssubset hF.toIsActing (hF.isSystem_chordUnion hσ)
      ha hb hs) ?_
    obtain ⟨A, hA, hc⟩ := hn.1
    obtain ⟨c, hok, rfl⟩ := hσ.1 A hA
    obtain ⟨k, hk, rfl⟩ : c ∈ chordOrbit H s(x, y) := by
      rw [chordOrbit_eq_of_mem hc]; exact self_mem_chordOrbit c
    refine ((hF.finite_linked a b (k • x) (k • y) hab hok).image (· * k)).subset
      fun g ⟨hg, hl⟩ => ?_
    refine ⟨g * k⁻¹, ⟨H.mul_mem hg (H.inv_mem hk), ?_⟩, inv_mul_cancel_right g k⟩
    simpa [mul_smul] using hl
  · intro σ _ v u h
    refine ⟨hins σ v u h, ?_⟩
    obtain ⟨hσ, x, y, hn, hg, rfl, rfl⟩ := h
    refine ⟨x, y, ?_, hg, rfl, rfl⟩
    have he : chordUnion (insert (chordOrbit H s(x, a)) σ) =
        chordUnion σ ∪ chordOrbit H s(x, a) := by
      ext c
      simp only [chordUnion, Finset.mem_insert, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨A, rfl | hA, hc⟩
        exacts [.inr hc, .inl ⟨A, hA, hc⟩]
      · rintro (⟨A, hA, hc⟩ | hc)
        exacts [⟨A, .inr hA, hc⟩, ⟨_, .inl rfl, hc⟩]
    rw [he]
    exact hn.union_orbit hF.toIsActing (hF.isSystem_chordUnion hσ) ha hb hs
  · rintro σ hσ τ _ _ ⟨-, x, y, hn, hg, rfl, rfl⟩ hsub hv
    exact ⟨isLowerSet_loopFaces H Ok hsub hσ, x, y,
      hn.mono (fun c ⟨A, hA, hc⟩ => ⟨A, hsub hA, hc⟩) ⟨_, hv, self_mem_chordOrbit _⟩,
      hg, rfl, rfl⟩
  refine hF.insert_mem hσ hab fun d hd hcr => ?_
  obtain ⟨A, hA, hdA⟩ := hd
  obtain ⟨e, he, rfl⟩ := hσ.1 A hA
  obtain ⟨k, hk, rfl⟩ := hdA
  induction e using Sym2.ind with
  | h p q =>
    have h0 := hz _ hA
    rw [IsLoopFamily.weight_chordOrbit, crossers,
      Set.ncard_eq_zero (hF.finite_linked a b p q hab he)] at h0
    exact Set.eq_empty_iff_forall_notMem.mp h0 k ⟨hk, crosses_mk.mp hcr⟩

end IsChordFamily

end StableMappingClass.Chord
