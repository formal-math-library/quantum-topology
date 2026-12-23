/-
Systems of loops at one marked point, with the data of the surgery flow.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.Surgery
import Canon.Lemmas.StableMappingClass.Chord.Crossing
import Mathlib.Order.Lattice.Nat

/-!
# Loops at one marked point

The lifts of one marked point form one orbit `O` of the group.  An arc is the orbit of a chord; a
face is a finite set of arcs whose chords do not cross.  For a fixed loop `ab` we define the weight
of an arc, its number of crossings with `ab`, and show that every face with crossings has a
distinguished arc, the nearest to `a`, and a surgered one of smaller weight that may be added.

## Main definitions

* `chordOrbit`, `IsSimple`, `loopFaces`: arcs and their complex.
* `weight`, `IsSurgery`: the data of the flow.

## Main results

* `exists_isSurgery`, `IsSurgery.unique`, `IsSurgery.insert_surgered`, `IsSurgery.subset`,
  `IsSurgery.weight_lt`: what the flow needs.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P}

/-- The translates of a chord: an arc. -/
def chordOrbit (H : Subgroup π) (c : Sym2 P) : Set (Sym2 P) :=
  {d | ∃ g ∈ H, translate g c = d}

/-- A chord is simple when it crosses none of its translates. -/
def IsSimple (H : Subgroup π) (c : Sym2 P) : Prop :=
  ∀ g ∈ H, ¬Crosses c (translate g c)

/-- The finite sets of arcs, with representatives in `Ok`, whose chords do not cross. -/
def loopFaces (H : Subgroup π) (Ok : Set (Sym2 P)) : Set (Finset (Set (Sym2 P))) :=
  {s | (∀ A ∈ s, ∃ c ∈ Ok, A = chordOrbit H c) ∧
    ∀ A ∈ s, ∀ B ∈ s, ∀ c ∈ A, ∀ d ∈ B, ¬Crosses c d}

/-- The chords of a finite set of arcs. -/
def chordUnion (s : Finset (Set (Sym2 P))) : Set (Sym2 P) :=
  {c | ∃ A ∈ s, c ∈ A}

/-- The hypotheses on the loops at the point `o`: their ends are lifts of `o`, they are simple,
every simple chord between lifts with lifts on both sides is one, and crossings are finite. -/
structure IsLoopFamily (H : Subgroup π) (Q : Set P) (o : P) (Ok : Set (Sym2 P)) : Prop
    extends IsActing H Q where
  /-- The marked point is a point. -/
  base_mem : o ∈ Q
  /-- The ends of a loop are lifts of the point. -/
  exists_eq : ∀ p q, s(p, q) ∈ Ok → ∃ g ∈ H, g • o = p
  /-- The ends of a loop differ. -/
  ne : ∀ p q, s(p, q) ∈ Ok → p ≠ q
  /-- Loops are simple. -/
  isSimple : ∀ c ∈ Ok, IsSimple H c
  /-- Every essential simple chord between lifts is a loop. -/
  mem_of_isSimple : ∀ g ∈ H, ∀ k ∈ H, g • o ≠ k • o → IsSimple H s(g • o, k • o) →
    (∃ l ∈ H, Between (g • o) (l • o) (k • o)) → (∃ l ∈ H, Between (k • o) (l • o) (g • o)) →
    s(g • o, k • o) ∈ Ok
  /-- Finitely many translates of a loop cross another. -/
  finite_linked : ∀ p q r s, s(p, q) ∈ Ok → s(r, s) ∈ Ok →
    {g : π | g ∈ H ∧ Linked p q (g • r) (g • s)}.Finite

/-- The number of translates of an arc that cross `ab`, counted by group elements. -/
noncomputable def weight (H : Subgroup π) (a b : P) (A : Set (Sym2 P)) : ℕ :=
  sInf {n | ∃ x y, A = chordOrbit H s(x, y) ∧ n = (crossers H a b x y).ncard}

/-- `v` is the arc of `σ` nearest to `a` along `ab` and `u` the arc by which it is surgered: the
one ending at the side of `a` where a lift of the point is cut off, the first one if both do. -/
def IsSurgery (H : Subgroup π) (o a b : P) (σ : Finset (Set (Sym2 P)))
    (v u : Set (Sym2 P)) : Prop :=
  ∃ x y, IsNearest (chordUnion σ) a b x y ∧ Between a x b ∧ v = chordOrbit H s(x, y) ∧
    ((∃ l ∈ H, Between a (l • o) x) ∧ u = chordOrbit H s(x, a) ∨
      (¬∃ l ∈ H, Between a (l • o) x) ∧ u = chordOrbit H s(y, a))

section Orbits

omit [LinearOrder P]

/-- A chord belongs to its orbit. -/
theorem self_mem_chordOrbit (c : Sym2 P) : c ∈ chordOrbit H c :=
  ⟨1, H.one_mem, translate_one c⟩

/-- Orbits are invariant. -/
theorem translate_mem_chordOrbit {c d : Sym2 P} (h : d ∈ chordOrbit H c) {g : π} (hg : g ∈ H) :
    translate g d ∈ chordOrbit H c := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨g * k, H.mul_mem hg hk, translate_mul g k c⟩

/-- An orbit is that of any of its chords. -/
theorem chordOrbit_eq_of_mem {c d : Sym2 P} (h : d ∈ chordOrbit H c) :
    chordOrbit H d = chordOrbit H c := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact translate_mem_chordOrbit h hg
  · obtain ⟨k, hk, rfl⟩ := h
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g * k⁻¹, H.mul_mem hg (H.inv_mem hk), by rw [translate_mul, translate_inv_translate]⟩

end Orbits

/-- Subsets of faces are faces. -/
theorem isLowerSet_loopFaces (H : Subgroup π) (Ok : Set (Sym2 P)) :
    IsLowerSet (loopFaces H Ok) :=
  fun _ _ hst h => ⟨fun A hA => h.1 A (hst hA), fun A hA B hB => h.2 A (hst hA) B (hst hB)⟩

variable {o a b : P} {Ok : Set (Sym2 P)} (hO : IsLoopFamily H Q o Ok)

namespace IsLoopFamily

include hO

/-- The ends of a loop are points. -/
theorem left_mem {p q : P} (h : s(p, q) ∈ Ok) : p ∈ Q := by
  obtain ⟨g, hg, rfl⟩ := hO.exists_eq p q h
  exact hO.smul_mem g hg o hO.base_mem

/-- The ends of a loop are points. -/
theorem right_mem {p q : P} (h : s(p, q) ∈ Ok) : q ∈ Q :=
  hO.left_mem (q := p) (Sym2.eq_swap ▸ h)

/-- A fixed loop crosses none of its translates. -/
theorem not_linked_smul {p q : P} (h : s(p, q) ∈ Ok) :
    ∀ g ∈ H, ¬Linked p q (g • p) (g • q) := fun g hg hl =>
  hO.isSimple _ h g hg (crosses_mk.mpr hl)

/-- The ends of a chord of a face are lifts of the point. -/
theorem exists_eq_of_mem_chordUnion {σ : Finset (Set (Sym2 P))} (hσ : σ ∈ loopFaces H Ok)
    {p q : P} (h : s(p, q) ∈ chordUnion σ) :
    ∃ g ∈ H, g • o = p := by
  obtain ⟨A, hA, hpA⟩ := h
  obtain ⟨c, hc, rfl⟩ := hσ.1 A hA
  obtain ⟨g, hg, hgc⟩ := hpA
  induction c using Sym2.ind with
  | h r t =>
    rcases Sym2.eq_iff.mp hgc with ⟨e, -⟩ | ⟨-, e⟩
    · obtain ⟨k, hk, rfl⟩ := hO.exists_eq r t hc
      exact ⟨g * k, H.mul_mem hg hk, by rw [mul_smul]; exact e⟩
    · obtain ⟨k, hk, rfl⟩ := hO.exists_eq t r (Sym2.eq_swap ▸ hc)
      exact ⟨g * k, H.mul_mem hg hk, by rw [mul_smul]; exact e⟩

/-- The chords of a face form a system. -/
theorem isSystem_chordUnion {σ : Finset (Set (Sym2 P))} (hσ : σ ∈ loopFaces H Ok) :
    IsSystem H Q (chordUnion σ) where
  mem p q h := by
    obtain ⟨g, hg, rfl⟩ := hO.exists_eq_of_mem_chordUnion hσ h
    exact hO.smul_mem g hg o hO.base_mem
  ne p q h e := by
    obtain ⟨A, hA, hpA⟩ := h
    obtain ⟨c, hc, rfl⟩ := hσ.1 A hA
    obtain ⟨g, hg, hgc⟩ := hpA
    induction c using Sym2.ind with
    | h r t =>
      subst e
      refine hO.ne r t hc ?_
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

omit hO in
/-- The arc of a chord of a face belongs to it. -/
theorem chordOrbit_mem {σ : Finset (Set (Sym2 P))} (hσ : σ ∈ loopFaces H Ok) {c : Sym2 P}
    (h : c ∈ chordUnion σ) : chordOrbit H c ∈ σ := by
  obtain ⟨A, hA, hc⟩ := h
  obtain ⟨e, -, rfl⟩ := hσ.1 A hA
  rwa [chordOrbit_eq_of_mem hc]

/-- Finitely many chords of a face cross the fixed loop. -/
theorem finite_crosses (hab : s(a, b) ∈ Ok) {σ : Finset (Set (Sym2 P))}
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
      exact (hO.finite_linked a b p q hab hok).subset fun g ⟨hg, hl⟩ =>
        ⟨hg, linked_comm.mp (crosses_mk.mp hl)⟩
  · rw [show A = chordOrbit H (r ⟨A, hA⟩) from hrA ⟨A, hA⟩] at hc
    obtain ⟨g, hg, rfl⟩ := hc
    exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, g, ⟨hg, hcr⟩, rfl⟩

omit hO in
/-- The weight of the arc of a chord is its number of crossers. -/
theorem weight_chordOrbit {x y : P} :
    weight H a b (chordOrbit H s(x, y)) = (crossers H a b x y).ncard := by
  have key : ∀ p q, chordOrbit H s(x, y) = chordOrbit H s(p, q) →
      (crossers H a b p q).ncard = (crossers H a b x y).ncard := by
    intro p q hc
    obtain ⟨k, hk, hkc⟩ : s(x, y) ∈ chordOrbit H s(p, q) := hc ▸ self_mem_chordOrbit _
    refine (Set.ncard_congr (fun g _ => g * k⁻¹) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_)
    · rintro g ⟨hg, hl⟩
      refine ⟨H.mul_mem hg (H.inv_mem hk), ?_⟩
      rcases Sym2.eq_iff.mp hkc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simp only [← e1, ← e2, mul_smul, inv_smul_smul] at hl ⊢
      · exact hl
      · exact linked_swap_right.mpr hl
    · rintro g ⟨hg, hl⟩
      refine ⟨g * k, ⟨H.mul_mem hg hk, ?_⟩, mul_inv_cancel_right g k⟩
      rcases Sym2.eq_iff.mp hkc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simp only [← e1, ← e2] at hl <;> simp only [mul_smul]
      · exact hl
      · exact linked_swap_right.mpr hl
  have hset : {n | ∃ p q, chordOrbit H s(x, y) = chordOrbit H s(p, q) ∧
      n = (crossers H a b p q).ncard} = {(crossers H a b x y).ncard} :=
    Set.ext fun n => ⟨fun ⟨p, q, h, e⟩ => e.trans (key p q h), fun e => ⟨x, y, rfl, e⟩⟩
  rw [weight, hset, csInf_singleton]

/-- A face with an arc of positive weight has a surgery. -/
theorem exists_isSurgery (hab : s(a, b) ∈ Ok) {σ : Finset (Set (Sym2 P))}
    (hσ : σ ∈ loopFaces H Ok) {A : Set (Sym2 P)} (hA : A ∈ σ) (hw : weight H a b A ≠ 0) :
    ∃ v u, IsSurgery H o a b σ v u := by
  obtain ⟨c, -, rfl⟩ := hσ.1 A hA
  induction c using Sym2.ind with
  | h p q =>
    rw [weight_chordOrbit] at hw
    obtain ⟨g, hg, hl⟩ := Set.nonempty_of_ncard_ne_zero hw
    obtain ⟨x, y, hn, hx⟩ := exists_isNearest (hO.isSystem_chordUnion hσ)
      (hO.finite_crosses hab hσ) (p := g • p) (q := g • q) ⟨_, hA, g, hg, rfl⟩ hl
    by_cases h : ∃ l ∈ H, Between a (l • o) x
    · exact ⟨_, _, x, y, hn, hx, rfl, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, _, x, y, hn, hx, rfl, .inr ⟨h, rfl⟩⟩

end IsLoopFamily

namespace IsSurgery

variable {σ τ : Finset (Set (Sym2 P))} {v u v' u' : Set (Sym2 P)}

/-- A surgery is unique. -/
theorem unique (h : IsSurgery H o a b σ v u) (h' : IsSurgery H o a b σ v' u') :
    v = v' ∧ u = u' := by
  obtain ⟨x, y, hn, hx, rfl, hu⟩ := h
  obtain ⟨x', y', hn', hx', rfl, hu'⟩ := h'
  have key : x = x' ∧ y = y' := by
    rcases Sym2.eq_iff.mp (hn.unique hn') with e | ⟨rfl, rfl⟩
    · exact e
    · have := hn.2.1
      grind [Between, Linked]
  obtain ⟨rfl, rfl⟩ := key
  refine ⟨rfl, ?_⟩
  rcases hu with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hu' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  exacts [rfl, absurd h1 h2, absurd h2 h1, rfl]

/-- The surgery of a face is that of every smaller face that still has the nearest arc. -/
theorem subset (h : IsSurgery H o a b σ v u) (hsub : τ ⊆ σ) (hv : v ∈ τ) :
    IsSurgery H o a b τ v u := by
  obtain ⟨x, y, hn, hx, rfl, hu⟩ := h
  exact ⟨x, y, hn.mono (fun c ⟨A, hA, hc⟩ => ⟨A, hsub hA, hc⟩) ⟨_, hv, self_mem_chordOrbit _⟩,
    hx, rfl, hu⟩

variable (hab : s(a, b) ∈ Ok) (hσ : σ ∈ loopFaces H Ok) (h : IsSurgery H o a b σ v u)

include hO hab hσ h

omit hO hab in
/-- The nearest arc belongs to the face. -/
theorem mem : v ∈ σ := by
  obtain ⟨x, y, hn, -, rfl, -⟩ := h
  exact IsLoopFamily.chordOrbit_mem hσ hn.1

/-- The surgered arc may be added, and has smaller weight. -/
theorem exists_chord : ∃ x y, IsNearest (chordUnion σ) a b x y ∧
    v = chordOrbit H s(x, y) ∧ u = chordOrbit H s(x, a) ∧ s(x, a) ∈ Ok := by
  obtain ⟨x, y, hn, hx, rfl, hu⟩ := h
  have hS := hO.isSystem_chordUnion hσ
  have ha := hO.left_mem hab
  have hb := hO.right_mem hab
  have hs := hO.not_linked_smul hab
  obtain ⟨ga, hga, hga'⟩ := hO.exists_eq a b hab
  obtain ⟨gb, hgb, hgb'⟩ := hO.exists_eq b a (Sym2.eq_swap ▸ hab)
  obtain ⟨gx, hgx, hgx'⟩ := hO.exists_eq_of_mem_chordUnion hσ hn.1
  obtain ⟨gy, hgy, hgy'⟩ := hO.exists_eq_of_mem_chordUnion hσ hn.symm.1
  have hl := hn.2.1
  have hxy := hn.1
  have mem : ∀ z gz, gz ∈ H → gz • o = z → z ≠ a →
      (∀ g ∈ H, ¬Linked z a (g • z) (g • a)) → (∃ l ∈ H, Between z (l • o) a) →
      (∃ l ∈ H, Between a (l • o) z) → s(z, a) ∈ Ok := by
    intro z gz hgz e hne hsim h1 h2
    subst e hga'
    refine hO.mem_of_isSimple gz hgz ga hga hne (fun g hg hc => hsim g hg ?_) h1 h2
    rwa [translate_mk, crosses_mk] at hc
  rcases hu with ⟨hz, rfl⟩ | ⟨hz, rfl⟩
  · refine ⟨x, y, hn, rfl, rfl, mem x gx hgx hgx' (by grind [Between])
      (fun g hg => hn.not_linked_translate hO.toIsActing hS ha hb hs hg)
      ⟨gb, hgb, by rw [hgb']; grind [Between, Linked]⟩ hz⟩
  · refine ⟨y, x, hn.symm, by rw [Sym2.eq_swap], rfl, mem y gy hgy hgy' (by grind [Between, Linked])
      (fun g hg => hn.symm.not_linked_translate hO.toIsActing hS ha hb hs hg) ?_
      ⟨gb, hgb, by rw [hgb']; grind [Between, Linked]⟩⟩
    by_contra hy
    -- translate the nearest chord by the element moving `a` to its neighbour `x`
    have hm : gx * ga⁻¹ ∈ H := H.mul_mem hgx (H.inv_mem hga)
    have hmx : (gx * ga⁻¹) • a = x := by
      rw [← hga', mul_smul, inv_smul_smul, hgx']
    have hxQ := hS.mem x y hn.1
    have hyQ := hS.mem_right hn.1
    have hv : s((gx * ga⁻¹) • x, (gx * ga⁻¹) • y) ∈ chordUnion σ :=
      hS.translate_mem _ hm _ hn.1
    have hun := hS.not_linked hn.1 hv
    have e1 := hO.between_smul _ hm a ha x hxQ b hb
    have e2 := hO.between_smul _ hm b hb y hyQ a ha
    rw [hmx] at e1 e2
    push Not at hy hz
    rw [mul_smul] at hmx
    -- no lift lies between `x` and its translate, nor between the translate of `y` and `x`
    have empty : ∀ l ∈ H, ¬Between x (l • o) ((gx * ga⁻¹) • x) ∧
        ¬Between ((gx * ga⁻¹) • y) (l • o) x := by
      intro l hlH
      have hz' := hz _ (H.mul_mem (H.inv_mem hm) hlH)
      have hy' := hy _ (H.mul_mem (H.inv_mem hm) hlH)
      have hlo := hO.smul_mem l hlH o hO.base_mem
      have hm' := H.inv_mem hm
      have em : (gx * ga⁻¹)⁻¹ • x = a := by
        rw [inv_smul_eq_iff, mul_smul, hmx]
      refine ⟨fun k => hz' ?_, fun k => hy' ?_⟩
      · have := hO.between_smul _ hm' _ hxQ _ hlo _ (hO.smul_mem _ hm x hxQ) k
        rw [inv_smul_smul, em] at this
        rwa [mul_smul]
      · have := hO.between_smul _ hm' _ (hO.smul_mem _ hm y hyQ) _ hlo _ hxQ k
        rw [inv_smul_smul, em] at this
        rwa [mul_smul]
    have ea := (empty ga hga).2
    have eb := (empty gb hgb).1
    have ey := (empty gy hgy).1
    rw [hga'] at ea
    rw [hgb'] at eb
    rw [hgy'] at ey
    have a1 := hy _ (H.mul_mem hm hgx)
    have a2 := hz _ (H.mul_mem hm hgx)
    have a3 := hy _ (H.mul_mem hm hgy)
    have a4 := hz _ (H.mul_mem hm hgy)
    have a5 := hy gx hgx
    rw [mul_smul, hgx'] at a1 a2
    rw [mul_smul, hgy'] at a3 a4
    rw [hgx'] at a5
    generalize (gx * ga⁻¹) • x = X, (gx * ga⁻¹) • y = Y, (gx * ga⁻¹) • b = B' at *
    have hd : X ≠ Y ∧ X ≠ x ∧ Y ≠ x := by grind [Between, Linked]
    have hY : Y = a := by grind [Between, Linked]
    subst hY
    have hX : Between x X y := by grind [Between, Linked]
    exact hun (.inl ⟨hX, by grind [Between, Linked]⟩)

/-- The surgered arc is lighter than the nearest one. -/
theorem weight_lt : weight H a b u < weight H a b v := by
  obtain ⟨x, y, hn, rfl, rfl, -⟩ := h.exists_chord hO hab hσ
  rw [IsLoopFamily.weight_chordOrbit, IsLoopFamily.weight_chordOrbit]
  refine Set.ncard_lt_ncard (hn.crossers_ssubset hO.toIsActing (hO.isSystem_chordUnion hσ)
    (hO.left_mem hab) (hO.right_mem hab) (hO.not_linked_smul hab)) ?_
  obtain ⟨A, hA, hc⟩ := hn.1
  obtain ⟨c, hok, rfl⟩ := hσ.1 A hA
  obtain ⟨k, hk, rfl⟩ : c ∈ chordOrbit H s(x, y) := by
    rw [chordOrbit_eq_of_mem hc]; exact self_mem_chordOrbit c
  refine ((hO.finite_linked a b (k • x) (k • y) hab hok).image (· * k)).subset
    fun g ⟨hg, hl⟩ => ?_
  refine ⟨g * k⁻¹, ⟨H.mul_mem hg (H.inv_mem hk), ?_⟩, inv_mul_cancel_right g k⟩
  simpa [mul_smul] using hl

/-- Adding the surgered arc gives a face. -/
theorem insert_mem [DecidableEq (Set (Sym2 P))] : insert u σ ∈ loopFaces H Ok := by
  obtain ⟨x, y, hn, -, rfl, hok⟩ := h.exists_chord hO hab hσ
  have hS := hO.isSystem_chordUnion hσ
  have ha := hO.left_mem hab
  have hb := hO.right_mem hab
  have hxQ := hS.mem x y hn.1
  have old : ∀ g ∈ H, ∀ d ∈ chordUnion σ, ¬Crosses (translate g s(x, a)) d := fun g hg d hd hc => by
    induction d using Sym2.ind with
    | h p q =>
      have hk := H.inv_mem hg
      refine hn.not_crosses_of_mem hS (hS.translate_mem _ hk _ hd) ?_
      rw [← translate_inv_translate g s(x, a)]
      exact (hO.toIsActing.crosses_translate_iff hk (hO.smul_mem g hg x hxQ)
        (hO.smul_mem g hg a ha) (hS.mem p q hd) (hS.mem_right hd)).mpr hc
  refine ⟨fun A hA => ?_, fun A hA B hB c hc d hd => ?_⟩
  · rcases Finset.mem_insert.mp hA with rfl | hA
    exacts [⟨_, hok, rfl⟩, hσ.1 A hA]
  rcases Finset.mem_insert.mp hA with rfl | hA <;> rcases Finset.mem_insert.mp hB with rfl | hB
  · obtain ⟨g, hg, rfl⟩ := hc
    obtain ⟨k, hk, rfl⟩ := hd
    rw [← mul_inv_cancel_left g k, translate_mul]
    have hgk := H.mul_mem (H.inv_mem hg) hk
    rw [translate_mk (g⁻¹ * k), hO.toIsActing.crosses_translate_iff hg hxQ ha
      (hO.smul_mem _ hgk x hxQ) (hO.smul_mem _ hgk a ha)]
    exact hO.isSimple _ hok _ hgk
  · obtain ⟨g, hg, rfl⟩ := hc
    exact old g hg d ⟨B, hB, hd⟩
  · obtain ⟨g, hg, rfl⟩ := hd
    rw [crosses_comm]
    exact old g hg c ⟨A, hA, hc⟩
  · exact hσ.2 A hA B hB c hc d hd

/-- Adding the surgered arc does not change the surgery. -/
theorem insert_surgered [DecidableEq (Set (Sym2 P))] : IsSurgery H o a b (insert u σ) v u := by
  obtain ⟨x, y, hn, hx, rfl, hu⟩ := id h
  refine ⟨x, y, ?_, hx, rfl, hu⟩
  have hS := hO.isSystem_chordUnion hσ
  have ha := hO.left_mem hab
  have hb := hO.right_mem hab
  have hs := hO.not_linked_smul hab
  have hE : chordUnion (insert u σ) = chordUnion σ ∪ u := by
    ext c
    simp only [chordUnion, Finset.mem_insert, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨A, rfl | hA, hc⟩
      exacts [.inr hc, .inl ⟨A, hA, hc⟩]
    · rintro (⟨A, hA, hc⟩ | hc)
      exacts [⟨A, .inr hA, hc⟩, ⟨u, .inl rfl, hc⟩]
  rw [hE]
  rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hn.union_orbit hO.toIsActing hS ha hb hs
  · exact (hn.symm.union_orbit hO.toIsActing hS ha hb hs).symm

end IsSurgery

end StableMappingClass.Chord
