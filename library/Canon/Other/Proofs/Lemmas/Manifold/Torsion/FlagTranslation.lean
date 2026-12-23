import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagExponents
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFaces

/-!
# The translation between flags read by their last and by their first faces

Let each face lie with its point in a region, monotone along the order, and let values `W` of
pairs of points add on triangles in each region. The flags that end in a set, twisted through
their last faces, and those that start in a smaller one, through their first, differ in torsion
by the value at the signed sums of the segments from the last and the first faces and the
constants of the components into which the other flags fall.

## Main results

* `Canon.EndingFlag.exists_sign_torsion_last_first`
-/

noncomputable section

open Canon.BasedChainComplex (IsSquareZero IsCocycle twist ofFaces)

namespace Canon.EndingFlag

variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} [IsTrans ι lt] {p q : ι → Prop} {m : ℕ}
  [inst : Fintype {f : EndingFlag lt q m // p f.first}] {F : Type*} [Field F]
  {G : Type*} [AddCommGroup G]

omit [Fintype ι] in
/-- The first face of a flag is at most its last. -/
theorem first_eq_or_lt_last (s : EndingFlag lt q m) : s.first = s.last ∨ lt s.first s.last :=
  eq_or_lt_of_le (isFlagFor_iff_liftFun.1 s.2.2.1) (Fin.zero_le _)

/-- The flags that end in `q`, twisted through their last faces by minus the values `W` of the
segments between the points of the faces, against those that start in `p`, twisted through their
first: one is acyclic with the other, and the torsions differ, up to sign, by the value at
`-Σ ± W (last, flag) + Σ ± W (first, flag)` times the constants `K` of the components. -/
theorem exists_sign_torsion_last_first (E : AddChar G Fˣ) (hq : ∀ {r s}, q r → lt r s → q s)
    (hp : ∀ {r s}, p r → lt r s → p s) {P : Type*} (W : P → P → G) (pt : ι → P)
    (b : EndingFlag lt q m → P) (C : ι → Set P) (hC : ∀ {r s}, lt r s → C r ⊆ C s)
    (hpt : ∀ f, q f → pt f ∈ C f) (hpt' : ∀ f, p f → pt f ∈ C f) (hb : ∀ s, b s ∈ C s.last)
    (hW : ∀ f, ∀ x ∈ C f, ∀ y ∈ C f, ∀ z ∈ C f, W x y + W y z = W x z)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (comp : {s : EndingFlag lt q m // ¬p s.first} → κ)
    (hcomp : ∀ r s : {s : EndingFlag lt q m // ¬p s.first}, incidence r.1 s.1 ≠ 0 →
      comp r = comp s)
    [DecidablePred fun f : EndingFlag lt q m => p f.first]
    (K : κ → F)
    (hK : ∀ j (c : {s : {s : EndingFlag lt q m // ¬p s.first} // comp s = j} → Fˣ)
      (a : _ → _ → F)
      (ha : IsSquareZero
        (fun s : {s : {s : EndingFlag lt q m // ¬p s.first} // comp s = j} => s.1.1.deg) a),
      (∀ r s, s.1.1.deg = r.1.1.deg + 1 → a r s * c s =
        c r * twist (fun r s : {s : {s : EndingFlag lt q m // ¬p s.first} // comp s = j} =>
            incidence r.1.1 s.1.1)
          (fun r s => E (-W (b s.1.1) (b r.1.1))) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : F) * (∏ s, (c s : F) ^ ((-1 : ℤ) ^ (s.1.1.deg + 1))) * K j)
    (hL : IsSquareZero deg fun r s : EndingFlag lt q m =>
      (twist incidence (fun r s => E (-W (pt s.last) (pt r.last))) r s : F))
    (hF : IsSquareZero (fun f : {f : EndingFlag lt q m // p f.first} => f.1.deg) fun r s =>
      (twist incidence (fun r s => E (-W (pt s.first) (pt r.first))) r.1 s.1 : F)) :
    ((ofFaces _ _ hL).IsAcyclic ↔ (ofFaces _ _ hF).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (h : (ofFaces _ _ hL).IsAcyclic) (h' : (ofFaces _ _ hF).IsAcyclic),
        h.torsion = ((ε : ℤ) : F) *
          E (-(∑ s : EndingFlag lt q m, (-1 : ℤ) ^ s.deg • W (pt s.last) (b s)) +
            ∑ s : {f : EndingFlag lt q m // p f.first},
              (-1 : ℤ) ^ s.1.deg • W (pt s.1.first) (b s.1)) * (∏ j, K j) * h'.torsion := by
  obtain rfl : inst = Subtype.fintype _ := Subsingleton.elim _ _
  have hle : ∀ {x y}, x = y ∨ lt x y → C x ⊆ C y := fun h => h.elim (fun e => e ▸ subset_rfl) hC
  have hlast : ∀ {r s : EndingFlag lt q m}, incidence r s ≠ 0 →
      b r ∈ C s.last ∧ pt r.last ∈ C s.last ∧ pt s.last ∈ C s.last := fun {r s} h =>
    ⟨hle (first_last_of_incidence h).2 (hb r),
      hle (first_last_of_incidence h).2 (hpt _ r.mem_last), hpt _ s.mem_last⟩
  have hfirst : ∀ (s : EndingFlag lt q m), p s.first → pt s.first ∈ C s.last :=
    fun s hs => hle s.first_eq_or_lt_last (hpt' _ hs)
  have hcocycle : IsCocycle (incidence : EndingFlag lt q m → EndingFlag lt q m → ℤ)
      fun r s => E (-W (b s) (b r)) := fun r t t' s h₁ h₂ h₁' h₂' => by
    have e : ∀ {t}, incidence r t ≠ 0 → incidence t s ≠ 0 →
        E (-W (b t) (b r)) * E (-W (b s) (b t)) = E (-W (b s) (b r)) := fun {t} hr hs => by
      rw [← AddChar.map_add_eq_mul, ← hW s.last (b s) (hb s) (b t) (hlast hs).1 (b r)
        (hle (first_last_of_incidence hs).2 (hlast hr).1)]
      congr 1
      abel
    rw [e h₁ h₂, e h₁' h₂']
  obtain ⟨hiff, ε, hε⟩ := BasedChainComplex.exists_sign_torsion_segmentTranslation E
    (d := incidence) (p := fun s : EndingFlag lt q m => p s.first)
    (isSquareZero_incidence (lt := lt) (q := q) (m := m) hq) W b hcocycle
    (fun r s hs h => mem_first_of_incidence (p := p) hp hs h)
    (fun s => pt s.last) (fun s => pt s.1.first)
    (fun r s h => by
      obtain ⟨h1, h2, h3⟩ := hlast h
      rw [hW _ _ h3 _ (hb s) _ h1, hW _ _ h3 _ h2 _ h1])
    (fun r s h => by
      obtain ⟨h1, -, -⟩ := hlast h
      have hr := hle (first_last_of_incidence h).2 (hfirst r.1 r.2)
      rw [hW _ _ (hfirst s.1 s.2) _ (hb s) _ h1, hW _ _ (hfirst s.1 s.2) _ hr _ h1])
    comp hcomp K hK hL (by exact hF)
  refine ⟨hiff, ε, fun h h' => ?_⟩
  have := hε h h'
  convert this using 4
  rfl

end Canon.EndingFlag

end
