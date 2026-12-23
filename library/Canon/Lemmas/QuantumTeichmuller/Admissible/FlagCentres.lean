import Canon.Lemmas.QuantumTeichmuller.Admissible.Flags
import Canon.Lemmas.QuantumTeichmuller.Admissible.StarHomology

/-!
# The flags of a triangulation

A flag is a side of a tetrahedron with one of its vertices, and so with the edge opposite to this
vertex in the side.  Every flag has its star in the barycentric subdivision.  The stars of two flags
have one centre in an edge and a side if the flags are glued, one in an edge and a tetrahedron if
they have the same edge of the same tetrahedron, and one in a side and a tetrahedron if they have
the same side of the same tetrahedron.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.Flag`: the flags.
* `QuantumTeichmuller.OrderedTriangulation.turn`: the other flag of an edge of a tetrahedron.
* `QuantumTeichmuller.OrderedTriangulation.flagCentre`: the centre of the star of a flag.
-/

noncomputable section

open Finset TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

variable (X) in
/-- A side of a tetrahedron with one of its vertices. -/
abbrev Flag : Type :=
  (X.Tet × Fin 4) × Fin 3

/-- The flag of the other side of the tetrahedron at the same edge. -/
def turn (f : X.Flag) : X.Flag :=
  ((f.1.1, f.1.2.succAbove f.2), f.2.predAbove f.1.2)

/-- The two flags of an edge of a tetrahedron. -/
theorem eq_or_eq_turn_iff {f f' : X.Flag} : f' = f ∨ f' = turn f ↔
    f'.1.1 = f.1.1 ∧ flagEdge f'.1.2 f'.2 = flagEdge f.1.2 f.2 := by
  obtain ⟨⟨t, c⟩, k⟩ := f
  obtain ⟨⟨t', c'⟩, k'⟩ := f'
  have key : ∀ (c c' : Fin 4) (k k' : Fin 3), (c' = c ∧ k' = k) ∨
      (c' = c.succAbove k ∧ k' = k.predAbove c) ↔ flagEdge c' k' = flagEdge c k := by
    decide
  rw [← key, turn]
  simp only [Prod.mk.injEq]
  tauto

/-- The point of a flag. -/
def flagSpace (f : X.Flag) : X.space :=
  toSpace ⟨f.1.1, flagPoint f.1.2 f.2, flagPoint_mem_stdSimplex f.1.2 f.2⟩

theorem flagSpace_mem_stars {S : Finset ℕ} (h : S ⊆ {1, 2, 3}) (f : X.Flag) :
    flagSpace f ∈ X.stars S :=
  fun k hk => hasTopSet_flagPoint f.1.2 f.2 k (h hk)

/-- The centre of the star of a flag. -/
def flagCentre {S : Finset ℕ} (hS : S.Nonempty) (h : S ⊆ {1, 2, 3}) (f : X.Flag) : X.Centre hS :=
  toCentre hS ⟨flagSpace f, flagSpace_mem_stars h f⟩

/-- The centres as points of the tetrahedra. -/
theorem flagCentre_eq_iff {S : Finset ℕ} (hS : S.Nonempty) (h : S ⊆ {1, 2, 3}) {f f' : X.Flag} :
    flagCentre hS h f = flagCentre hS h f' ↔
      toSpace (X := X) ⟨f.1.1, starCentre S (flagPoint f.1.2 f.2), starCentre_mem_stdSimplex hS
          fun k hk => hasTopSet_flagPoint _ _ k (h hk)⟩ =
        toSpace ⟨f'.1.1, starCentre S (flagPoint f'.1.2 f'.2), starCentre_mem_stdSimplex hS
          fun k hk => hasTopSet_flagPoint _ _ k (h hk)⟩ := by
  rw [← slide_one hS (flagSpace_mem_stars h f), ← slide_one hS (flagSpace_mem_stars h f')]
  exact toCentre_eq_iff hS

/-- Centres in tetrahedra agree if the tetrahedra and the top sets do. -/
theorem flagCentre_eq_iff_of_mem {S : Finset ℕ} (hS : S.Nonempty) (h : S ⊆ {1, 2, 3}) (h₃ : 3 ∈ S)
    {f f' : X.Flag} : flagCentre hS h f = flagCentre hS h f' ↔ f.1.1 = f'.1.1 ∧ ∀ l ∈ S,
      topSet l (flagPoint f.1.2 f.2) = topSet l (flagPoint f'.1.2 f'.2) := by
  obtain ⟨⟨t, c⟩, k⟩ := f
  obtain ⟨⟨t', c'⟩, k'⟩ := f'
  have hp (c k) (l) (hl : l ∈ S) := hasTopSet_flagPoint c k l (h hl)
  rw [← starCentre_eq_iff (hp _ _) (hp _ _), flagCentre_eq_iff]
  constructor
  · intro e
    have h₁ := eq_of_toSpace_eq (fun i => (isOnTop_starCentre (hp c' k') h₃ i (by
      rw [topSet_three_flagPoint]; exact mem_univ i)).1) e
    exact ⟨congrArg Sigma.fst h₁, congrArg (fun p : X.Point => p.2.1) h₁⟩
  · rintro ⟨rfl, e⟩
    exact congrArg toSpace (Sigma.ext rfl (heq_of_eq (Subtype.ext e)))

/-- The flags of an edge of a tetrahedron. -/
theorem flagCentre_eq_iff_turn {f f' : X.Flag} : flagCentre (S := {1, 3}) (by simp) (by simp) f' =
    flagCentre (by simp) (by simp) f ↔ f' = f ∨ f' = turn f := by
  refine (flagCentre_eq_iff_of_mem _ _ (by simp)).trans ?_
  simp [eq_or_eq_turn_iff, topSet_one_flagPoint, topSet_three_flagPoint, flagEdge]

/-- The flags of a side of a tetrahedron. -/
theorem flagCentre_eq_iff_side {f f' : X.Flag} : flagCentre (S := {2, 3}) (by simp) (by simp) f' =
    flagCentre (by simp) (by simp) f ↔ f'.1 = f.1 := by
  have key : ∀ c c' : Fin 4, univ.map c.succAboveEmb = univ.map c'.succAboveEmb ↔ c = c' := by
    decide
  refine (flagCentre_eq_iff_of_mem _ _ (by simp)).trans ?_
  simp [topSet_two_flagPoint, topSet_three_flagPoint, key, Prod.ext_iff]

/-- The centre in a side and one of its edges lies inside the side. -/
theorem starCentre_flagPoint_eq_zero_iff {c : Fin 4} {k : Fin 3} {j : Fin 4} :
    starCentre {1, 2} (flagPoint c k) j = 0 ↔ j = c := by
  refine ⟨fun h => by_contra fun hne => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    refine (isOnTop_starCentre (fun l hl => hasTopSet_flagPoint c k l ?_) (k := 2) (by simp) _
      ?_).1.ne' h
    · exact (by decide : ({1, 2} : Finset ℕ) ⊆ {1, 2, 3}) hl
    · rw [topSet_two_flagPoint]
      simp
  · rintro rfl
    simp [starCentre, barycentre, topSet_one_flagPoint, topSet_two_flagPoint, Fin.succAbove_ne]

/-- The flags that are glued. -/
theorem flagCentre_eq_iff_partner {f f' : X.Flag} :
    flagCentre (S := {1, 2}) (by simp) (by simp) f' = flagCentre (by simp) (by simp) f ↔
      f' = f ∨ f' = (X.partner f.1, f.2) := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨⟨t, c⟩, k⟩ := f
    obtain ⟨⟨t', c'⟩, k'⟩ := f'
    have hp (c k) (l) (hl : l ∈ ({1, 2} : Finset ℕ)) := hasTopSet_flagPoint c k l
      ((by decide : ({1, 2} : Finset ℕ) ⊆ {1, 2, 3}) hl)
    have htop (c k) : IsOnTop (starCentre {1, 2} (flagPoint c k))
        ((univ.erase k).map c.succAboveEmb) := by
      rw [← topSet_one_flagPoint]
      exact isOnTop_starCentre (hp c k) (by simp)
    have key : ∀ k k' : Fin 3, univ.erase k = univ.erase k' → k' = k := by decide
    rcases eq_or_isGlued_of_toSpace_eq (i := c) (starCentre_flagPoint_eq_zero_iff.2 rfl)
      (fun l => ((starCentre_mem_stdSimplex (by simp) (hp c k)).1 _).lt_of_ne' fun h =>
        Fin.succAbove_ne c l (starCentre_flagPoint_eq_zero_iff.1 h))
      ((flagCentre_eq_iff _ _).1 e) with h | ⟨i', hi, hg⟩
    · obtain rfl : t' = t := congrArg Sigma.fst h
      have h' : starCentre {1, 2} (flagPoint c' k') = starCentre {1, 2} (flagPoint c k) :=
        congrArg (fun p : X.Point => p.2.1) h
      obtain rfl : c = c' := starCentre_flagPoint_eq_zero_iff.1
        ((congrFun h' c).trans (starCentre_flagPoint_eq_zero_iff.2 rfl))
      have h₁ := (htop c k').eq_of_card_eq (h' ▸ htop c k) (by simp)
      rw [key k k' (map_injective _ h₁).symm]
      exact Or.inl rfl
    · obtain rfl : i' = c' := starCentre_flagPoint_eq_zero_iff.1 hg.right_eq_zero
      obtain ⟨B, hB, hB'⟩ := hg.exists_isOnTop (htop c k)
      obtain rfl := map_injective _ hB
      rw [key k k' (map_injective _ (hB'.eq_of_card_eq (htop _ _) (by simp)))]
      exact Or.inr (Prod.ext hi.symm rfl)
  · rintro (rfl | rfl)
    · rfl
    · refine ((flagCentre_eq_iff _ _).2 (toSpace_eq_of_isGlued rfl
        (isGlued_starCentre fun k hk => ?_))).symm
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨_, topSet_one_flagPoint _ _, topSet_one_flagPoint _ _⟩
      · exact ⟨_, topSet_two_flagPoint _ _, topSet_two_flagPoint _ _⟩

/-- The flags are the triangles of the barycentric subdivision, up to the choice of a vertex of an
edge. -/
theorem flagCentre_bijective :
    Function.Bijective (flagCentre (X := X) (S := {1, 2, 3}) (by simp) subset_rfl) := by
  constructor
  · rintro ⟨⟨t, c⟩, k⟩ ⟨⟨t', c'⟩, k'⟩ e
    obtain ⟨rfl, h⟩ := (flagCentre_eq_iff_of_mem _ _ (by simp)).1 e
    have key : ∀ (c c' : Fin 4) (k k' : Fin 3), univ.map c.succAboveEmb = univ.map c'.succAboveEmb →
        flagEdge c k = flagEdge c' k' → c = c' ∧ k = k' := by
      decide
    obtain ⟨rfl, rfl⟩ := key c c' k k' (by simpa only [topSet_two_flagPoint] using h 2 (by simp))
      (Subtype.ext (by simpa only [topSet_one_flagPoint, flagEdge] using h 1 (by simp)))
    rfl
  · rintro ⟨_, ⟨z, hz⟩, rfl⟩
    obtain ⟨⟨t, x⟩, rfl⟩ := isQuotientMap_toSpace.surjective z
    have key : ∀ A B : Finset (Fin 4), A.card = 2 → B.card = 3 → A ⊆ B → ∃ (c : Fin 4) (k : Fin 3),
        (univ.erase k).map c.succAboveEmb = A ∧ univ.map c.succAboveEmb = B := by
      decide
    have h₁ := hz 1 (by simp)
    have h₂ := hz 2 (by simp)
    have h₃ := hz 3 (by simp)
    obtain ⟨c, k, e₁, e₂⟩ := key _ _ h₁.card_topSet h₂.card_topSet
      (h₁.isOnTop_topSet.subset h₂.isOnTop_topSet (by rw [h₁.card_topSet, h₂.card_topSet]; decide))
    refine ⟨((t, c), k), (toCentre_eq_iff _).2
      ((slide_one _ (flagSpace_mem_stars subset_rfl _)).trans (Eq.trans ?_ (slide_one _ hz).symm))⟩
    refine congrArg toSpace (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (starCentre_congr fun l hl => ?_))))
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · rw [topSet_one_flagPoint, e₁]
    · rw [topSet_two_flagPoint, e₂]
    · rw [topSet_three_flagPoint, (card_eq_iff_eq_univ _).1 h₃.card_topSet]

end QuantumTeichmuller.OrderedTriangulation

end
