/-
Every normal disc and every octagon is of one of the ten types, so surfaces have coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations
import Canon.Lemmas.NormalSurface.GluingPieces

/-!
# The ten types of pieces

A normal disc separates some proper set of vertices from the others, and it may be read from
either side, so it is of one of the seven disc types; an octagon of any ordering of the vertices is
of one of the three octagon types.  Hence normal and octagonal almost normal surfaces have piece
coordinates, in the latter case with exactly one octagon.
-/

open Set

namespace NormalSurface

/-- The disc separating a set of vertices also separates the others from it. -/
theorem IsDiscSeparating.compl {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) : IsDiscSeparating Pᶜ D := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  refine ⟨φ, -c, hφ, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simpa using hpos i (Finset.mem_compl.1 hi)
  · simpa using hneg i (by simpa using hi)
  · congr 1
    ext x
    simp [affineValue, Finset.sum_neg_distrib]

/-- A normal disc is of one of the seven disc types. -/
theorem IsNormalDisc.exists_isPieceOfType {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    ∃ k : Fin 7, IsPieceOfType (k.castLE (by norm_num)) D := by
  obtain ⟨φ, c, hφ, hc, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := h
  set P : Finset (Fin 4) := Finset.univ.filter fun l => c l < 0 with hP
  have hmem : ∀ l, l ∈ P ↔ c l < 0 := fun l => by simp [hP]
  have hD : IsDiscSeparating P (φ '' {x | affineValue c x = 0}) :=
    ⟨φ, c, hφ, fun l hl => (hmem l).1 hl,
      fun l hl => lt_of_le_of_ne (le_of_not_gt fun e => hl ((hmem l).2 e)) (hc l).symm, rfl⟩
  obtain ⟨k, hk⟩ :=
    (by decide : ∀ P : Finset (Fin 4), P ≠ ∅ → P ≠ Finset.univ →
      ∃ k, P = separatedCorners k ∨ Pᶜ = separatedCorners k) P
      (Finset.ne_empty_of_mem ((hmem i).2 hi))
      (fun e => lt_asymm hj ((hmem j).1 (e ▸ Finset.mem_univ j)))
  refine ⟨k, ?_⟩
  rw [isPieceOfType_disc]
  rcases hk with e | e
  · exact e ▸ hD
  · exact e ▸ hD.compl

/-- The eight orderings of the vertices that name the same octagon as the given one. -/
def octagonSymmetries : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3),
    Equiv.swap 2 3 * (Equiv.swap 0 2 * Equiv.swap 1 3),
    Equiv.swap 0 1 * Equiv.swap 2 3 * (Equiv.swap 0 2 * Equiv.swap 1 3)]

/-- An octagon is of one of the three octagon types. -/
theorem IsOctagon.exists_isPieceOfType {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    ∃ k : Fin 3, IsPieceOfType (k.natAdd 7) D := by
  obtain ⟨π, φ, hφ, rfl⟩ := h
  obtain ⟨k, s, hs, rfl⟩ :=
    (by decide : ∀ π : Equiv.Perm (Fin 4), ∃ k, ∃ s ∈ octagonSymmetries, π = octagonPerm k * s) π
  refine ⟨k, ?_⟩
  rw [isPieceOfType_octagon]
  refine ⟨φ, hφ, ?_⟩
  congr 1
  ext x
  have h2 : octagonValue (octagonPerm k * s) x = octagonValue (octagonPerm k) x ∨
      octagonValue (octagonPerm k * s) x = -octagonValue (octagonPerm k) x := by
    simp only [octagonSymmetries, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | (left; simp [octagonValue]; done)
        | (left; simp [octagonValue, Equiv.swap_apply_def]; ring1)
        | (right; simp [octagonValue, Equiv.swap_apply_def]; ring1)
  rcases h2 with e | e <;> simp [e]

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- A surface that meets every tetrahedron in finitely many disjoint pieces of the ten types has
piece coordinates, the numbers of the pieces of each type. -/
theorem exists_hasPieceCoordinates_of_pieces {S : Set g.space}
    (G : τ → Finset (Set (stdSimplex ℝ (Fin 4)))) (ty : τ → Set (stdSimplex ℝ (Fin 4)) → Fin 10)
    (hty : ∀ t, ∀ D ∈ G t, IsPieceOfType (ty t D) D)
    (hdisj : ∀ t, (G t : Set (Set (stdSimplex ℝ (Fin 4)))).PairwiseDisjoint id)
    (hpart : ∀ t, g.tetrahedronPart t S = ⋃ D ∈ G t, D) :
    g.HasPieceCoordinates S fun p => ((G p.1).filter fun D => ty p.1 D = p.2).card := by
  intro t
  let H (k : Fin 10) := (G t).filter fun D => ty t D = k
  refine ⟨fun p => ((H p.1).equivFin.symm p.2 : Set _), fun p => ?_, ?_, ?_⟩
  · obtain ⟨hm, he⟩ := Finset.mem_filter.1 ((H p.1).equivFin.symm p.2).2
    exact he ▸ hty t _ hm
  · rintro ⟨k, i⟩ ⟨l, j⟩ hne
    obtain ⟨hm, he⟩ := Finset.mem_filter.1 ((H k).equivFin.symm i).2
    obtain ⟨hm', he'⟩ := Finset.mem_filter.1 ((H l).equivFin.symm j).2
    refine hdisj t hm hm' fun e => hne ?_
    obtain rfl : k = l := he.symm.trans ((congrArg (ty t) e).trans he')
    exact congrArg (Sigma.mk k) ((H k).equivFin.symm.injective (Subtype.ext e))
  · rw [hpart t]
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨D, hD, hy⟩
      exact ⟨⟨ty t D, (H (ty t D)).equivFin ⟨D, Finset.mem_filter.2 ⟨hD, rfl⟩⟩⟩, by simpa using hy⟩
    · rintro ⟨p, hy⟩
      exact ⟨_, (Finset.mem_filter.1 ((H p.1).equivFin.symm p.2).2).1, hy⟩

/-- An octagonal almost normal surface has piece coordinates with exactly one octagon. -/
theorem IsOctagonalAlmostNormalSurface.exists_hasPieceCoordinates [Fintype τ] {S : Set g.space}
    (h : g.IsOctagonalAlmostNormalSurface S) :
    ∃ x, g.HasPieceCoordinates S x ∧ ∑ t, ∑ k : Fin 3, x (t, k.natAdd 7) = 1 := by
  classical
  obtain ⟨t₀, A, B, hA, ⟨F₀, hF₀, hdisj₀, hnd₀, rfl⟩, hAB, hpart₀, hrest⟩ := h
  obtain ⟨kA, hkA⟩ := hA.exists_isPieceOfType
  have hF : ∀ t, ∃ F : Set (Set (stdSimplex ℝ (Fin 4))), F.Finite ∧ F.PairwiseDisjoint id ∧
      (∀ D ∈ F, IsNormalDisc D) ∧ (t ≠ t₀ → ⋃₀ F = g.tetrahedronPart t S) ∧
        (t = t₀ → F = F₀) := fun t => by
    by_cases ht : t = t₀
    · exact ⟨F₀, hF₀, hdisj₀, hnd₀, fun h => absurd ht h, fun _ => rfl⟩
    · obtain ⟨F, h1, h2, h3, h4⟩ := hrest t ht
      exact ⟨F, h1, h2, h3, fun _ => h4, fun h => absurd h ht⟩
  choose F hfin hFdisj hnd hU hF0 using hF
  have hAF : A ∉ F t₀ := fun hm => hA.not_isNormalPieces
    ⟨{A}, finite_singleton _, pairwiseDisjoint_singleton _ _,
      fun D hD => mem_singleton_iff.1 hD ▸ hnd t₀ A hm, sUnion_singleton _⟩
  let ty (t : τ) (D : Set (stdSimplex ℝ (Fin 4))) : Fin 10 :=
    if t = t₀ ∧ D = A then kA.natAdd 7
    else if hD : IsNormalDisc D then hD.exists_isPieceOfType.choose.castLE (by norm_num) else 0
  let G (t : τ) : Finset (Set (stdSimplex ℝ (Fin 4))) :=
    if t = t₀ then insert A (hfin t).toFinset else (hfin t).toFinset
  have hcase : ∀ t, ∀ D ∈ G t, (t = t₀ ∧ D = A) ∨ D ∈ F t := fun t D hD => by
    simp only [G] at hD
    split_ifs at hD with ht
    · exact (Finset.mem_insert.1 hD).imp (fun e => ⟨ht, e⟩) (hfin t).mem_toFinset.1
    · exact Or.inr ((hfin t).mem_toFinset.1 hD)
  have hx := g.exists_hasPieceCoordinates_of_pieces (S := S) G ty
    (fun t D hD => by
      rcases hcase t D hD with hA' | hD'
      · rw [show ty t D = kA.natAdd 7 from if_pos hA', hA'.2]
        exact hkA
      · have hne : ¬(t = t₀ ∧ D = A) := fun e => hAF (e.1 ▸ e.2 ▸ hD')
        rw [show ty t D = (hnd t D hD').exists_isPieceOfType.choose.castLE (by norm_num) from
          (if_neg hne).trans (dif_pos (hnd t D hD'))]
        exact (hnd t D hD').exists_isPieceOfType.choose_spec)
    (fun t D hD E hE hne => by
      rcases hcase t D hD with ⟨ht, rfl⟩ | hD' <;> rcases hcase t E hE with ⟨ht', rfl⟩ | hE'
      · exact absurd rfl hne
      · exact hAB.mono_right (subset_sUnion_of_mem (hF0 t ht ▸ hE'))
      · exact (hAB.mono_right (subset_sUnion_of_mem (hF0 t ht' ▸ hD'))).symm
      · exact hFdisj t hD' hE' hne)
    (fun t => by
      simp only [G]
      split_ifs with ht
      · subst ht
        rw [hpart₀, Finset.set_biUnion_insert, sUnion_eq_biUnion]
        simp [hF0 t rfl]
      · rw [← hU t ht, sUnion_eq_biUnion]
        simp)
  refine ⟨_, hx, ?_⟩
  have hocc : ∀ t, ∀ k : Fin 3, ((G t).filter fun D => ty t D = k.natAdd 7) =
      if t = t₀ ∧ k = kA then {A} else ∅ := fun t k => by
    ext D
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hD, hk⟩
      rcases hcase t D hD with hA' | hD'
      · rw [show ty t D = kA.natAdd 7 from if_pos hA'] at hk
        rw [if_pos ⟨hA'.1, Fin.ext (by simpa [Fin.ext_iff] using hk.symm)⟩]
        exact Finset.mem_singleton.2 hA'.2
      · have hne : ¬(t = t₀ ∧ D = A) := fun e => hAF (e.1 ▸ e.2 ▸ hD')
        rw [show ty t D = (hnd t D hD').exists_isPieceOfType.choose.castLE (by norm_num) from
          (if_neg hne).trans (dif_pos (hnd t D hD'))] at hk
        have := congrArg Fin.val hk
        simp only [Fin.val_castLE, Fin.val_natAdd] at this
        omega
    · intro hD
      split_ifs at hD with hc
      · rw [Finset.mem_singleton] at hD
        exact ⟨by simp [G, hc.1, hD],
          by rw [show ty t D = kA.natAdd 7 from if_pos ⟨hc.1, hD⟩, hc.2]⟩
      · simp at hD
  simp only [hocc]
  rw [Finset.sum_eq_single t₀ (fun t _ ht => by simp [ht]) (by simp)]
  rw [Finset.sum_eq_single kA (fun k _ hk => by simp [hk]) (by simp)]
  simp

end TetrahedralGluing
