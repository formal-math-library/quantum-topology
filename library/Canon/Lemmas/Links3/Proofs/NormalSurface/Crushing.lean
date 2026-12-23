import Canon.Lemmas.Links3.NormalSurface.Crushing
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere

/-!
# Crushing a triangulation

The proofs crush a triangulation along the coordinates of a normal sphere with squares. The types of
the squares, the tetrahedra without squares and the triangulation that they form are the official
ones, and the coordinates are those of the official non-trivial normal spheres.

## Main results

* `Published3.Links.Crushing.squareTypes_eq_polarization`: the types of the squares.
* `Published3.Links.Crushing.coe_survivors`, `survivor_eq_uncrushed`: the tetrahedra that remain.
* `Published3.Links.Crushing.isCrushing_iff_eq_crush`, `crushed_eq_reindex`: the triangulation that
  they form.
* `Published3.Links.Crushing.isCrushingSphere_iff`: the coordinates of the spheres.
-/

open NormalSurface TetrahedralGluing NormalSurfaces

namespace Published3.Links.Crushing

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- The types of the squares of a coordinate vector are its official polarization. -/
theorem squareTypes_eq_polarization (x : Fin n × Fin 10 → ℕ) :
    squareTypes x = polarization fun t k => x (t, ⟨k.val + 4, by omega⟩) :=
  rfl

/-- The set of the tetrahedra that remain is the official one. -/
theorem coe_survivors (x : Fin n × Fin 10 → ℕ) :
    (survivors x : Set (Fin n)) = uncrushed (squareTypes x) := by
  ext t
  simp [survivors, uncrushed]

/-- The type of the tetrahedra that remain is the official one. -/
theorem survivor_eq_uncrushed {τ : Type*} (q : τ → Option (Fin 3)) : Survivor q = uncrushed q :=
  rfl

/-- **The crushed triangulation** is the one that arises by crushing in the official sense. -/
theorem isCrushing_iff_eq_crush {τ : Type*} [Finite τ] (g : TetrahedralGluing τ)
    (q : τ → Option (Fin 3)) (g' : TetrahedralGluing (uncrushed q)) :
    IsCrushing g q g' ↔ g' = crush g q :=
  ⟨fun h => h.eq (isCrushing_crush g q), fun h => h ▸ isCrushing_crush g q⟩

/-- **The tetrahedra are numbered in their old order** in the triangulation of the proofs. Otherwise
it is the one that arises by crushing in the official sense. -/
theorem crushed_eq_reindex {g' : TetrahedralGluing (uncrushed (squareTypes x))}
    (h : IsCrushing g (squareTypes x) g') : crushed g x = g'.reindex (survivorEquiv x) := by
  rw [(isCrushing_iff_eq_crush g _ g').1 h]
  rfl

/-- The type of a square has a coordinate that is not zero. -/
theorem apply_ne_zero {S : Set g.space} (hx : g.HasPieceCoordinates S x) (hS : g.IsNormalSurface S)
    {t : Fin n} {k : Fin 3} {D A : Set (stdSimplex ℝ (Fin 4))} (hD : IsDiscSeparating {0, k.succ} D)
    (hA : IsNormalPieces A) (hDA : Disjoint D A) (hpart : g.tetrahedronPart t S = D ∪ A) :
    x (t, ⟨k.val + 4, by omega⟩) ≠ 0 := by
  classical
  have hk : IsPieceOfType ⟨k.val + 4, by omega⟩ D := by fin_cases k <;> exact hD
  have hG : ∀ s, ∃ G : Finset (Set (stdSimplex ℝ (Fin 4))), (∀ E ∈ G, IsNormalDisc E) ∧
      (G : Set (Set (stdSimplex ℝ (Fin 4)))).PairwiseDisjoint id ∧
        g.tetrahedronPart s S = ⋃ E ∈ G, E ∧ (s = t → D ∈ G) := fun s => by
    by_cases hs : s = t
    · subst hs
      obtain ⟨F, hfin, hdisj, hn, rfl⟩ := hA
      refine ⟨insert D hfin.toFinset, ?_, ?_, ?_, fun _ => Finset.mem_insert_self _ _⟩
      · simpa using ⟨isNormalDisc_of_isPieceOfType (show k.val + 4 < 7 by omega) hk, hn⟩
      · simpa using hdisj.insert fun E hE _ => hDA.mono_right (Set.subset_sUnion_of_mem hE)
      · rw [hpart, Finset.set_biUnion_insert, Set.sUnion_eq_biUnion]
        simp
    · obtain ⟨F, hfin, hdisj, hn, hF⟩ := hS s
      exact ⟨hfin.toFinset, by simpa using hn, by simpa using hdisj,
        by rw [← hF, Set.sUnion_eq_biUnion]; simp, fun h => absurd h hs⟩
  choose G hn hdisj hU hDG using hG
  let ty (E : Set (stdSimplex ℝ (Fin 4))) : Fin 10 :=
    if hE : ∃ l, IsPieceOfType l E then hE.choose else 0
  have hty : ∀ E, IsNormalDisc E → IsPieceOfType (ty E) E := fun E hE => by
    have h : ∃ l, IsPieceOfType l E := ⟨_, hE.exists_isPieceOfType.choose_spec⟩
    rw [show ty E = h.choose from dif_pos h]
    exact h.choose_spec
  rw [hx.unique g (g.exists_hasPieceCoordinates_of_pieces G (fun _ => ty)
    (fun s E hE => hty E (hn s E hE)) hdisj hU)]
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2
    ⟨hDG t rfl, (hty D (hn t D (hDG t rfl))).unique hk⟩)

/-- **The coordinates along which one crushes** are those of the non-trivial normal spheres, in
every triangulation without an edge that is glued to itself with the ends exchanged. The
triangulations of closed 3-manifolds have no such edge. -/
theorem isCrushingSphere_iff (hg : g.HasNoReversedEdge) :
    IsCrushingSphere g x ↔ ∃ S, g.HasPieceCoordinates S x ∧ IsNontrivialNormalSphere g S := by
  have hoct : octagonCount x = 0 → ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1 := fun h t => by
    rw [Fin.sum_univ_three]
    exact (Finset.sum_eq_zero_iff.1 h t (Finset.mem_univ t)).trans_le zero_le_one
  constructor
  · intro h
    obtain ⟨S, hS⟩ := g.exists_hasPieceCoordinates h.solves h.compatible (by rw [h.octagon]; omega)
    refine ⟨S, hS, hS.isNormalSurface h.octagon,
      (hS.nonempty_homeomorph_sphere_iff hg (hoct h.octagon)).2 ⟨h.connected, h.euler⟩, ?_⟩
    obtain ⟨t, ht⟩ := h.exists_square
    rw [Ne, squareTypes_eq_none_iff, not_forall] at ht
    obtain ⟨k, hk⟩ := ht
    obtain ⟨D, hD, hdisj, hU⟩ := hS t
    let p : Σ k : Fin 10, Fin (x (t, k)) := ⟨⟨k.val + 4, by omega⟩, ⟨0, Nat.pos_of_ne_zero hk⟩⟩
    refine ⟨t, k, D p, ⋃₀ (D '' {p}ᶜ), ?_, ⟨D '' {p}ᶜ, Set.toFinite _, ?_, ?_, rfl⟩, ?_, ?_⟩
    · have := hD p
      fin_cases k <;> exact this
    · rintro _ ⟨q, -, rfl⟩ _ ⟨r, -, rfl⟩ hne
      exact hdisj fun e => hne (congrArg D e)
    · rintro _ ⟨q, -, rfl⟩
      exact isNormalDisc_of_isPieceOfType (val_lt_seven_of_ne_zero
        (Finset.sum_eq_zero_iff.1 h.octagon t (Finset.mem_univ t)) q.2.pos.ne') (hD q)
    · rw [Set.disjoint_sUnion_right]
      rintro _ ⟨q, hq, rfl⟩
      exact hdisj (Ne.symm hq)
    · rw [hU, ← Set.sUnion_insert, ← Set.image_insert_eq, ← Set.singleton_union,
        Set.union_compl_self, Set.image_univ, Set.sUnion_range]
  · rintro ⟨S, hS, hn, hs, t, k, D, A, hD, hA, hDA, hpart⟩
    obtain ⟨y, hy, h0⟩ := exists_hasPieceCoordinates_of_isNormalSurface hn
    obtain rfl := hS.unique g hy
    obtain ⟨hc, he⟩ := (hS.nonempty_homeomorph_sphere_iff hg (hoct h0)).1 hs
    exact ⟨g.solvesAll_of_hasPieceCoordinates hS, hS.isCompatible g (hoct h0), h0, hc, he, t,
      fun h => apply_ne_zero hS hn hD hA hDA hpart (squareTypes_eq_none_iff.1 h k)⟩

end Published3.Links.Crushing
