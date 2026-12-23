/-
The normal surface got by filling the two ends of a tube.
-/
import Canon.Lemmas.NormalSurface.Gluing.SphereCriterion
import Canon.Lemmas.NormalSurfaces.Tube.Coordinates

/-!
# The filled surface

A surface with a tube has the traces of a normal surface: in place of the tube two disjoint discs
that miss the other discs.  This surface is numbered by layers, and the two discs that replace the
tube are named.

## Main results

* `NormalSurfaces.TubeFamily.exists_filledSurface`: the normal surface.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space}

/-- The normal surface got from a surface with a tube by filling the two ends of the tube. -/
structure FilledSurface (T : TubeFamily g S) where
  /-- The surface. -/
  carrier : Set g.space
  /-- Its pieces, numbered by layers. -/
  piece : ∀ t, (Σ k : Fin 10, Fin (T.num (t, k))) → Set (stdSimplex ℝ (Fin 4))
  /-- The number of the disc that fills the first end. -/
  fst : Σ k : Fin 10, Fin (T.num (T.tet, k))
  /-- The number of the disc that fills the second end. -/
  snd : Σ k : Fin 10, Fin (T.num (T.tet, k))
  /-- Each piece is of its type. -/
  isPiece : ∀ t p, IsPieceOfType p.1 (piece t p)
  /-- The pieces are disjoint. -/
  disjoint : ∀ t, Pairwise fun p q => Disjoint (piece t p) (piece t q)
  /-- The surface consists of the pieces. -/
  part_eq : ∀ t, g.tetrahedronPart t carrier = ⋃ p, piece t p
  /-- The numbering is by layers. -/
  layered : ∀ t a, ∃ L, IsArcLayout a (fun b => arcSum T.num (t, a) b) L ∧
    layoutUnion (fun b => arcSum T.num (t, a) b) L = g.tetrahedronPart t carrier ∩ faceSet a ∧
    ∀ p : Σ k : Fin 10, Fin (T.num (t, k)), piece t p ∩ faceSet a =
      ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc T.num (t, p.1, (p.2 : ℕ)) a b i), L b i
  /-- The first filling disc is of the type of the first disc of the tube. -/
  fst_kind : fst.1 = T.fstPiece.1
  /-- The second filling disc is of the type of the second disc of the tube. -/
  snd_kind : snd.1 = T.sndPiece.1
  /-- The first filling disc has the trace of the first disc. -/
  fst_trace : piece T.tet fst ∩ simplexBoundary =
    T.chart '' {x | affineValue T.fst x = 0} ∩ simplexBoundary
  /-- The second filling disc has the trace of the second disc. -/
  snd_trace : piece T.tet snd ∩ simplexBoundary =
    T.chart '' {x | affineValue T.snd x = 0} ∩ simplexBoundary
  /-- The other pieces miss the tube. -/
  disjoint_tube : ∀ p, p ≠ fst → p ≠ snd →
    Disjoint (T.chart '' tubedModel T.order T.fst T.snd T.radius) (piece T.tet p)
  /-- Away from the tube the two surfaces agree. -/
  part_away : ∀ t, t ≠ T.tet → g.tetrahedronPart t S = g.tetrahedronPart t carrier
  /-- In the tetrahedron of the tube the surface consists of it and the other pieces. -/
  part_tet : g.tetrahedronPart T.tet S = T.chart '' tubedModel T.order T.fst T.snd T.radius ∪
    ⋃ (p) (_ : p ≠ fst ∧ p ≠ snd), piece T.tet p

/-- In one tetrahedron: disjoint layered pieces with the traces of given ones, equal to those
outside an exceptional set. -/
theorem exists_filled_tetrahedron {x : τ × Fin 10 → ℕ} {t : τ} (hc : IsCompatible x)
    (hoct : ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1)
    {D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hd : Pairwise fun p q => Disjoint (D p ∩ simplexBoundary) (D q ∩ simplexBoundary))
    (K : Set (Σ k : Fin 10, Fin (x (t, k))))
    (hK : ∀ p q, p ≠ q → p ∉ K → q ∉ K → Disjoint (D p) (D q)) :
    ∃ (E : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)))
      (σ : (Σ k : Fin 10, Fin (x (t, k))) ≃ (Σ k : Fin 10, Fin (x (t, k)))),
      (∀ p, IsPieceOfType p.1 (E p)) ∧ Pairwise (fun p q => Disjoint (E p) (E q)) ∧
      (∀ p, (σ p).1 = p.1) ∧ (∀ p, D (σ p) ∩ simplexBoundary = E p ∩ simplexBoundary) ∧
      (∀ p, σ p ∉ K → E p = D (σ p)) ∧
      ∀ a, ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
        layoutUnion (fun b => arcSum x (t, a) b) L = (⋃ p, E p) ∩ faceSet a ∧
        ∀ p : Σ k : Fin 10, Fin (x (t, k)), E p ∩ faceSet a =
          ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc x (t, p.1, (p.2 : ℕ)) a b i), L b i := by
  classical
  obtain ⟨D₁, hD₁, hd₁, hu₁⟩ := exists_disjoint_pieces_of_traces hc hoct hD hd
  obtain ⟨D₂, hD₂, hd₂, hu₂, hlay⟩ := exists_layered_numbering hc t hoct D₁ hD₁ hd₁
  obtain ⟨σ, hσ⟩ := exists_equiv_trace_eq (D := D₂) (E := D) (k := Sigma.fst) (l := Sigma.fst) hD₂
    hD (fun p q h => (hd₂ h).mono inter_subset_left inter_subset_left) hd
    (by rw [← iUnion_inter, hu₂, iUnion_inter, hu₁])
  obtain ⟨H, hH, hHD⟩ := exists_homeomorph_extend (ι := {p // σ p ∉ K})
    (D := fun p => D₂ p.1) (D' := fun p => D (σ p.1))
    (fun p q hpq => hd₂ fun e => hpq (Subtype.ext e))
    (fun p q hpq => hK _ _ (fun e => hpq (Subtype.ext (σ.injective e))) p.2 q.2)
    (fun p => isNormalDisc_or_isOctagon (hD₂ p.1)) (fun p => isNormalDisc_or_isOctagon (hD _))
    continuousOn_id (bijOn_id _) fun p => by rw [image_id, (hσ p.1).2]
  have hHf : IsFacePreserving H := fun y i => by
    by_cases hy : y ∈ simplexBoundary
    · rw [hH hy]
      rfl
    · refine ⟨fun h0 => ?_, fun h0 => absurd ⟨i, h0⟩ hy⟩
      have e := H.injective (hH (show H y ∈ simplexBoundary from ⟨i, h0⟩))
      exact absurd (e ▸ ⟨i, h0⟩) hy
  have hHW : ∀ W, H '' W ∩ simplexBoundary = W ∩ simplexBoundary := fun W => by
    rw [← hHf.image_simplexBoundary, ← image_inter H.injective, hHf.image_simplexBoundary,
      (show EqOn H id (W ∩ simplexBoundary) from hH.mono inter_subset_right).image_eq, image_id]
  have hface : ∀ W a, H '' W ∩ faceSet a = W ∩ faceSet a := fun W a => by
    have hfs : faceSet a ⊆ simplexBoundary := fun y hy => ⟨a, hy⟩
    rw [← inter_eq_self_of_subset_right hfs, ← inter_assoc, ← inter_assoc, hHW]
  refine ⟨fun p => H '' D₂ p, σ, fun p => (hD₂ p).image hHf,
    fun p q hpq => disjoint_image_of_injective H.injective (hd₂ hpq), fun p => (hσ p).1,
    fun p => (hσ p).2.trans (hHW _).symm, fun p hp => hHD ⟨p, hp⟩, fun a => ?_⟩
  obtain ⟨L, hL, hLu, hLp⟩ := hlay a
  refine ⟨L, hL, ?_, fun p => (hface _ a).trans (hLp p)⟩
  rw [← image_iUnion, hface, hu₂]
  exact hLu

/-- **The ends of the tube can be filled.** -/
theorem TubeFamily.exists_filledSurface (T : TubeFamily g S) : Nonempty (FilledSurface T) := by
  classical
  have hoct : ∀ t, ∑ o : Fin 3, T.num (t, o.natAdd 7) ≤ 1 := fun t => by
    rw [Finset.sum_eq_zero fun o _ => ?_]
    · exact zero_le_one
    · by_contra h
      exact absurd (T.no_octagon t _ h) (by simp)
  have hfill : ∀ t, ∃ (E : (Σ k : Fin 10, Fin (T.num (t, k))) → Set (stdSimplex ℝ (Fin 4))),
      (∀ p, IsPieceOfType p.1 (E p)) ∧ Pairwise (fun p q => Disjoint (E p) (E q)) ∧
      (∀ a, ∃ L, IsArcLayout a (fun b => arcSum T.num (t, a) b) L ∧
        layoutUnion (fun b => arcSum T.num (t, a) b) L = (⋃ p, E p) ∩ faceSet a ∧
        ∀ p : Σ k : Fin 10, Fin (T.num (t, k)), E p ∩ faceSet a =
          ⋃ b, ⋃ i, ⋃ (_ : IsPieceArc T.num (t, p.1, (p.2 : ℕ)) a b i), L b i) ∧
      (⋃ p, E p ∩ simplexBoundary) = g.tetrahedronPart t S ∩ simplexBoundary ∧
      (t ≠ T.tet → (⋃ p, E p) = g.tetrahedronPart t S) ∧
      ∀ h : t = T.tet, ∃ p q : Σ k : Fin 10, Fin (T.num (t, k)),
        p.1 = T.fstPiece.1 ∧ q.1 = T.sndPiece.1 ∧
        E p ∩ simplexBoundary = T.chart '' {x | affineValue T.fst x = 0} ∩ simplexBoundary ∧
        E q ∩ simplexBoundary = T.chart '' {x | affineValue T.snd x = 0} ∩ simplexBoundary ∧
        (∀ r, r ≠ p → r ≠ q →
          Disjoint (T.chart '' tubedModel T.order T.fst T.snd T.radius) (E r)) ∧
        g.tetrahedronPart t S = T.chart '' tubedModel T.order T.fst T.snd T.radius ∪
          ⋃ (r) (_ : r ≠ p ∧ r ≠ q), E r := by
    intro t
    have htr := T.part_inter_simplexBoundary t
    by_cases ht : t = T.tet
    · subst ht
      obtain ⟨E, σ, hE, hEd, hσk, hσt, hσe, hlay⟩ := exists_filled_tetrahedron T.isCompatible
        (hoct _) (T.isPiece _) (T.disjoint_traces _) {T.fstPiece, T.sndPiece}
        fun p q hpq hp hq => by
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hp hq
          exact T.disjoint_others p q hpq hp.1 hp.2 hq.1 hq.2
      have hord : ∀ r, r ≠ σ.symm T.fstPiece → r ≠ σ.symm T.sndPiece →
          σ r ≠ T.fstPiece ∧ σ r ≠ T.sndPiece := fun r hp hq =>
        ⟨fun e => hp ((σ.eq_symm_apply).2 e), fun e => hq ((σ.eq_symm_apply).2 e)⟩
      refine ⟨E, hE, hEd, hlay, ?_, fun h => absurd rfl h,
        fun _ => ⟨σ.symm T.fstPiece, σ.symm T.sndPiece, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [htr]
        exact (iUnion_congr fun p => (hσt p).symm).trans
          (σ.surjective.iUnion_comp fun p => T.disc _ p ∩ simplexBoundary)
      · rw [← hσk (σ.symm _), σ.apply_symm_apply]
      · rw [← hσk (σ.symm _), σ.apply_symm_apply]
      · rw [← hσt, σ.apply_symm_apply, T.disc_fst]
      · rw [← hσt, σ.apply_symm_apply, T.disc_snd]
      · intro r hp hq
        obtain ⟨h1, h2⟩ := hord r hp hq
        rw [hσe r (by simp [h1, h2])]
        exact T.disjoint_tube _ h1 h2
      · rw [T.part_tet]
        refine congrArg (T.chart '' tubedModel T.order T.fst T.snd T.radius ∪ ·)
          (Subset.antisymm (iUnion₂_subset fun p hp => ?_) (iUnion₂_subset fun r hr => ?_))
        · intro y hy
          refine mem_iUnion₂.2 ⟨σ.symm p, ⟨fun e => hp.1 (σ.symm.injective e),
            fun e => hp.2 (σ.symm.injective e)⟩, ?_⟩
          rw [hσe _ (by simp [hp.1, hp.2]), σ.apply_symm_apply]
          exact hy
        · obtain ⟨h1, h2⟩ := hord r hr.1 hr.2
          rw [hσe r (by simp [h1, h2])]
          exact subset_iUnion₂ (s := fun p (_ : p ≠ T.fstPiece ∧ p ≠ T.sndPiece) => T.disc _ p)
            (σ r) ⟨h1, h2⟩
    · obtain ⟨E, σ, hE, hEd, hσk, hσt, hσe, hlay⟩ := exists_filled_tetrahedron T.isCompatible
        (hoct _) (T.isPiece t) (T.disjoint_traces t) ∅ fun p q hpq _ _ => T.disjoint_away t ht hpq
      refine ⟨E, hE, hEd, hlay, ?_, fun _ => ?_, fun h => absurd h ht⟩
      · rw [htr]
        exact (iUnion_congr fun p => (hσt p).symm).trans
          (σ.surjective.iUnion_comp fun p => T.disc _ p ∩ simplexBoundary)
      · rw [T.part_eq t ht]
        exact (iUnion_congr fun p => hσe p (notMem_empty _)).trans
          (σ.surjective.iUnion_comp fun p => T.disc t p)
  choose E hE hEd hlay htrace haway htet using hfill
  obtain ⟨p₀, q₀, hk₁, hk₂, ht₁, ht₂, hdt, hpart₀⟩ := htet T.tet rfl
  set S' : Set g.space := ⋃ t, (fun y => Quot.mk g.Glued ⟨t, y⟩) '' ⋃ p, E t p
  have hpart : ∀ t, g.tetrahedronPart t S' = ⋃ p, E t p := fun t => by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => mem_iUnion.2 ⟨t, y, hy, rfl⟩
    obtain ⟨t', w, hw, e⟩ := mem_iUnion.1 hy
    refine mem_of_mk_eq (S := {r : Σ _ : τ, stdSimplex ℝ (Fin 4) | r.2 ∈ ⋃ p, E r.1 p})
      (fun r hr s hrs => ?_) (p := ⟨t', w⟩) hw e
    obtain ⟨a, ha, -, -⟩ := id hrs
    obtain ⟨b, hb, -, -⟩ := hrs.symm
    have h1 : r.2 ∈ g.tetrahedronPart r.1 S ∩ simplexBoundary := by
      rw [← htrace, ← iUnion_inter]
      exact ⟨hr, a, ha⟩
    have h2 : s.2 ∈ g.tetrahedronPart s.1 S ∩ simplexBoundary := by
      refine ⟨?_, b, hb⟩
      show Quot.mk g.Glued s ∈ S
      rw [← Quot.sound hrs]
      exact h1.1
    rw [← htrace, ← iUnion_inter] at h2
    exact h2.1
  refine ⟨{
    carrier := S', piece := E, fst := p₀, snd := q₀, isPiece := hE, disjoint := hEd,
    part_eq := hpart
    layered := fun t a => by rw [hpart]; exact hlay t a
    fst_kind := hk₁, snd_kind := hk₂, fst_trace := ht₁, snd_trace := ht₂, disjoint_tube := hdt
    part_away := fun t ht => (haway t ht).symm.trans (hpart t).symm
    part_tet := hpart₀ }⟩

namespace FilledSurface

variable {T : TubeFamily g S} (F : FilledSurface T)

/-- The filled surface has the coordinates of the family. -/
theorem hasPieceCoordinates : g.HasPieceCoordinates F.carrier T.num := fun t =>
  ⟨F.piece t, F.isPiece t, F.disjoint t, F.part_eq t⟩

/-- The two filling discs are different. -/
theorem fst_ne_snd : F.fst ≠ F.snd := fun e =>
  T.kind_ne (F.fst_kind ▸ F.snd_kind ▸ congrArg Sigma.fst e)

end FilledSurface

end NormalSurfaces
