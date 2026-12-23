/-
Normal surfaces given by coordinate vectors and normal surfaces as subsets of a glued space.
-/
import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.PieceSurfaces
import Canon.Lemmas.NormalSurface.Gluing.Realisation
import Canon.ThreeDIndex.NormalSurface

/-!
# Normal surfaces as coordinate vectors and as sets

A closed normal surface of glued tetrahedra is given by numbers of triangles and quadrilaterals.
A gluing with the same face pairings has normal surfaces as subsets of its space.  The two are
the same up to normal isotopy.

## Main results

* `TuraevViro.GluedTetrahedra.exists_tetrahedralGluing`: a gluing with the same face pairings.
* `TuraevViro.GluedTetrahedra.NormalSurface.exists_isNormalSurface`: every vector is realised.
* `TuraevViro.GluedTetrahedra.NormalSurface.existsUnique_hasPieceCoordinates`: every normal
  surface has exactly one vector.
-/

open Set

namespace TuraevViro.GluedTetrahedra

open _root_.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The gluing `g` pairs the faces as the glued tetrahedra `T` do, by the same maps of vertices. -/
def HasSamePairings (T : GluedTetrahedra M) (g : TetrahedralGluing T.Tet) : Prop :=
  ∀ f, g.partner (T.side (f, false)) = T.side (f, true) ∧
    g.vertexMap (T.side (f, false)) = T.perm f

/-- There is a gluing with the same pairings. -/
theorem exists_tetrahedralGluing (T : GluedTetrahedra M) :
    ∃ g : TetrahedralGluing T.Tet, T.HasSamePairings g := by
  let σ : T.Face × Bool → Equiv.Perm (Fin 4) := fun z => if z.2 then (T.perm z.1)⁻¹ else T.perm z.1
  have hσ : ∀ z : T.Face × Bool, σ z (T.side z).2 = (T.side (z.1, !z.2)).2 := by
    rintro ⟨f, _ | _⟩
    · exact T.perm_apex f
    · simp only [σ, if_true, Bool.not_true]
      rw [Equiv.Perm.inv_eq_iff_eq, T.perm_apex]
  refine ⟨{ partner := fun p => T.side ((T.side.symm p).1, !(T.side.symm p).2)
            vertexMap := fun p => σ (T.side.symm p)
            partner_partner := fun p => by simp
            partner_ne := fun p h => by
              have := congrArg Prod.snd (T.side.symm_apply_eq.2 h.symm)
              simp at this
            vertexMap_self := fun p => by simpa using hσ (T.side.symm p)
            vertexMap_partner := fun p => by
              rcases h : T.side.symm p with ⟨f, _ | _⟩ <;> simp [σ] }, fun f => ?_⟩
  simp [σ]

namespace NormalSurface

/-- The coordinates of the ten types of pieces of a normal surface given by its vector: triangles,
quadrilaterals and no octagon. -/
def pieceCoordinates (N : T.NormalSurface) (p : T.Tet × Fin 10) : ℕ :=
  Fin.append (Fin.append (N.tri p.1) (N.quad p.1)) (0 : Fin 3 → ℕ) p.2

/-- Numbers of pieces with no octagon have in each face the arcs that the vector counts. -/
theorem arcSum_eq_faceArcs (x : T.Tet × Fin 10 → ℕ) (ho : ∀ t (o : Fin 3), x (t, o.natAdd 7) = 0)
    (t : T.Tet) {b c : Fin 4} (h : b ≠ c) :
    TetrahedralGluing.arcSum x (t, b) c = faceArcs (fun t a => x (t, a.castLE (by norm_num)))
      (fun t j => x (t, (j.natAdd 4).castLE (by norm_num))) t b c := by
  have hq : ∀ b c : Fin 4, b ≠ c → ∀ k : Fin 10, k.val < 7 → arcNumber k b c =
      if k = c.castLE (by norm_num) ∨ k = ((pairType b c).natAdd 4).castLE (by norm_num)
        then 1 else 0 := by
    unfold pairType
    decide +kernel
  have hne : (c.castLE (by norm_num) : Fin 10) ≠
      ((pairType b c).natAdd 4).castLE (by norm_num) := fun e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castLE, Fin.val_natAdd] at this
    omega
  rw [TetrahedralGluing.arcSum, faceArcs, ← Finset.sum_subset (Finset.subset_univ
    {c.castLE (by norm_num), ((pairType b c).natAdd 4).castLE (by norm_num)}) fun k _ hk => ?_]
  · rw [Finset.sum_pair hne, hq b c h _ (by simp; omega), hq b c h _ (by simp; omega),
      if_pos (Or.inl rfl), if_pos (Or.inr rfl), one_mul, one_mul]
  · rcases lt_or_ge k.val 7 with h7 | h7
    · rw [hq b c h k h7, if_neg (by simpa using hk), zero_mul]
    · obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
        ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
      simp [ho]

theorem pieceCoordinates_tri (N : T.NormalSurface) (t : T.Tet) (a : Fin 4) :
    N.pieceCoordinates (t, a.castLE (by norm_num)) = N.tri t a := by
  fin_cases a <;> rfl

theorem pieceCoordinates_quad (N : T.NormalSurface) (t : T.Tet) (j : Fin 3) :
    N.pieceCoordinates (t, (j.natAdd 4).castLE (by norm_num)) = N.quad t j := by
  fin_cases j <;> rfl

theorem pieceCoordinates_octagon (N : T.NormalSurface) (t : T.Tet) (o : Fin 3) :
    N.pieceCoordinates (t, o.natAdd 7) = 0 := by
  fin_cases o <;> rfl

/-- **Every vector is realised**: in a gluing with the same pairings there is a normal surface
with these numbers of triangles and quadrilaterals, and any two are normally isotopic. -/
theorem exists_isNormalSurface {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g)
    (N : T.NormalSurface) :
    ∃ S, g.IsNormalSurface S ∧ g.HasPieceCoordinates S N.pieceCoordinates ∧
      ∀ S', g.HasPieceCoordinates S' N.pieceCoordinates → g.IsNormallyIsotopic S S' := by
  set x := N.pieceCoordinates
  have ho : ∀ t (o : Fin 3), x (t, o.natAdd 7) = 0 := N.pieceCoordinates_octagon
  have harc : ∀ t b c, b ≠ c → TetrahedralGluing.arcSum x (t, b) c =
      faceArcs N.tri N.quad t b c := fun t b c h => by
    rw [arcSum_eq_faceArcs x ho t h]
    simp only [x, pieceCoordinates_tri, pieceCoordinates_quad]
  have hdiag : ∀ p : T.Tet × Fin 4, TetrahedralGluing.arcSum x p p.2 = 0 := fun p => by
    simp [TetrahedralGluing.arcSum, arcNumber]
  have hface : ∀ f b, TetrahedralGluing.arcSum x (T.side (f, false)) b =
      TetrahedralGluing.arcSum x (T.side (f, true)) (T.perm f b) := fun f b => by
    rcases eq_or_ne b (T.side (f, false)).2 with rfl | hb
    · rw [T.perm_apex, hdiag, hdiag]
    · have hb' : T.perm f b ≠ (T.side (f, true)).2 := by
        rw [← T.perm_apex]
        exact (T.perm f).injective.ne hb
      rw [harc _ _ _ hb.symm, harc _ _ _ hb'.symm]
      exact (N.matching f b hb).symm
  have heq : ∀ p b, TetrahedralGluing.arcSum x p b =
      TetrahedralGluing.arcSum x (g.partner p) (g.vertexMap p b) := fun p b => by
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective p
    · rw [(hg f).1, (hg f).2]
      exact hface f b
    · have h1 : g.partner (T.side (f, true)) = T.side (f, false) := by
        rw [← (hg f).1, g.partner_partner]
      have h2 : g.vertexMap (T.side (f, true)) = (T.perm f)⁻¹ := by
        rw [← (hg f).1, g.vertexMap_partner, (hg f).2]
      rw [h1, h2, hface f, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hmid : TetrahedralGluing.IsCompatible x := fun t k l hk hl hkl => by
    have key : ∀ m : Fin 10, IsMiddleType m → x (t, m) = 0 ∨
        ∃ j : Fin 3, (j.natAdd 4).castLE (by norm_num) = m ∧ N.quad t j ≠ 0 := fun m hm => by
      have hm' : 4 ≤ m.val := hm
      by_cases h7 : m.val < 7
      · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, (j.natAdd 4).castLE (by norm_num) = m :=
          ⟨⟨m.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩
        rcases eq_or_ne (N.quad t j) 0 with h | h
        · exact Or.inl ((N.pieceCoordinates_quad t j).trans h)
        · exact Or.inr ⟨j, rfl, h⟩
      · obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = m :=
          ⟨⟨m.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
        exact Or.inl (ho t o)
    rcases key k hk with h | ⟨i, rfl, hi⟩
    · exact Or.inl h
    rcases key l hl with h | ⟨j, rfl, hj⟩
    · exact Or.inr h
    exact absurd (by rw [N.admissible t i j hi hj]) hkl
  obtain ⟨S, hS⟩ := g.exists_hasPieceCoordinates_of_solves heq hmid fun t => by simp [ho]
  refine ⟨S, fun t => ?_, hS, fun S' h => hS.isNormallyIsotopic h⟩
  obtain ⟨D, hD, hdisj, hpart⟩ := hS t
  refine ⟨range D, finite_range D, ?_, ?_, by rw [sUnion_range, hpart]⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    exact hdisj fun e => hne (e ▸ rfl)
  · rintro _ ⟨⟨k, i⟩, rfl⟩
    refine isNormalDisc_of_isPieceOfType (not_le.1 fun h7 => ?_) (hD ⟨k, i⟩)
    dsimp only at h7
    obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
      ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
    exact absurd i.pos (by simp [ho])

/-- **Every normal surface has exactly one vector**: the numbers of its triangles and
quadrilaterals satisfy the conditions on a vector and determine it up to normal isotopy. -/
theorem existsUnique_hasPieceCoordinates {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g)
    {S : Set g.space} (hS : g.IsNormalSurface S) :
    ∃! N : T.NormalSurface, g.HasPieceCoordinates S N.pieceCoordinates := by
  classical
  choose F hfin hdisj hnd hU using hS
  let ty : T.Tet → Set (stdSimplex ℝ (Fin 4)) → Fin 10 := fun _ D =>
    if hD : IsNormalDisc D then hD.exists_isPieceOfType.choose.castLE (by norm_num) else 0
  have hx := g.exists_hasPieceCoordinates_of_pieces (S := S) (fun t => (hfin t).toFinset) ty
    (fun t D hD => by
      have h := hnd t D ((hfin t).mem_toFinset.1 hD)
      rw [show ty t D = h.exists_isPieceOfType.choose.castLE (by norm_num) from dif_pos h]
      exact h.exists_isPieceOfType.choose_spec)
    (fun t => by simpa using hdisj t)
    (fun t => by rw [← hU t, sUnion_eq_biUnion]; simp)
  set x : T.Tet × Fin 10 → ℕ :=
    fun p => ((hfin p.1).toFinset.filter fun D => ty p.1 D = p.2).card
  have ho : ∀ t (o : Fin 3), x (t, o.natAdd 7) = 0 := fun t o => by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun D hD e => ?_)
    have h := hnd t D ((hfin t).mem_toFinset.1 hD)
    rw [show ty t D = h.exists_isPieceOfType.choose.castLE (by norm_num) from dif_pos h] at e
    have := congrArg Fin.val e
    simp only [Fin.val_castLE, Fin.val_natAdd] at this
    omega
  have hc := hx.isCompatible g fun t => by simp [ho]
  let N : T.NormalSurface :=
    { tri := fun t a => x (t, a.castLE (by norm_num))
      quad := fun t j => x (t, (j.natAdd 4).castLE (by norm_num))
      admissible := fun t i j hi hj => by
        by_contra hij
        rcases hc t ((i.natAdd 4).castLE (by norm_num)) ((j.natAdd 4).castLE (by norm_num))
          (by simp [IsMiddleType]) (by simp [IsMiddleType])
          (fun e => hij (Fin.ext (by simpa [Fin.ext_iff] using e))) with h | h
        · exact hi h
        · exact hj h
      matching := fun f c hne => by
        have hne' : T.perm f c ≠ (T.side (f, true)).2 := by
          rw [← T.perm_apex]
          exact (T.perm f).injective.ne hne
        have h := g.arcSum_eq_of_hasPieceCoordinates hx (T.side (f, false)) c
        rw [(hg f).1, (hg f).2] at h
        rw [← arcSum_eq_faceArcs x ho _ hne'.symm, ← arcSum_eq_faceArcs x ho _ hne.symm]
        exact h.symm }
  have hN : N.pieceCoordinates = x := funext fun ⟨t, k⟩ => by
    induction k using Fin.addCases (m := 7) (n := 3) with
    | left k =>
      induction k using Fin.addCases (m := 4) (n := 3) with
      | left a => exact N.pieceCoordinates_tri t a
      | right j => exact N.pieceCoordinates_quad t j
    | right o => exact (N.pieceCoordinates_octagon t o).trans (ho t o).symm
  refine ⟨N, show g.HasPieceCoordinates S N.pieceCoordinates from hN.symm ▸ hx, fun N' h => ?_⟩
  have e : N'.pieceCoordinates = x := TetrahedralGluing.HasPieceCoordinates.unique g h hx
  ext t j
  · rw [← N'.pieceCoordinates_tri, e]
  · rw [← N'.pieceCoordinates_quad, e]

end NormalSurface

end TuraevViro.GluedTetrahedra
