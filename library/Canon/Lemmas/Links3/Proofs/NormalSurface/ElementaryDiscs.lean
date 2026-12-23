import Canon.Lemmas.NormalSurfaces.Counting.Components
import Canon.Lemmas.Topology.FinitePieces
import Canon.Published3.NormalSurface.ElementaryDisc

/-!
# The pieces of a normal surface are its elementary discs

The proofs that count the components of a normal surface work with coordinates `x`. A piece is a
tetrahedron, one of the ten types of discs and a number below the coordinate of this type, and the
arcs of the pieces are numbered, too. For a surface with the coordinates `x` the pieces are the
elementary discs, and two pieces share an arc exactly when the discs are adjacent.

## Main results

* `Published3.Links.ElementaryDiscs.exists_discEquiv`
-/

open Set NormalSurface NormalSurfaces NormalSurfaces.OrbitCount TetrahedralGluing

namespace Published3.Links.ElementaryDiscs

/-- In a set with finitely many closed connected pieces the components are the pieces. -/
theorem mk_eq_mk_iff {X ι : Type*} [TopologicalSpace X] [Finite ι] {C : ι → Set X} {A : Set X}
    (hcl : ∀ i, IsClosed (C i)) (hC : ∀ i, IsPreconnected (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (hA : A = ⋃ i, C i) {i : ι} {y z : A}
    (hy : y.1 ∈ C i) : ConnectedComponents.mk z = ConnectedComponents.mk y ↔ z.1 ∈ C i := by
  have hsub : C i ⊆ A := hA ▸ subset_iUnion C i
  rw [ConnectedComponents.coe_eq_coe']
  constructor
  · intro hz
    refine FinitePieces.subset_of_inter_nonempty hcl hd (isPreconnected_connectedComponent.image
      _ continuous_subtype_val.continuousOn) ?_ ⟨y, ⟨y, mem_connectedComponent, rfl⟩, hy⟩
      ⟨z, hz, rfl⟩
    rintro _ ⟨w, -, rfl⟩
    exact hA ▸ w.2
  · intro hz
    refine IsPreconnected.subset_connectedComponent (s := Subtype.val ⁻¹' C i) ?_ hy hz
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact hC i

variable {n : ℕ} {G : PartialGluing n} {S : Set G.space} {x : Fin n × Fin 10 → ℕ}

/-- The points of an elementary disc. -/
def points (D : ElementaryDisc G S) : Set (stdSimplex ℝ (Fin 4)) :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {D.component})

/-- **The pieces are the elementary discs.** Let `S` meet each tetrahedron `t` in `x (t, k)` discs
of each type `k`, at most one of them an octagon. Pieces that share an arc are adjacent discs, and
adjacent discs are adjacent pieces. -/
theorem exists_discEquiv
    (h : ∀ t, ∃ D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
      (∀ p, IsPieceOfType p.1 (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
        {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    ∃ e : allPieces x ≃ ElementaryDisc G S,
      (∀ p, (e p).tetrahedron = p.1.1 ∧ IsPieceOfType p.1.2.1 (points (e p))) ∧
        (∀ p q a b i, SharesArc G x p.1 q.1 a b i → (e p).Adjacent (e q)) ∧
          ∀ p q, (e p).Adjacent (e q) → Adjacent G x p.1 q.1 := by
  obtain ⟨D, L, hD, hemp, hd, hU, hL, hLp, hglue⟩ := exists_numberedPieces h hoct
  have hmem {p : Piece n} {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D p) : p ∈ allPieces x :=
    by_contra fun hp => by simp [hemp p hp] at hy
  have hball (p : allPieces x) : IsClosed (D p) ∧ IsConnected (D p) := by
    obtain ⟨φ, face, hφ⟩ := exists_piece_polygon (hD p.1 p.2)
    rw [← hφ.image_eq]
    exact ⟨((isCompact_closedBall _ _).image_of_continuousOn hφ.continuousOn).isClosed,
      ((convex_closedBall _ _).isConnected ⟨0, by simp⟩).image _ hφ.continuousOn⟩
  have hmk (p : allPieces x) {y z : {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨p.1.1, y⟩ ∈ S}}
      (hy : y.1 ∈ D p) : ConnectedComponents.mk z = ConnectedComponents.mk y ↔ z.1 ∈ D p := by
    refine mk_eq_mk_iff (C := fun q : {q : allPieces x // q.1.1 = p.1.1} => D q.1)
      (A := {y | Quot.mk G.Glued ⟨p.1.1, y⟩ ∈ S}) (i := ⟨p, rfl⟩) (fun q => (hball q.1).1)
      (fun q => (hball q.1).2.isPreconnected) (fun q r hne => hd _ _ (q.2.trans r.2.symm)
        fun e => hne (Subtype.ext (Subtype.ext e))) ?_ hy
    ext y
    simp only [mem_ofPred_eq, hU, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨q, hq, hy⟩ => ⟨q, hmem hy, hq, hy⟩, fun ⟨q, _, hq, hy⟩ => ⟨q, hq, hy⟩⟩
  choose pt hpt using fun p : allPieces x => (hball p).2.nonempty
  have hS (p : allPieces x) : Quot.mk G.Glued ⟨p.1.1, pt p⟩ ∈ S := (hU _ _).2 ⟨p, rfl, hpt p⟩
  let f (p : allPieces x) : ElementaryDisc G S :=
    ⟨p.1.1, ConnectedComponents.mk ⟨pt p, hS p⟩⟩
  have hf (p : allPieces x) : points (f p) = D p := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmk p (hpt p)).1 hy
    · exact fun hy => ⟨⟨y, (hU _ _).2 ⟨p, rfl, hy⟩⟩, (hmk p (hpt p)).2 hy, rfl⟩
  have hinj : Function.Injective f := fun p q e => by
    by_contra hne
    refine disjoint_left.1 (hd p q (congrArg ElementaryDisc.tetrahedron e)
      fun e => hne (Subtype.ext e)) (hpt p) ?_
    rw [← hf q, ← e, hf]
    exact hpt p
  have hsurj : Function.Surjective f := by
    rintro ⟨t, c⟩
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, rfl, hy⟩ := (hU _ _).1 y.2
    exact ⟨⟨p, hmem hy⟩, congrArg (ElementaryDisc.mk p.1) ((hmk ⟨p, hmem hy⟩ hy).2 (hpt _))⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun p => ⟨rfl, (hf p).symm ▸ hD p.1 p.2⟩, ?_, ?_⟩
  · rintro p q a b i ⟨g, σ, hg, -, hp, hq, hq'⟩
    obtain ⟨w, hw, hw0⟩ := ((hL p.1.1 a).isCornerArc b i hp.lt_arcSum).exists_open_point
    have hwp : w ∈ D p := ((hLp p a).superset
      (mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hp, hw⟩⟩⟩)).1
    have hwq : relabelPoint σ⁻¹ w ∈ D q := ((hLp q g.2).superset
      (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hq', hq ▸ hglue _ _ _ _ hg _ _ _
        hp.lt_arcSum hw⟩⟩⟩)).1
    exact ⟨⟨w, (hU _ _).2 ⟨p, rfl, hwp⟩⟩, ⟨_, (hU _ _).2 ⟨q, rfl, hwq⟩⟩, (hmk p (hpt p)).2 hwp,
      (hmk q (hpt q)).2 hwq, a, g, σ, hg, (hw0 a).2 rfl, hq.symm, fun c => by simp⟩
  · rintro p q ⟨y, z, hy, hz, a, g, σ, hg, hya, hq, hyz⟩
    replace hg : G.pairing (p.1.1, a) = some (g, σ) := hg
    replace hq : g.1 = q.1.1 := hq
    obtain ⟨b, i, hba, hpi, hyL⟩ := exists_arc_of_mem hLp ((hmk p (hpt p)).1 hy) hya
    have hzL := hglue _ a g σ hg b i y hpi.lt_arcSum hyL
    have hyz' : relabelPoint σ⁻¹ y = z.1 := by
      ext c
      obtain ⟨c, rfl⟩ := σ.surjective c
      simpa using (hyz c).symm
    rw [hyz', hq] at hzL
    obtain ⟨c, j, -, hqj, hzL'⟩ := exists_arc_of_mem hLp ((hmk q (hpt q)).1 hz)
      (a := g.2) ((congrArg z.1.1 (G.pairing_opposite _ _ _ hg).symm).trans ((hyz a).trans hya))
    have hlt : i < arcSum x (q.1.1, g.2) (σ b) := by
      have := arcSum_eq_of_hasPieceCoordinates (mirrorDouble G)
        (hasPieceCoordinates_foldMap_preimage G h) ((p.1.1, false), a) b
      simp only [mirrorDouble, mirrorPair_of_some G hg, arcSum_mirrorCoordinates, hq] at this
      exact hpi.lt_arcSum.trans_eq this
    obtain ⟨rfl, rfl⟩ : c = σ b ∧ j = i := by
      by_contra hne
      exact disjoint_left.1 ((hL _ _).disjoint c j hqj.lt_arcSum _ i hlt
        fun e => hne (Prod.mk.inj e)) hzL' hzL
    exact ⟨a, b, j, g, σ, hg, hba, hpi, hq.symm, hqj⟩

end Published3.Links.ElementaryDiscs
