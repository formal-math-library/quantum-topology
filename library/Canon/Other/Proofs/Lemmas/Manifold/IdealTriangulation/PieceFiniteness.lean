import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Developing

/-!
# Pieces are locally finite

Near each point of a crossing covering, and hence along a compact path in it, only finitely many
sheets of faces occur.

## Main results

* `Canon.IdealTriangulation.finite_sheets_of_isCompact`
-/

noncomputable section

open scoped Topology
open Set Filter

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S} {A : Type*}
  {w : Fin T.numFaces → Fin 3 → Equiv.Perm A} [TopologicalSpace A] [DiscreteTopology A]

/-- Near a point only finitely many sheets of pieces occur. -/
lemma exists_finite_eventually_inPiece (e : T.CrossingSpace w) :
    ∃ B : Set A, B.Finite ∧ ∀ᶠ e' in 𝓝 e, ∀ f y a, InPiece e' f y a → a ∈ B := by
  have hproj : ∀ {U : Set S.carrier}, IsOpen U → (T.crossingProj w e).1 ∈ U →
      ∀ᶠ e' in 𝓝 e, (T.crossingProj w e').1 ∈ U := fun hU hx =>
    ((continuous_subtype_val.comp (T.isCoveringMap_crossingProj w).continuous).continuousAt
      ).preimage_mem_nhds (hU.mem_nhds hx)
  rcases T.exists_mem_openFace_or_edgeStar (T.crossingProj w e).2 with ⟨g, hg⟩ | ⟨i, hi⟩
  · refine ⟨{T.sheet w (.inl g) e}, finite_singleton _, ?_⟩
    filter_upwards [hproj (T.isOpen_openFace g) hg,
      T.eventually_sheet_eq w (c := .inl g) (e := e) hg] with e' he' hs f y a hp
    obtain ⟨hy, hyx, ⟨hyi, ha⟩ | ⟨k, hk, -⟩⟩ := hp
    · obtain ⟨z, hz, hzx⟩ := he'
      obtain ⟨rfl, -⟩ := T.eq_of_face_eq_interior hy hz (hyx.trans hzx.symm)
      exact ha.symm.trans hs
    · exact (disjoint_left.1 (T.edge_face_disjoint _ g) ((T.face_side f k).mapsTo hk)
        (hyx.symm ▸ he')).elim
  · refine ⟨range fun p : Fin T.numFaces × Fin 3 => (w p.1 p.2)⁻¹ (T.sheet w (.inr i) e),
      finite_range _, ?_⟩
    filter_upwards [hproj (T.isOpen_edgeStar i) hi,
      T.eventually_sheet_eq w (c := .inr i) (e := e) hi] with e' he' hs f y a hp
    obtain ⟨hy, hyx, ⟨hyi, ha⟩ | ⟨k, hk, ha⟩⟩ := hp
    · obtain ⟨k, hk, hx⟩ := T.exists_sector_of_mem_edgeStar he' ⟨y, hyi, hyx⟩
      refine ⟨(f, k), ?_⟩
      have h := T.sheet_edgeStar w hx
      rw [hk, hs, ha] at h
      simp [h]
    · obtain rfl : T.side f k = i := by_contra fun hne => by
        have hin : T.face f y ∈ (T.edge (T.side f k)).inner := (T.face_side f k).mapsTo hk
        simp only [edgeStar, mem_union, mem_iUnion] at he'
        rcases he' with h' | ⟨⟨c, j⟩, -, y', hy', e₁⟩
        · exact disjoint_left.1 (T.edge_disjoint hne) hin (hyx ▸ h')
        · exact disjoint_left.1 (T.edge_face_disjoint _ c) hin ⟨y', hy'.1, e₁.trans hyx.symm⟩
      exact ⟨(f, k), by simp [← hs, ha]⟩

/-- Along a compact piece of a path in the covering only finitely many sheets of pieces occur. -/
theorem finite_sheets_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {G : X → T.CrossingSpace w} (hG : ContinuousOn G K) :
    {a : A | ∃ x ∈ K, ∃ f y, InPiece (G x) f y a}.Finite := by
  refine hK.induction_on (p := fun s => {a : A | ∃ x ∈ s, ∃ f y, InPiece (G x) f y a}.Finite)
    ?_ (fun s t hst ht => ht.subset fun a ⟨x, hx, h⟩ => ⟨x, hst hx, h⟩) (fun s t hs ht => ?_)
    fun x hx => ?_
  · simp
  · refine (hs.union ht).subset ?_
    rintro a ⟨x, hx | hx, h⟩
    exacts [.inl ⟨x, hx, h⟩, .inr ⟨x, hx, h⟩]
  · obtain ⟨B, hB, hev⟩ := exists_finite_eventually_inPiece (G x)
    exact ⟨_, (hG x hx).eventually hev, hB.subset fun a ⟨x', hx', f, y, h⟩ => hx' f y a h⟩

end Canon.IdealTriangulation

end
