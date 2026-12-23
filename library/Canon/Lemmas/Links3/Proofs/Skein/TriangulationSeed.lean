import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Bridge.Proofs.MullerSkein.Transport

/-!
# The quantum seed of a triangulated marked surface

Each official triangulation of a marked surface `M` with its marked points on the boundary gives a
`Canon.IdealTriangulation` with the same edges, and the official skein algebra of `M` is isomorphic
to its algebra of links, edge classes to the classes of the edges. Along this isomorphism and the
renaming of the indices the quantum seeds `Canon.IdealTriangulation.IsTriangulationSeed` in a skew
field of fractions are the official ones.

## Main results

* `Published3.Links.TriangulationSeed.isTriangulationSeed_iff`
* `Published3.Links.TriangulationSeed.exists_isTriangulationSeed_iff`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published3.Links.TriangulationSeed

open Canon.MarkedSurface Skein.MullerSkein Cluster

/-- The mutable indices are renamed to the mutable ones. -/
theorem apply_mem_map_iff {ι E : Type*} (s : Finset ι) (e : ι ≃ E) (i : ι) :
    e i ∈ s.map e.toEmbedding ↔ i ∈ s := by
  simp

variable {M : Canon.MarkedSurface} {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  {R : Type*} [CommRing R] {v : Rˣ} {K : Type*} [DivisionRing K] [Algebra R K]

section Matrices

variable {U : TopologicalSpace.Opens M.carrier} (T : Surface.IdealTriangulation U F E)
  (T' : Canon.IdealTriangulation M) (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)

/-- A seed with renamed indices has the data of the triangulation `T` exactly when the seed has
those of the triangulation `T'` with the same sides. -/
theorem isSeedOf_ofOther_iff (hside : ∀ f k, eE (T'.side f k) = T.side (eF f) k)
    (Q : Canon.QuantumSeed v K T'.gluing.interiorEdges) (y : E → K) :
    IsTriangulationSeed.IsSeedOf (QuantumSeed.ofOther eE (apply_mem_map_iff _ eE) Q) T y ↔
      Q.B = T'.gluing.clusterExchangeMatrix ∧ Q.Λ = T'.gluing.orientationMatrix ∧
        ∀ i, Q.M (Pi.single i 1) = y (eE i) := by
  have hint : ∀ i, i ∈ T'.gluing.interiorEdges ↔ ¬T.IsBoundaryEdge (eE i) :=
    T'.gluing.mem_interiorEdges_iff eE eF hside
  have hB : ∀ i (j : T'.gluing.interiorEdges), T'.gluing.clusterExchangeMatrix i j =
      T.exchangeMatrix (eE i) ⟨eE j, (hint j).1 j.2⟩ := fun i j => by
    show -T'.gluing.skewAdjacency i _ = T.skewAdjacency (eE i) (eE j)
    rw [T'.gluing.skewAdjacency_eq_neg_of_labelling eE eF hside, neg_neg]
    rfl
  have hΛ : ∀ i j, T'.gluing.orientationMatrix i j = T.orientationMatrix (eE i) (eE j) :=
    T'.gluing.orientationMatrix_eq_of_labelling eE eF hside
  have hs : ∀ i, (Pi.single (eE i) (1 : ℤ) : E → ℤ) ∘ eE = Pi.single i 1 := fun i => by
    funext j
    simp [Pi.single_apply]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨?_, ?_, fun i => ?_⟩
    · ext i j
      rw [hB, ← h1 _ _ _ ((apply_mem_map_iff _ eE _).2 j.2)]
      show _ = Q.B (eE.symm (eE i)) ((QuantumSeed.indexEquiv eE _).symm ⟨eE j, _⟩)
      rw [eE.symm_apply_apply]
      congr 1
      exact Subtype.ext (by simp)
    · ext i j
      rw [hΛ, ← h2]
      show _ = Q.Λ (eE.symm (eE i)) (eE.symm (eE j))
      simp
    · rw [← h3, ← hs]
      rfl
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => ?_, fun a b hb hb' => ?_, ?_, fun a => ?_⟩
    · obtain ⟨i, rfl⟩ := eE.surjective a
      rw [apply_mem_map_iff, hint]
    · obtain ⟨i, rfl⟩ := eE.surjective a
      obtain ⟨j, rfl⟩ := eE.surjective b
      show Q.B (eE.symm (eE i)) ((QuantumSeed.indexEquiv eE _).symm ⟨eE j, hb'⟩) = _
      rw [h1, hB]
      congr 1
      · simp
      · exact Subtype.ext (by simp)
    · ext a b
      show Q.Λ (eE.symm a) (eE.symm b) = _
      rw [h2, hΛ]
      simp
    · obtain ⟨i, rfl⟩ := eE.surjective a
      show Q.M (Pi.single (eE i) 1 ∘ eE) = _
      rw [hs, h3]

end Matrices

variable {T : Surface.IdealTriangulation M.punctured F E} {T' : Canon.IdealTriangulation M}
  {eE : Fin T'.numEdges ≃ E} {eF : Fin T'.numFaces ≃ F}

/-- Along an isomorphism which takes the links of each edge to the class of the edge, the quantum
seeds of a triangulation in a skew field of fractions of the skein algebra are the official ones. -/
theorem isTriangulationSeed_iff (hM : M.BoundaryMarked)
    (hT : IsTriangulation (Manifold.Orientation.ofOther M.orientation) T)
    (hside : ∀ f k, eE (T'.side f k) = T.side (eF f) k)
    (ψ : MullerAlgebra M R v →ₐ[R] Skein.MullerSkein
      (Manifold.Orientation.ofOther M.orientation) ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2))
    (hψ : ∀ i L x, T'.IsEdgeLink i L →
      (IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T (eE i) x ↔
        x = ψ (MullerAlgebra.mk R v L)))
    {φ : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
      ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2) →ₐ[R] K}
    (hφ : IsSkewFieldOfFractions φ.toRingHom)
    (Q : Canon.QuantumSeed v K T'.gluing.interiorEdges) :
    T'.IsTriangulationSeed (φ.comp ψ) Q ↔
      IsTriangulationSeed (Manifold.Orientation.ofOther M.orientation) v T φ
        (QuantumSeed.ofOther eE (apply_mem_map_iff _ eE) Q) := by
  choose Ln hLn using fun i => T'.exists_isEdgeLink hM i
  have hx : ∀ x : E → Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
      ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2),
      (∀ e, IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T e (x e)) ↔
        ∀ i, x (eE i) = ψ (MullerAlgebra.mk R v (Ln i)) := fun x =>
    ⟨fun h i => (hψ i _ _ (hLn i)).1 (h _), fun h e => by
      obtain ⟨i, rfl⟩ := eE.surjective e
      exact (hψ i _ _ (hLn i)).2 (h i)⟩
  have hL : ∀ i L, T'.IsEdgeLink i L →
      ψ (MullerAlgebra.mk R v L) = ψ (MullerAlgebra.mk R v (Ln i)) := fun i L h =>
    (hψ i _ _ (hLn i)).1 ((hψ i L _ h).2 rfl)
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨hT, hφ, fun e => ?_, fun x h => (isSeedOf_ofOther_iff T T' eE eF hside Q _).2
      ⟨h1, h2, fun i => ?_⟩⟩
    · obtain ⟨i, rfl⟩ := eE.surjective e
      exact ⟨_, (hψ i _ _ (hLn i)).2 rfl⟩
    · rw [(hx x).1 h]
      exact (h3 i).2 _ (hLn i)
  · rintro ⟨-, -, -, h⟩
    obtain ⟨h1, h2, h3⟩ := (isSeedOf_ofOther_iff T T' eE eF hside Q _).1
      (h (fun e => ψ (MullerAlgebra.mk R v (Ln (eE.symm e)))) ((hx _).2 fun i => by simp))
    refine ⟨hM, h1, h2, fun i => ⟨⟨_, hLn i⟩, fun L hL' => ?_⟩⟩
    rw [h3, eE.symm_apply_apply, AlgHom.comp_apply, hL i L hL']

/-- **Each official triangulation** `T` of a marked surface comes with a triangulation `T'` with the
same edges and sides and with an isomorphism of the skein algebras which takes the links of each
edge to the class of the edge, and their quantum seeds are the same. -/
theorem exists_isTriangulationSeed_iff (hM : M.BoundaryMarked)
    (T : Surface.IdealTriangulation M.punctured F E)
    (hT : IsTriangulation (Manifold.Orientation.ofOther M.orientation) T) (v : Rˣ) :
    ∃ (T' : Canon.IdealTriangulation M) (eE : Fin T'.numEdges ≃ E) (eF : Fin T'.numFaces ≃ F)
      (ψ : MullerAlgebra M R v ≃ₐ[R] Skein.MullerSkein
        (Manifold.Orientation.ofOther M.orientation) ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2)),
      (∀ f k, eE (T'.side f k) = T.side (eF f) k) ∧
      (∀ i, (T'.edge i).inner = Subtype.val '' T.edgeSet (eE i)) ∧
      (∀ i L, T'.IsEdgeLink i L → IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T
        (eE i) (ψ (MullerAlgebra.mk R v L))) ∧
      ∀ {K : Type*} [DivisionRing K] [Algebra R K]
        (φ : Skein.MullerSkein (Manifold.Orientation.ofOther M.orientation)
          ((M.punctured : Set M.carrier)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom → ∀ Q : Canon.QuantumSeed v K T'.gluing.interiorEdges,
          T'.IsTriangulationSeed (φ.comp ψ.toAlgHom) Q ↔
            IsTriangulationSeed (Manifold.Orientation.ofOther M.orientation) v T φ
              (QuantumSeed.ofOther eE (apply_mem_map_iff _ eE) Q) := by
  obtain ⟨o', ho', hs⟩ := hT.2.2.2.1
  obtain ⟨T', eE, eF, hside, hface, hinner⟩ := T.exists_other ho' hs
  obtain ⟨ψ, hψ, hval⟩ := T'.exists_bijective_algHom_liftValue hM v
  have hc : (M.punctured : Set M.carrier)ᶜ = M.marked := compl_compl _
  obtain ⟨hid, hid'⟩ : Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier)
        (M.punctured : Set M.carrier)ᶜ id ∧
      Skein.IsMarkedInclusion (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther M.orientation) (M.punctured : Set M.carrier)ᶜ
        (M.marked : Set M.carrier) id := by
    rw [hc, and_self_iff]
    exact ⟨contMDiff_id, Function.injective_id, fun x => Manifold.Orientation.preservesAt_id _ x,
      fun _ h => h, fun _ _ h => h, fun _ _ _ _ h => h⟩
  have hbij : Function.Bijective (map hid R (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hid hid' (fun _ => rfl) _),
      Function.RightInverse.surjective (map_leftInverse hid' hid (fun _ => rfl) _)⟩
  let Ψ := AlgEquiv.ofBijective ((map hid R (v ^ 2)).comp ψ) (hbij.comp hψ)
  have hΨ : ∀ i L x, T'.IsEdgeLink i L →
      (IsEdgeClass (Manifold.Orientation.ofOther M.orientation) v T (eE i) x ↔
        x = Ψ (MullerAlgebra.mk R v L)) := fun i L x hL =>
    T'.isEdgeClass_iff_of_forall_exists T eE hM hT Ψ.toAlgHom (fun i x hx => by
      obtain ⟨L, hL, hxL⟩ := T.exists_isEdgeLink_of_isEdgeClass hM ho' hs eE eF hside hface
        (hasLiftExchange hM v) hid (fun _ => rfl) hx
      exact ⟨L, hL, hxL.trans (congrArg _ (hval L).symm)⟩) hL x
  exact ⟨T', eE, eF, Ψ, hside, hinner, fun i L hL => (hΨ i L _ hL).2 rfl, fun φ hφ Q =>
    isTriangulationSeed_iff hM hT hside Ψ.toAlgHom hΨ hφ Q⟩

end Published3.Links.TriangulationSeed
