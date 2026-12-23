import Canon.Bridge.Proofs.Manifold3.HakenSurface
import Canon.Bridge.Proofs.Surface.HyperellipticCentre
import Canon.Bridge.Proofs.Surface.OfType

/-!
# Hyperelliptic involutions: two definitions agree

Both `Canon.MappingClassGroup.IsHyperellipticInvolution` and `Surface.IsHyperellipticInvolution`
ask a mapping class to be the class of an orientation preserving involution with `2 g + 2` fixed
points.  The first one is a predicate for any oriented manifold and says that this is a closed
surface of genus `g`; the second one starts from such a surface.  On compact smooth surfaces, where
the two mapping class groups are isomorphic by the identity on representatives, they agree.
-/

open scoped Manifold ContDiff

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- A compact Hausdorff oriented smooth surface is of type `(g, 0)`, read through its first
homology, exactly when it is homeomorphic to the standard closed surface of genus `g`. -/
theorem isSurfaceOfType_iff_isOfType [CompactSpace S] [T2Space S]
    (o : Manifold.Orientation (𝓡 2) S) :
    Canon.IsSurfaceOfType g 0 S ↔ Surface.IsOfType S g 0 0 := by
  refine ⟨fun h => ?_, fun h => h.isSurfaceOfType⟩
  obtain ⟨T, Φ, -⟩ := o.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have hT : Canon.IsSurfaceOfType g 0 T.carrier := h.of_homeomorph Φ.toHomeomorph
  have := hT.connectedSpace
  have := hT.orientable.1.secondCountable
  obtain ⟨n, hn⟩ := Surface.exists_isOfType_closed hT.orientable
  obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
  obtain ⟨a⟩ := hT.firstHomology x
  obtain ⟨b⟩ := hn.isSurfaceOfType.firstHomology x
  obtain rfl : n = g := by
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    omega
  exact hn.of_homeomorph Φ.toHomeomorph.symm

/-- A diffeomorphism of a closed oriented surface of genus `g` is hyperelliptic in one sense exactly
when it is so in the other. -/
theorem isHyperellipticDiffeo_iff (Sg : Surface.ClosedOriented S g)
    (τ : Surface.diffeoGroup Sg.orientation (∅ : Set S)) :
    Surface.IsHyperellipticDiffeo Sg τ ↔
      Canon.IsHyperellipticDiffeomorphism g
        (Surface.diffeoGroupEquivOther Sg.orientation ∅ τ) := by
  have hinv : (∀ x, (τ : S ≃ₜ S) ((τ : S ≃ₜ S) x) = x) ↔ τ * τ = 1 :=
    ⟨fun h => Subtype.ext (Homeomorph.ext h), fun h x =>
      congrArg (fun f : Surface.diffeoGroup Sg.orientation (∅ : Set S) => (f : S ≃ₜ S) x) h⟩
  rw [Surface.IsHyperellipticDiffeo, Canon.IsHyperellipticDiffeomorphism, ← map_mul,
    EmbeddingLike.map_eq_one_iff, hinv]
  exact ⟨fun h => ⟨Sg.isOfType.isSurfaceOfType, h⟩, fun h => h.2⟩

variable [CompactSpace S] [T2Space S]

/-- **Hyperelliptic involutions agree** on a closed oriented surface of genus `g`: the isomorphism
of the two mapping class groups, which is the identity on representatives, takes the hyperelliptic
involutions of one definition to those of the other. -/
theorem isHyperellipticInvolution_iff (Sg : Surface.ClosedOriented S g)
    (c : Surface.Mod Sg.orientation (∅ : Set S)) :
    Surface.IsHyperellipticInvolution Sg c ↔
      Canon.MappingClassGroup.IsHyperellipticInvolution g
        (Surface.modEquivOther Sg.orientation c) := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨_, (isHyperellipticDiffeo_iff Sg τ).1 hτ, rfl⟩
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨τ, rfl⟩ := (Surface.diffeoGroupEquivOther Sg.orientation (∅ : Set S)).surjective φ
    exact ⟨τ, (isHyperellipticDiffeo_iff Sg τ).2 hφ,
      (Surface.modEquivOther Sg.orientation).injective h⟩

/-- The same for every compact oriented smooth surface: a mapping class is a hyperelliptic
involution of genus `g` in the sense of `Canon.MappingClassGroup` exactly when the surface is the
closed surface of genus `g` and the class is a hyperelliptic involution of it. -/
theorem isHyperellipticInvolution_modEquivOther_iff (o : Manifold.Orientation (𝓡 2) S)
    (c : Surface.Mod o (∅ : Set S)) :
    Canon.MappingClassGroup.IsHyperellipticInvolution g (Surface.modEquivOther o c) ↔
      ∃ h : Surface.IsOfType S g 0 0, Surface.IsHyperellipticInvolution ⟨o, h⟩ c := by
  constructor
  · intro hc
    have h : Surface.IsOfType S g 0 0 := by
      obtain ⟨φ, hφ, -⟩ := hc
      exact (isSurfaceOfType_iff_isOfType o).1 hφ.1
    exact ⟨h, (isHyperellipticInvolution_iff ⟨o, h⟩ c).2 hc⟩
  · rintro ⟨h, hc⟩
    exact (isHyperellipticInvolution_iff ⟨o, h⟩ c).1 hc

end Published3.Links
