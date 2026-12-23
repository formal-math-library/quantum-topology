/-
Dehn fillings along tori with coordinates.
-/
import Canon.Bridge.Proofs.Manifold.DehnFilling

/-!
# The two notions of a Dehn filling agree

`Manifold3.IsDehnFilling N T c M` fills boundary components `T i` of a 3-manifold `N` so that
parametrised curves `c i` bound discs; `Canon.IsDehnFilling e s M` fills tori parametrised by
embeddings `e i` along slopes `s i`. On boundary components the two relations agree: the slope of
the coprime numbers `p` and `q` is the class of the curve `u ↦ (u ^ q, u ^ p)` on the torus.

## Main results

* `SharedLemmasB.isDehnFilling_iff`.
-/

open Set Topology

namespace SharedLemmasB

variable {ι N M : Type*} [Finite ι] [TopologicalSpace N] [TopologicalSpace M]

/-- **The two notions of a Dehn filling agree.** A space is the filling of a 3-manifold along
coordinate tori that are components of its boundary, with the slopes of coprime pairs, in the one
sense exactly when it is so in the other. -/
theorem isDehnFilling_iff (hN : TopManifold.IsTopologicalManifold 3 N) {e : ι → Canon.Torus → N}
    (he : ∀ i, IsEmbedding (e i))
    (hT : ∀ i, ∃ x ∈ TopManifold.boundary 3 N,
      range (e i) = connectedComponentIn (TopManifold.boundary 3 N) x)
    {p q : ι → ℤ} (hpq : ∀ i, IsCoprime (p i) (q i)) :
    Manifold3.IsDehnFilling N (fun i => range (e i))
        (fun i u => e i (Canon.torusCurve (p i) (q i) u)) M ↔
      Canon.IsDehnFilling e (fun i => Canon.Slope.ofCoprime (p i) (q i) (hpq i)) M := by
  constructor
  · rintro ⟨-, -, j, g, hg⟩
    exact ⟨j, _, hg.isDehnFillingBy he (fun _ => rfl) (k := fun i => Canon.torusCurve (p i) (q i))
      (fun _ _ => rfl) fun i => ⟨_, rfl⟩⟩
  · rintro ⟨j, h, hf⟩
    exact ⟨hN, hT, j, hf.exists_isDehnFillingGluing⟩

end SharedLemmasB
