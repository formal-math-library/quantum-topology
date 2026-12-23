/-
Triangulations of the cobordisms in the class of a mapping cylinder.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Equiv

/-!
# Values on mapping cylinders

A cobordism whose class is that of another followed by the mapping cylinder of an isomorphism `q`
of surfaces has a triangulation into the triangulation carried by `q` whose value is the old one
followed by the identification of the state spaces.  In particular a cobordism in the class of a
mapping cylinder is triangulated by a triangulation of the cylinder.

## Main results

* `ShortProofs.TuraevViroExtended.exists_value_vcomp_ofDiffeo`, `exists_value_ofDiffeo_vcomp`:
  after and before the mapping cylinder of an isomorphism.
* `ShortProofs.TuraevViroExtended.exists_value_ofDiffeo`: a cobordism in the class of a mapping
  cylinder.
-/

open scoped Manifold ContDiff
open BordismB BordismB.TwoBordism

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat TuraevViro

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' U : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- A cobordism in the class of `W₀` followed by the mapping cylinder of `q` is triangulated into
the carried triangulation with the value of `W₀` followed by the identification. -/
theorem exists_value_vcomp_ofDiffeo {W₀ : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W₀ T T')
    (q : CollarDiffeo S' U) {W : TwoBordism S U}
    (hW : Class.mk W = Class.vcomp (Class.mk W₀) (Class.ofDiffeo q)) :
    ∃ K' : CobordismTriangulation W T (transportSurface T' q),
      ∀ x, K'.value k Y r D x = transportEquiv T' q k Y (K.value k Y r D x) := by
  rw [← Class.mk_relabelTarget] at hW
  obtain ⟨K', hK'⟩ := exists_value_eq_of_equiv k Y r D (Class.mk_eq_mk_iff.1 hW.symm)
    (relabelTargetTriangulation K q)
  exact ⟨K', fun x => by rw [hK']; exact value_relabelTargetTriangulation K k Y r D q x⟩

/-- A cobordism in the class of the mapping cylinder of `q` followed by `W₀` is triangulated from
the carried triangulation with the value of `W₀` after the identification. -/
theorem exists_value_ofDiffeo_vcomp {W₀ : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
    {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W₀ T T')
    (q : CollarDiffeo S U) {W : TwoBordism U S'}
    (hW : Class.mk W = Class.vcomp (Class.ofDiffeo q.symm) (Class.mk W₀)) :
    ∃ K' : CobordismTriangulation W (transportSurface T q) T',
      ∀ x, K'.value k Y r D (transportEquiv T q k Y x) = K.value k Y r D x := by
  rw [← Class.mk_relabelSource] at hW
  obtain ⟨K', hK'⟩ := exists_value_eq_of_equiv k Y r D (Class.mk_eq_mk_iff.1 hW.symm)
    (relabelSourceTriangulation K q)
  exact ⟨K', fun x => by rw [hK']; exact value_relabelSourceTriangulation K k Y r D q x⟩

/-- A cobordism in the class of the mapping cylinder of `q` is triangulated by a triangulation of
the cylinder, with its value followed by the identification. -/
theorem exists_value_ofDiffeo {T T' : SurfaceTriangulation reversed S p}
    (K : CobordismTriangulation (TwoBordism.cylinder S) T T') (q : CollarDiffeo S U)
    {W : TwoBordism S U} (hW : Class.mk W = Class.ofDiffeo q) :
    ∃ K' : CobordismTriangulation W T (transportSurface T' q),
      ∀ x, K'.value k Y r D x = transportEquiv T' q k Y (K.value k Y r D x) :=
  exists_value_vcomp_ofDiffeo k Y r D K q (hW.trans (Class.id_vcomp _).symm)

end ShortProofs.TuraevViroExtended
