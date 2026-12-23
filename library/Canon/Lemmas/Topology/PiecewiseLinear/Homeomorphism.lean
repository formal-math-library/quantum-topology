import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.Topology.PiecewiseLinear.MapToComplex
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Piecewise linear homeomorphisms of finite complexes

Between finite complexes the piecewise linear homeomorphisms are the piecewise linear equivalences
by which combinatorial balls and spheres are defined.

* `Geometry.SimplicialComplex.isPLHomeomorphism_iff_exists_plEquiv`: the two notions agree.
* `Geometry.SimplicialComplex.IsCombinatorialBall.iff_exists_isPLHomeomorphism`,
  `Geometry.SimplicialComplex.IsCombinatorialSphere.iff_exists_isPLHomeomorphism`: the balls and the
  spheres are the complexes piecewise linearly homeomorphic to one of them.
-/

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- **Piecewise linear homeomorphisms of finite complexes** are the piecewise linear
equivalences. -/
theorem isPLHomeomorphism_iff_exists_plEquiv (hK : K.faces.Finite) (hL : L.faces.Finite)
    {e : K.space ≃ L.space} : IsPLHomeomorphism e ↔ ∃ f : PLEquiv K L, f.toEquiv = e := by
  rw [IsPLHomeomorphism, isPiecewiseLinear_iff_isPLMap hK hL, isPiecewiseLinear_iff_isPLMap hL hK]
  exact ⟨fun h => ⟨⟨e, h.1, h.2⟩, rfl⟩, fun ⟨f, hf⟩ => hf ▸ ⟨f.isPLMap_toFun, f.isPLMap_invFun⟩⟩

/-- If `L` is piecewise linearly equivalent to `M`, then the finite complexes equivalent to `M` are
those piecewise linearly homeomorphic to `L`. -/
theorem PLEquiv.nonempty_iff_exists_isPLHomeomorphism {G : Type*} [AddCommGroup G] [Module ℝ G]
    {M : SimplicialComplex ℝ G} (f : PLEquiv L M) (hK : K.faces.Finite) :
    Nonempty (PLEquiv K M) ↔ ∃ e : K.space ≃ L.space, IsPLHomeomorphism e := by
  have hL : L.faces.Finite := f.isPLMap_toFun.1
  exact ⟨fun ⟨g⟩ => ⟨_, (isPLHomeomorphism_iff_exists_plEquiv hK hL).2 ⟨g.trans f.symm, rfl⟩⟩,
    fun ⟨_, he⟩ => ((isPLHomeomorphism_iff_exists_plEquiv hK hL).1 he).elim fun g _ => ⟨g.trans f⟩⟩

/-- The combinatorial `n`-balls are the finite complexes piecewise linearly homeomorphic to one of
them. -/
theorem IsCombinatorialBall.iff_exists_isPLHomeomorphism {n : ℕ} (hL : L.IsCombinatorialBall n)
    (hK : K.faces.Finite) :
    K.IsCombinatorialBall n ↔ ∃ e : K.space ≃ L.space, IsPLHomeomorphism e :=
  hL.some.nonempty_iff_exists_isPLHomeomorphism hK

/-- The combinatorial `n`-spheres are the finite complexes piecewise linearly homeomorphic to one of
them. -/
theorem IsCombinatorialSphere.iff_exists_isPLHomeomorphism {n : ℕ}
    (hL : L.IsCombinatorialSphere n) (hK : K.faces.Finite) :
    K.IsCombinatorialSphere n ↔ ∃ e : K.space ≃ L.space, IsPLHomeomorphism e :=
  hL.some.nonempty_iff_exists_isPLHomeomorphism hK

end Geometry.SimplicialComplex
