import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.RingTheory.SymmetricAlgebraFibres
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.SmoothOverlaps

/-!
# Values at points of functions on the singularities

Let functions on the singularities of smooth charts act on a sheaf. If functions on the charts agree
on overlaps up to nilpotent ones, then the values at a closed point of the maps given by their
powers do not depend on the chart.

## Main result

* `SatakeTheory.MainEquivalence.edgeHom_act_pow_eq`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack DG

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S : Prestack k}
  {M : StableHomotopy (isStableCategory_qcoh S)}
  {act : ∀ (y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) (d : ℕ),
    SingularityRing (smoothAlgebra y) →+ ChartHom M (2 * d : ℤ) (smoothPoint y)}
  (hact : ∀ {y y' : (smoothPoints S : SSet.{u + 1}) _⦋0⦌} (e : Edge y y')
    (φ : smoothAlgebra y ⟶ smoothAlgebra y'),
    (algebraEdge φ).edge = (smoothPoints.algebra S).app _ e.edge →
      ∀ x x', singularCodifferential φ x' = singularityProjection φ x → ∀ d : ℕ,
        edgeHom (e.map ((smoothPoints S).ι ≫ dgPoints.point S)) (act y d x) = act y' d x')
  {s : DiscretePoint S.proj} (hs : Function.Bijective (algebraMap k s.R))
  (hact' : ∀ (y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) (ε : Edge (smoothPoint y) s.pt) (d : ℕ),
    ∀ g ∈ (RingHom.ker (smoothValue y ε)).map
      (algebraMap _ (SingularityRing (smoothAlgebra y))), edgeHom ε (act y d g) = 0)
  {f : ∀ y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌, SingularityRing (smoothAlgebra y)}
  (hf : ∀ {y y' : (smoothPoints S : SSet.{u + 1}) _⦋0⦌} (e : Edge y y')
    (φ : smoothAlgebra y ⟶ smoothAlgebra y'),
    (algebraEdge φ).edge = (smoothPoints.algebra S).app _ e.edge →
      ∃ g, singularCodifferential φ g = singularityProjection φ (f y) ∧ IsNilpotent (g - f y'))

include hs in
/-- The functions on a chart that vanish at a point over `k` are a maximal ideal. -/
theorem isMaximal_ker_smoothValue {y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌}
    (ε : Edge (smoothPoint y) s.pt) : (RingHom.ker (smoothValue y ε)).IsMaximal := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k s.R) hs
  have h : RingHom.ker (smoothValue y ε) =
      RingHom.ker (e.symm.toAlgHom.comp (smoothValue y ε)) := by
    ext r
    simp [RingHom.mem_ker]
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun r =>
    ⟨algebraMap k _ r, (e.symm.toAlgHom.comp (smoothValue y ε)).commutes r⟩

include hact hs hact' hf in
/-- **The values at a point** of powers of functions that agree on overlaps do not depend on the
chart. -/
theorem edgeHom_act_pow_eq (n d : ℕ) {y y' : (smoothPoints S : SSet.{u + 1}) _⦋0⦌}
    (ε : Edge (smoothPoint y) s.pt) (ε' : Edge (smoothPoint y') s.pt) :
    edgeHom ε (act y d (f y ^ n)) = edgeHom ε' (act y' d (f y' ^ n)) := by
  obtain ⟨z, e, e', δ, ⟨σ⟩, ⟨σ'⟩⟩ := exists_smooth_overlap ε ε'
  have key {y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌} (e : Edge y z)
      {ε : Edge (smoothPoint y) s.pt}
      (σ : Edge.CompStruct (e.map ((smoothPoints S).ι ≫ dgPoints.point S)) δ ε) :
      edgeHom ε (act y d (f y ^ n)) = edgeHom δ (act z d (f z ^ n)) := by
    obtain ⟨φ, hφ⟩ := exists_algebraMap_of_edge (e.map (smoothPoints S).ι)
    obtain ⟨g, hg, hn⟩ := hf e φ hφ
    have := isMaximal_ker_smoothValue hs δ
    have h : IsNilpotent (g ^ n - f z ^ n) := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow g (f z) n
      exact hc ▸ (Commute.all _ _).isNilpotent_mul_right hn
    have h₀ := hact' z δ d _ (SymmetricAlgebra.nilradical_le_map (RingHom.ker (smoothValue z δ)) h)
    rw [← edgeHom_edgeHom σ, hact e φ hφ (f y ^ n) (g ^ n) (by rw [map_pow, map_pow, hg]) d]
    have h₁ : act z d (g ^ n) = act z d (f z ^ n) + act z d (g ^ n - f z ^ n) := by
      rw [← map_add, add_sub_cancel]
    exact (congrArg (edgeHom δ) h₁).trans ((restrictHom_add _ _ _ _).trans
      ((congrArg (_ + ·) h₀).trans (add_zero _)))
  exact (key e σ).trans (key e' σ').symm

end SatakeTheory.MainEquivalence

end
