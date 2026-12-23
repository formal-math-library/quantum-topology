import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CoordinateChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetWindow

/-!
# Changes of coordinate keep the Schubert cells

A rational jet of a change of coordinate and an arc gives an automorphism of the lattice ambient,
which carries the point of a loop to that of the arc times the changed loop.  It keeps the closed
points of each Schubert cell.

## Main definitions

* `LanglandsStatement.MatrixRealisation.discJetTranslation ρ N g`: the automorphism.

## Main results

* `LanglandsStatement.MatrixRealisation.discJetTranslation_loopClosedPoint`.
* `LanglandsStatement.MatrixRealisation.discJetTranslation_mem_schubertCell_iff`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel.DiscChange

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (c : DiscChange (CommAlgCat.of k k) (CommAlgCat.of k k))

/-- A change of coordinate moves the point of a cocharacter by an arc. -/
theorem exists_loops_tPow (l : H →ₐc[k] LaurentPolynomial k) : ∃ a : ArcGroup k H k,
    c.loops H (AffineGrassmannian.tPow k H l) =
      AffineGrassmannian.tPow k H l * ArcGroup.toLoopGroup k H k a := by
  let χ : LaurentPolynomial k →ₐ[k] k⟦X⟧ := AddMonoidAlgebra.lift k _ ℤ
    ((Units.coeHom _).comp (zpowersHom _ c.factor))
  have key : c.laurent.comp (LaurentPolynomial.toLaurentSeriesAlgHom k) =
      (toConv (LaurentPolynomial.toLaurentSeriesAlgHom k) *
        toConv ((LaurentSeries.ofPowerSeriesAlgHom k k).comp χ)).ofConv := by
    refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (by ext)
    have ht : LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T n) =
        HahnSeries.single n 1 := (AddMonoidAlgebra.lift_single _ _ _).trans
      ((Algebra.smul_def _ _).trans (by rw [map_one, one_mul]; rfl))
    have hχ : χ (LaurentPolynomial.T n) = (c.factor ^ n).val :=
      (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
    change c.laurent (LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T n)) = _
    rw [ht, c.laurent_single_one]
    simp [AlgHom.convMul_apply, ht, hχ]
  refine ⟨HopfAlgebra.Points.ofAlgHom k H (χ.comp (l : H →ₐ[k] _)),
    Units.ext (WithConv.ofConv_injective ?_)⟩
  change (c.laurent.comp (LaurentPolynomial.toLaurentSeriesAlgHom k)).comp (l : H →ₐ[k] _) = _
  rw [key]
  exact AlgHom.convMul_comp_bialgHom_distrib _ _ l

end SatakeTheory.OneLabel.DiscChange

namespace LanglandsStatement.MatrixRealisation

open SatakeTheory.OneLabel

section Translation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (N : ℕ)

/-- A family of matrices that moves the windows of a loop to those of another moves its point. -/
theorem loopPoint_linearTranslation {C : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k}
    (hC : ∀ j, ∃ D, C j * D = 1) {x y : LoopGroup k H k}
    (h : ∀ j, ρ.window N y j = (ρ.window N x j).map (C j).vecMulLinear) :
    ρ.loopPoint N x ≫ ρ.linearTranslation N C hC = ρ.loopPoint N y := by
  refine Over.OverMorphism.ext (ρ.ambient_hom_ext N ?_ fun j => ?_)
  · rw [Over.w, Over.w]
  · rw [Over.comp_left, Category.assoc]
    refine (congrArg ((ρ.loopPoint N x).left ≫ ·) (ρ.ambientMap_factor N _ _ _ j)).trans ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (over_pi_lift_left _ j)).trans ?_
    exact (subspacePoint_latticeFactorMap _ _ _ _ (h j)).trans
      (over_pi_lift_left (fun i => subspacePoint (ρ.window N y i) (ρ.finrank_window_lt N _ i))
        j).symm

/-- The automorphism of the ambient given by a rational jet. -/
def discJetTranslation (g : DiscJet k H (CommAlgCat.of k k) (2 * N)) :
    ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k where
  hom := ρ.linearTranslation N (fun j => ρ.discJetMatrix N j g)
    fun j => ⟨_, ρ.discJetMatrix_mul_inv N j g⟩
  inv := ρ.linearTranslation N (fun j => ρ.discJetMatrix N j g⁻¹)
    fun j => ⟨_, ρ.discJetMatrix_mul_inv N j g⁻¹⟩
  hom_inv_id := ρ.linearTranslation_comp_eq_id N _ _ fun j => ρ.discJetMatrix_mul_inv N j g
  inv_hom_id := ρ.linearTranslation_comp_eq_id N _ _ fun j => by
    have := ρ.discJetMatrix_mul_inv N j g⁻¹
    rwa [inv_inv] at this

/-- The automorphism of the jet of a change of coordinate and an arc carries the point of a loop to
that of the arc times the changed loop. -/
theorem discJetTranslation_loopClosedPoint {c : DiscChange (CommAlgCat.of k k) (CommAlgCat.of k k)}
    (hc : c.base = 𝟙 _) (a : ArcGroup k H k) {x : LoopGroup k H k}
    (hx : ∀ j, ρ.HasNoPolesBelow N j x) :
    (ρ.discJetTranslation N (c.jet (2 * N) a)).hom.left (ρ.loopClosedPoint N x) =
      ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k a * c.loops H x) := by
  rw [loopClosedPoint, loopClosedPoint, ← ρ.loopPoint_linearTranslation N
    (fun j => ⟨_, ρ.discJetMatrix_mul_inv N j (c.jet (2 * N) a)⟩)
    fun j => window_arc_mul_loops c hc (hx j) a]
  rfl

end Translation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG

/-- The automorphism of a jet keeps the closed points of a Schubert cell. -/
theorem discJetTranslation_mem_schubertCell (hm : P.IsDominant m)
    (g : DiscJet k H (CommAlgCat.of k k) (2 * N)) {z : (ρ.latticeAmbient N k).left}
    (hz : z ∈ closedPoints (ρ.latticeAmbient N k).left) (hzm : z ∈ ρ.schubertCell P N m) :
    (ρ.discJetTranslation N g).hom.left z ∈ ρ.schubertCell P N m := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨c, a, hc, rfl⟩ := DiscJet.exists_jet_eq g
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hm
  obtain ⟨x, ⟨hx, b, hb⟩, rfl⟩ := hpts.subset ⟨hzm, hz⟩
  have hx' := (ρ.isBounded_iff N).1 hx
  rw [ρ.discJetTranslation_loopClosedPoint N hc a fun j => (hx' j).1]
  refine (hpts.superset ⟨_, ⟨(ρ.isBounded_iff N).2 fun j => ⟨((hx' j).1.loops c).arc_mul a, ?_⟩,
    a * c.arcs H b, ?_⟩, rfl⟩).1
  · rw [mul_inv_rev, ← map_inv, ← map_inv]
    exact ((hx' j).2.loops c).mul_arc a⁻¹
  · obtain ⟨b', hb'⟩ := loopQuotientPoint_ground_eq_iff.1 hb
    obtain ⟨d, hd⟩ := c.exists_loops_tPow (P.cocharacterHom m)
    refine loopQuotientPoint_ground_eq_iff.2 ⟨d * c.arcs H b', ?_⟩
    have hl : c.loops H (P.loopPoint m) = P.loopPoint m * ArcGroup.toLoopGroup k H k d := hd
    rw [eq_inv_mul_iff_mul_eq] at hb'
    have hx : c.loops H x = ArcGroup.toLoopGroup k H k (c.arcs H b) * (P.loopPoint m *
        ArcGroup.toLoopGroup k H k d) * ArcGroup.toLoopGroup k H k (c.arcs H b') := by
      rw [← hb', map_mul, map_mul, hl]
      exact congrArg₂ (fun y z => y * _ * z) (c.loops_toLoopGroup H b) (c.loops_toLoopGroup H b')
    rw [hx, map_mul, map_mul]
    group

/-- The automorphism of a jet keeps the closed points of a Schubert cell and of its complement. -/
theorem discJetTranslation_mem_schubertCell_iff (hm : P.IsDominant m)
    (g : DiscJet k H (CommAlgCat.of k k) (2 * N)) {z : (ρ.latticeAmbient N k).left}
    (hz : z ∈ closedPoints (ρ.latticeAmbient N k).left) :
    (ρ.discJetTranslation N g).hom.left z ∈ ρ.schubertCell P N m ↔ z ∈ ρ.schubertCell P N m := by
  let σ := ρ.discJetTranslation N g
  have : IsIso σ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map σ.hom))
  have hcl : σ.hom.left z ∈ closedPoints (ρ.latticeAmbient N k).left := by
    rw [mem_closedPoints_iff, ← Set.image_singleton (f := σ.hom.left)]
    exact σ.hom.left.homeomorph.isClosedMap _ (mem_closedPoints_iff.1 hz)
  refine ⟨fun hσ => ?_, discJetTranslation_mem_schubertCell hG P ρ hm g hz⟩
  have h := discJetTranslation_mem_schubertCell hG P ρ hm g⁻¹ hcl hσ
  have e : (ρ.discJetTranslation N g⁻¹).hom.left (σ.hom.left z) = z :=
    congr($(σ.hom_inv_id).left z)
  rwa [e] at h

end LanglandsStatement.MatrixRealisation
