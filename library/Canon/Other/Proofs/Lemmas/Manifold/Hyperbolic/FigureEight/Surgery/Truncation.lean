import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTori
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.PeripheralPair
import Canon.Other.Proofs.Manifold.Hyperbolic.CuspTruncation

/-!
# The compact core of the figure-eight orbit space

The orbit space of the figure-eight group with its cusp cut off at height two is a horoball
truncation, whose boundary torus is read in the longitude `2 + 4ω` and the meridian `1`. It is
the manifold that surgery on the figure-eight knot fills.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.truncatedCore`
* `Canon.UpperHalfSpace3.FigureEight.Surgery.cuspTorus`
* `Canon.UpperHalfSpace3.FigureEight.Surgery.isHoroballTruncationBy_truncatedCore`
-/

noncomputable section

open Set Topology Real
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt
open scoped QuadraticAlgebra

/-- The projection of hyperbolic space to the orbit space. -/
def orbit (p : UpperHalfSpace3) : OrbitSpace :=
  Quotient.mk (MulAction.orbitRel figureEightGroup UpperHalfSpace3) p

/-- Two points have one orbit exactly when an element of the group joins them. -/
theorem orbit_eq_orbit {p q : UpperHalfSpace3} :
    orbit p = orbit q ↔ ∃ γ : figureEightGroup, γ • q = p :=
  ⟨fun h => MulAction.orbitRel_apply.1 (Quotient.exact' h), fun h =>
    Quotient.sound' (MulAction.orbitRel_apply.2 h)⟩

/-- The projection is continuous. -/
theorem continuous_orbit : Continuous orbit := continuous_quotient_mk'

/-- The orbit space with the open cusp above height two removed. -/
def truncatedCore : Set OrbitSpace := (orbit '' {p | 2 < p.height})ᶜ

/-- A point lies in the core exactly when its orbit stays at height at most two. -/
theorem orbit_mem_truncatedCore {p : UpperHalfSpace3} :
    orbit p ∈ truncatedCore ↔ ∀ γ : figureEightGroup, (γ • p).height ≤ 2 := by
  refine ⟨fun h γ => not_lt.1 fun hγ => h ⟨γ • p, hγ, orbit_eq_orbit.2 ⟨γ, rfl⟩⟩, ?_⟩
  rintro h ⟨q, hq, hqp⟩
  obtain ⟨γ, rfl⟩ := orbit_eq_orbit.1 hqp
  exact (h γ).not_gt hq

/-- An element carrying a point of height above one to height above one keeps all heights. -/
theorem height_smul_of_high {γ : figureEightGroup} {p : UpperHalfSpace3} (hp : 1 < p.height)
    (hγ : 1 < (γ • p).height) (q : UpperHalfSpace3) : (γ • q).height = q.height := by
  obtain ⟨n, j, rfl⟩ := eq_cuspShift_of_height hp hγ
  rw [toGroup_cuspShift_smul, translationMatrix_smul_height]

/-- The point of height two over the coordinates `v` in the longitude and the meridian. -/
def horospherePoint (v : ℝ × ℝ) : UpperHalfSpace3 :=
  ⟨v.1 * toComplex longitude + v.2 * 1, 2, two_pos⟩

/-- The point over given coordinates has height two. -/
theorem height_horospherePoint (v : ℝ × ℝ) : (horospherePoint v).height = 2 := rfl

/-- The horosphere of height two is parametrised continuously. -/
theorem continuous_horospherePoint : Continuous horospherePoint :=
  UpperHalfSpace3.continuous_mk (by fun_prop) continuous_const _

/-- Integral changes of the coordinates are cusp shifts. -/
theorem cuspShift_smul_horospherePoint (v : ℝ × ℝ) (m n : ℤ) :
    toGroup (cuspShift n m) • horospherePoint v =
      horospherePoint (v + ((m : ℝ), (n : ℝ))) := by
  rw [toGroup_cuspShift_smul]
  refine UpperHalfSpace3.ext ?_ ?_
  · rw [translationMatrix_smul_base]
    simp [horospherePoint]
    ring
  · rw [translationMatrix_smul_height]
    rfl

/-- The points of the horosphere of height two lie in the core. -/
theorem orbit_horospherePoint_mem (v : ℝ × ℝ) : orbit (horospherePoint v) ∈ truncatedCore := by
  refine orbit_mem_truncatedCore.2 fun γ => not_lt.1 fun hγ => ?_
  have h := height_smul_of_high (p := horospherePoint v) (γ := γ)
    (by rw [height_horospherePoint]; exact one_lt_two) (one_lt_two.trans hγ) (horospherePoint v)
  rw [h, height_horospherePoint] at hγ
  exact lt_irrefl _ hγ

/-- The boundary torus of the core: the longitude along `2 + 4ω`, the meridian along `1`. -/
def cuspTorus (z : Torus) : truncatedCore :=
  ⟨orbit (horospherePoint (Complex.arg z.1 / (2 * π), Complex.arg z.2 / (2 * π))),
    orbit_horospherePoint_mem _⟩

/-- The boundary torus, lifted to the coordinate plane. -/
theorem coe_cuspTorus_torusExp (v : ℝ × ℝ) :
    (cuspTorus (Gaussian.torusExp v) : OrbitSpace) = orbit (horospherePoint v) := by
  have hv : Gaussian.torusExp (Complex.arg (Gaussian.torusExp v).1 / (2 * π),
      Complex.arg (Gaussian.torusExp v).2 / (2 * π)) = Gaussian.torusExp v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Gaussian.torusExp, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Circle.exp_arg]
  obtain ⟨m, n, hmn⟩ := Gaussian.exists_eq_add_of_torusExp_eq hv
  exact orbit_eq_orbit.2 ⟨toGroup (cuspShift n m), by rw [cuspShift_smul_horospherePoint, ← hmn]⟩

/-- The boundary torus is continuous. -/
theorem continuous_cuspTorus : Continuous cuspTorus := by
  refine continuous_induced_rng.2 (Gaussian.isOpenQuotientMap_torusExp.continuous_comp_iff.1 ?_)
  rw [show (Subtype.val ∘ cuspTorus) ∘ Gaussian.torusExp = orbit ∘ horospherePoint from
    funext coe_cuspTorus_torusExp]
  exact continuous_orbit.comp continuous_horospherePoint

/-- The longitude and the meridian span the plane. -/
theorem linearIndependent_longitude_meridian :
    LinearIndependent ℝ ![toComplex longitude, (1 : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp [toComplex_longitude] at h1 h2
  exact ⟨h1, h2⟩

/-- The boundary torus is injective. -/
theorem injective_cuspTorus : Function.Injective cuspTorus := by
  intro z w h
  obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  obtain ⟨u, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective w
  have h' := congrArg Subtype.val h
  rw [coe_cuspTorus_torusExp, coe_cuspTorus_torusExp] at h'
  obtain ⟨γ, hγ⟩ := orbit_eq_orbit.1 h'
  have h1 : 1 < (horospherePoint u).height := one_lt_two
  obtain ⟨n, m, rfl⟩ := eq_cuspShift_of_height (γ := γ) h1 (by rw [hγ]; exact one_lt_two)
  rw [cuspShift_smul_horospherePoint] at hγ
  have hb := congrArg UpperHalfSpace3.base hγ
  have hi := congrArg Complex.im hb
  have hr := congrArg Complex.re hb
  simp [horospherePoint, toComplex_longitude] at hi hr
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
  · rw [← hi]; ring
  · rw [← hr]; ring

/-- The orbit space is Hausdorff, so the boundary torus is embedded. -/
theorem isEmbedding_cuspTorus : IsEmbedding cuspTorus := by
  have := t2Space_orbitSpace
  exact (continuous_cuspTorus.isClosedEmbedding injective_cuspTorus).isEmbedding

/-- The core is compact. -/
theorem isCompact_truncatedCore : IsCompact truncatedCore := by
  obtain ⟨K, hK, hcore⟩ := exists_compact_core (M := 2) zero_le_two
  refine (hK.image continuous_orbit).of_isClosed_subset ?_ fun x hx => ?_
  · exact (isOpenMap_quotient_mk'_mul _
      (isOpen_lt continuous_const continuous_height)).isClosed_compl
  · obtain ⟨p, rfl⟩ := Quotient.mk''_surjective x
    rcases hcore p with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
    · exact ⟨γ • p, hγ, orbit_eq_orbit.2 ⟨γ, rfl⟩⟩
    · exact absurd (orbit_mem_truncatedCore.1 hx γ) (not_le.2 hγ)

/-- The core with its boundary torus is the truncation of the figure-eight group at height two. -/
theorem isHoroballTruncationBy_truncatedCore :
    IsHoroballTruncationBy figureEightGroup (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => 2)
      (fun _ => toComplex longitude) (fun _ => 1) Subtype.val (fun _ => cuspTorus) where
  isUniformizingGroup := isUniformizingGroup_figureEightGroup
  compactSpace := isCompact_iff_compactSpace.1 isCompact_truncatedCore
  isEmbedding := IsEmbedding.subtypeVal
  height_pos _ := two_pos
  linearIndependent _ := linearIndependent_longitude_meridian
  eq_of_inter_nonempty i k γ := by
    simp only [one_smul, image_id']
    rintro ⟨_, ⟨p, hp, rfl⟩, hγp⟩
    have hh := height_smul_of_high (one_lt_two.trans hp) (one_lt_two.trans hγp)
    refine ⟨trivial, Subset.antisymm ?_ fun q hq => ⟨γ⁻¹ • q, ?_, smul_inv_smul _ _⟩⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hq : (2 : ℝ) < q.height).trans_eq (hh q).symm
    · show (2 : ℝ) < (γ⁻¹ • q).height
      rw [← hh (γ⁻¹ • q), smul_inv_smul]
      exact hq
  range_eq := by
    rw [Subtype.range_coe]
    simp only [one_smul, image_id', iUnion_const]
    rfl
  isEmbedding_torus := by
    have := t2Space_orbitSpace
    refine ((continuous_sigma fun _ => continuous_cuspTorus).isClosedEmbedding ?_).isEmbedding
    rintro ⟨⟨⟩, z⟩ ⟨⟨⟩, w⟩ h
    exact congrArg (Sigma.mk ()) (injective_cuspTorus h)
  apply_torus _ s t p hb hh := by
    refine (coe_cuspTorus_torusExp (s, t)).trans ?_
    rw [one_smul]
    exact congrArg orbit (UpperHalfSpace3.ext (by simp [horospherePoint, hb]) hh.symm)

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
