/-
Integral surgeries as chains of fillings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling

/-!
# The chain of fillings of a surgery

The complement of a link, with the coordinates of its tori changed, is filled to the result of an
integral surgery; the cores are the reversed meridians, and a class which vanishes on no meridian
is admissible on the complement.

## Main results

* `SeibergWitten.TorsionSide.FillPath.isAdmissible_comp_iff`: admissibility along a chain.
* `SeibergWitten.TorsionSide.exists_fillPath_surgery`: the chain of a surgery.
-/

open scoped Manifold ContDiff
open Set Knot SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

universe u v w

/-- A class is admissible before a chain of fillings if and only if it is so afterwards and
vanishes on none of the cores. -/
theorem FillPath.isAdmissible_comp_iff {𝒯 : TorusSystem.{u, v, w}} {E M : 𝒯.Piece}
    (p : FillPath 𝒯 E M) (c : 𝒯.H M →+ ℤ) :
    𝒯.IsAdmissible E (c.comp p.incl) ↔ 𝒯.IsAdmissible M c ∧ ∀ g ∈ p.cores, c g ≠ 0 := by
  induction p with
  | refl M => simp [FillPath.incl, FillPath.cores]
  | cons f p ih =>
    rw [show c.comp (FillPath.cons f p).incl = (c.comp p.incl).comp (𝒯.fillIncl f) from rfl,
      𝒯.isAdmissible_fill f (c.comp p.incl), ih c,
      show (FillPath.cons f p).cores = p.incl (𝒯.core f) :: p.cores from rfl,
      List.forall_mem_cons, AddMonoidHom.comp_apply, and_assoc, and_comm (b := _ ≠ 0)]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [PathConnectedSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Link (𝓡 3) Y (n + 1)} {T : Tube L} {g : Y → M}

/-- **The chain of fillings of a surgery**: from the complement of the link, in other coordinates
of its tori which respect the product, to the result of surgery with coefficients `0 / 1`; the map
is that of the surgery, the cores are the reversed meridians, and a class is admissible on the
complement as soon as it vanishes on no meridian. -/
theorem exists_fillPath_surgery (K : Comparison) (hK : K.Restricts)
    (hg : Manifold3.IsSurgeryMap oY T 0 1 oM g) (b : K.Base (closedPiece oM))
    (μ : Fin (n + 1) → C(Circle, M)) (hμ : ∀ i (z : Circle), μ i z = g (T i (0, (z : ℂ)))) :
    ∃ (φ : Fin (n + 1) → TorusDiffeomorph) (_ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
      (i₀ : C(((linkPiece T oY).reparam φ).carrier, M)) (_ : ∀ y, i₀ y = g y.1)
      (b₀ : K.Base ((linkPiece T oY).reparam φ))
      (p : FillPath (geometricSystem K) (K.piece ((linkPiece T oY).reparam φ) b₀)
        (K.piece (closedPiece oM) b)),
      p.incl = TorusManifold.mapH i₀ ∧
      (p.cores = List.ofFn fun i =>
        -(closedPiece oM).classMap (integralH1.map (μ i) integralH1.circleGenerator)) ∧
      ∀ c : (closedPiece oM).H →+ ℤ,
        (∀ i, c ((closedPiece oM).classMap
          (integralH1.map (μ i) integralH1.circleGenerator)) ≠ 0) →
        ((linkPiece T oY).reparam φ).IsAdmissible (c.comp p.incl) := by
  obtain ⟨L', T', φ, d, hd, hφ, -, hcore⟩ := exists_drilling_core_eq_neg hg
  have : PathConnectedSpace ((linkPiece T oY).reparam φ).carrier :=
    pathConnectedSpace_linkPiece T oY
  obtain ⟨b₀, p, hincl, hcores⟩ :=
    exists_fillPath_drilling K hK b (TorusTubes.ofTube T' oM) d
  have hcores' : p.cores = List.ofFn fun i =>
      -(closedPiece oM).classMap (integralH1.map (μ i) integralH1.circleGenerator) :=
    hcores.trans (congrArg List.ofFn (funext fun i =>
      (congrArg (closedPiece oM).classMap (hcore i (μ i) (hμ i))).trans (map_neg _ _)))
  refine ⟨φ, hφ, d.incl, hd, b₀, p, hincl, hcores', fun c hc => ?_⟩
  refine (p.isAdmissible_comp_iff c).2 ⟨TorusManifold.isAdmissible_of_numEnds_eq_zero _ rfl
    fun h => hc 0 (by rw [h]; rfl), fun x hx => ?_⟩
  rw [hcores'] at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact fun h => hc i (neg_eq_zero.1 ((map_neg c _).symm.trans h))

end SeibergWitten.TorsionSide

end
