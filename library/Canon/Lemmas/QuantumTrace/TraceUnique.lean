/-
How the State Sum Property propagates the agreement of two quantum traces.
-/
import Canon.QuantumTrace.Trace
import Canon.Lemmas.QuantumTrace.GluingHom
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.TangleAlgebra

/-!
# Agreement of two quantum traces

Two families `Tr`, `Tr'` with the State Sum Property and the Elementary Cases of
`Skein.IsQuantumTrace` are compared here one stated tangle at a time.  The gluing maps of the
Chekhov–Fock algebras are injective, so the State Sum Property carries agreement from the pieces
of a gluing to the glued surface, and back when a stated tangle is cut in one way only.

## Main results

* `Skein.IsQuantumTrace.algHom_ext_mk`: algebra maps on the opposite of the skein algebra of
  stated tangles are equal when they agree on the classes of the stated tangles.
* `Skein.IsQuantumTrace.apply_mk_eq_of_isGluing`, `apply_mk_eq_of_isSelfGluing`: two quantum
  traces that agree on all the pieces of a stated tangle agree on it.
* `Skein.IsQuantumTrace.apply_mk_eq_of_forall_isSelfGluing_eq`: two quantum traces that agree on
  a stated tangle of a glued surface agree on the stated tangle that it is cut into, if there is
  only one.
* `Skein.IsQuantumTrace.eq_of_selfGluing`: agreement on a surface gives agreement on the surface
  glued from it, when every stated tangle there is isotopic to one that can be cut open.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u v t

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}

/-- Two algebra maps on the opposite of the skein algebra of stated tangles of a surface which
agree on the classes of the stated tangles are equal. -/
theorem algHom_ext_mk {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Rˣ} {B : Type*} [Semiring B]
    [Algebra R B] {φ φ' : (CoarseStatedSkein o R A)ᵐᵒᵖ →ₐ[R] B}
    (h : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      φ (op (CoarseStatedSkein.mk o R A K)) = φ' (op (CoarseStatedSkein.mk o R A K))) :
    φ = φ' := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  refine TangleSkein.induction_on o _ ℤˣ R A
    (p := fun x => φ (op x) = φ' (op x)) x h ?_ ?_ ?_
  · rw [op_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [op_add, map_add, map_add, hx, hy]
  · intro r x hx
    rw [op_smul, map_smul, map_smul, hx]

variable {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
  (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
  lam.IsSmooth (𝓡∂ 2) o →
    ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o : Manifold.Orientation (𝓡∂ 2) S}
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type t} [Fintype F₁] [Fintype F₂] [Fintype F]
  {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁} {lam₂ : Surface.IdealTriangulation S₂ F₂ E₂}
  {lam : Surface.IdealTriangulation S F E}

/-- Two quantum traces agree on a stated tangle of a surface glued from two surfaces, if they
agree on all the pairs of stated tangles that it is cut into. -/
theorem apply_mk_eq_of_isGluing (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.Gluing lam₁ lam₂ lam)
    (hG₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hG₁' : o₁.Preserves o G.map₁)
    (hG₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hG₂' : o₂.Preserves o G.map₂)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    {K₂ : StatedSurfaceTangle (𝓡∂ 2) S₂} (hK : StatedTangle.IsGluing G.map₁ G.map₂ K K₁ K₂)
    (heq₁ : ∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) (L₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
      StatedTangle.IsGluing G.map₁ G.map₂ K L₁ L₂ →
      Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) =
        Tr' S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)))
    (heq₂ : ∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁) (L₂ : StatedSurfaceTangle (𝓡∂ 2) S₂),
      StatedTangle.IsGluing G.map₁ G.map₂ K L₁ L₂ →
      Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ L₂)) =
        Tr' S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ L₂))) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) := by
  refine Subtype.ext (G.chekhovFockHom_injective w ?_)
  rw [hTr.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ hG₁' hG₂ hG₂' K K₁ K₂ hK,
    hTr'.1 S₁ S₂ S o₁ o₂ o F₁ F₂ F E₁ E₂ E lam₁ lam₂ lam h₁ h₂ h G hG₁ hG₁' hG₂ hG₂' K K₁ K₂ hK]
  unfold stateSum
  refine finsum_congr fun q => finsum_congr fun hq => ?_
  beta_reduce
  rw [heq₁ q.1 q.2 hq, heq₂ q.1 q.2 hq]

end Gluing

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t} [Fintype F₁] [Fintype F]
  {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁} {lam : Surface.IdealTriangulation S F E}

/-- Two quantum traces agree on a stated tangle of a surface glued to itself, if they agree on
all the stated tangles that it is cut into. -/
theorem apply_mk_eq_of_isSelfGluing (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : StatedTangle.IsSelfGluing G.map K K₁)
    (heq : ∀ L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁, StatedTangle.IsSelfGluing G.map K L₁ →
      Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁)) =
        Tr' S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ L₁))) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) := by
  apply G.balancedHom_injective w
  rw [hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hG' K K₁ hK,
    hTr'.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hG' K K₁ hK]
  unfold selfStateSum
  exact finsum_congr fun q => finsum_congr fun hq => heq q hq

/-- Two quantum traces that agree on a stated tangle of a surface glued to itself agree on the
stated tangle that it is cut into, if there is only one: this is the case when the tangle does
not meet the glued edge. -/
theorem apply_mk_eq_of_forall_isSelfGluing_eq (hTr : IsQuantumTrace w Tr)
    (hTr' : IsQuantumTrace w Tr') (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} {K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hK : StatedTangle.IsSelfGluing G.map K K₁)
    (huniq : ∀ L₁ : StatedSurfaceTangle (𝓡∂ 2) S₁, StatedTangle.IsSelfGluing G.map K L₁ →
      L₁ = K₁)
    (heq : Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ K))) :
    Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ K₁)) =
      Tr' S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ K₁)) := by
  have key : ∀ f : StatedSurfaceTangle (𝓡∂ 2) S₁ → ↥(ChekhovFock.balanced (R := R) w lam₁.side),
      selfStateSum G.map f K = f K₁ := by
    intro f
    unfold selfStateSum
    rw [finsum_eq_single (fun q => ∑ᶠ _ : StatedTangle.IsSelfGluing G.map K q, f q) K₁
      fun q hq => by
        have : IsEmpty (StatedTangle.IsSelfGluing G.map K q) := ⟨fun hq' => hq (huniq q hq')⟩
        exact finsum_of_isEmpty _]
    have : Unique (StatedTangle.IsSelfGluing G.map K K₁) := uniqueProp hK
    exact finsum_unique _
  have e := hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hG' K K₁ hK
  have e' := hTr'.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hG' K K₁ hK
  rw [key] at e e'
  rw [← e, ← e', heq]

/-- Agreement of two quantum traces passes through a self-gluing, when every stated tangle of
the glued surface is isotopic to one that can be cut open. -/
theorem eq_of_selfGluing (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (hcut : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) S)
      (K₁ : StatedSurfaceTangle (𝓡∂ 2) S₁), K.IsotopicB K' ∧ StatedTangle.IsSelfGluing G.map K' K₁)
    (heq : Tr S₁ o₁ F₁ E₁ lam₁ h₁ = Tr' S₁ o₁ F₁ E₁ lam₁ h₁) :
    Tr S o F E lam h = Tr' S o F E lam h := by
  refine algHom_ext_mk fun K => ?_
  obtain ⟨K', K₁, hKK', hK'⟩ := hcut K
  have e : CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K = CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K' :=
    TangleSkein.mk_eq_of_isotopicB o _ ℤˣ R _ hKK'
  rw [e]
  exact apply_mk_eq_of_isSelfGluing hTr hTr' h₁ h G hG hG' hK' fun L₁ _ => by rw [heq]

end SelfGluing

end IsQuantumTrace

end Skein
