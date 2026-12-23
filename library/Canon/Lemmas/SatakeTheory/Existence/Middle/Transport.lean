import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantAlong

/-!
# Transport of points on spaces that are constant along it

Let `M` be a space over a space `W` of points over operations, and let a map of operations move the
points of `W` along a path.  If `M` is constant along the path, then the map of operations moves the
points of `M` too, over those of `W`, and the map of the points of `M` is a base change of that of
the points of `W`.

## Main definitions and results

* `SatakeTheory.operationPointsMap`: the points over one operation under a map of spaces.
* `SatakeTheory.IsConstantAlong.exists_transport`: the map of points is a base change.
* `SatakeTheory.IsConstantOver`: spaces that are constant along all paths over a map of operations.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {W M : SSet.{u}}
  {ω : W ⟶ nerve (Operation π)} {ω' : M ⟶ nerve (Operation π)} {g : M ⟶ W} (hω : g ≫ ω = ω')

/-- The points over one operation under a map of spaces over the operations. -/
def operationPointsMap (ρ : Operation π) : operationPoints ω' ρ ⟶ operationPoints ω ρ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc, hω]; exact pullback.condition)

/-- It is the map of points. -/
@[reassoc]
theorem operationPointsMap_snd (ρ : Operation π) :
    operationPointsMap hω ρ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g :=
  pullback.lift_snd _ _ _

/-- It lies over the base. -/
@[reassoc]
theorem operationPointsMap_base {B : SSet.{u}} {β : W ⟶ B} {β' : M ⟶ B} (hβ : g ≫ β = β')
    (ρ : Operation π) :
    operationPointsMap hω ρ ≫ operationPoints.base ω β ρ = operationPoints.base ω' β' ρ := by
  refine (operationPointsMap_snd_assoc hω ρ β).trans ?_
  rw [hβ]

/-- The points over one operation are a base change. -/
theorem isPullback_operationPointsMap (ρ : Operation π) :
    IsPullback (pullback.snd _ _ : operationPoints ω' ρ ⟶ M) (operationPointsMap hω ρ) g
      (pullback.snd _ _) := by
  subst hω
  refine IsPullback.of_bot (v₂₂ := ω) (h₃₁ := SSet.const _) ?_
    (operationPointsMap_snd rfl ρ).symm (IsPullback.of_hasPullback (SSet.const _) ω).flip
  rw [operationPointsMap, pullback.lift_fst]
  exact (IsPullback.of_hasPullback _ _).flip

variable {ρ σ : Operation π} {h : operationPoints ω ρ ⟶ operationPoints ω σ}
  {L : operationPoints ω ρ ⊗ Δ[1] ⟶ W}

/-- Transport of points on a space whose pullback along it is a product with the interval. -/
theorem exists_transport_of_isPullback {P : SSet.{u}} {d : P ⟶ operationPoints ω ρ}
    {J : P ⊗ Δ[1] ⟶ M} (hJ : IsPullback J (d ▷ Δ[1]) g L) (h₀ : ι₀ ≫ L = pullback.snd _ _)
    (h₁ : ι₁ ≫ L = h ≫ pullback.snd _ _) :
    ∃ (i : operationPoints ω' ρ ≅ P) (h' : operationPoints ω' ρ ⟶ operationPoints ω' σ),
      i.hom ≫ d = operationPointsMap hω ρ ∧ i.hom ≫ ι₀ ≫ J = pullback.snd _ _ ∧
        i.hom ≫ ι₁ ≫ J = h' ≫ pullback.snd _ _ ∧
        IsPullback (operationPointsMap hω ρ) h' h (operationPointsMap hω σ) := by
  have sq := IsPullback.of_hasPullback h (operationPointsMap hω σ)
  obtain ⟨i, e, hi, hi₀, hi₁, he⟩ := exists_ends_of_isPullback hJ
    (h₀ ▸ isPullback_operationPointsMap hω ρ)
    (h₁ ▸ sq.flip.paste_horiz (isPullback_operationPointsMap hω σ))
  refine ⟨i, e.hom ≫ pullback.snd _ _, hi, hi₀, by rw [hi₁, Category.assoc], ?_⟩
  exact sq.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← he]) (by simp)
    (by simp) (by simp)

/-- **Transport of points on a space that is constant along it** is a base change. -/
theorem IsConstantAlong.exists_transport (hg : IsConstantAlong g L)
    (h₀ : ι₀ ≫ L = pullback.snd _ _) (h₁ : ι₁ ≫ L = h ≫ pullback.snd _ _) :
    ∃ (h' : operationPoints ω' ρ ⟶ operationPoints ω' σ) (L' : operationPoints ω' ρ ⊗ Δ[1] ⟶ M),
      L' ≫ g = operationPointsMap hω ρ ▷ Δ[1] ≫ L ∧ ι₀ ≫ L' = pullback.snd _ _ ∧
        ι₁ ≫ L' = h' ≫ pullback.snd _ _ ∧
        IsPullback (operationPointsMap hω ρ) h' h (operationPointsMap hω σ) := by
  obtain ⟨P, d, J, hJ⟩ := hg
  obtain ⟨i, h', hi, hi₀, hi₁, sq⟩ := exists_transport_of_isPullback hω hJ h₀ h₁
  refine ⟨h', i.hom ▷ Δ[1] ≫ J, ?_, hi₀, hi₁, sq⟩
  rw [Category.assoc, hJ.w, ← comp_whiskerRight_assoc, hi]

/-- A space over `W` is *constant over* a map of operations when it is constant along all homotopies
over this map that are constant in the base. -/
def IsConstantOver {B : SSet.{u}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (g : M ⟶ W)
    (f : ρ ⟶ σ) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ (L : K ⊗ Δ[1] ⟶ W) (b : K ⟶ B),
    L ≫ ω = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge → L ≫ β = fst _ _ ≫ b →
      IsConstantAlong g L

end SatakeTheory

end
