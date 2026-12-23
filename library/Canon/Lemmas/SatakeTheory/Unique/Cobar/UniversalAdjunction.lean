import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.FibreFinal
import Canon.Lemmas.SatakeTheory.Unique.Cobar.FinalAdjunction

/-!
# Adjunctions of families from universal arrows of the fibres

Let `F : R ⟶ T` be a map of coCartesian families over the nerve of a category, with stable fibres,
that is exact on the fibres and keeps coCartesian edges.  If every object of a fibre of `T` has a
universal arrow from a value of `F`, in the homotopy category of the fibre, then `F` has a right
adjoint over the base, which is exact on the fibres; where `F` is the identity it can be taken to be
the identity (compare Lurie, *Higher algebra*, Proposition 7.3.2.6).

## Main results

* `SatakeTheory.nonempty_adjunction_fibreMap_of_isFinalOver`: the adjunctions of the fibres.
* `SatakeTheory.FamilyAdjunction.exists_of_isHomUniversal`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.vertArrows
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A right adjoint between stable infinity-categories is right exact. -/
theorem isRightExact_of_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj) :
    SSet.IsRightExact G.hom :=
  have := D.property
  have := C.property
  adj.isRightExact_of_pullback_iff_pushout hD.exists_zero.choose_spec hC.exists_zero.choose_spec
    (fun _ => isPullbackSquare_iff_isPushoutSquare_of_stable hC _)
    (fun _ => isPullbackSquare_iff_isPushoutSquare_of_stable hD _)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hD) _)

variable {D : Type u} [Category.{v} D] {B R T : SSet.{max u v}} {i : B ⟶ R} {t : B ⟶ T}
  {p : R ⟶ nerve D} {p' : T ⟶ nerve D} {F : R ⟶ T} (hF : F ≫ p' = p)

section

variable [InnerFibration p] [InnerFibration p'] {σ : T ⟶ vertArrows p' F (𝟙 T)}
  (hσ₁ : σ ≫ π₁ p' F (𝟙 T) = 𝟙 T) {G : T ⟶ R} (hσ₀ : σ ≫ π₀ p' F (𝟙 T) = G)
  (hσ : ∀ y, IsFinalOver (π₁ p' F (𝟙 T)) (σ.app _ y)) (hG : G ≫ p = p')

include hσ₁ hσ₀ hσ in
/-- The source of a section of final arrows is right adjoint on the fibres. -/
theorem nonempty_adjunction_fibreMap_of_isFinalOver (s : (nerve D) _⦋0⦌)
    [hR : Quasicategory (fibre p s : SSet.{max u v})]
    [hT : Quasicategory (fibre p' s : SSet.{max u v})] :
    Nonempty (InfinityCat.Adjunction (C := ⟨_, hR⟩) (D := ⟨_, hT⟩)
      (ObjectProperty.homMk (fibreMap F hF s)) (ObjectProperty.homMk (fibreMap G hG s))) := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  obtain ⟨η, η₀, η₁, hη, ⟨a, ha, a₂, a₀, a₁⟩, c, hc, c₂, c₀, c₁⟩ :=
    exists_unit_of_isFinalOver σ hσ₁ hσ
  have ε₀ := ι₀_counit σ
  rw [hF] at hη ha hc
  rw [hσ₀] at c₂ c₀ c₁ ε₀
  let adj : InfinityCat.Adjunction (C := ⟨R, inferInstance⟩) (D := ⟨T, inferInstance⟩)
      (ObjectProperty.homMk F) (ObjectProperty.homMk G) :=
    { unit := η
      counit := counit σ
      ι₀_unit := η₀
      ι₁_unit := η₁.trans (congrArg (F ≫ ·) hσ₀)
      ι₀_counit := ε₀
      ι₁_counit := ι₁_counit hσ₁
      left_triangle := ⟨a, a₂, a₀, a₁⟩
      right_triangle := ⟨c, c₂, c₀, c₁⟩ }
  exact nonempty_adjunction_fibreMap hF hG adj hη (counit_comp_proj hσ₁) ⟨a, ha, a₂, a₀, a₁⟩
    ⟨c, hc, c₂, c₀, c₁⟩ s

end

section

variable (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration p')
  (hR : ∀ s, IsStableCategory (fibre p s : SSet.{max u v}))
  (hFc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge p' (F.app _ e))
  (hFr : ∀ s, SSet.IsRightExact (fibreMap F hF s))

include hp hp' hR hFc hFr

/-- **Universal arrows of the fibres are final** among all vertical arrows. -/
theorem isFinalOver_of_isHomUniversal {s : (nerve D) _⦋0⦌}
    {x : (fibre p s : SSet.{max u v}) _⦋0⦌} {y : (fibre p' s : SSet.{max u v}) _⦋0⦌}
    (c : Edge ((fibreMap F hF s).app _ x) y) (hc : IsHomUniversal (fibreMap F hF s) c)
    {z : (vertArrows p' F (𝟙 T)) _⦋0⦌} (h₀ : (π₀ p' F (𝟙 T)).app _ z = x.1)
    (h₁ : (π₁ p' F (𝟙 T)).app _ z = y.1)
    (hz : arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ SSet.yonedaEquiv.symm c.edge.1) :
    IsFinalOver (π₁ p' F (𝟙 T)) z := by
  subst hF
  have := hp.1
  have := hp'.1
  obtain ⟨y, hy⟩ := y
  obtain rfl : p'.app _ y = s := (vertex_mem_fibre_iff p' s y).1 hy
  have hC : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ), HasColimitsOfShape (∂Δ[n + 1] : SSet.{max u v})
      (fibre (F ≫ p') s : SSet.{max u v}) := fun s n =>
    have := (hR s).quasicategory
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable (hR s)) _
  have hP : ∀ (s : (nerve D) _⦋0⦌) (n : ℕ),
      PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{max u v}) (fibreMap F rfl s) := fun s n => by
    have := (hR s).quasicategory
    have := quasicategory_of_innerFibration p'
    have := quasicategory_fibre p' s
    exact fun h x hh => (isRightExact_iff_isColimitCocone _).1 (hFr s) _ h x hh
  exact isFinalOver_of_isFinalFrom hp ((Category.id_comp p').symm ▸ hp') hFc hC hP h₀ h₁
    (c.map (fibre p' _).ι) hz ((isFinalFrom_iff_isHomUniversal rfl c).2 hc)

/-- **The adjunction from universal arrows of the fibres.**  It is exact on the fibres, and the
right adjoint is the source of a section of final arrows. -/
theorem FamilyAdjunction.exists_of_isHomUniversal [Mono i] [Mono t] (hB : i ≫ F = t)
    (hT : ∀ s, IsStableCategory (fibre p' s : SSet.{max u v}))
    (hfin : ∀ s (y : (fibre p' s : SSet.{max u v}) _⦋0⦌),
      ∃ (x : (fibre p s : SSet.{max u v}) _⦋0⦌) (c : Edge ((fibreMap F hF s).app _ x) y),
        IsHomUniversal (fibreMap F hF s) c)
    (hbase : ∀ s (x : (fibre p s : SSet.{max u v}) _⦋0⦌), (∃ b, i.app _ b = x.1) →
      IsHomUniversal (fibreMap F hF s) (Edge.id ((fibreMap F hF s).app _ x))) :
    ∃ (adj : FamilyAdjunction i t p p') (σ : T ⟶ vertArrows p' F (𝟙 T)), adj.left = F ∧
      σ ≫ π₁ p' F (𝟙 T) = 𝟙 T ∧ σ ≫ π₀ p' F (𝟙 T) = adj.right ∧
        (∀ y, IsFinalOver (π₁ p' F (𝟙 T)) (σ.app _ y)) ∧
          ∀ s, SSet.IsRightExact (fibreMap adj.right adj.right_comp s) := by
  have := hp.1
  have := hp'.1
  have key : ∀ {s} {x : (fibre p s : SSet.{max u v}) _⦋0⦌} {y : (fibre p' s : SSet.{max u v}) _⦋0⦌}
      (c : Edge ((fibreMap F hF s).app _ x) y), ∃ z : (vertArrows p' F (𝟙 T)) _⦋0⦌,
        (π₀ p' F (𝟙 T)).app _ z = x.1 ∧ (π₁ p' F (𝟙 T)).app _ z = y.1 ∧
          arrow (SSet.const (X := Δ[0]) z) = fst _ _ ≫ SSet.yonedaEquiv.symm c.edge.1 :=
    fun {s x y} c => exists_vertArrow (q := p') (F := F) (T := 𝟙 T) (a := x.1) (r := y.1)
      (c.map (fibre p' s).ι) ((app_fibre_edge p' s c.edge).trans (congrArg _
        ((vertex_mem_fibre_iff p' s _).1 ((fibreMap F hF s).app _ x).2).symm))
  have hfin' : ∀ y, ∃ z, (π₁ p' F (𝟙 T)).app _ z = y ∧ IsFinalOver (π₁ p' F (𝟙 T)) z := fun y => by
    obtain ⟨x, c, hc⟩ := hfin (p'.app _ y) ⟨y, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    obtain ⟨z, h₀, h₁, hz⟩ := key c
    exact ⟨z, h₁, isFinalOver_of_isHomUniversal hF hp hp' hR hFc hFr c hc h₀ h₁ hz⟩
  obtain ⟨adj, σ, rfl, hσ₁, hσ₀, hσ⟩ := FamilyAdjunction.exists_of_final F hF hB hfin' fun b => by
    let s := p.app _ (i.app _ b)
    let x : (fibre p s : SSet.{max u v}) _⦋0⦌ := ⟨i.app _ b, (vertex_mem_fibre_iff _ _ _).2 rfl⟩
    refine isFinalOver_of_isHomUniversal hF hp hp' hR hFc hFr _ (hbase s x ⟨b, rfl⟩) ?_ ?_ ?_
    · exact congrArg (fun f : R ⟶ R => f.app _ (i.app _ b)) (identityArrows_π₀ p' F)
    · exact congrArg (fun f : R ⟶ T => f.app _ (i.app _ b)) (identityArrows_π₁ p' F)
    · rw [NatTrans.comp_app_apply, ← const_comp, arrow_comp, arrow_identityArrows,
        whiskerLeft_snd_assoc, const_comp, comp_const]
      refine ((congrArg (fst _ _ ≫ ·) (?_ : SSet.yonedaEquiv.symm (T.σ 0 (F.app _ (i.app _ b))) =
        SSet.const (F.app _ (i.app _ b)))).trans (comp_const _ _)).symm
      rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, comp_const]
  refine ⟨adj, σ, rfl, hσ₁, hσ₀, hσ, fun s => ?_⟩
  have := (hR s).quasicategory
  have := (hT s).quasicategory
  obtain ⟨adj'⟩ := nonempty_adjunction_fibreMap_of_isFinalOver adj.left_comp hσ₁ hσ₀ hσ
    adj.right_comp s
  exact isRightExact_of_adjunction adj' (hR s) (hT s)

end

end SatakeTheory

end
