import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Existence
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Reduction
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The universal cocone on a punctured closed surface

Off the centre of a disc a closed connected surface is connected without boundary, so its spaces of
discs are path connected and the models give a universal cocone there. Hence a closed surface with
a marked point has factorization homology.

## Main results

* `Canon.exists_isUniversal_punctured`: the universal cocone.
* `Canon.exists_isFactorizationHomology_closed_markedPoint`: existence with a marked point.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction hiding curriedAction

namespace Canon

universe w v u

attribute [local instance 1100] Abelian.hasCoequalizers

/-- The universal cocone of a punctured closed surface, in an abelian presentable category, with a
conservative cocontinuous right adjoint of its value at the marked disc. -/
theorem exists_isUniversal_punctured {k : Type w} [Field k] {A : Type u} [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [BalancedBraided A] [IsRigidCompactlyGenerated k A]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hsurface : manifoldInterior 2 S = Set.univ) (o : SurfaceOrientation S)
    (d : DiscEmbeddings o 1) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : Abelian E) (_ : Linear k E)
      (_ : IsLocallyPresentable.{v} E)
      (σ : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, max u v} k)
        (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl))
      (G : E ⥤ A) (_ : σ.oneDisc d.punctureInterval.disc ⊣ G),
      σ.IsUniversal ∧ PreservesColimitsOfSize.{v, v} G ∧ G.ReflectsIsomorphisms := by
  have hpre : manifoldInterior 2 ({d.centrePoint}ᶜ : Set S) = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      have : Nonempty ({d.centrePoint}ᶜ : Set S) := ⟨x⟩
      obtain ⟨c, hc⟩ : (x : S) ∈ manifoldInterior 2 S := hsurface ▸ Set.mem_univ _
      exact ⟨((isClosed_singleton (x := d.centrePoint)).isOpen_compl.isOpenEmbedding_subtypeVal
        |>.toOpenPartialHomeomorph Subtype.val).trans c, by simp [hc]⟩
  have hch : ∀ x, ∃ c ∈ o.charts, x ∈ c.source :=
    fun x => o.exists_chart x (hsurface ▸ Set.mem_univ x)
  choose c _ hcs using hch
  let _ : ChartedSpace ℂ S :=
    { atlas := Set.range c, chartAt := c, mem_chart_source := hcs,
      chart_mem_atlas := fun x => Set.mem_range_self x }
  have : PreconnectedSpace ({d.centrePoint}ᶜ : Set S) :=
    Subtype.preconnectedSpace (by
      rw [Set.compl_eq_univ_sdiff]
      exact isPreconnected_diff_singleton (by rw [Complex.rank_real_complex]; norm_num)
        isOpen_univ isPreconnected_univ _)
  have : ConnectedSpace ({d.centrePoint}ᶜ : Set S) :=
    { toNonempty := ⟨d.punctureInterval.disc.1 (0, Classical.arbitrary _)⟩ }
  have := fun r => pathConnectedSpace_discEmbeddings hpre
    (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r
  have := IsRigidCompactlyGenerated.isLocallyFinitelyPresentable (k := k) (C := A)
  have : IsLocallyPresentable.{v} A := ⟨⟨_, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
  have := IsRigidCompactlyGenerated.preservesColimits_tensorLeft (k := k) (C := A)
  have hunit := IsRigidCompactlyGenerated.isFinitelyPresentable_unit (k := k) (C := A)
  have hrigid := IsRigidCompactlyGenerated.hasDuals_of_compact (k := k) (C := A)
  exact ModuleCocone.exists_isUniversal_adjunction (k := k)
    (o := o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) hunit
    (IsRigidCompactlyGenerated.isFinitelyPresentable_tensor (k := k) (C := A))
    (fun X hX => (hrigid X hX).2) d.punctureInterval.toPushOffDisc d.punctureInterval.disc

/-- A closed connected surface with a marked point has factorization homology for rigid
coefficients and every presentable braided module category at the point. -/
theorem exists_isFactorizationHomology_closed_markedPoint {k : Type w} [Field k] {A : Type u}
    [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [BalancedBraided A] [IsRigidCompactlyGenerated k A]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hsurface : manifoldInterior 2 S = Set.univ) (o : SurfaceOrientation S)
    (d : DiscEmbeddings o 1)
    (M : PresentableLinearCategory.{w, v, max u v} k)
    [MonoidalLeftAction A M] [BraidedModuleCategory A M]
    (hleft : ∀ X : A, ∃ _ : (actionLeft (D := M) X).Additive,
      (actionLeft (D := M) X).Linear k ∧ PreservesColimitsOfSize.{v, v} (actionLeft (D := M) X))
    (hright : ∀ N : M, ∃ _ : (actionRight A N).Additive,
      (actionRight A N).Linear k ∧ PreservesColimitsOfSize.{v, v} (actionRight A N)) :
    ∃ (D : PresentableLinearCategory.{w, v, max u v} k) (σ : MarkedPointCocone k A D M d),
      σ.IsFactorizationHomology := by
  have := IsRigidCompactlyGenerated.isLocallyFinitelyPresentable (k := k) (C := A)
  have : IsLocallyPresentable.{v} A := ⟨⟨_, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
  have := IsRigidCompactlyGenerated.preservesColimits_tensorLeft (k := k) (C := A)
  obtain ⟨E, _, _, _, _, σ', G, adj, hσ', hG, hG'⟩ :=
    exists_isUniversal_punctured (k := k) (A := A) hsurface o d
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    hσ'.exists_linearEquiv_end_reduction
      (IsRigidCompactlyGenerated.isFinitelyPresentable_unit (k := k))
      (IsRigidCompactlyGenerated.hasDuals_of_compact (k := k)) hsurface adj
  obtain ⟨D, σ, hσ, _⟩ := h M hleft hright
  exact ⟨D, σ, hσ⟩

end Canon
