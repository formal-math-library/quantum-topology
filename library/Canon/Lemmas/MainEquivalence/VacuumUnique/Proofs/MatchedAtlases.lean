import Canon.Lemmas.MainEquivalence.Atlas.CocycleAtlas
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas
import Canon.Lemmas.MainEquivalence.Chart.FrameExists
import Canon.Lemmas.MainEquivalence.Chart.RootCocycles
import Canon.Lemmas.MainEquivalence.Connected.GluedTorsor
import Canon.Lemmas.MainEquivalence.Torsors.PointPairs
import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleCoordinates
import Canon.Lemmas.MainEquivalence.VacuumUnique.Gluings
import Canon.Lemmas.MainEquivalence.VacuumUnique.InducedGluing
import Canon.Lemmas.MainEquivalence.VacuumUnique.SimpleForms

/-!
# Matched atlases for an isogeny

An isogeny of pinned groups and a map of torus bundles along it map the bundles with the first fixed
torus bundle to those with the second.  Free atlases of both stacks are glued from the same cocycles
of the root groups.  A point of the torus can be chosen such that the root characters agree on
them.

## Main result

* `MainEquivalence.VacuumUnique.TorusBundleMap.exists_atlases`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard
open SatakeTheory.MainEquivalence (isFreeAtlas isogenyHom)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open scoped TensorProduct
open Multiplicative (ofAdd)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {X₁ X₂ : Type u} [AddCommGroup X₁] [AddCommGroup X₂]
  [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [Module.Free ℤ X₂] [Module.Finite ℤ X₂]
  {P₁ : Pinning k H₁ X₁} {P₂ : Pinning k H₂ X₂} {φ : H₂ →ₐc[k] H₁} {f : X₂ →+ X₁}
  {F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup X} {F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup X}

/-- Bundles glued by matching cocycles are matched by a map of bundles for the second group. -/
theorem TorusBundleMap.exists_hom_groupPoint (q : TorusBundleMap f F₁ F₂) {w : TorusFrame F₁}
    {a₁ : BunUnipotentPoint P₁.toBorelTorus X F₁} {a₂ : BunUnipotentPoint P₂.toBorelTorus X F₂}
    {γ₁ : Points k H₁ (a₁.borel.algebra ⊗[k] w.curve.A)}
    {γ₂ : Points k H₂ (a₂.borel.algebra ⊗[k] w.curve.A)} (ha₁ : w.IsGluedBy a₁ γ₁)
    (ha₂ : (q.frame w).IsGluedBy a₂ γ₂) (e : a₁.borel.algebra →ₐ[k] a₂.borel.algebra)
    (hγ : w.curve.GluesSame (pointsMap k H₂ (Algebra.TensorProduct.map e (.id k w.curve.A))
      (Points.comap φ γ₁)) γ₂) :
    ∃ μ : (inducedFunctor X (isogenyHom φ)).obj a₁.groupPoint ⟶ a₂.groupPoint,
      μ.map = CommAlgCat.ofHom e := by
  have : Algebra.FinitePresentation k H₂ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let r := restriction w.cover ((inducedFunctor X (isogenyHom φ)).obj a₁.groupPoint)
  let r' := restriction w.cover a₂.groupPoint
  obtain ⟨θ⟩ := (isGluedBy_induced φ ha₁ r).nonempty_hom_of_eq
    ((ha₂.isGluedBy_family r').of_gluesSame hγ) (f := e) rfl
  obtain ⟨t, -⟩ := r.exists_hom_eq r' (f := CommAlgCat.ofHom e) θ
  exact ⟨⟨_, t⟩, rfl⟩

variable [CharZero k] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {χ₁ : (bunUnipotentStack P₁.toBorelTorus X F₁).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {χ₂ : (bunUnipotentStack P₂.toBorelTorus X F₂).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

/-- **Matched atlases**: there are free atlases of both stacks over isomorphic polynomial algebras
with a map between their bundles for the second group, on which the root characters agree. -/
theorem TorusBundleMap.exists_atlases (q : TorusBundleMap f F₁ F₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (h : IsIsogeny P₁ P₂ φ f) (hχ₁ : IsRootCharacter P₁ F₁ χ₁)
    (hχ₂ : IsRootCharacter P₂ F₂ χ₂) :
    ∃ (a₁ : BunUnipotentPoint P₁.toBorelTorus X F₁) (a₂ : BunUnipotentPoint P₂.toBorelTorus X F₂)
      (n : ℕ) (e : a₁.borel.algebra ≃ₐ[k] a₂.borel.algebra)
      (μ : (inducedFunctor X (isogenyHom φ)).obj a₁.groupPoint ⟶ a₂.groupPoint),
      Nonempty (MvPolynomial (Fin n) k ≃ₐ[k] a₂.borel.algebra) ∧
        IsFreeAtlas (bunUnipotentStack P₁.toBorelTorus X F₁).p a₁ ∧
        IsFreeAtlas (bunUnipotentStack P₂.toBorelTorus X F₂).p a₂ ∧
        μ.map = CommAlgCat.ofHom e.toAlgHom ∧ e (lineValue χ₁ a₁) = lineValue χ₂ a₂ := by
  classical
  have : Algebra.FinitePresentation k H₁ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k H₂ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨ι₁, _, D₁, b₁, -, hD₁, -⟩ := P₁.toBorelTorus.exists_cellDatum h₁
  obtain ⟨ι₂, _, D₂, b₂, -, hD₂, -, -, -, -, -, -, -, hR, -⟩ := P₂.toBorelTorus.exists_cellDatum h₂
  obtain ⟨w⟩ := nonempty_torusFrame F₁
  obtain ⟨c⟩ := w.nonempty_rootCocycles D₁
  -- the roots
  have hpos (α : P₂.positiveRoots) : f α ∈ P₁.positiveRoots :=
    h.image_positiveRoots h₁ h₂ ▸ Set.mem_image_of_mem f α.2
  choose i hi using fun α : P₂.positiveRoots => D₁.exists_root_eq hD₁
    (P₁.positiveRoots_subset (hpos α))
  choose j hj using fun α : P₂.positiveRoots => D₂.exists_root_eq hD₂ (P₂.positiveRoots_subset α.2)
  choose u hu hx using fun α => h.exists_comap_x h₁ h₂ hD₁ hD₂ (i := i α) (j := j α)
    ((congrArg f (hj α)).trans (hi α).symm)
  have hβ (t) : ∃ α : P₂.positiveRoots, i α = c.index t := by
    obtain ⟨α, hα, h'⟩ := (h.image_positiveRoots h₁ h₂).symm ▸ c.root_mem t
    exact ⟨⟨α, hα⟩, D₁.P.root.injective ((hi _).trans h')⟩
  choose β hβ using hβ
  -- the linear forms
  obtain ⟨l₁, hl₁, hs₁, hv₁⟩ := TorusFrame.exists_lineValue_eq hχ₁ h₁ hD₁ w
  obtain ⟨l₂, hl₂, hs₂, hv₂⟩ := TorusFrame.exists_lineValue_eq hχ₂ h₂ hD₂ (q.frame w)
  have hsimple (α : P₂.positiveRoots) : D₁.P.root (i α) ∈ P₁.simpleRoots ↔
      D₂.P.root (j α) ∈ P₂.simpleRoots := by
    rw [hi, hj, ← h.image_simpleRoots h₁, h.injective.mem_set_image]
  have hl (α : P₂.positiveRoots) : ∃ v : kˣ, D₂.P.root (j α) ∈ P₂.simpleRoots →
      l₁ (i α) = (v : k) • l₂ (j α) := by
    by_cases hα : D₂.P.root (j α) ∈ P₂.simpleRoots
    · obtain ⟨m, hm⟩ := hχ₂.exists_ker_eq_coboundaries h₂ (q.frame w) hα
      have hm' : (q.frame w).coboundaries (D₂.P.root (j α)) ≤ LinearMap.ker (l₁ (i α)) := by
        refine le_trans ?_ (hl₁ (i α))
        rw [hi, ← hj]
        exact le_rfl
      obtain ⟨v, hv⟩ := Module.Dual.exists_eq_smul_of_ker_le (hm.le.trans (hl₂ (j α)))
        (hm.le.trans hm') ((hs₂ _).2 hα) ((hs₁ _).2 ((hsimple α).2 hα))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h' => (hα h').elim⟩
  choose v hv using hl
  -- the point of the torus
  obtain ⟨z, hz⟩ : ∃ z : Multiplicative X₂ →* kˣ, ∀ α, D₂.P.root (j α) ∈ P₂.simpleRoots →
      (z (ofAdd (D₂.P.root (j α))) : k) * u α = v α := by
    have hb (s : b₂.support) : D₂.P.root s ∈ P₂.positiveRoots :=
      P₂.simpleRoots_subset (hR.image_support ▸ Set.mem_image_of_mem _ s.2)
    obtain ⟨z, hz⟩ := b₂.exists_hom_units_root fun s =>
      v ⟨_, hb s⟩ / Units.mk0 (u ⟨_, hb s⟩) (hu _)
    refine ⟨z, fun α hα => ?_⟩
    obtain ⟨s, hs, hsα⟩ := hR.image_support.symm ▸ hα
    obtain rfl : α = ⟨_, hb ⟨s, hs⟩⟩ := Subtype.ext ((hj α).symm.trans hsα.symm)
    rw [← hsα, hz ⟨s, hs⟩, Units.val_div_eq_div_val, Units.val_mk0, div_mul_cancel₀ _ (hu _)]
  -- the atlases
  let y (t : Fin c.number) : k := (z (ofAdd (D₂.P.root (j (β t)))) : k) * u (β t)
  have hy (t) : y t ≠ 0 := mul_ne_zero (Units.ne_zero _) (hu _)
  have hj₂ (t) : D₂.P.root (j (β t)) ∈ P₂.positiveRoots := hj (β t) ▸ (β t).2
  obtain ⟨N₁, a₁, x, hx₁, ha₁, hN₁⟩ := c.exists_atlasPoint h₁ hD₁
  obtain ⟨a₂, e, ha₂⟩ := TorusFrame.exists_isGluedBy_gluing (w := q.frame w) h₂ hD₂ hj₂
    (fun t => y t • c.value t) a₁.borel.algebra x
  obtain ⟨N₂, hN₂⟩ := TorusFrame.exists_coproduct_gluing (w := q.frame w) h₂ hD₂ hj₂
    (f := fun t => y t • c.value t) fun s hs => by
      have hs' : D₁.P.root (i ⟨_, hs⟩) ∈ P₁.positiveRoots := (hi _).symm ▸ hpos _
      refine top_unique ((c.span_sup_coboundaries _ hs').ge.trans (sup_le_sup
        (Submodule.span_le.2 ?_) ?_))
      · rintro _ ⟨t, ht, rfl⟩
        have ht' : β t = ⟨_, hs⟩ := Subtype.ext (h.injective
          ((hi _).symm.trans ((congrArg D₁.P.root ((hβ t).trans ht)).trans (hi _))))
        refine (Submodule.smul_mem_iff _ (hy t)).1 (Submodule.subset_span ⟨t, ?_, rfl⟩)
        exact D₂.P.root.injective ((hj _).trans (congrArg Subtype.val ht'))
      · rw [hi]
        exact le_rfl
  have hx₂ : Function.Bijective (MvPolynomial.aeval (R := k) fun t => e (x t)) := by
    have : MvPolynomial.aeval (R := k) (fun t => e (x t)) =
        (e : _ →ₐ[k] _).comp (MvPolynomial.aeval x) := MvPolynomial.algHom_ext fun t => by simp
    rw [this]
    exact e.bijective.comp hx₁
  have hγ : w.curve.GluesSame (pointsMap k H₂ (Algebra.TensorProduct.map e.toAlgHom
      (.id k w.curve.A)) (Points.comap φ (w.gluing D₁ c.index c.value x)))
        ((q.frame w).gluing D₂ (fun t => j (β t)) (fun t => y t • c.value t) fun t => e (x t)) := by
    rw [q.comap_gluing h w hD₁ hD₂ (j := fun t => j (β t)) (c := fun t => u (β t))
      fun t R _ _ r => (hβ t) ▸ hx (β t) r]
    refine (congrArg (w.curve.GluesSame · _) ((q.frame w).pointsMap_gluing D₂ _ _ x
      e.toAlgHom)).mpr ?_
    simp only [y, mul_smul]
    exact (q.frame w).gluesSame_smul D₂ (fun t => j (β t)) (fun t => u (β t) • c.value t)
      (fun t => e (x t)) z
  obtain ⟨μ, hμ⟩ := q.exists_hom_groupPoint ha₁ ha₂ e.toAlgHom hγ
  refine ⟨a₁, a₂, c.number, e, μ, ⟨AlgEquiv.ofBijective _ hx₂⟩, isFreeAtlas hN₁,
    isFreeAtlas (hN₂ hx₂ ha₂), hμ, ?_⟩
  rw [hv₁ a₁ _ _ _ c.root_mem ha₁, hv₂ a₂ _ _ _ hj₂ ha₂, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_smul, ← hβ t]
  by_cases ht : D₂.P.root (j (β t)) ∈ P₂.simpleRoots
  · rw [hv _ ht, LinearMap.smul_apply, ← hz _ ht]
  · rw [not_not.1 fun h' => ht ((hs₂ _).1 h'),
      not_not.1 fun h' => ht ((hsimple _).1 ((hs₁ _).1 h')), LinearMap.zero_apply, smul_zero]

end MainEquivalence.VacuumUnique

end
