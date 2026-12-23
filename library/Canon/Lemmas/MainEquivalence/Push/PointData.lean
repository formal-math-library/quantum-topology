import Canon.Lemmas.DerivedGeometry.SchemeStackCover.OpenPoints
import Canon.Lemmas.MainEquivalence.Push.UniversalSectionData
import Canon.Lemmas.MainEquivalence.Zeros.TupleDegree

/-!
# Free atlases for a moving point of a curve

A point `x` of a curve is the zero of a section of a line of degree one, so it has a type `V`: the
bundle for the torus whose push along this section is a given bundle `F`. In a nonempty open part of
the curve the bundles for a Borel subgroup with this type have a free atlas. They have a universal
member after a push by a second cocharacter that exceeds the first one enough on the positive roots.

## Main result

* `MainEquivalence.exists_forall_pointData`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard HopfAlgebra
open SatakeTheory.MainEquivalence

namespace MainEquivalence

attribute [local instance] StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Free atlases for a moving point**: for points `x` in a nonempty open part of the curve the
type `V` whose push along the section with the zero `x` is constant has a free atlas and a universal
push. -/
theorem exists_forall_pointData (hH : IsReductive k H)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {μ : Λ →+ ℤ}
    (hcμ : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp
      P.torusRestriction)) (F : SchemeTorsor P.torusGroup X)
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    (hψ₀ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E'),
      m.right.map (ψ₀ E) = ψ₀ E') :
    ∃ N : ℕ, ∀ {ν : Λ →+ ℤ} (_ : ∀ α ∈ P.positiveRoots, μ α + N ≤ ν α)
      {c₁ : Contraction P.torusGroup} (_ : c₁.act = snd _ _)
      (_ : c₁.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν)),
      ∃ (U : X.left.Opens) (n : ℕ), Nonempty U ∧
        ∀ {S : CommAlgCat.{u} k} (x : (algSpec (.of k)).obj (op S) ⟶ X),
          Set.range x.left ⊆ U →
          ∃ (V : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op S)))
            (t : TypePush c' ⟨S, V⟩ (constantType F))
            (ψ : ∀ E : BundlesOfType X (groupMap r) ⟨S, V⟩, E.right.algebra)
            (b : BundlesOfType X (groupMap r) ⟨S, V⟩) (y : Fin n → b.right.algebra),
            t.sec.HasZeros (fun _ : PUnit.{u + 1} => x) ∧
              (∀ {E E' : BundlesOfType X (groupMap r) ⟨S, V⟩} (m : E ⟶ E'),
                m.right.map (ψ E) = ψ E') ∧ t.IsPullbackFunction c ψ ψ₀ ∧
              BunUnipotent.IsFreeExtension b.hom.map y ∧
              IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨S, V⟩) b ∧
              t.HasUniversalPush (groupMap r) c₁ := by
  have hI (V : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))) (χ : Λ) :
      (V.associatedBundle (FDComod.character k χ)).IsInvertible :=
    let ⟨i⟩ := nonempty_characterLine_iso V χ
    (inducedAlong (characterMap k χ) V).isInvertible_characterLine.of_iso i
  choose e he using fun χ => exists_hasFibreDegree (hI (constantType F).torsor χ)
  refine ⟨∑ᶠ α ∈ P.positiveRoots, (2 * curveGenus X + (e α).natAbs),
    fun {ν} hν {c₁} hc₁ hcν => ?_⟩
  -- a point of the curve, and an affine open part that contains it
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨p, -, hp⟩ := (isClosed_univ (X := X.left)).exists_closed_singleton Set.univ_nonempty
  let x₁ : (algSpec (.of k)).obj (op (.of k k)) ⟶ X :=
    Over.homMk (pointOfClosedPoint X.hom p hp)
      ((pointOfClosedPoint_comp X.hom p hp).trans (Spec.map_id _).symm)
  have hx₁ (z) : x₁.left z = p := pointOfClosedPoint_apply X.hom p hp z
  obtain ⟨_, ⟨W, hW, rfl⟩, hpW, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ p) isOpen_univ
  obtain ⟨A, j, hj, hjW⟩ := Scheme.exists_algSpec_range_eq hW
  obtain ⟨f₀, hf₀, -⟩ := Scheme.existsUnique_algSpec_lift j x₁ (by
    rintro _ ⟨z, rfl⟩
    rwa [hx₁, hjW])
  -- the types for all lines, and their pushes by the two cocharacters
  let b (A : CommAlgCat.{u} k) : (constantType F).algebra ⟶ A :=
    CommAlgCat.ofHom (Algebra.ofId k A)
  have hb {A B : CommAlgCat.{u} k} (f : (constantType F).algebra ⟶ A) (g : A ⟶ B) (f') :
      f ≫ g = f' := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  choose V _ hV using fun w : BunPoint X (lineUnits k) =>
    exists_typePush (V₀ := constantType F) hc' (b w.algebra) w.torsor
  choose V₁ τ using fun (w : BunPoint X (lineUnits k)) (s : SectionOfLine w.torsor) =>
    SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c₁ s (V w))
  let t (w : BunPoint X (lineUnits k)) (s : SectionOfLine w.torsor) :
    TypePush c' ⟨w.algebra, V w⟩ (constantType F) := ⟨_, s, b _, (hV w s).choose⟩
  let t₁ (w : BunPoint X (lineUnits k)) (s : SectionOfLine w.torsor) :
    TypePush c₁ ⟨w.algebra, V w⟩ ⟨w.algebra, V₁ w s⟩ := ⟨_, s, 𝟙 _, { (τ w s).some with
      hom_proj := (τ w s).some.hom_proj.trans
        (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm) }⟩
  have hm {v w : BunPoint X (lineUnits k)} (g : v ⟶ w) (s : SectionOfLine v.torsor)
      (s' : SectionOfLine w.torsor) :
      (∃ m : (⟨_, V v⟩ : BunPoint X P.torusGroup) ⟶ ⟨_, V w⟩, m.map = g.map) ∧
        ∃ m : (⟨_, V₁ v s⟩ : BunPoint X P.torusGroup) ⟶ ⟨_, V₁ w s'⟩, m.map = g.map :=
    ⟨exists_hom_of_pushMap hc' g (hb _ _ _) (t v s).map (t w s').map,
      exists_hom_of_pushes hc' hc₁ g (hb _ _ _) (t v s).map (t w s').map (τ v s).some
        (τ w s').some⟩
  -- the lines of the points, and the degrees of the types
  let ℓ {B : CommAlgCat.{u} k} (x : (algSpec (.of k)).obj (op B) ⟶ X) : BunPoint X (lineUnits k) :=
    ⟨B, divisorLine fun _ : PUnit.{u + 1} => x⟩
  let s {B : CommAlgCat.{u} k} (x : (algSpec (.of k)).obj (op B) ⟶ X) :
    SectionOfLine (ℓ x).torsor := divisorSection _
  obtain ⟨⟨q, hq⟩, q₁, hq₁⟩ := hm (v := ℓ j) (w := ℓ x₁) (divisorHom f₀ fun _ => hf₀) (s j) (s x₁)
  have hd : HasFibreDegree (ℓ x₁).torsor.characterLine 1 :=
    hasFibreDegree_of_hasLineDegree (hasLineDegree_divisorLine fun _ : PUnit.{u + 1} => x₁)
  have h₀ χ : HasFibreDegree ((V (ℓ x₁)).associatedBundle (FDComod.character k χ))
      (e χ - μ χ * 1) :=
    hasFibreDegree_of_pushMap hc' (hc.cocharacter_eq hr hcμ) (t _ (s x₁)).map (he χ) hd
  have h₁ χ : HasFibreDegree ((V₁ (ℓ x₁) (s x₁)).associatedBundle (FDComod.character k χ))
      (e χ + (ν χ - μ χ)) := by
    obtain ⟨a, ha⟩ := exists_hasFibreDegree (hI (V₁ (ℓ x₁) (s x₁)) χ)
    have h := (hasFibreDegree_of_pushMap hc₁ hcν (t₁ _ (s x₁)).map ha hd).eq (hI (V (ℓ x₁)) χ)
      (IsLocalRing.closedPoint k) (h₀ χ)
    rwa [show e χ + (ν χ - μ χ) = a by linear_combination -h]
  -- the atlas, and the universal bundle for the second push
  obtain ⟨f₁, hf₁, n, -, H₁⟩ :=
    exists_forall_isFreeAtlas_borel hH P hr Function.bijective_id q h₀
  obtain ⟨f₂, hf₂, H₂⟩ := exists_forall_universalBundle_borel hH hr
    (V₁ := ⟨.of k k, V₁ (ℓ x₁) (s x₁)⟩) Function.bijective_id q₁ h₁ fun α hα => by
      have h : 2 * curveGenus X + (e α).natAbs ≤
          ∑ᶠ α ∈ P.positiveRoots, (2 * curveGenus X + (e α).natAbs) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ P.finite_positiveRoots]
        exact Finset.single_le_sum (f := fun α => 2 * curveGenus X + (e α).natAbs)
          (fun _ _ => Nat.zero_le _) (P.finite_positiveRoots.mem_toFinset.2 hα)
      have h' := hν α hα
      omega
  -- the open part
  let f : A := f₁ * f₂
  have hf : f₀ f ≠ 0 := by
    change f₀ (f₁ * f₂) ≠ 0
    rw [map_mul]
    exact mul_ne_zero (M₀ := k) (ne_of_eq_of_ne (by rw [hq]; rfl) hf₁)
      (ne_of_eq_of_ne (by rw [hq₁]; rfl) hf₂)
  have := hj
  refine ⟨j.left ''ᵁ PrimeSpectrum.basicOpen f, n, ?_, fun {S} x hx => ?_⟩
  · let z : PrimeSpectrum A := PrimeSpectrum.comap f₀.hom.toRingHom ⊥
    have hz : z ∈ PrimeSpectrum.basicOpen f := hf
    exact ⟨⟨j.left z, z, hz, rfl⟩⟩
  obtain ⟨g, hg, -⟩ :=
    Scheme.existsUnique_algSpec_lift j x (hx.trans (Set.image_subset_range _ _))
  have hgf : IsUnit (g f) := by
    by_contra h
    obtain ⟨I, hI, hfI⟩ := exists_max_ideal_of_mem_nonunits h
    subst hg
    obtain ⟨w, hw, hw'⟩ := hx ⟨(⟨I, hI.isPrime⟩ : PrimeSpectrum S), rfl⟩
    obtain rfl := j.left.isOpenEmbedding.injective hw'
    exact hw hfI
  replace hgf : IsUnit (g f₁ * g f₂) := map_mul g.hom f₁ f₂ ▸ hgf
  obtain ⟨⟨m, hm⟩, m₁, hm₁⟩ := hm (v := ℓ j) (w := ℓ x) (divisorHom g fun _ => hg) (s j) (s x)
  obtain ⟨ψ, hψ, hψ'⟩ := (t _ (s x)).exists_function hc hψ₀
  obtain ⟨a, y, hy, ha⟩ := H₁ m (by
    rw [hm]
    exact isUnit_of_mul_isUnit_left hgf)
  obtain ⟨E, hE, hE'⟩ := H₂ m₁ (by
    rw [hm₁]
    exact isUnit_of_mul_isUnit_right hgf)
  exact ⟨V (ℓ x), t _ (s x), ψ, a, y, hasZeros_divisorSection _, hψ, hψ', hy, ha,
    ⟨S, V₁ (ℓ x) (s x)⟩, t₁ _ (s x), ⟨𝟙 _, .idMap _ (whiskerLeft_algSpec_id X _),
      Category.id_comp _⟩, E, inferInstance, rfl, hE, hE'⟩

end MainEquivalence

end
