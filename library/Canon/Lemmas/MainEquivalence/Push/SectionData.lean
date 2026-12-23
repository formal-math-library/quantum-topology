import Canon.Lemmas.MainEquivalence.DeepBundles.BorelAtlases
import Canon.Lemmas.MainEquivalence.Push.SectionsOfLargeDegree
import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.MainEquivalence.Reducible.UniversalScaling
import Canon.MainEquivalence.ConstantType

/-!
# Sections of a line of large degree and bundles for a Borel subgroup

Let `μ` be a dominant cocharacter and `F` a bundle for the torus. A section of a line of degree `d`
has a type `V`, the bundle for the torus whose push along the section is `F`. Near each line of
large degree there are a universal section and a free atlas of the bundles of type `V`. It has at
most `⟨μ, 2ρ⟩ d + N` coordinates, where `N` does not depend on the line.

## Main results

* `MainEquivalence.Contraction.IsCompatible.cocharacter_eq`: the cocharacter of the torus.
* `MainEquivalence.exists_forall_sectionData`: universal sections and free atlases.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard HopfAlgebra
open HopfAlgebra.BorelTorus TensorProduct SatakeTheory.MainEquivalence

namespace MainEquivalence

section Lines

variable {k : Type u} [CommRing k] {X M : Over (Spec (CommRingCat.of k))}

/-- Lines have sections. -/
theorem nonempty_sectionOfLine (v : BunPoint X (lineUnits k)) :
    Nonempty (SectionOfLine v.torsor) :=
  ⟨⟨v.torsor.proj ≫ snd _ _ ≫ lineFunction 0, by
    rw [reassoc_of% v.torsor.act_proj, ← Category.assoc, lineFunction_zero_mul]⟩⟩

/-- Types of pushed bundles are natural in the line. -/
theorem exists_hom_of_pushMap [GrpObj M] {c' : Contraction M} (hc' : c'.act = snd _ _)
    {V₀ : BunPoint X M} {v w : BunPoint X (lineUnits k)} (g : v ⟶ w)
    {f₁ : V₀.algebra ⟶ v.algebra} {f₂ : V₀.algebra ⟶ w.algebra} (hf : f₁ ≫ g.map = f₂)
    {s₁ : SectionOfLine v.torsor} {s₂ : SectionOfLine w.torsor}
    {V₁ : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (op v.algebra))}
    {V₂ : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (op w.algebra))}
    (h₁ : PushMap c' s₁ V₁ (X ◁ (algSpec (.of k)).map f₁.op) V₀.torsor)
    (h₂ : PushMap c' s₂ V₂ (X ◁ (algSpec (.of k)).map f₂.op) V₀.torsor) :
    ∃ m : (⟨v.algebra, V₁⟩ : BunPoint X M) ⟶ ⟨w.algebra, V₂⟩, m.map = g.map := by
  subst hf
  obtain ⟨n, -⟩ := exists_mapOver_of_pushMap hc' h₁ h₂ (whiskerLeft_algSpec_comp X f₁ g.map)
    g.torsor
  exact ⟨⟨g.map, n⟩, rfl⟩

end Lines

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- The cocharacter of the torus for a contraction of a Borel subgroup. -/
theorem Contraction.IsCompatible.cocharacter_eq {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
    (hc : c.IsCompatible c' (groupMap r)) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {μ : Λ →+ ℤ}
    (hcμ : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp
      P.torusRestriction)) :
    c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k μ) := by
  have h : groupMap P.torusRestriction ≫ groupMap r = 𝟙 _ := torusInclusion_borelProjection hr
  rw [← hc.cocharacter_comp, hcμ, ← groupMap_comp, Category.assoc, h, Category.comp_id]

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Universal sections and free atlases** exist near each line of large degree. -/
theorem exists_forall_sectionData (hH : IsReductive k H)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    (hcμ : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp
      P.torusRestriction)) (F : SchemeTorsor P.torusGroup X)
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    (hψ₀ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E'),
      m.right.map (ψ₀ E) = ψ₀ E') :
    ∃ N : ℕ, ∀ {ℓ : BunPoint X (lineUnits k)}
      {T : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
      (q : ℓ ⟶ ⟨.of k k, T⟩) {d : ℕ},
      (T.associatedBundle (FDComod.character k (1 : ℤ))).HasLineDegree
        (snd X ((algSpec (.of k)).obj (op (.of k k)))).left d → 2 * curveGenus X < d + 2 →
      ∃ f, q.map f ≠ 0 ∧ ∃ h n : ℕ, d + 1 = h + curveGenus X ∧
        (n : ℤ) ≤ μ P.twoRho * d + N ∧ ∀ {ℓ' : BunPoint X (lineUnits k)} (g : ℓ ⟶ ℓ'),
        IsUnit (g.map f) → ∃ (V : BunPoint X P.torusGroup) (t : TypePush c' V (constantType F))
          (m : ℓ' ⟶ ⟨V.algebra, t.line⟩) (x : Fin h → V.algebra)
          (z : (⟨V.algebra, t.line⟩ : BunPoint X (lineUnits k)) ⟶ ℓ')
          (s₀ : SectionOfLine ℓ'.torsor)
          (ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra)
          (b : BundlesOfType X (groupMap r) V) (y : Fin n → b.right.algebra),
          IsUniversalSection m t.sec ∧ IsSectionCoordinates m t.sec x ∧ m ≫ z = 𝟙 ℓ' ∧
            z.torsor.hom ≫ t.sec.toFun = (s₀.smul 0).toFun ∧
            (∀ {E E' : BundlesOfType X (groupMap r) V} (m : E ⟶ E'),
              m.right.map (ψ E) = ψ E') ∧ t.IsPullbackFunction c ψ ψ₀ ∧
            BunUnipotent.IsFreeExtension b.hom.map y ∧
            IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b := by
  choose e he using fun χ => exists_hasFibreDegree (X := X)
    (L := (constantType F).torsor.associatedBundle (FDComod.character k χ))
    (let ⟨i⟩ := nonempty_characterLine_iso (constantType F).torsor χ
     (inducedAlong (characterMap k χ) (constantType F).torsor).isInvertible_characterLine.of_iso i)
  let b (A : CommAlgCat.{u} k) : (constantType F).algebra ⟶ A :=
    CommAlgCat.ofHom (Algebra.ofId k A)
  have hb {A B : CommAlgCat.{u} k} (g : A ⟶ B) : b A ≫ g = b B :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  -- the types for all lines
  choose V p hp using fun w : BunPoint X (lineUnits k) =>
    exists_typePush (V₀ := constantType F) hc' (b w.algebra) w.torsor
  let W (w : BunPoint X (lineUnits k)) : BunPoint X P.torusGroup := ⟨w.algebra, V w⟩
  have hW {v w : BunPoint X (lineUnits k)} (g : v ⟶ w) : ∃ m : W v ⟶ W w, m.map = g.map := by
    obtain ⟨s⟩ := nonempty_sectionOfLine v
    obtain ⟨s'⟩ := nonempty_sectionOfLine w
    obtain ⟨m, -⟩ := hp v s
    obtain ⟨m', -⟩ := hp w s'
    exact exists_hom_of_pushMap hc' g (hb g.map) m m'
  refine ⟨∑ᶠ α ∈ P.positiveRoots, (curveGenus X + (e α).natAbs), fun {ℓ T} q {d} hd hdg => ?_⟩
  obtain ⟨f₁, hf₁, h, hh, H₁⟩ := exists_forall_isUniversalSection q hd hdg
  obtain ⟨q', hq'⟩ := hW q
  obtain ⟨f₂, hf₂, n, hn, H₂⟩ := exists_forall_isFreeAtlas_borel hH P hr (V₁ := W ⟨.of k k, T⟩)
    Function.bijective_id q' (e := fun χ => e χ - μ χ * d) fun χ => by
      obtain ⟨s⟩ := nonempty_sectionOfLine (⟨.of k k, T⟩ : BunPoint X (lineUnits k))
      obtain ⟨m, -⟩ := hp _ s
      exact hasFibreDegree_of_pushMap hc' (hc.cocharacter_eq hr hcμ) m (he χ)
        (hasFibreDegree_of_hasLineDegree hd)
  refine ⟨f₁ * f₂, ?_, h, n, hh, ?_, fun {ℓ'} g hg => ?_⟩
  · rw [map_mul]
    exact mul_ne_zero (M₀ := k) hf₁ (hq' ▸ hf₂)
  · have hfin := P.finite_positiveRoots
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hn ⊢
    rw [BorelTorus.twoRho, μ.map_finsum_mem _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      Finset.sum_mul, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine (Nat.cast_le.2 hn).trans ((Nat.cast_sum _ _).trans_le (Finset.sum_le_sum fun α hα => ?_))
    have : 0 ≤ μ α * d := mul_nonneg (hμ α (hfin.mem_toFinset.1 hα)) (Nat.cast_nonneg d)
    omega
  · rw [map_mul] at hg
    obtain ⟨w, m, s, x, z, s₀, h₁, h₂, h₃, h₄⟩ := H₁ g (isUnit_of_mul_isUnit_left hg)
    obtain ⟨i, -⟩ := hp w s
    let t : TypePush c' (W w) (constantType F) := ⟨w.torsor, s, b w.algebra, i⟩
    obtain ⟨ψ, hψ, hψ'⟩ := t.exists_function hc hψ₀
    obtain ⟨m', hm'⟩ := hW (g ≫ m)
    obtain ⟨a, y, hy, ha⟩ := H₂ m' (by
      rw [hm']
      exact (isUnit_of_mul_isUnit_right hg).map m.map.hom)
    exact ⟨W w, t, m, x, z, s₀, ψ, a, y, h₁, h₂, h₃, h₄, hψ, hψ', hy, ha⟩

end MainEquivalence

end
