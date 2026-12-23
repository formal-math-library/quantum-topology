import Canon.Lemmas.MainEquivalence.DeepBundles.BorelSections
import Canon.Lemmas.MainEquivalence.Parabolic.DiscSections
import Canon.Lemmas.MainEquivalence.Parabolic.PoleDegree
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedModifications
import Canon.Lemmas.MainEquivalence.Parabolic.TorusDegrees
import Canon.Lemmas.MainEquivalence.PrincipalSteps.AttractorCoefficients
import Canon.Lemmas.MainEquivalence.Separated.LoopCells
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.MainEquivalence.BorelDegree

/-!
# Degrees of modifications of a torsor with a Borel reduction

By the Iwasawa decomposition each loop of a reductive group is the product of an arc and a loop of a
Borel subgroup. So a modification at a point of a torsor with a reduction to the Borel subgroup has
such a reduction as well. If its poles have order at most `N`, the degrees rise by at most `N`.

## Main results

* `MainEquivalence.exists_arc_mul_borel`: the Iwasawa decomposition.
* `MainEquivalence.HasBorelDegree.exists_source`: the degrees of a modification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  HopfAlgebra.BorelTorus LanglandsSpectral LanglandsStatement PositiveGradedBialgebra
  SatakeTheory.Parabolic
open AlgebraicGeometry.SchemeTorsor (exists_affineRestriction)
open scoped LaurentSeries PowerSeries TensorProduct

namespace MainEquivalence

section Iwasawa

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
  (P : BorelTorus k H Λ)

include hH

/-- A Borel subgroup is the attractor of a cocharacter. -/
theorem exists_borel_eq_attractorIdeal :
    ∃ l : Λ →+ ℤ, P.borel = attractorIdeal (innerAction P.torus) l := by
  obtain ⟨ι, _, R, _, F, b, -, hb, -⟩ := exists_leviDecomposition hH P 0
  obtain ⟨l, hl⟩ := exists_regular b
  refine ⟨l, hb.trans (attractorIdeal_eq_borelIdeal F l fun i ↦ ?_).symm⟩
  have := hl i
  rw [this.1]
  omega

/-- **The Iwasawa decomposition** for copies of the rings of power series and Laurent series. -/
theorem exists_arc_mul_borel {S K : Type u} [CommRing S] [Algebra k S] [CommRing K] [Algebra k K]
    {χ : S →ₐ[k] K} (e : S ≃ₐ[k] k⟦X⟧) (e' : K ≃ₐ[k] k⸨X⸩)
    (he : ∀ s, e' (χ s) = LaurentSeries.ofPowerSeriesAlgHom k k (e s)) (g : Points k H K) :
    ∃ (a : Points k H S) (p : Points k (H ⧸ P.borel) K), pointsMap k H χ a *
      Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) p = g := by
  obtain ⟨l, hl⟩ := exists_borel_eq_attractorIdeal hH P
  obtain ⟨a, p, hp, h⟩ := exists_arc_mul_attractor P hH l (pointsMap k H e'.toAlgHom g)
  obtain ⟨q, hq⟩ := exists_subgroupPoints_eq P.borel (g := p) (hl ▸ mem_attractorPoints.1 hp)
  refine ⟨pointsMap k H e.symm.toAlgHom a, pointsMap k _ e'.symm.toAlgHom q, ?_⟩
  have h₁ : Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) q = p := hq
  have h₂ : χ.comp e.symm.toAlgHom =
      e'.symm.toAlgHom.comp (LaurentSeries.ofPowerSeriesAlgHom k k) := AlgHom.ext fun s ↦ by
    refine (e'.symm_apply_eq.2 ?_).symm
    exact ((he _).trans (congrArg _ (e.apply_symm_apply s))).symm
  rw [← Points.pointsMap_comap, h₁, pointsMap_pointsMap_apply, h₂, ← pointsMap_pointsMap_apply]
  refine (map_mul (pointsMap k H e'.symm.toAlgHom) _ _).symm.trans ((congrArg _ h).trans ?_)
  exact Units.ext (WithConv.ext (AlgHom.ext fun x ↦ e'.symm_apply_apply _))

end Iwasawa

variable {k L Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing L]
  [HopfAlgebra k L] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

/-- **The Borel degree of a modification** with poles of order at most `N` is larger by at most `N`
on the weights of the representation. -/
theorem HasBorelDegree.exists_source {I : Type u} [Fintype I] [Unique I] (hL : IsReductive k L)
    {P : BorelTorus k L Λ} {x : I → ((Spec (.of k)).asOver (Spec (.of k)) ⟶ X)}
    {Q : SchemeTorsor P.ambientGroup (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {d : Λ →+ ℤ}
    (hQ : HasBorelDegree P ⟨.of k k, Q⟩ d) (m : Modification k x Q) :
    ∃ d' : Λ →+ ℤ, HasBorelDegree P ⟨.of k k, m.source⟩ d' ∧
      ∀ {n : ℕ} {c : Fin n → Fin n → L} {χ : Fin n → Λ} (_ : FDComod.IsComatrix (k := k) c)
        (_ : ∀ p q, P.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
        {N : I → ℤ}, HasPolesLE N c m.off → ∀ p, d' (χ p) ≤ d (χ p) + ∑ i, N i := by
  classical
  obtain ⟨B, F, j, t, hj, ht, hF⟩ := hQ
  have hinj := P.productHom_injective (P.injective_torus_radical hL)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hL
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  have : Algebra.FinitePresentation k L := .of_finiteType.1 ‹_›
  have : Algebra.FinitePresentation k (L ⧸ P.borel) := .of_finiteType.1 inferInstance
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  let π := Bialgebra.Quotient.mkBialgHom (R := k) P.borel
  let wB : TorsorMapAlong π B Q := ⟨j, hj.comp_proj.trans (Category.comp_id _), hj.equivariant⟩
  let wF : TorsorMapAlong ρ B F := ⟨t, ht'.1.trans (Category.comp_id _), ht'.2⟩
  obtain ⟨e, e', he⟩ := exists_series_discRing (paramTuple x m.map)
  obtain ⟨v⟩ := exists_affineRestriction m.source (discι (paramTuple x m.map))
  obtain ⟨s, hs⟩ := exists_section_restriction e v
  obtain ⟨s', hs'⟩ := exists_section_puncturedTorsor B e
  obtain ⟨N, o, wN, hN⟩ := exists_reduction_modification π (exists_arc_mul_borel hL P e e' he) wB
    m.off hs hs'
  obtain ⟨F', t', h₁, h₂⟩ := SchemeTorsor.exists_induced_of_monHom (borelProjection ρ) N
  let wF' : TorsorMapAlong ρ N F' := ⟨t', h₁, h₂⟩
  obtain ⟨d', hd'⟩ := exists_hasFibreDegree_character F'
  refine ⟨d', ⟨N, F', wN.hom, t', ⟨wN.hom_proj.trans (Category.comp_id _).symm, wN.act_hom⟩,
    (inducesTorusTorsor_iff hinj hρ).2 ⟨h₁.trans (Category.comp_id _).symm, h₂⟩, hd'⟩,
    fun {n c χ} hc hχ {M} hM p ↦ ?_⟩
  -- the diagonal coefficients are characters of the Borel subgroup
  obtain ⟨l, hl⟩ := exists_isContraction_borel hL hρ
  have h₀ := comatrix_mem_grading (φ := P.torusRestriction) (isComatrix_comp π hc) hχ p p
  have key : ρ (AddMonoidAlgebra.single (χ p) 1) = π (c p p) := by
    refine (congrArg ρ ?_).trans (hl.apply_apply_of_eq_zero (by rw [sub_self, map_zero]) h₀)
    exact ((hχ p p).trans (if_pos rfl)).symm
  let g : GroupLike k (L ⧸ P.borel) :=
    ⟨_, (AddMonoidAlgebra.isGroupLikeElem_single_one (χ p)).map ρ⟩
  exact ((hM.of_torsorMapAlong wB wN hN hc).degree_le (isComatrix_comp π hc) (g := g)
    (Submodule.subset_span ⟨(p, p), key.symm⟩)
    (hasFibreDegree_characterTorsor wF (g := g) rfl (hF (χ p)))
    (hasFibreDegree_characterTorsor wF' (g := g) rfl (hd' (χ p)))).1

end MainEquivalence
