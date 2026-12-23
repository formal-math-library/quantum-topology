import Canon.Lemmas.MainEquivalence.Truncation.LocalisedChart
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct
import Canon.Lemmas.Unicity.Density
import Canon.MainEquivalence.LeviBundle

/-!
# The zero section of a contracting chart of bundles

Let `M` be a subgroup of `P` with a retraction, and `P ⟶ G` a homomorphism. Suppose that the
`G`-bundle of the universal `P`-bundle with a given `M`-bundle `F` is a contracting chart, with the
algebra of `F` as coefficients, whose zero section has the `P`-bundles that come from `M` as its
points. Then the zero section is the `G`-bundle that `F` induces. This applies to the Levi subgroup
of the attractor of a one-parameter group.

## Main results

* `MainEquivalence.exists_hom_leviBundle_of_zeroIdeal_le`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory.BunPicard PositiveGradedBialgebra SatakeTheory

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra

namespace MainEquivalence

section

variable {k : Type u} [Field k] {X M P : Over (Spec (CommRingCat.of k))} [GrpObj M] [GrpObj P]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] [IsAffineHom P.hom]
  [Flat P.hom] [LocallyOfFinitePresentation P.hom] {i : M ⟶ P} {π : P ⟶ M} [IsMonHom i]
  [IsMonHom π]

/-- A bundle is induced along a retraction from the bundle that it induces. -/
theorem exists_hom_inducedFunctor_inducedFunctor (h : i ≫ π = 𝟙 M) (F : BunPoint X M) :
    ∃ m : F ⟶ (inducedFunctor X π).obj ((inducedFunctor X i).obj F), m.map = 𝟙 F.algebra := by
  obtain ⟨c⟩ := Tori.nonempty_bunStackMap_comp X i π
  have key : ∀ (ρ : M ⟶ M) [IsMonHom ρ], ρ = 𝟙 M →
      ∃ n : F ⟶ (inducedFunctor X ρ).obj F, n.map = 𝟙 F.algebra := by
    rintro _ _ rfl
    obtain ⟨e⟩ := Tori.nonempty_hom_bunStackMap_id X M
    exact ⟨e.app F, (@IsHomLift.eq_of_isHomLift _ _ _ _ (bunStack X M).p F
      ((inducedFunctor X (𝟙 M)).obj F) (𝟙 F.algebra) (e.app F) (e.isHomLift' F)).symm⟩
  obtain ⟨n, hn⟩ := key _ h
  let A : BunPoint X M := (inducedFunctor X π).obj ((inducedFunctor X i).obj F)
  let m : A ⟶ (inducedFunctor X (i ≫ π)).obj F := c.app F
  have hm : m.map = 𝟙 F.algebra := (@IsHomLift.eq_of_isHomLift _ _ _ _ (bunStack X M).p A
    ((inducedFunctor X (i ≫ π)).obj F) (𝟙 F.algebra) m (c.isHomLift' F)).symm
  obtain ⟨χ, hχ, -⟩ := (bunStack X M).exists_factor m (𝟙 A) (𝟙 F.algebra)
    ((Category.comp_id _).trans hm).symm
  exact ⟨n ≫ χ, (congrArg₂ (· ≫ ·) hn hχ).trans (Category.comp_id _)⟩

/-- The zero section of a contracting chart of bundles, for a subgroup with a retraction. -/
theorem exists_hom_of_zeroIdeal_le [IsAlgClosed k] (h : i ≫ π = 𝟙 M)
    {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {j : P ⟶ G} [IsMonHom j] {F : BunPoint X M}
    [Algebra.Smooth k F.algebra] {E : StructuredArrow F (inducedFunctor X π)}
    (hE : Limits.IsInitial E) {d : (bunStack X G).ContractingChart}
    (g : (inducedFunctor X j).obj E.right ≅ d.point) {q : F.algebra →ₐ[k] d.base}
    (hq : Function.Bijective q)
    (hd : ∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
      MvPolynomial.C (q a))
    (h₀ : ∀ (e : BunPoint X P) (f : E.right ⟶ e), Function.Bijective (algebraMap k e.algebra) →
      (d.zeroIdeal.map ((bunStack X _).p.map (g.inv ≫ (inducedFunctor X j).map f)).hom ≠ ⊤ ↔
        ∃ W, Nonempty ((inducedFunctor X i).obj W ⟶ e))) {y : BunPoint X G} (n : d.point ⟶ y)
    (hn : d.zeroIdeal ≤ RingHom.ker ((bunStack X _).p.map n).hom) :
    Nonempty ((inducedFunctor X j).obj ((inducedFunctor X i).obj F) ⟶ y) := by
  let I := inducedFunctor X j
  let J := inducedFunctor X i
  obtain ⟨m, hm⟩ := exists_hom_inducedFunctor_inducedFunctor h F
  let R : StructuredArrow F (inducedFunctor X π) := StructuredArrow.mk m
  let σ : E.right ⟶ J.obj F := (hE.to R).right
  have hσ (a : F.algebra) : σ.map.hom (E.hom.map.hom a) = a := by
    have h := congrArg BunPoint.Hom.map (StructuredArrow.w (hE.to R))
    exact congrArg (fun f => f.hom a) (h.trans hm)
  let τ : d.point ⟶ I.obj (J.obj F) := g.inv ≫ I.map σ
  have hτg (x : E.right.algebra) : ((bunStack X _).p.map τ).hom
      (((bunStack X _).p.map g.hom).hom x) = σ.map.hom x :=
    congrArg (fun f : I.obj E.right ⟶ I.obj (J.obj F) => ((bunStack X G).p.map f).hom x)
      (g.hom_inv_id_assoc (I.map σ))
  have hτ : d.zeroIdeal ≤ RingHom.ker ((bunStack X _).p.map τ).hom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨t, rfl⟩
    have := Algebra.Smooth.isReduced_of_field (k := k) (S := F.algebra)
    by_contra ha
    obtain ⟨v, hv⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (Z := F.algebra) ha
    obtain ⟨W, ν, e, hν⟩ := (bunStack X M).exists_lift_iso F
      (CommAlgCat.ofHom v : F.algebra ⟶ CommAlgCat.of k k)
    have hW : Function.Bijective (algebraMap k (J.obj W).algebra) := by
      have h : ⇑(algebraMap k ((bunStack X M).p.obj W)) = e.hom :=
        funext fun r => (e.hom.hom.commutes r).symm
      exact (congrArg Function.Bijective h).mpr (ConcreteCategory.bijective_of_isIso e.hom)
    refine (h₀ (J.obj W) (σ ≫ J.map ν) hW).2 ⟨W, ⟨𝟙 _⟩⟩ (Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, rfl⟩)) ?_)
    have h₁ : (bunStack X G).p.map (g.inv ≫ I.map (σ ≫ J.map ν)) =
        (bunStack X G).p.map τ ≫ CommAlgCat.ofHom v ≫ e.hom :=
      congrArg ((bunStack X G).p.map τ ≫ ·) hν
    rw [h₁]
    exact (isUnit_iff_ne_zero.2 hv).map e.hom.hom
  have hn' : (bunStack X G).p.map n = (bunStack X G).p.map τ ≫ E.hom.map ≫
      (bunStack X G).p.map g.hom ≫ (bunStack X G).p.map n := by
    ext z
    obtain ⟨a, ha⟩ := hq.2 (MvPolynomial.constantCoeff (d.coordinates z))
    have hz : z - ((bunStack X _).p.map g.hom).hom (E.hom.map.hom a) ∈ d.zeroIdeal := by
      rw [d.mem_zeroIdeal_iff, map_sub, map_sub, hd, MvPolynomial.constantCoeff_C, ha, sub_self]
    have h₁ := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hn hz))
    have h₂ := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hτ hz))
    exact h₁.trans (congrArg (fun b : F.algebra => ((bunStack X G).p.map n).hom
      (((bunStack X G).p.map g.hom).hom (E.hom.map.hom b))) ((h₂.trans (hτg _)).trans (hσ a)).symm)
  obtain ⟨χ, -, -⟩ := (bunStack X G).exists_factor τ n _ hn'
  exact ⟨χ⟩

end

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] {T : CharacterAction k H Λ} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsAffineHom (hopfGroup k H).hom]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **The zero section of the contracting chart of a family of bundles for the Levi subgroup** is
the family of induced bundles. -/
theorem exists_hom_leviBundle_of_zeroIdeal_le {F : BunPoint X (leviGroup T l)}
    [Algebra.Smooth k F.algebra] {E : Reductions F} (hE : Limits.IsInitial E)
    {d : (bunStack X (hopfGroup k H)).ContractingChart}
    (g : (inducedFunctor X (parabolicInclusion T l)).obj E.right ≅ d.point)
    {q : F.algebra →ₐ[k] d.base} (hq : Function.Bijective q)
    (hd : ∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
      MvPolynomial.C (q a))
    (h₀ : ∀ (e : BunPoint X (parabolicGroup T l)) (f : E.right ⟶ e),
      Function.Bijective (algebraMap k e.algebra) → (d.zeroIdeal.map ((bunStack X _).p.map
        (g.inv ≫ (inducedFunctor X (parabolicInclusion T l)).map f)).hom ≠ ⊤ ↔
          ∃ W, Nonempty ((inducedFunctor X (leviToParabolic T l)).obj W ⟶ e)))
    {y : BunPoint X (hopfGroup k H)} (n : d.point ⟶ y)
    (hn : d.zeroIdeal ≤ RingHom.ker ((bunStack X _).p.map n).hom) :
    Nonempty (leviBundle F ⟶ y) :=
  exists_hom_of_zeroIdeal_le (leviToParabolic_parabolicToLevi T l) hE g hq hd h₀ n hn

end MainEquivalence

end
