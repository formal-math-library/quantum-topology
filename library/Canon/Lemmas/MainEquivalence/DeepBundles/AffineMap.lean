import Canon.Lemmas.DerivedGeometry.MappingPrestack.PrestackTriples
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.MainEquivalence.DeepBundles.AffineSpace

/-!
# The map from bundles of unipotent radicals to bundles is affine

Let `F` be a torsor of the torus of a Borel subgroup on a smooth projective curve such that the
lines of the positive roots have no global sections.  Then `Bun_{N,F}` is an affine space and the
stack of bundles has affine diagonal, so `Bun_{N,F} ⟶ Bun_G` is affine: for a bundle `E` over an
algebra `R` the points of `Bun_{N,F}` with a map from `E` to their bundle have an initial one, and
its algebra is of finite type over `R`.

## Main results

* `LanglandsStatement.BunUnipotentPoint.exists_universalReduction`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra
open scoped TensorProduct

/-- Morphisms of bundles over algebras factor uniquely through morphisms of bundles as their maps of
algebras do. -/
theorem ClassicalLanglands.BunPoint.existsUnique_factor {K : CommRingCat.{u}}
    {X G : Over (Spec K)} [GrpObj G] {A B D : BunPoint X G} (m : A ⟶ B) (n : A ⟶ D)
    (g : B.algebra ⟶ D.algebra) (h : n.map = m.map ≫ g) : ∃! t : B ⟶ D, t.map = g ∧ m ≫ t = n :=
  (bunStack X G).existsUnique_hom_of_fac m g n h

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- Morphisms of points factor uniquely through morphisms of points as their maps of algebras
do. -/
theorem existsUnique_factor {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
    {F : SchemeTorsor P.torusGroup C} {a b d : BunUnipotentPoint P C F} (m : a ⟶ b) (n : a ⟶ d)
    (g : b.borel.algebra ⟶ d.borel.algebra) (h : n.borel.map = m.borel.map ≫ g) :
    ∃! t : b ⟶ d, t.borel.map = g ∧ m ≫ t = n :=
  (bunUnipotentStack P C F).existsUnique_hom_of_fac m g n h

/-- **`Bun_{N,F} ⟶ Bun_G` is affine of finite type** if the lines of the positive roots have no
sections: the reductions of a bundle `E` over an algebra have a universal one. -/
theorem exists_universalReduction [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k (A := H)) (P : BorelTorus k H X)
    (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
    (F : SchemeTorsor P.torusGroup C)
    (hF : ∀ α ∈ P.positiveRoots,
      ∀ s : Γ(F.associatedBundle (FDComod.character k α), ⊤), s = 0)
    (E : BunPoint C P.ambientGroup) :
    ∃ (a : BunUnipotentPoint P C F) (m : E ⟶ a.groupPoint), m.map.hom.toRingHom.FiniteType ∧
      ∀ (b : BunUnipotentPoint P C F) (n : E ⟶ b.groupPoint), ∃! q : a ⟶ b, m ≫ q.group = n := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨N, a₀, ha₀, ⟨h₀⟩⟩ := exists_isInitial hG P C F hF
  obtain ⟨c, i, j, hc, hft⟩ := BunPoint.exists_coproduct E a₀.groupPoint
  obtain ⟨a, m', hm'⟩ := exists_lift a₀ j.map
  obtain ⟨ε, hε⟩ : ∃ ε : c.algebra ≅ a.borel.algebra, m'.borel.map = j.map ≫ ε.hom :=
    ⟨eqToIso (IsHomLift.codomain_eq (toAlgebra P C F) j.map m').symm, by
      refine (IsHomLift.fac' (toAlgebra P C F) j.map m').trans ?_
      exact Category.id_comp _⟩
  obtain ⟨κ, ⟨hκ, hκ'⟩, -⟩ := BunPoint.existsUnique_factor j m'.group ε.hom
    (m'.group_map.trans hε)
  refine ⟨a, i ≫ κ, ?_, fun b n ↦ ?_⟩
  · have hA : Algebra.FiniteType k a₀.borel.algebra := by
      rw [ha₀]
      exact inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin N) k))
    have hκ'' : (i ≫ κ).map = i.map ≫ ε.hom := congrArg (i.map ≫ ·) hκ
    have hi : i.map.hom.toRingHom.FiniteType := by
      have : Algebra.FiniteType E.algebra (E.algebra ⊗[k] a₀.borel.algebra) := inferInstance
      have h := RingHom.FiniteType.comp hft (RingHom.finiteType_algebraMap.2 this)
      rwa [← Algebra.TensorProduct.productMap_left i.map.hom j.map.hom]
    rw [hκ'']
    exact RingHom.FiniteType.comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso ε.hom).2) hi
  obtain ⟨t, ⟨hit, hjt⟩, huniq⟩ := hc n (h₀.to b).group
  have hq₀ : (h₀.to b).borel.map = m'.borel.map ≫ ε.inv ≫ t.map := by
    rw [hε, Category.assoc, ε.hom_inv_id_assoc, ← (h₀.to b).group_map, ← hjt]
    rfl
  obtain ⟨q, ⟨hq, hq'⟩, hquniq⟩ := existsUnique_factor m' (h₀.to b) (ε.inv ≫ t.map) hq₀
  have hκq : ∀ q' : a ⟶ b, j ≫ κ ≫ q'.group = (h₀.to b).group := fun q' ↦ by
    rw [← Category.assoc, hκ']
    exact congrArg Hom.group (h₀.hom_ext (m' ≫ q') (h₀.to b))
  refine ⟨q, ?_, fun q' hq'' ↦ hquniq q' ⟨?_, h₀.hom_ext _ _⟩⟩
  · have h : κ ≫ q.group = t :=
      (BunPoint.existsUnique_factor j (h₀.to b).group t.map
        (congrArg BunPoint.Hom.map hjt.symm)).unique
        ⟨(congrArg₂ (· ≫ ·) hκ (q.group_map.trans hq)).trans (ε.hom_inv_id_assoc t.map), hκq q⟩
        ⟨rfl, hjt⟩
    exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) h).trans hit)
  · have h : κ ≫ q'.group = t := huniq _ ⟨(Category.assoc _ _ _).symm.trans hq'', hκq q'⟩
    have h' : ε.hom ≫ q'.borel.map = t.map :=
      (congrArg₂ (· ≫ ·) hκ.symm q'.group_map.symm).trans (congrArg BunPoint.Hom.map h)
    rw [← h', ε.inv_hom_id_assoc]

end LanglandsStatement.BunUnipotentPoint

end
