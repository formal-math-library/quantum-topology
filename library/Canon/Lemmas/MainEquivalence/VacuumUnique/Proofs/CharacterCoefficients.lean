import Canon.Lemmas.MainEquivalence.Coefficients.ConstantType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.Groups.DualQuotients
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.MatchedAtlases
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeProduct

/-!
# All root characters of a torus bundle give the same coefficient

Two torus bundles with isomorphic lines have free atlases for the bundles of these types that are
glued from the same cocycles.  They can be chosen such that two given root characters agree on
them.  Over a polynomial algebra all square roots of a line are isomorphic, so the coefficients of
the two characters agree.

## Main results

* `MainEquivalence.exists_bundlesOfType_pair`: the free atlases.
* `MainEquivalence.nonempty_coefficient_iso_of_isRootCharacter`: the coefficients.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard TensorProduct SatakeTheory SatakeTheory.MainEquivalence

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

open MonoidalCategory CartesianMonoidalCategory in
/-- Torus bundles with isomorphic lines have an equivariant map between them. -/
theorem VacuumUnique.nonempty_torusBundleMap_of_lines {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian X.left] {P : Pinning k H Λ}
    {F F' : SchemeTorsor P.toBorelTorus.torusGroup X}
    (hF : ∀ χ : Λ, Nonempty (F.associatedBundle (FDComod.character k χ) ≅
      F'.associatedBundle (FDComod.character k χ))) :
    Nonempty (VacuumUnique.TorusBundleMap (.id Λ) F F') := by
  obtain ⟨e⟩ := SplitTorus.nonempty_iso_of_lines (F := F) (F' := F') (Module.Free.chooseBasis ℤ Λ)
    fun _ => (hF _).some
  have h : VacuumUnique.torusMap k (.id Λ) = 𝟙 _ := by
    rw [VacuumUnique.torusMap, AddMonoidAlgebra.mapDomainBialgHom_id]
    exact algHomEquivSpec_id
  refine ⟨⟨e.hom.hom, e.hom.hom_proj, e.hom.act_hom.trans ?_⟩⟩
  rw [h, Category.comp_id]

/-- A bundle maps to the one that it induces along the identity of the group. -/
theorem exists_hom_inducedFunctor_id {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} (E : BunPoint X (hopfGroup k H)) :
    ∃ m : E ⟶ (inducedFunctor X (isogenyHom (BialgHom.id k H))).obj E, m.map = 𝟙 E.algebra := by
  have h (π : hopfGroup k H ⟶ hopfGroup k H) [IsMonHom π] (hπ : π = 𝟙 _) :
      ∃ m : E ⟶ (inducedFunctor X π).obj E, m.map = 𝟙 E.algebra := by
    subst hπ
    obtain ⟨t⟩ := SatakeTheory.Tori.nonempty_hom_bunStackMap_id X (hopfGroup k H)
    exact ⟨t.app E, (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (t.isHomLift' E)).trans
      ((Category.id_comp _).trans (Category.id_comp _))⟩
  exact h _ algHomEquivSpec_id

section

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : Pinning k H Λ}

/-- **Matched bundles of constant type** for isomorphic torus bundles: free atlases over polynomial
algebras that induce isomorphic bundles, on which the root characters agree. -/
theorem exists_bundlesOfType_pair (hH : IsReductive k H)
    (hinj : Function.Injective P.toBorelTorus.productHom)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {F F' : SchemeTorsor P.toBorelTorus.torusGroup X}
    (hF : ∀ χ : Λ, Nonempty (F.associatedBundle (FDComod.character k χ) ≅
      F'.associatedBundle (FDComod.character k χ)))
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsRootCharacter P F χ)
    {χ' : (bunUnipotentStack P.toBorelTorus X F').toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ' : IsRootCharacter P F' χ') :
    ∃ (b : BundlesOfType X (groupMap r) (constantType F))
      (b' : BundlesOfType X (groupMap r) (constantType F')) (n : ℕ)
      (θ : (inducedFunctor X P.toBorelTorus.borelInclusion).obj b.right ≅
        (inducedFunctor X P.toBorelTorus.borelInclusion).obj b'.right),
      Nonempty (b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F')) b' ∧
        θ.hom.map (lineValue χ ((constantTypeFunctor hinj hr F).obj b)) =
          lineValue χ' ((constantTypeFunctor hinj hr F').obj b') := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  obtain ⟨q⟩ := VacuumUnique.nonempty_torusBundleMap_of_lines hF
  obtain ⟨a, a', n, ε, μ, ⟨σ⟩, ha, ha', hμ, hε⟩ := q.exists_atlases hH hH (.refl P) hχ hχ'
  have := isEquivalence_constantTypeFunctor hinj hr F
  have := isEquivalence_constantTypeFunctor hinj hr F'
  let b := (constantTypeFunctor hinj hr F).inv.obj a
  let b' := (constantTypeFunctor hinj hr F').inv.obj a'
  let j : (constantTypeFunctor hinj hr F).obj b ≅ a :=
    (constantTypeFunctor hinj hr F).asEquivalence.counitIso.app a
  let j' : (constantTypeFunctor hinj hr F').obj b' ≅ a' :=
    (constantTypeFunctor hinj hr F').asEquivalence.counitIso.app a'
  -- the bundles for the group
  let B := bunStack X P.toBorelTorus.ambientGroup
  obtain ⟨m, hm⟩ := exists_hom_inducedFunctor_id a.groupPoint
  let ν : a.groupPoint ⟶ a'.groupPoint := m ≫ μ
  have hν : ν.map = CommAlgCat.ofHom ε.toAlgHom := (congrArg (· ≫ μ.map) hm).trans
    ((Category.id_comp _).trans hμ)
  have : IsIso (B.p.map ν) := (congrArg (fun t => IsIso t) hν).mpr (CommAlgCat.isoMk ε).isIso_hom
  have := B.isStronglyCocartesian ν
  have : IsIso ν := Functor.IsStronglyCocartesian.isIso_of_base_isIso B.p (B.p.map ν) ν
  let i : (inducedFunctor X P.toBorelTorus.borelInclusion).obj b.right ≅ a.groupPoint :=
    (bunUnipotentToBunGroup P.toBorelTorus X F).toFunctor.mapIso j
  let i' : (inducedFunctor X P.toBorelTorus.borelInclusion).obj b'.right ≅ a'.groupPoint :=
    (bunUnipotentToBunGroup P.toBorelTorus X F').toFunctor.mapIso j'
  refine ⟨b, b', n, i ≪≫ asIso ν ≪≫ i'.symm, ?_, ?_, ?_, ?_⟩
  · have h := (BunUnipotentPoint.toAlgebra P.toBorelTorus X F).mapIso j
    exact ⟨h ≪≫ CommAlgCat.isoMk (ε.trans σ.symm)⟩
  · exact IsFreeAtlas.map_of_isEquivalence (p := BunUnipotentPoint.toAlgebra P.toBorelTorus X F)
      (p' := BundlesOfType.toAlgebra X (groupMap r) (constantType F))
      (Functor.isoWhiskerRight (constantTypeFunctor hinj hr F).asEquivalence.counitIso
        (BunUnipotentPoint.toAlgebra P.toBorelTorus X F)) ha
  · exact IsFreeAtlas.map_of_isEquivalence (p := BunUnipotentPoint.toAlgebra P.toBorelTorus X F')
      (p' := BundlesOfType.toAlgebra X (groupMap r) (constantType F'))
      (Functor.isoWhiskerRight (constantTypeFunctor hinj hr F').asEquivalence.counitIso
        (BunUnipotentPoint.toAlgebra P.toBorelTorus X F')) ha'
  · have h₁ : i.hom.map (lineValue χ ((constantTypeFunctor hinj hr F).obj b)) = lineValue χ a :=
      (ConcreteCategory.congr_hom j.hom.group_map _).trans (map_lineValue χ j.hom)
    have h₂ : i'.inv.map (lineValue χ' a') =
        lineValue χ' ((constantTypeFunctor hinj hr F').obj b') :=
      (ConcreteCategory.congr_hom j'.inv.group_map _).trans (map_lineValue χ' j'.inv)
    have h₃ : ν.map (lineValue χ a) = lineValue χ' a' :=
      (ConcreteCategory.congr_hom hν _).trans hε
    exact (congrArg (fun t => i'.inv.map (ν.map t)) h₁).trans ((congrArg _ h₃).trans h₂)

end

section Roots

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [∀ (R : Type u) [CommRing R]
    [Algebra k R], HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {r : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : r ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

open MonoidalCategory

/-- Coefficients at bundles over isomorphic polynomial algebras that induce isomorphic bundles. -/
theorem CoefficientDatum.nonempty_coefficient_ofRoots_iso
    {V V' : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (.op (.of k k)))}
    {ψ : ∀ E : BundlesOfType X π ⟨.of k k, V⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π ⟨.of k k, V⟩} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {ψ' : ∀ E : BundlesOfType X π ⟨.of k k, V'⟩, E.right.algebra}
    (hψ' : ∀ {E E' : BundlesOfType X π ⟨.of k k, V'⟩} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E')
    {b : BundlesOfType X π ⟨.of k k, V⟩} {b' : BundlesOfType X π ⟨.of k k, V'⟩} {n : ℕ}
    (σ : b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    (θ : (inducedFunctor X j).obj b.right ≅ (inducedFunctor X j).obj b'.right)
    (h : θ.hom.map (ψ b) = ψ' b')
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((ofRoots i _ ψ hψ).point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((ofRoots i _ ψ' hψ').point.obj b'))] :
    Nonempty ((ofRoots i _ ψ hψ).coefficient b ≅ (ofRoots i _ ψ' hψ').coefficient b') := by
  let D := ofRoots i _ ψ hψ
  let D' := ofRoots i _ ψ' hψ'
  have : Algebra.Smooth k D.type.algebra := inferInstanceAs (Algebra.Smooth k k)
  have h₁ : (i.hom.app b.right).map ((i.inv.app b.right).map (ψ b)) = ψ b :=
    ConcreteCategory.congr_hom (congrArg BunPoint.Hom.map (i.inv_hom_id_app b.right)) (ψ b)
  exact D.nonempty_coefficient_iso_joint b σ (Q := D'.point.obj b')
    (i.app b.right ≪≫ θ ≪≫ (i.app b'.right).symm) (f := (b'.hom.map ≫ D'.toPoint b').hom)
      (Subsingleton.elim _ _) (ψ := D'.toPoint b' (D'.function b'))
        (congrArg (i.inv.app b'.right).map ((congrArg θ.hom.map h₁).trans h))

/-- Coefficients for two types of bundles agree if free atlases of both over isomorphic polynomial
algebras induce isomorphic bundles. -/
theorem CoefficientDatum.nonempty_coefficient_ofRoots_iso_of_isFreeAtlas
    {V V' : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (.op (.of k k)))}
    {ψ : ∀ E : BundlesOfType X π ⟨.of k k, V⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π ⟨.of k k, V⟩} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {ψ' : ∀ E : BundlesOfType X π ⟨.of k k, V'⟩, E.right.algebra}
    (hψ' : ∀ {E E' : BundlesOfType X π ⟨.of k k, V'⟩} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E')
    {a b : BundlesOfType X π ⟨.of k k, V⟩} {a' b' : BundlesOfType X π ⟨.of k k, V'⟩} {n : ℕ}
    (ha : IsFreeAtlas (BundlesOfType.toAlgebra X π _) a)
    (ha' : IsFreeAtlas (BundlesOfType.toAlgebra X π _) a')
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π _) b)
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X π _) b')
    (σ : b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    (θ : (inducedFunctor X j).obj b.right ≅ (inducedFunctor X j).obj b'.right)
    (h : θ.hom.map (ψ b) = ψ' b')
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((ofRoots i _ ψ hψ).point.obj a))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((ofRoots i _ ψ' hψ').point.obj a'))] :
    Nonempty ((ofRoots i _ ψ hψ).coefficient a ≅ (ofRoots i _ ψ' hψ').coefficient a') := by
  have : Algebra.Smooth k (ofRoots i _ ψ hψ).type.algebra := inferInstanceAs (Algebra.Smooth k k)
  have : Algebra.Smooth k (ofRoots i _ ψ' hψ').type.algebra := inferInstanceAs (Algebra.Smooth k k)
  have hn : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
  let p := (bunStack X G).p
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj ((ofRoots i _ ψ hψ).point.obj b)) :=
    hn.of_equiv (CommAlgCat.algEquivOfIso (p.mapIso (i.app b.right) ≪≫ σ).symm)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj ((ofRoots i _ ψ' hψ').point.obj b')) :=
    hn.of_equiv (CommAlgCat.algEquivOfIso
      (p.mapIso (i.app b'.right ≪≫ θ.symm) ≪≫ σ).symm)
  obtain ⟨j₁⟩ := (ofRoots i _ ψ hψ).nonempty_coefficient_iso ha hb
  obtain ⟨j₂⟩ := (ofRoots i _ ψ' hψ').nonempty_coefficient_iso hb' ha'
  obtain ⟨j⟩ := nonempty_coefficient_ofRoots_iso i hψ hψ' σ θ h
  exact ⟨j₁ ≪≫ j ≪≫ j₂⟩

end Roots

/-- **All root characters of a torus bundle** give the same coefficient. -/
theorem nonempty_coefficient_iso_of_isRootCharacter {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) {P : Pinning k H Λ}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {F F' : SchemeTorsor P.toBorelTorus.torusGroup X}
    (hF : ∀ χ : Λ, Nonempty (F.associatedBundle (FDComod.character k χ) ≅
      F'.associatedBundle (FDComod.character k χ)))
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsRootCharacter P F χ)
    {χ' : (bunUnipotentStack P.toBorelTorus X F').toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ' : IsRootCharacter P F' χ')
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F)} (m : E ⟶ E'),
      m.right.map (lineValue χ ((constantTypeFunctor hinj hr F).obj E)) =
        lineValue χ ((constantTypeFunctor hinj hr F).obj E'))
    (hψ' : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F')} (m : E ⟶ E'),
      m.right.map (lineValue χ' ((constantTypeFunctor hinj hr F').obj E)) =
        lineValue χ' ((constantTypeFunctor hinj hr F').obj E'))
    {b : BundlesOfType X (groupMap r) (constantType F)}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b)
    {b' : BundlesOfType X (groupMap r) (constantType F')}
    (hb' : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F')) b')
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i (constantType F)
      (fun E => lineValue χ ((constantTypeFunctor hinj hr F).obj E)) hψ).point.obj b))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i (constantType F')
      (fun E => lineValue χ' ((constantTypeFunctor hinj hr F').obj E)) hψ').point.obj b'))] :
    Nonempty ((CoefficientDatum.ofRoots i (constantType F)
        (fun E => lineValue χ ((constantTypeFunctor hinj hr F).obj E)) hψ).coefficient b ≅
      (CoefficientDatum.ofRoots i (constantType F')
        (fun E => lineValue χ' ((constantTypeFunctor hinj hr F').obj E)) hψ').coefficient b') := by
  have h := exists_bundlesOfType_pair hH hinj hr hF hχ hχ'
  obtain ⟨b₁, b₂, n, θ, ⟨σ⟩, hb₁, hb₂, hθ⟩ := h
  exact CoefficientDatum.nonempty_coefficient_ofRoots_iso_of_isFreeAtlas i hψ hψ' hb hb' hb₁ hb₂ σ θ
    hθ

end MainEquivalence

end
