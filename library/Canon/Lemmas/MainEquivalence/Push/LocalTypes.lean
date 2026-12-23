import Canon.Lemmas.MainEquivalence.DeepBundles.BorelAtlases
import Canon.Lemmas.MainEquivalence.DeepBundles.SmoothAtlases
import Canon.Lemmas.MainEquivalence.Push.FunctionBaseChange
import Canon.Lemmas.MainEquivalence.Push.LeviContraction
import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.MainEquivalence.Reducible.UniversalScaling
import Canon.Lemmas.MainEquivalence.Torsors.FibreProductBundles

/-!
# Types of bundles near a point

Near each point of a base, a type of bundles for a Borel subgroup has a base change with a free
atlas. The functions that are inverse images along a push have base changes, too. If the section of
the push is zero, so are its inverse images.

## Main results

* `MainEquivalence.exists_towerFunction`: functions on bundles in two steps.
* `MainEquivalence.TypePush.IsPullbackFunction.exists_baseChange`: base changes of functions.
* `MainEquivalence.exists_pullback_zero`: inverse images of the section zero.
* `MainEquivalence.exists_leviSection`: the Borel subgroup of a Levi subgroup.
* `MainEquivalence.exists_baseChange_isFreeAtlas`: base changes with a free atlas.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard HopfAlgebra SatakeTheory.Parabolic
open AlgebraicGeometry.SchemeTorsor (MapOver)
open HopfAlgebra.BorelTorus TensorProduct SatakeTheory.MainEquivalence PositiveGradedBialgebra

namespace MainEquivalence

section Functions

variable {k : Type u} [CommRing k] {X B B' T : Over (Spec (.of k))} [GrpObj B] [GrpObj B']
  [GrpObj T] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ] [IsMonHom π]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] {V V₀ V' : BunPoint X T}

/-- **Functions on bundles in two steps**: a function on the bundles for `B'` of type `V` gives one
on those for `B`. -/
theorem exists_towerFunction [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
    (h : ρ ≫ τ = π) {ψ : ∀ E : BundlesOfType X τ V, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X τ V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E') :
    ∃ ψ' : ∀ E : BundlesOfType X π V, E.right.algebra,
      (∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E') ∧
        ∀ (E : BundlesOfType X τ V) (E' : BundlesOfType X ρ E.right),
          ψ' ((E.tower h).obj E') = E'.hom.map (ψ E) := by
  have (E : BunPoint X B) : IsIso ((inducedSteps X h).app E) := isIso_of_map _ (by
    rw [map_inducedSteps]
    exact IsIso.id _)
  let f (E : BundlesOfType X π V) : BundlesOfType X τ V :=
    StructuredArrow.mk (Y := (inducedFunctor X ρ).obj E.right)
      (E.hom ≫ inv ((inducedSteps X h).app E.right))
  refine ⟨fun E => ψ (f E), fun {E E'} m => ?_, fun E E' => ?_⟩
  · refine hψ (StructuredArrow.homMk (f := f E) (f' := f E') ((inducedFunctor X ρ).map m.right) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (E.hom ≫ ·) ?_).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (StructuredArrow.w m))))
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    exact (inducedSteps X h).naturality m.right
  · refine (hψ (StructuredArrow.homMk (f := E) (f' := f ((E.tower h).obj E')) E'.hom ?_)).symm
    exact (IsIso.eq_comp_inv _).2 (Category.assoc _ _ _)

/-- **Functions have base changes** that are inverse images along the push. -/
theorem TypePush.IsPullbackFunction.exists_baseChange {c' : Contraction T} {t : TypePush c' V V₀}
    {c : Contraction B} {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra} (h : t.IsPullbackFunction c ψ ψ₀)
    (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E') (n : V ⟶ V')
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op V'.algebra))}
    (y : MapOver (X ◁ (algSpec (.of k)).map n.map.op) L t.line) {s : SectionOfLine L}
    (hs : y.hom ≫ t.sec.toFun = s.toFun) :
    ∃ ψ' : ∀ E : BundlesOfType X π V', E.right.algebra,
      (∀ {E E' : BundlesOfType X π V'} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E') ∧
        (∀ E, ψ ((StructuredArrow.map n).obj E) = ψ' E) ∧
          (t.baseChange n y hs).IsPullbackFunction c ψ' ψ₀ :=
  ⟨_, fun m => hψ ((StructuredArrow.map n).map m), fun _ => rfl, h.baseChange n y hs⟩

/-- **The inverse image of the section zero** is the section zero. -/
theorem exists_pullback_zero {v ℓ : BunPoint X (lineUnits k)} (z : v ⟶ ℓ)
    {s : SectionOfLine v.torsor} {s₀ : SectionOfLine ℓ.torsor}
    (hz : z.torsor.hom ≫ s.toFun = (s₀.smul 0).toFun) {A : CommAlgCat.{u} k} (g : ℓ.algebra ⟶ A)
    {f : v.algebra ⟶ A} (hf : z.map ≫ g = f) :
    ∃ (L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A)))
      (y : MapOver (X ◁ (algSpec (.of k)).map f.op) L v.torsor) (s' : SectionOfLine L),
      y.hom ≫ s.toFun = s'.toFun ∧ (s'.smul (v := ⟨A, L⟩) 0).toFun = s'.toFun := by
  subst hf
  refine ⟨ℓ.torsor.pullback (X ◁ (algSpec (.of k)).map g.op),
    (MapOver.ofPullback ℓ.torsor _).compOver z.torsor ?_, (s₀.smul 0).pullback _,
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hz), (lineFunction_zero_mul _ _).trans ?_⟩
  · rw [op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
  · refine Eq.trans ?_ (congrArg (ℓ.torsor.pullbackFst _ ≫ ·) (lineFunction_zero_mul _ _)).symm
    rw [reassoc_of% ℓ.torsor.pullbackFst_proj, whiskerLeft_snd_assoc, map_comp_lineFunction,
      map_zero]

end Functions

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : BorelTorus k H Λ}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hr

/-- **The Borel subgroup of a Levi subgroup** is a subgroup of that of the group, and the
contraction restricts to it. -/
theorem exists_leviSection {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P μ).borel}
    (hr' : ∀ f, (leviBorelTorus hH P μ).productHom (r' f) = f ⊗ₜ[k] 1)
    {c : Contraction P.borelGroup} {c' : Contraction P.torusGroup}
    (hc : c.IsCompatible c' (groupMap r)) (hcμ : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k μ).comp P.torusRestriction)) :
    ∃ (s : H ⧸ P.borel →ₐc[k] _ ⧸ (leviBorelTorus hH P μ).borel)
      (c₀ : Contraction (leviBorelTorus hH P μ).borelGroup),
      (∀ x : H, s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) ∧
        groupMap s ≫ groupMap r = groupMap r' ∧ c₀.IsCompatible c (groupMap s) ∧
          c₀.IsCompatible c' (groupMap r') := by
  obtain ⟨-, q, s, c₀, -, -, -, hs, hc₀, h⟩ := exists_borelToLevi hH P hμ
  have h' := (h (r := r) (r' := r') hr hr').2
  obtain ⟨hcs, -⟩ := hc₀ c hcμ
  refine ⟨s, c₀, hs, h', hcs, ?_, ?_⟩
  · rw [← h', ← Category.assoc, hcs.cocharacter_comp, hc.cocharacter_comp]
  · rw [← h', ← Category.assoc, hcs.act_comp, Category.assoc, hc.act_comp, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]

include hH

/-- **Base changes with a free atlas** near a point, for a Borel subgroup. -/
theorem exists_baseChange_isFreeAtlas {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (V : BunPoint X P.torusGroup) {A : CommAlgCat.{u} k}
    [Algebra.Smooth k A] (f : V.algebra ⟶ A) (p : PrimeSpectrum A) :
    ∃ (V' : BunPoint X P.torusGroup) (_ : Algebra.Smooth k V'.algebra) (n : V ⟶ V')
      (g : A ⟶ V'.algebra) (b : BundlesOfType X (groupMap r) V')
      (_ : Algebra.Smooth k b.right.algebra),
      f ≫ g = n.map ∧ g.hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) ∧
          IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V') b := by
  let V₁ : BunPoint X P.torusGroup := ⟨A, V.torsor.pullback (X ◁ (algSpec (.of k)).map f.op)⟩
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨a, ha⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  let V₂ : BunPoint X P.torusGroup :=
    ⟨.of k k, V₁.torsor.pullback (X ◁ (algSpec (.of k)).map (CommAlgCat.ofHom a).op)⟩
  let q : V₁ ⟶ V₂ := ⟨CommAlgCat.ofHom a, .ofPullback V₁.torsor _⟩
  choose e he using fun χ => exists_hasFibreDegree (X := X)
    (L := V₂.torsor.associatedBundle (FDComod.character k χ))
    (let ⟨i⟩ := nonempty_characterLine_iso V₂.torsor χ
     (inducedAlong (characterMap k χ) V₂.torsor).isInvertible_characterLine.of_iso i)
  obtain ⟨g, hg, n, -, h⟩ := exists_forall_isFreeAtlas_borel hH P hr Function.bijective_id q he
  let A' := Localization.Away (M := A) g
  let ι : A ⟶ .of k A' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A')
  let V' : BunPoint X P.torusGroup :=
    ⟨.of k A', V₁.torsor.pullback (X ◁ (algSpec (.of k)).map ι.op)⟩
  let n₂ : V₁ ⟶ V' := ⟨ι, .ofPullback V₁.torsor _⟩
  obtain ⟨b, x, hx, hb⟩ := h n₂ (IsLocalization.Away.algebraMap_isUnit (S := A') g)
  have hg' : Algebra.Smooth A A' := .of_isLocalization_Away g
  have hA' : Algebra.Smooth k V'.algebra := .comp k A A'
  have hb' := (RingHom.smooth_algebraMap.2 hA').comp (smooth_of_isFreeExtension hx)
  exact ⟨V', hA', ⟨f, .ofPullback V.torsor _⟩ ≫ n₂, ι, b, RingHom.smooth_algebraMap.1
    ((congrArg RingHom.Smooth b.hom.map.hom.comp_algebraMap).mp hb'), rfl,
    RingHom.smooth_algebraMap.2 hg', (PrimeSpectrum.localization_away_comap_range A' g).ge
      fun hgp => hg (ha.ge (hpm hgp)), hb⟩

end MainEquivalence
