import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowFactorData
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.JetChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.SliceReading

/-!
# The fibres of the family of an object

The family of an object of the Satake category on a window times the line has a fibre at the origin,
the object on the window, and one at each point where the roots are apart, with the classes of the
object.  Each of them gives fibres of the families of all pairs of which the object is the first one.

## Main results

* `SatakeTheory.exists_slice_of_eq`: a slice passes to smooth spaces equal to the varieties.
* `SatakeTheory.exists_objectFibres`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows
  SatakePackage.LanglandsSatake.PairingWindows HopfAlgebra

open ClassicalLanglands hiding gradedMap

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] hasModuleExt

section Slice

variable {k : Type u} [Field k] [CharZero k] {Z T : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth T.hom] {S W : SmoothSpace k}
  {p : Z ⟶ T} {p' : S.toOver ⟶ W.toOver} {s : Γ(Z.left, ⊤)} {s' : Γ(S.toOver.left, ⊤)}
  {K : SheafOfModules.{u} (differentialOperatorSheaf Z)} {K' : S.Modules}
  {M : SheafOfModules.{u} (differentialOperatorSheaf T)} {M' : W.Modules}

omit [CharZero k] in
/-- The image of a slice, read on smooth spaces equal to the varieties, is exact and linear. -/
theorem exact_sliceImage_of_eq (h : (sliceImage p s).Additive ∧
      PreservesFiniteLimits (sliceImage p s) ∧ PreservesFiniteColimits (sliceImage p s) ∧
        (sliceImage p s).Linear k)
    (hZ : Z = S.toOver) (hT : T = W.toOver) (hp : p ≍ p') (hs : s ≍ s') :
    (sliceImage p' s').Additive ∧ PreservesFiniteLimits (sliceImage p' s') ∧
      PreservesFiniteColimits (sliceImage p' s') ∧ (sliceImage p' s').Linear k := by
  subst hZ hT; cases hp; cases hs; exact h

/-- **A slice of a module passes to smooth spaces equal to the varieties.** -/
theorem exists_slice_of_eq [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
    [PreservesFiniteColimits (sliceImage p s)] [(sliceImage p' s').Additive]
    [PreservesFiniteLimits (sliceImage p' s')] [PreservesFiniteColimits (sliceImage p' s')]
    (θ : (cutTarget s).obj K ≅ (sliceImage p s).obj M)
    (hγ : ∀ m, Function.Bijective
      (gysinClass (sliceImage p s) (sliceClass p s) (N := M) (m := m) rfl))
    (hZ : Z = S.toOver) (hT : T = W.toOver) (hp : p ≍ p') (hs : s ≍ s') (hK : K ≍ K')
    (hM : M ≍ M') :
    ∃ _ : (cutTarget s').obj K' ≅ (sliceImage p' s').obj M', ∀ m, Function.Bijective
      (gysinClass (sliceImage p' s') (sliceClass p' s') (N := M') (m := m) rfl) := by
  subst hZ hT; cases hp; cases hs; cases hK; cases hM; exact ⟨θ, hγ⟩

/-- Following by a cut, read on a smooth space equal to the variety. -/
theorem bijective_comp_cut_space (h : ∀ n, Function.Bijective
      fun x : Ext.{u} (structureModule Z) K n => x.comp (cut s K) rfl)
    (hZ : Z = S.toOver) (hs : s ≍ s') (hK : K ≍ K') (n : ℕ) : Function.Bijective
      fun x : Ext.{u} (structureModule S.toOver) K' n => x.comp (cut s' K') rfl := by
  subst hZ; cases hs; cases hK; exact h n

end Slice

attribute [local instance] zariskiTopologyPoints SheafOfModules.isGrothendieckAbelian
  smooth_graphAmbient smooth_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient
  smooth_line LanglandsSatake.smooth_latticeAmbient_jets

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {A : ρ.SatakeCategory P} {N a : ℕ} {t : k}
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r q : R'[X]} (hs : IsUnit s')
  (hq : IsRootMultiplier N a s' r q) (φ : R' →ₐ[k] k)
  [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
  [PreservesFiniteColimits (modulePullback (jetFst ρ N a))]

omit [ConnectedSpace (PrimeSpectrum H)]
  [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
  [PreservesFiniteColimits (modulePullback (jetFst ρ N a))] in
/-- The fibre of the family of an object at a point where the roots are apart is holonomic. -/
theorem isHolonomicDModule_apart
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
      ((modulePullback (jetFst ρ N a)).obj M)) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  let f : prodVariety (ambientVariety ρ N) (jetVariety k H a) ⟶ graphVariety ρ a (N + a) :=
    ObjectProperty.homMk (rootSlice ρ hs hq φ)
  have : IsClosedImmersion (toSchemeHom f) := isClosedImmersion_rootSlice ρ hs hq φ
  have : Smooth (jetFst ρ N a).left :=
    (smooth_prod_fst_snd (ambientVariety ρ N).property.1 (jetVariety k H a).property.1).1
  exact isHolonomicDModule_pushforward f (isHolonomicDModule_transferPullback (jetFst ρ N a) hM)

set_option maxHeartbeats 1600000 in
-- the conclusion is large to elaborate
include hG in
/-- **The two fibres of the family of an object**, at the origin and at a point where the roots are
apart: both are fibres of the families of all pairs of which the object is the first one, and
classes of the object give classes of the second one. -/
theorem exists_objectFibres (hφ : φ s' = t) (hA : HasSatakeLevel ρ P A N) {Hc : Type u}
    [AddCommGroup Hc] [Module k Hc] (f : Hc →ₗ[k] ∀ n, Ext.{u}
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N) n) :
    ∃ (F₀ : FactorFibre.{u, u} k (C₁ := (familyLine ρ a (N + a)).Modules)
        (C₁₀ := (windowSpace ρ a (N + a)).Modules)
        (structureModule (familyLine ρ a (N + a)).toOver) (objectFamily ρ A N a)
        (((smoothPullbackSystem k).pull
          ((systemPoints k).terminal.from (windowSpace ρ a (N + a)))).obj (systemPoints k).O)
        (windowObj ρ P A a (N + a)))
      (F₁ : FactorFibre.{u, u} k (C₁ := (familyLine ρ a (N + a)).Modules)
        (C₁₀ := (windowSpace ρ a (N + a)).Modules)
        (structureModule (familyLine ρ a (N + a)).toOver) (objectFamily ρ A N a)
        (structureModule (windowSpace ρ a (N + a)).toOver)
        ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
          ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))),
      (∀ n, Function.Surjective fun x : Ext.{u} (structureModule (familyLine ρ a (N + a)).toOver)
        (objectFamily ρ A N a) n => x.comp F₁.cls (add_comm n 1)) ∧
      (∀ B : ρ.SatakeCategory P, HasSatakeLevel ρ P B a →
        HasCutFibre (E := smoothExternalSystem k) F₀ (Y := windowSpace ρ 0 a)
          (Q := ((smoothPullbackSystem k).pull
            ((systemPoints k).terminal.from (windowSpace ρ 0 a))).obj (systemPoints k).O)
          (Q' := windowObj ρ P B 0 a)
          (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
          (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
          fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)) R) ∧
      (∀ B : ρ.SatakeCategory P, HasSatakeLevel ρ P B a →
        HasCutFibre (E := smoothExternalSystem k) F₁ (Y := windowSpace ρ 0 a)
          (Q := ((smoothPullbackSystem k).pull
            ((systemPoints k).terminal.from (windowSpace ρ 0 a))).obj (systemPoints k).O)
          (Q' := windowObj ρ P B 0 a)
          (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) t) (windowSpace ρ 0 a)))
          (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
            (windowSpace ρ 0 a)))
          fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
            (windowSpace ρ 0 a)) R) ∧
      ∃ (G : ∀ c, Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
          ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
            (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))) c)
        (source : Hc →ₗ[k] ∀ n, Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
          ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
            ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n),
        (∀ x, source x = gradedComp G (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ))
          (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
            (gradedMap (modulePullback (jetFst ρ N a)) (f x))))) ∧
        (∀ M : SheafOfModules.{u}
            (differentialOperatorSheaf (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))),
          Function.Bijective fun x : ∀ l, Ext.{u} (structureModule _) M l =>
            gradedComp G (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ)) x)) ∧
        ∀ m : ℕ, gradedPost G ((pushforwardDModule (rootSlice ρ hs hq φ)).map
            (dimensionProjection _ m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule (graphAmbient ρ a (N + a)))
            ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
              (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))) := by
  have H := exists_windowFactorData hG P ρ hs hq φ A hA t hφ f
  obtain ⟨i₁, i₂, i₃, i₄, j₁, j₂, j₃, j₄, θ₀, hγ₀, θ₁, hγ₁, hcut, Γ, source, hsource, hΓ, hΓd⟩ := H
  obtain ⟨_, _, _, _⟩ := exact_sliceImage_of_eq (S := familyLine ρ a (N + a))
    (W := windowSpace ρ a (N + a)) (p' := windowRetraction ρ a (N + a) 0)
    (s' := windowParameter ρ a (N + a) (X : k[X])) ⟨i₁, i₂, i₃, i₄⟩ rfl rfl HEq.rfl HEq.rfl
  obtain ⟨_, _, _, _⟩ := exact_sliceImage_of_eq (S := familyLine ρ a (N + a))
    (W := windowSpace ρ a (N + a)) (p' := windowRetraction ρ a (N + a) t)
    (s' := windowParameter ρ a (N + a) (X - C t : k[X])) ⟨j₁, j₂, j₃, j₄⟩ rfl rfl HEq.rfl HEq.rfl
  obtain ⟨θ₀, hγ₀⟩ := exists_slice_of_eq (S := familyLine ρ a (N + a))
    (W := windowSpace ρ a (N + a)) (p' := windowRetraction ρ a (N + a) 0)
    (s' := windowParameter ρ a (N + a) (X : k[X])) (K' := objectFamily ρ A N a)
    (M' := windowObj ρ P A a (N + a)) θ₀ hγ₀ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  obtain ⟨θ₁, hγ₁⟩ := exists_slice_of_eq (S := familyLine ρ a (N + a))
    (W := windowSpace ρ a (N + a)) (p' := windowRetraction ρ a (N + a) t)
    (s' := windowParameter ρ a (N + a) (X - C t : k[X])) (K' := objectFamily ρ A N a)
    (M' := (pushforwardDModule (rootSlice ρ hs hq φ)).obj
      ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))
    θ₁ hγ₁ rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  have hcut := bijective_comp_cut_space (S := familyLine ρ a (N + a))
    (s' := windowParameter ρ a (N + a) (X - C t : k[X])) (K' := objectFamily ρ A N a) hcut rfl
    HEq.rfl HEq.rfl
  exact ⟨(sliceFactorFibre (windowRetraction ρ a (N + a) 0)
      (windowParameter ρ a (N + a) (X : k[X])) θ₀ hγ₀).ofUnitIso
        (pointUnitIso (windowSpace ρ a (N + a))),
    (sliceFactorFibre (windowRetraction ρ a (N + a) t)
      (windowParameter ρ a (N + a) (X - C t : k[X])) θ₁ hγ₁).ofUnitIso (Iso.refl _),
    fun n => surjective_comp_ofUnitIso_sliceFactorFibre_cls (windowRetraction ρ a (N + a) t)
      (windowParameter ρ a (N + a) (X - C t : k[X])) θ₁ hγ₁ (Iso.refl _) n (hcut n),
    fun B hB => hasCutFibre_origin hG ρ hA hB θ₀ hγ₀,
    fun B hB => hasCutFibre_apart hG ρ hA hB hs hq φ t hφ
      (isHolonomicDModule_apart ρ hs hq φ (hA.2 N le_rfl).1.1) θ₁ hγ₁,
    Γ, source, hsource, hΓ, hΓd⟩

end SatakePackage.SatakeTheory

end
