import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositeClassHoms
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPairFamily
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.OriginExchange
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Slices
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.SystemSpelling

/-!
# A reading of a pair at the windows of graphs

The families of two objects of the Satake category on the windows times the line, with the module
of their product on the lattices of a level times the line, give a reading of the pair.  Maps,
functions and modules are linked to those of the system of smooth spaces by equations, so that they
may be used in the form in which they are known.

## Main definitions

* `SatakeTheory.systemFunctions`: the functions of a space as those of the point of the system.

## Main results

* `SatakeTheory.exists_windowReading_of_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows HopfAlgebra

open ClassicalLanglands hiding gradedMap

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints hasModuleExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver
  smooth_graphAmbient_baseOver smooth_graphAmbient_prod preservesFiniteLimits_latticeSlice
  preservesFiniteColimits_latticeSlice additive_latticeSlice linear_latticeSlice

/-- The functions of a space as those of the point of the system. -/
abbrev systemFunctions {k : Type u} [Field k] [CharZero k] (S : SmoothSpace k) : S.Modules :=
  ((smoothPullbackSystem k).pull ((systemPoints k).terminal.from S)).obj (systemPoints k).O

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H)
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PsiFamily (space := windowSpace ρ) (systemMult ρ) (windowObj ρ P)}
  (he : IsEvenFamily psi) (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)

set_option maxHeartbeats 8000000 in
-- the spaces of the system are compared with products of windows in each argument
/-- **A reading of a pair at the windows of graphs**, from the module of the family of the product
and the fibres of the family of the first object, in any form of the modules and maps. -/
theorem exists_windowReading_of_eq
    {A B : ρ.SatakeCategory P} {N a : ℕ} {t : k}
    -- the fibres of the family of the first object
    {M : (windowSpace ρ a (N + a)).Modules}
    {F₀ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
      (objectFamily ρ A N a) (systemFunctions (windowSpace ρ a (N + a)))
      (windowObj ρ P A a (N + a))}
    {F₁ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
      (objectFamily ρ A N a) (structureModule (windowSpace ρ a (N + a)).toOver) M}
    (h₁ : ∀ n, Function.Surjective fun x : Ext.{u}
        (structureModule (familyLine (k := k) ρ a (N + a)).toOver) (objectFamily ρ A N a) n =>
      x.comp F₁.cls (add_comm n 1))
    (source : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
      Ext.{u} (structureModule (windowSpace ρ a (N + a)).toOver) M n)
    (fibre₀ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₀
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)) R))
    (fibre₁ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₁
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) t) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)) R))
    -- the maps and functions of the line
    {f : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
      ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]} (hf : familyMult ρ a (N + a) (X : k[X]) ≍ f)
    {r₀ r₁ : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
      graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
    (hr₀ : pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k)) ≍ r₀)
    (hr₁ : pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t) ≍ r₁)
    {s₀ s₁ : Γ(((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left, ⊤)}
    (hs₀ : pairParameter ρ a (N + a) (X : k[X]) ≍ s₀)
    (hs₁ : pairParameter ρ a (N + a) (X - C t : k[X]) ≍ s₁)
    -- the modules of the pairs
    {O K : SheafOfModules.{u} (differentialOperatorSheaf
      ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a))}
    (hO : HEq O ((((smoothExternalSystem k).ext (familyLine ρ a (N + a)) (windowSpace ρ 0 a)).obj
      (structureModule (familyLine (k := k) ρ a (N + a)).toOver)).obj
        (systemFunctions (windowSpace ρ 0 a))))
    (hK : HEq K ((((smoothExternalSystem k).ext (familyLine ρ a (N + a)) (windowSpace ρ 0 a)).obj
      (objectFamily ρ A N a)).obj (windowObj ρ P B 0 a)))
    {R₀ K₀ R₁ K₁ : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))}
    (hR₀ : HEq R₀ ((((smoothExternalSystem k).ext (windowSpace ρ a (N + a)) (windowSpace ρ 0 a)).obj
      (systemFunctions (windowSpace ρ a (N + a)))).obj (systemFunctions (windowSpace ρ 0 a))))
    (hK₀ : HEq K₀ ((((smoothExternalSystem k).ext (windowSpace ρ a (N + a)) (windowSpace ρ 0 a)).obj
      (windowObj ρ P A a (N + a))).obj (windowObj ρ P B 0 a)))
    (hR₁ : HEq R₁ ((((smoothExternalSystem k).ext (windowSpace ρ a (N + a)) (windowSpace ρ 0 a)).obj
      (structureModule (windowSpace ρ a (N + a)).toOver)).obj
        (systemFunctions (windowSpace ρ 0 a))))
    (hK₁ : HEq K₁ ((((smoothExternalSystem k).ext (windowSpace ρ a (N + a)) (windowSpace ρ 0 a)).obj
      M).obj (windowObj ρ P B 0 a)))
    {box : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B → ∀ n, Ext.{u} R₁ K₁ n}
    (hbox : HEq box (bottomProducts (Φ := smoothPullbackSystem k) (E := smoothExternalSystem k)
      (U := systemPoints k) (F := ρ.cohomology P γ) (space := windowSpace ρ) (obj := windowObj ρ P)
      (T₁ := windowSpace ρ a (N + a)) source (systemBottom P ρ γ hγ B a)))
    -- the product
    {O₀ N₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (N + a)))}
    (hO₀ : HEq O₀ (systemFunctions (windowSpace (k := k) ρ 0 (N + a))))
    (hN₀ : HEq N₀ (windowObj ρ P (A ⊗ B) 0 (N + a)))
    {b₀ : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k] ∀ n, Ext.{u} O₀ N₀ n}
    (hb₀ : HEq b₀ (systemBottom P ρ γ hγ (A ⊗ B) (N + a)))
    {ψ₀ : ∀ n, Ext.{u} ((modulePullback (graphComp ρ 0 a (N + a))).obj N₀) K₀ n}
    (hpsi : HEq ψ₀ (psi A B 0 a (N + a)))
    -- the family of the product
    {L : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]))}
    {N₁ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k))}
    (L₁ : FactorFibre.{u, u} k (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L
      (structureModule (ρ.latticeAmbient (N + a) k)) N₁)
    {γ₀ : Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]))
      ((sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
        (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj O₀) 1}
    (hg : ∀ n, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))) γ₀ (N := N₀) (m := n) rfl))
    (κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B ≃ₗ[k] ∀ n,
      Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k)) N₁ n)
    [Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
    [Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom]
    [(modulePullback r₀ ⋙ cutTarget s₀).Additive] [(modulePullback r₀ ⋙ cutTarget s₀).Linear k]
    [PreservesFiniteLimits (modulePullback r₀ ⋙ cutTarget s₀)]
    [PreservesFiniteColimits (modulePullback r₀ ⋙ cutTarget s₀)]
    [(modulePullback r₁ ⋙ cutTarget s₁).Additive]
    [PreservesFiniteLimits (modulePullback r₁ ⋙ cutTarget s₁)]
    [PreservesFiniteColimits (modulePullback r₁ ⋙ cutTarget s₁)]
    [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
    -- the fibre at the origin
    (hG : IsReductive k H)
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (huniv : IsUniversalFromZero ψ A B a (N + a)) (hψ₀ : HEq (ψ A B 0 a (N + a)) ψ₀)
    (hpair : HEq (liftPair ρ P A B 0 a (N + a)) K₀)
    [Mono ((localisationUnit (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).app L)]
    (θL₀ : (cutTarget (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj L ≅
      (sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
        (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj N₀)
    (hcut₀ : ∀ n, Function.Bijective fun x : Ext.{u}
        (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
      x.comp (cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) L) rfl)
    {Ψ : ∀ n, Ext.{u} ((modulePullback f).obj L) K n}
    (hΨ : Ψ ∈ codimensionClasses f (jetsDimension k H (2 * a)) L K)
    (hmoved : Function.Injective fun x : ∀ n, Ext.{u}
        (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
      gradedComp (gradedMap (modulePullback f) x) Ψ)
    (e₀ : structureModule (graphAmbient ρ 0 (N + a)) ≅ O₀)
    (hγ₀ : γ₀ = sliceUnitClass (prod.fst ≫ inverseLattice ρ (N + a))
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) e₀)
    (e₀' : structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ≅ R₀)
    -- the fibre at the point
    (bijective₁ : Function.Bijective L₁.restrict)
    (products : MovedReads (modulePullback f) (modulePullback r₁) (cutTarget s₁)
      (fun R => cut s₁ R) O Ψ fun ξ (w : N₁ ⟶ N₁) => box (κ.symm (gradedPost (L₁.restrict ξ) w)))
    (hB : Function.Bijective (systemBottom P ρ γ hγ B a))
    (hAB : Function.Bijective (systemBottom P ρ γ hγ (A ⊗ B) (N + a))) :
    ∃ (w : N₁ ⟶ N₁) (φ : N₀ ⟶ N₀) (e : (ρ.cohomology P γ).obj (A ⊗ B) ≃ₗ[k] ∀ n,
        Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n),
      (∀ x, fibreRestrict k (sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
          (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))) hg
        (((cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) L).comp
          (Ext.mk₀ θL₀.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
              (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).map φ)) (add_zero 1))
                (e x) = b₀ x) ∧
      IsPairReading (F := ρ.cohomology P γ) (systemBottom P ρ γ hγ) (isAssociativeMult_systemMult ρ)
        he @hn ha (B := B) (factorTransport k F₀ F₁ h₁ source)
        fun x => κ.symm (gradedPost (L₁.restrict (e x)) w) := by
  have eL : (⟨SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]))⟩ : LinearCategory k) =
      ⟨(latticeLine ρ (N + a)).Modules⟩ := rfl
  have eL₀ : (⟨SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 (N + a)))⟩ :
      LinearCategory k) = ⟨(windowSpace ρ 0 (N + a)).Modules⟩ := rfl
  have eL₁ : (⟨SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k))⟩ :
      LinearCategory k) = ⟨(latticeSpace ρ (N + a)).Modules⟩ := rfl
  have eP : (⟨SheafOfModules.{u} (differentialOperatorSheaf
      ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a))⟩ : LinearCategory k) =
      ⟨(((smoothExternalSystem k).tensor.obj (familyLine ρ a (N + a))).obj
        (windowSpace ρ 0 a)).Modules⟩ := rfl
  have eP₀ : (⟨SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))⟩ : LinearCategory k) =
      ⟨(((smoothExternalSystem k).tensor.obj (windowSpace ρ a (N + a))).obj
        (windowSpace ρ 0 a)).Modules⟩ := rfl
  have : Smooth (familyMult ρ a (N + a) (X : k[X])).left := smooth_familyMult ρ a (N + a) X
  have : Smooth (graphComp ρ 0 a (N + a)).left := smooth_graphComp ρ 0 a (N + a)
  have : PreservesFiniteLimits (modulePullback (graphComp ρ 0 a (N + a))) :=
    preservesFiniteLimits_transferPullback _
  have : PreservesFiniteColimits (modulePullback (graphComp ρ 0 a (N + a))) :=
    preservesFiniteColimits_transferPullback _
  have origin := exists_pairOrigin ρ hγ hG (φ₀ := Polynomial.aeval (0 : k)) (r := (X : k[X]))
    (by simp) (fun φ' h => Polynomial.algHom_ext (by simpa using h))
    (smoothOfRelativeDimension_line k) huniv
    (S := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
    (S₀ := graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)
    (T := ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]) (T₀ := graphAmbient ρ 0 (N + a))
    rfl rfl rfl rfl hf (f₀ := graphComp ρ 0 a (N + a)) HEq.rfl
    (p := prod.fst ≫ inverseLattice ρ (N + a)) HEq.rfl hr₀
    (s := parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) HEq.rfl
    hs₀ hpair hN₀.symm hψ₀ θL₀ hcut₀ hΨ hmoved e₀ hγ₀ hg (O' := O) e₀'
  exact exists_isPairReading_of_eq (Φ := smoothPullbackSystem k) (E := smoothExternalSystem k)
    (N := smoothAssociatorSystem k) (U := systemPoints k) (F := ρ.cohomology P γ)
    (space := windowSpace ρ) (obj := windowObj ρ P) (mult := systemMult ρ) (psi := psi)
    (bottom := systemBottom P ρ γ hγ) (hom := windowHom ρ P) (isAssociativeMult_systemMult ρ)
    he hn ha (A := A) (B := B) (a := a) (b := N + a) (T := familyLine ρ a (N + a))
    (T₁ := windowSpace ρ a (N + a)) F₀ F₁ h₁ source fibre₀ fibre₁
    (WS := latticeLine ρ (N + a)) (W₁ := latticeSpace ρ (N + a)) (familyMultiplication ρ a (N + a))
    eL eL₀ eL₁ eP eP₀ eP₀
    (OL := structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) (L := L)
    (O₀ := O₀) (N₀ := N₀)
    (ON := structureModule (ρ.latticeAmbient (N + a) k)) (N₁ := N₁)
    hO₀ hN₀ hO hK hR₀ hK₀ hR₁ hK₁
    (p := modulePullback f)
    (m := modulePullback (graphComp ρ 0 a (N + a)))
    (q₀ := modulePullback r₀)
    (q₁ := modulePullback r₁)
    (t₀ := cutTarget s₀)
    (t₁ := cutTarget s₁)
    (modulePullback_heq rfl rfl (hf.symm.trans HEq.rfl)) HEq.rfl
    (modulePullback_heq rfl rfl (hr₀.symm.trans HEq.rfl))
    (modulePullback_heq rfl rfl (hr₁.symm.trans HEq.rfl))
    (cutTarget_heq (S := ((smoothExternalSystem k).tensor.obj (familyLine ρ a (N + a))).obj
      (windowSpace ρ 0 a)) rfl (hs₀.symm.trans HEq.rfl))
    (cutTarget_heq (S := ((smoothExternalSystem k).tensor.obj (familyLine ρ a (N + a))).obj
      (windowSpace ρ 0 a)) rfl (hs₁.symm.trans HEq.rfl))
    (d₀ := fun R => cut s₀ R)
    (d₁ := fun R => cut s₁ R)
    (cut_heq (X := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
      (S := ((smoothExternalSystem k).tensor.obj (familyLine ρ a (N + a))).obj (windowSpace ρ 0 a))
        rfl (hs₀.symm.trans HEq.rfl))
    (cut_heq (X := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
      (S := ((smoothExternalSystem k).tensor.obj (familyLine ρ a (N + a))).obj (windowSpace ρ 0 a))
        rfl (hs₁.symm.trans HEq.rfl)) hpsi
    (b₀ := b₀) hb₀ hbox L₁ (sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))) γ₀ hg Ψ κ _ origin hmoved
    bijective₁ products (fun P Q => isIso_systemPoints_iota P Q)
    (fun g f _ e K => isIso_compMap_app g f e K) hB hAB

end SatakePackage.SatakeTheory

end
