import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapFibreReadings
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapKunneth

/-!
# Exchanged readings from two families on the line

The fibres at the origin of the families of two pairs are read by classes followed by
endomorphisms, out of functions isomorphic to those of the window.  The exchange of the slices
then exchanges the readings of the transports at the points `c` and `-c`, when these are Künneth
equivalences after endomorphisms.

## Main results

* `LanglandsSatake.exists_exchange_of_changes`: the exchange read through changed classes.
* `LanglandsSatake.bijective_gradedPost_of_readings`: endomorphisms in readings are bijective.
* `LanglandsSatake.exists_exchanged_readings_of_changes`: the exchanged readings from changed
  classes.
* `LanglandsSatake.exists_exchanged_readings_line`: the exchanged readings on the line.
-/

noncomputable section

universe w t t' u v v₀ u₀ v₁ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- Bijective Gysin maps are bijective in the name of the degree of the readings. -/
theorem bijective_of_gysinClass {A B : Type*} [Category A] [Abelian A] [HasExt.{t} A]
    [Category B] [Abelian B] [HasExt.{t} B] {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {O : B} {O₀ M : A} {g : Ext O (F.obj O₀) 1}
    (h : ∀ m, Function.Bijective (gysinClass F g (N := M) (m := m) (rfl : 1 + m = 1 + m))) (n : ℕ) :
    Function.Bijective fun z : Ext O₀ M n => g.comp (z.mapExactFunctor F) (add_comm 1 n) := by
  suffices ∀ (l : ℕ) (hl : 1 + n = l),
      Function.Bijective fun z : Ext O₀ M n => g.comp (z.mapExactFunctor F) hl from this _ _
  rintro _ rfl
  exact h n

section Changes

variable {T : Type u} [Category.{v} T] [Abelian T] [HasExt.{t} T] {D₀ : Type u₀}
  [Category.{v₀} D₀] [Abelian D₀] [HasExt.{t} D₀]
  (j : D₀ ⥤ T) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (ψ : D₀ ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  {OL L L' : T} {O O₀ N N' : D₀} (g : Ext.{t} OL (j.obj O) 1)
  (hgN : ∀ n, Function.Bijective fun y : Ext.{t} O N n =>
    g.comp (y.mapExactFunctor j) (add_comm 1 n))
  (hgN' : ∀ n, Function.Bijective fun y : Ext.{t} O N' n =>
    g.comp (y.mapExactFunctor j) (add_comm 1 n))
  (c₁ : Ext.{t} L (j.obj N) 1) (c₁' : Ext.{t} L' (j.obj N') 1) (φ χ : N ⟶ N) (φ' : N' ⟶ N')
  (hχ : ∀ z : ∀ n, Ext.{t} O N n, gradedPost (gradedPost z φ) χ = z) (e : O ≅ O₀)
  {γ : Ext.{t} OL (j.obj O₀) 1} (hγ : γ = g.comp (Ext.mk₀ (j.map e.hom)) (add_zero 1))
  {cls : Ext.{t} L (j.obj N) 1} (hcls : cls = c₁.comp (Ext.mk₀ (j.map φ)) (add_zero 1))
  {cls' : Ext.{t} L' (j.obj N') 1} (hcls' : cls' = c₁'.comp (Ext.mk₀ (j.map φ')) (add_zero 1))
  (v₀ : O ⟶ ψ.obj O) (E : ∀ n, Ext.{t} OL L n → Ext.{t} OL L' n → Prop)

include hgN hgN' hχ hγ hcls hcls' in
/-- **An exchange read through changed classes**: both classes of the fibres followed by
endomorphisms, the first inverted on classes, and the source replaced by an isomorphic one. -/
theorem exists_exchange_of_changes
    (h : ∃ φ₀ : N ⟶ ψ.obj N', ∀ (n : ℕ) (x : Ext.{t} OL L n), ∃ x' : Ext.{t} OL L' n,
      (∀ (y : Ext.{t} O N n) (y' : Ext.{t} O N' n),
        x.comp c₁ rfl = g.comp (y.mapExactFunctor j) (add_comm 1 n) →
          x'.comp c₁' rfl = g.comp (y'.mapExactFunctor j) (add_comm 1 n) →
          y.comp (Ext.mk₀ φ₀) (add_zero n) =
            (Ext.mk₀ v₀).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧ E n x x') :
    ∃ φ₁ : N ⟶ ψ.obj N', ∀ (n : ℕ) (x : Ext.{t} OL L n), ∃ x' : Ext.{t} OL L' n,
      (∀ (y : Ext.{t} O₀ N n) (y' : Ext.{t} O₀ N' n),
        x.comp cls rfl = γ.comp (y.mapExactFunctor j) (add_comm 1 n) →
          x'.comp cls' rfl = γ.comp (y'.mapExactFunctor j) (add_comm 1 n) →
          y.comp (Ext.mk₀ φ₁) (add_zero n) = (Ext.mk₀ (e.inv ≫ v₀ ≫ ψ.map e.hom)).comp
            (y'.mapExactFunctor ψ) (zero_add n)) ∧ E n x x' := by
  obtain ⟨φ₀, hφ₀⟩ := h
  refine ⟨χ ≫ φ₀ ≫ ψ.map φ', fun n x => ?_⟩
  obtain ⟨x', hx', hE⟩ := hφ₀ n x
  refine ⟨x', fun y y' hy hy' => ?_, hE⟩
  obtain ⟨z, hz⟩ := (hgN n).2 (x.comp c₁ rfl)
  obtain ⟨z', hz'⟩ := (hgN' n).2 (x'.comp c₁' rfl)
  dsimp only at hz hz'
  have hyz : (Ext.mk₀ e.hom).comp y (zero_add n) = z.comp (Ext.mk₀ φ) (add_zero n) := (hgN n).1 (by
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hγ, hcls,
      Ext.comp_assoc_of_second_deg_zero] at hy ⊢
    rw [← hy, ← Ext.comp_assoc_of_third_deg_zero g, hz, Ext.comp_assoc_of_third_deg_zero])
  have hyz' : (Ext.mk₀ e.hom).comp y' (zero_add n) = z'.comp (Ext.mk₀ φ') (add_zero n) :=
    (hgN' n).1 (by
      simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hγ, hcls',
        Ext.comp_assoc_of_second_deg_zero] at hy' ⊢
      rw [← hy', ← Ext.comp_assoc_of_third_deg_zero g, hz', Ext.comp_assoc_of_third_deg_zero])
  have hinv : (z.comp (Ext.mk₀ φ) (add_zero n)).comp (Ext.mk₀ χ) (add_zero n) = z := by
    simpa [gradedPost] using congrFun (hχ (Pi.single n z)) n
  have key : ((Ext.mk₀ e.hom).comp y (zero_add n)).comp (Ext.mk₀ (χ ≫ φ₀ ≫ ψ.map φ'))
      (add_zero n) = (Ext.mk₀ v₀).comp
        (((Ext.mk₀ e.hom).comp y' (zero_add n)).mapExactFunctor ψ) (zero_add n) := by
    rw [hyz, hyz', ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hinv,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hx' z z' hz.symm hz'.symm]
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]
  have h' := congrArg (fun a => (Ext.mk₀ e.inv).comp a (zero_add n)) key
  simpa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] using h'

end Changes

section Readings

/-- **Endomorphisms in faithful readings are bijective on classes.** -/
theorem bijective_gradedPost_of_readings (k : Type t) [Field k] {D : Type u} [Category.{v} D]
    [Abelian D] [Linear k D] [HasExt.{t} D] {O N : D} [Module.Finite k (∀ n, Ext.{t} O N n)]
    {V W : Type*} (r : V → W) (hr : Function.Injective r) (R : V → ∀ n, Ext.{t} O N n)
    (hR : Function.Surjective R) (f : (∀ n, Ext.{t} O N n) → W) (u : N ⟶ N)
    (hread : ∀ v, r v = f (gradedPost (R v) u)) :
    Function.Bijective fun z : ∀ n, Ext.{t} O N n => gradedPost z u := by
  have hi : Function.Injective (gradedPostLinear k O u) := fun a b hab => by
    obtain ⟨x, rfl⟩ := hR a
    obtain ⟨y, rfl⟩ := hR b
    exact congrArg R (hr ((hread x).trans ((congrArg f hab).trans (hread y).symm)))
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

end Readings

section Fibres

variable {k : Type t} [Field k] {T : Type u} [Category.{v} T] [Abelian T] [Linear k T]
  [HasExt.{t} T] {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{t} D₀]
  {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [Linear k D₁] [HasExt.{t} D₁]
  (ψ : D₀ ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  (S : D₁ ⥤ D₁) [S.Additive] [S.Linear k] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (p : D₀ ⥤ T) [p.Additive] [p.Linear k] [PreservesFiniteLimits p] [PreservesFiniteColimits p]
  {OL L L' : T} {O O₀ N N' : D₀} {O₁ X X' : D₁} (g : Ext.{t} OL (p.obj O) 1)
  (hgN : ∀ n, Function.Bijective fun y : Ext.{t} O N n =>
    g.comp (y.mapExactFunctor p) (add_comm 1 n))
  (hgN' : ∀ n, Function.Bijective fun y : Ext.{t} O N' n =>
    g.comp (y.mapExactFunctor p) (add_comm 1 n))
  (c₁ : Ext.{t} L (p.obj N) 1) (c₁' : Ext.{t} L' (p.obj N') 1) (φ χ : N ⟶ N) (φ' : N' ⟶ N')
  (hχ : ∀ z : ∀ n, Ext.{t} O N n, gradedPost (gradedPost z φ) χ = z) (e : O ≅ O₀)
  {γ : Ext.{t} OL (p.obj O₀) 1} (hγ : γ = g.comp (Ext.mk₀ (p.map e.hom)) (add_zero 1))
  {cls : Ext.{t} L (p.obj N) 1} (hcls : cls = c₁.comp (Ext.mk₀ (p.map φ)) (add_zero 1))
  {cls' : Ext.{t} L' (p.obj N') 1} (hcls' : cls' = c₁'.comp (Ext.mk₀ (p.map φ')) (add_zero 1))
  (hγN : ∀ m, Function.Bijective (gysinClass p γ (N := N) (m := m) rfl))
  (hγN' : ∀ m, Function.Bijective (gysinClass p γ (N := N') (m := m) rfl))
  (L₁ : FactorFibre.{t, t} k OL L O₁ X) (L₁' : FactorFibre.{t, t} k OL L' O₁ X')
  (hL₁' : Function.Bijective L₁'.restrict)
  (v₀ : O ≅ ψ.obj O) (v₁ : O₁ ⟶ S.obj O₁)
  (hS : ∀ M n, Function.Bijective fun y : Ext.{t} O₁ M n =>
    (Ext.mk₀ v₁).comp (y.mapExactFunctor S) (zero_add n))
  (hexchange : ∀ w : X ⟶ S.obj X', ∃ φ₀ : N ⟶ ψ.obj N', ∀ n (x : Ext.{t} OL L n),
    ∃ x' : Ext.{t} OL L' n,
    (∀ (y : Ext.{t} O N n) (y' : Ext.{t} O N' n),
      x.comp c₁ rfl = g.comp (y.mapExactFunctor p) (add_comm 1 n) →
        x'.comp c₁' rfl = g.comp (y'.mapExactFunctor p) (add_comm 1 n) →
          y.comp (Ext.mk₀ φ₀) (add_zero n) =
            (Ext.mk₀ v₀.hom).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧
    ∀ (y : Ext.{t} O₁ X n) (y' : Ext.{t} O₁ X' n),
      x.comp L₁.cls rfl = L₁.γ.comp (y.mapExactFunctor L₁.push) (add_comm 1 n) →
        x'.comp L₁'.cls rfl = L₁'.γ.comp (y'.mapExactFunctor L₁'.push) (add_comm 1 n) →
          y.comp (Ext.mk₀ w) (add_zero n) =
            (Ext.mk₀ v₁).comp (y'.mapExactFunctor S) (zero_add n))
  {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] (F : 𝒞 ⥤ ModuleCat.{t} k) {A B : 𝒞}
  [FiniteDimensional k (F.obj (B ⊗ A))]
  (eF : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{t} OL L n) (eF' : F.obj (B ⊗ A) ≃ₗ[k] ∀ n, Ext.{t} OL L' n)
  (bottom : F.obj (A ⊗ B) → ∀ n, Ext.{t} O₀ N n) (bottom' : F.obj (B ⊗ A) → ∀ n, Ext.{t} O₀ N' n)
  (hbottom' : Function.Injective bottom')
  (he : ∀ x, fibreRestrict k p hγN cls (eF x) = bottom x)
  (he' : ∀ x, fibreRestrict k p hγN' cls' (eF' x) = bottom' x)
  (hmor : ∀ v : O₀ ⟶ ψ.obj O₀, IsIso v → ∀ φ₀ : N ⟶ ψ.obj N', ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ x y',
    gradedPost (bottom x) φ₀ = gradedPre v (LanglandsSatake.gradedMap ψ y') → bottom' ((F.map f).hom
        x) = y')
  {Q Q' P P' : Type*} [AddCommGroup Q] [_root_.Module k Q] [AddCommGroup Q']
  [_root_.Module k Q'] [AddCommGroup P] [_root_.Module k P] [AddCommGroup P']
  [_root_.Module k P'] {TA : FactorTransport.{t, t'} k (F.obj A) Q}
  {TB : FactorTransport.{t, t'} k (F.obj B) Q'}
  {box : Q ⊗[k] (F.obj B : Type t) →ₗ[k] P} {box' : Q' ⊗[k] (F.obj A : Type t) →ₗ[k] P'}
  {j : F.obj (A ⊗ B) →ₗ[k] P} {j' : F.obj (B ⊗ A) →ₗ[k] P'}
  (S₁ : PairTransport TA box j) (S₂ : PairTransport TB box' j')
  (kA : (F.obj A : Type t) ⊗[k] (F.obj B : Type t) ≃ₗ[k] ∀ n, Ext.{t} O₁ X n)
  (kB : (F.obj B : Type t) ⊗[k] (F.obj A : Type t) ≃ₗ[k] ∀ n, Ext.{t} O₁ X' n)
  {w₀ : X ⟶ S.obj X'}
  (hw₀ : ∀ z, gradedPost (kA z) w₀ = gradedPre v₁ (LanglandsSatake.gradedMap S (kB
      (TensorProduct.comm k _ _ z))))
  (u₁ : X ⟶ X) (u₁' : X' ⟶ X')
  (hread : ∀ x, S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor (F.obj B)
    (kA.symm (gradedPost (L₁.restrict (eF x)) u₁))))
  (hread' : ∀ x, S₂.res₁ (S₂.family x) = S₂.box₁ (TB.source.rTensor (F.obj A)
    (kB.symm (gradedPost (L₁'.restrict (eF' x)) u₁'))))

include hgN hgN' hχ e hγ hcls hcls' hL₁' hS hexchange hbottom' he he' hmor hw₀ hread hread' in
/-- **The exchange of the readings from changed classes of the fibres at the origin**, the
endomorphisms of the readings being arbitrary. -/
theorem exists_exchanged_readings_of_changes :
    ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ x, ∃ s,
      S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor (F.obj B) s) ∧
      S₂.res₁ (S₂.family ((F.map f).hom x)) =
        S₂.box₁ (TB.source.rTensor (F.obj A) (TensorProduct.comm k _ _ s)) := by
  have : Module.Finite k (∀ n, Ext.{t} O₁ X' n) :=
    Module.Finite.equiv (eF'.trans (LinearEquiv.ofBijective _ hL₁'))
  have : Module.Finite k ((classesFunctor k O₁).obj X') := this
  have hu₁' := bijective_gradedPost_of_readings k (fun x => S₂.res₁ (S₂.family x))
    (S₂.res₁_injective.comp S₂.family_injective) _ (hL₁'.2.comp eF'.surjective)
    (fun z => S₂.box₁ (TB.source.rTensor _ (kB.symm z))) u₁' hread'
  exact exists_exchanged_readings_of_fibres ψ S
    { push := p, γ := γ, gysin_bijective := hγN, cls := cls } L₁
    { push := p, γ := γ, gysin_bijective := hγN', cls := cls' } L₁'
    (e.inv ≫ v₀.hom ≫ ψ.map e.hom) v₁ hS
    (fun w => exists_exchange_of_changes p ψ g hgN hgN' c₁ c₁' φ χ φ' hχ e hγ hcls hcls' v₀.hom _
      (hexchange w))
    F eF eF' bottom bottom' hbottom' he he' (hmor _ inferInstance) S₁ S₂ u₁ u₁' hu₁' kA.symm
    kB.symm hread hread' w₀ (symm_movedBack_eq S hS hw₀)

end Fibres

section Line

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P' : HolonomicPreservation.{w} k} (I : HolonomicInputs P')
  {c : ℕ} (x₀ : k) [Algebra.Smooth k k[X]]
  [Smooth (ρ.latticeAmbient c k ⨯ baseOver k k[X]).hom]

variable [(sliceImage (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).Additive]
  [(sliceImage (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X])))]
  [(lineSliceImage ρ c 0).Additive] [PreservesFiniteLimits (lineSliceImage ρ c 0)]
  [PreservesFiniteColimits (lineSliceImage ρ c 0)]
  [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X]))).Additive]
  [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X]))).Linear k]
  [PreservesFiniteLimits
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X])))]
  [PreservesFiniteColimits
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X])))]
  [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X]))).Additive]
  [(sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X]))).Linear k]
  [PreservesFiniteLimits
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])))]
  [PreservesFiniteColimits
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])))]
  [IsIso (lineProductTranslation ρ c).left] [IsIso (latticeTranslation ρ c x₀).left]
  [(modulePullback (lineProductTranslation ρ c)).Additive]
  [PreservesFiniteLimits (modulePullback (lineProductTranslation ρ c))]
  [PreservesFiniteColimits (modulePullback (lineProductTranslation ρ c))]
  [(modulePullback (latticeTranslation ρ c x₀)).Additive]
  [(modulePullback (latticeTranslation ρ c x₀)).Linear k]
  [PreservesFiniteLimits (modulePullback (latticeTranslation ρ c x₀))]
  [PreservesFiniteColimits (modulePullback (latticeTranslation ρ c x₀))]
  [(modulePullback (𝟙 (ρ.latticeAmbient c k))).Additive]
  [PreservesFiniteLimits (modulePullback (𝟙 (ρ.latticeAmbient c k)))]
  [PreservesFiniteColimits (modulePullback (𝟙 (ρ.latticeAmbient c k)))]
  [(modulePullback (𝟙 (graphAmbient ρ 0 c))).Additive]
  [PreservesFiniteLimits (modulePullback (𝟙 (graphAmbient ρ 0 c)))]
  [PreservesFiniteColimits (modulePullback (𝟙 (graphAmbient ρ 0 c)))]

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] (F : 𝒞 ⥤ ModuleCat.{u} k)
  [∀ A, FiniteDimensional k (F.obj A)] {A₁ A₂ : 𝒞}
  {O₀ N N' : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 c))}
  (hN : IsHolonomicDModule N) (hN' : IsHolonomicDModule N')
  {L L' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ baseOver k k[X]))}
  {X₂ X₂' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  (hX₂' : IsHolonomicDModule X₂')
  (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj L ≅
    (sliceImage (prod.fst ≫ inverseLattice ρ c)
      (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj N)
  (θ₀' : (cutTarget (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj L' ≅
    (sliceImage (prod.fst ≫ inverseLattice ρ c)
      (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj N')
  (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X]))).obj L ≅
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X]))).obj X₂)
  (θ₁' : (cutTarget (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X]))).obj L' ≅
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X]))).obj X₂')
  (hlift : Function.Surjective
    ((cutTarget (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X]))).map :
      (L ⟶ (modulePullback (lineProductTranslation ρ c)).obj L') → _))
  -- the classes of the fibres at the origin
  (φ χ : N ⟶ N)
  (φ' : N' ⟶ N')
  (hχ : ∀ z : ∀ n, Ext (structureModule (graphAmbient ρ 0 c)) N n,
    gradedPost (gradedPost z φ) χ = z)
  (e : structureModule (graphAmbient ρ 0 c) ≅
    O₀)
  {γ₀ : Ext (structureModule (ρ.latticeAmbient c k ⨯ baseOver k k[X]))
    ((sliceImage (prod.fst ≫ inverseLattice ρ c)
      (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj
        O₀) 1}
  (hγ₀ : γ₀ = (sliceClass (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).comp
      (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ c)
        (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).map e.hom)) (add_zero 1))
  {cls : Ext L ((sliceImage (prod.fst ≫ inverseLattice ρ c)
      (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj
        N) 1}
  (hcls : cls = ((cut (parameterFunction (ρ.latticeAmbient c k) (X : k[X])) L).comp
      (Ext.mk₀ θ₀.hom) (add_zero 1)).comp (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ c)
        (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).map φ)) (add_zero 1))
  {cls' : Ext L' ((sliceImage (prod.fst ≫ inverseLattice ρ c)
      (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).obj
        N') 1}
  (hcls' : cls' = ((cut (parameterFunction (ρ.latticeAmbient c k) (X : k[X])) L').comp
      (Ext.mk₀ θ₀'.hom) (add_zero 1)).comp (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ c)
        (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))).map φ')) (add_zero 1))
  (hgN : ∀ m, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))) γ₀
      (N := N) (m := m) rfl))
  (hgN' : ∀ m, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ c)
    (parameterFunction (ρ.latticeAmbient c k) (X : k[X]))) γ₀
      (N := N') (m := m) rfl))
  (hg₁ : ∀ m, Function.Bijective (gysinClass
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X])))
    (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X])))
      (N := X₂) (m := m) rfl))
  (hg₁' : ∀ m, Function.Bijective (gysinClass
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])))
    (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])))
      (N := X₂') (m := m) rfl))
  (hL₁' : Function.Bijective (sliceFactorFibre prod.fst
    (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])) θ₁' hg₁').restrict)
  (eF : F.obj (A₁ ⊗ A₂) ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient c k ⨯ baseOver k k[X])) L n)
  (eF' : F.obj (A₂ ⊗ A₁) ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient c k ⨯ baseOver k k[X])) L' n)
  (bottom : F.obj (A₁ ⊗ A₂) → ∀ n, Ext O₀ N n) (bottom' : F.obj (A₂ ⊗ A₁) → ∀ n, Ext O₀ N' n)
  (hbottom' : Function.Injective bottom')
  (he : ∀ x, fibreRestrict k _ hgN cls (eF x) = bottom x)
  (he' : ∀ x, fibreRestrict k _ hgN' cls' (eF' x) = bottom' x)
  (hmor : ∀ v : O₀ ⟶ (modulePullback (𝟙 (graphAmbient ρ 0 c))).obj O₀, IsIso v →
    ∀ φ₀ : N ⟶ (modulePullback (𝟙 (graphAmbient ρ 0 c))).obj N',
      ∃ f : A₁ ⊗ A₂ ⟶ A₂ ⊗ A₁, ∀ x y',
        gradedPost (bottom x) φ₀ =
            gradedPre v (LanglandsSatake.gradedMap (modulePullback (𝟙 (graphAmbient ρ 0 c))) y') →
          bottom' ((F.map f).hom x) = y')
  {Q Q' P₂ P₂' : Type*} [AddCommGroup Q] [_root_.Module k Q] [AddCommGroup Q']
  [_root_.Module k Q'] [AddCommGroup P₂] [_root_.Module k P₂] [AddCommGroup P₂']
  [_root_.Module k P₂'] {TA : FactorTransport.{u, t'} k (F.obj A₁) Q}
  {TB : FactorTransport.{u, t'} k (F.obj A₂) Q'}
  {box : Q ⊗[k] (F.obj A₂ : Type u) →ₗ[k] P₂}
  {box' : Q' ⊗[k] (F.obj A₁ : Type u) →ₗ[k] P₂'}
  {j : F.obj (A₁ ⊗ A₂) →ₗ[k] P₂}
  {j' : F.obj (A₂ ⊗ A₁) →ₗ[k] P₂'}
  (S₁ : PairTransport TA box j) (S₂ : PairTransport TB box' j')
  (kA : (F.obj A₁ : Type u) ⊗[k] (F.obj A₂ : Type u) ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient c k)) X₂ n)
  (kB : (F.obj A₂ : Type u) ⊗[k] (F.obj A₁ : Type u) ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient c k)) X₂' n)
  (hw : ∀ v : structureModule (ρ.latticeAmbient c k) ⟶
      (modulePullback (latticeTranslation ρ c x₀)).obj (structureModule (ρ.latticeAmbient c k)),
    ∃ w₀ : X₂ ⟶ (modulePullback (latticeTranslation ρ c x₀)).obj X₂',
      ∀ z, gradedPost (kA z) w₀ = gradedPre v
        (LanglandsSatake.gradedMap (modulePullback (latticeTranslation ρ c x₀))
            (kB (TensorProduct.comm k _ _ z))))
  (u₁ : X₂ ⟶ X₂) (u₁' : X₂' ⟶ X₂')
  (hread : ∀ x, S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor (F.obj A₂)
    (kA.symm (gradedPost ((sliceFactorFibre prod.fst
      (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X])) θ₁ hg₁).restrict (eF x)) u₁))))
  (hread' : ∀ x, S₂.res₁ (S₂.family x) = S₂.box₁ (TB.source.rTensor (F.obj A₁)
    (kB.symm (gradedPost ((sliceFactorFibre prod.fst
      (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])) θ₁' hg₁').restrict (eF' x))
      u₁'))))

set_option linter.unusedSectionVars false in
include I hN hN' hbottom' hmor hX₂' hlift hχ hγ₀ hcls hcls' hL₁' he he' hw hread hread' in
/-- **The exchange of the readings from two families on the line.** -/
theorem exists_exchanged_readings_line :
    ∃ f : A₁ ⊗ A₂ ⟶ A₂ ⊗ A₁, ∀ x, ∃ s,
      S₁.res₁ (S₁.family x) = S₁.box₁ (TA.source.rTensor (F.obj A₂) s) ∧
      S₂.res₁ (S₂.family ((F.map f).hom x)) =
        S₂.box₁ (TB.source.rTensor (F.obj A₁)
          (TensorProduct.comm k _ _ s)) := by
  obtain ⟨v₀, v₁, hex⟩ := exists_exchange_on_line ρ c I x₀
  obtain ⟨w₀, hw₀⟩ := hw v₁.hom
  exact exists_exchanged_readings_of_changes (modulePullback (𝟙 (graphAmbient ρ 0 c)))
    (modulePullback (latticeTranslation ρ c x₀)) _
    (sliceClass (prod.fst ≫ inverseLattice ρ c)
      (parameterFunction (ρ.latticeAmbient c k) (X : k[X])))
    (bijective_of_gysinClass (fun m => bijective_gysinClass_originSlice ρ c hN m))
    (bijective_of_gysinClass (fun m => bijective_gysinClass_originSlice ρ c hN' m))
    _ _ φ χ φ' hχ e hγ₀ hcls hcls' hgN hgN'
    (sliceFactorFibre prod.fst
      (parameterFunction (ρ.latticeAmbient c k) (X - C x₀ : k[X])) θ₁ hg₁)
    (sliceFactorFibre prod.fst
      (parameterFunction (ρ.latticeAmbient c k) (X - C (-x₀) : k[X])) θ₁' hg₁') hL₁'
    v₀ v₁.hom (bijective_comp_mapExactFunctor_source (latticeTranslation ρ c x₀) v₁)
    (hex hN hN' hX₂' θ₀ θ₀' θ₁ θ₁' hlift)
    F eF eF' bottom bottom' hbottom' he he' hmor S₁ S₂ kA kB hw₀ u₁ u₁' hread hread'

end Line

end SatakePackage.LanglandsSatake

end
