/-
Alternating Čech complexes commute with derived tensor products.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Exchange
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Composite
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TwoSidedBar.CoverComplex

/-!
# Alternating Čech complexes commute with derived tensor products

Let `Φ` and `Φ'` be functors to diagrams of modules with exact values and `κ` a natural map from
the tensor product with `K` after `Φ` to `Φ'` after the tensor product with `K'`.  If at the
values of `Φ` on free covers the bar complex of `K` is exact away from degree zero and `κ` is
invertible, then on derived categories the alternating Čech complex of `Φ` followed by the derived
tensor product with `K` is the derived tensor product with `K'` followed by that of `Φ'`.

## Main results

* `KernelCalculus.CategoryTheory.AlternatingCech.exchangeIsoOfMap`
* `KernelCalculus.CategoryTheory.Linear.RightModule.cechExchangeIso`
-/

universe v

open CategoryTheory Limits ComplexShape HomologicalComplex₂ AlternatingCech
  KernelCalculus.CategoryTheory.AlternatingCech

noncomputable section

namespace KernelCalculus.CategoryTheory.AlternatingCech

open KernelCalculus

universe w₁ w₂ w₃ w₄ u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {ι : Type} [LinearOrder ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  {E : Type u₁} [Category.{v₁} E] [Abelian E] {A : Type u₂} [Category.{v₂} A] [Abelian A]
  {E' : Type u₃} [Category.{v₃} E'] [Abelian E'] {A' : Type u₄} [Category.{v₄} A'] [Abelian A']
  [∀ J : Type, HasColimitsOfShape (Discrete J) A] [∀ J : Type, HasColimitsOfShape (Discrete J) A']
  [∀ K : HomologicalComplex₂ E (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ E' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ (CochainComplex A' ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- Invertibility of a natural map of diagrams at an object and a member of the diagrams. -/
def IsIsoAt {J E E' A A' : Type*} [Category J] [Category E] [Category E'] [Category A] [Category A']
    {Φ : E ⥤ J ⥤ A} {Φ' : E' ⥤ J ⥤ A'} {T : A ⥤ A'} {T' : E ⥤ E'}
    (κ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ⟶ T' ⋙ Φ') (M : E) (s : J) : Prop :=
  IsIso ((κ.app M).app s)

theorem isIsoAt_of_isZero {J E E' A A' : Type*} [Category J] [Category E] [Abelian E] [Category E']
    [Abelian E'] [Category A] [Abelian A] [Category A'] [Abelian A'] {Φ : E ⥤ J ⥤ A} [Φ.Additive]
    {Φ' : E' ⥤ J ⥤ A'} [Φ'.Additive] {T : A ⥤ A'} [T.Additive] {T' : E ⥤ E'} [T'.Additive]
    (κ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ⟶ T' ⋙ Φ') {M : E} (hM : IsZero M) (s : J) :
    IsIsoAt κ M s :=
  ⟨0, ((Φ ⋙ (evaluation J _).obj s ⋙ T).map_isZero hM).eq_of_src _ _,
    ((T' ⋙ Φ' ⋙ (evaluation J _).obj s).map_isZero hM).eq_of_src _ _⟩

/-- The exchange from a natural map on the values, if the Čech complexes of resolutions are
bounded above, the comparison is a quasi-isomorphism at their terms and the natural map is
invertible on resolutions. -/
def exchangeIsoOfMap {R : Type u} [Ring R]
    [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
    {G : σ → A' ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
    [∀ i, PreservesFiniteColimits (G i)]
    [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]
    {Φ : E ⥤ Finset ι ⥤ A} [Φ.Additive] {Φ' : E' ⥤ Finset ι ⥤ A'} [Φ'.Additive]
    [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
    [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
    [∀ (s : Finset ι) (J : Type),
      PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)]
    [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
    [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
    [∀ (s : Finset ι) (J : Type),
      PreservesColimitsOfShape (Discrete J) (Φ' ⋙ (evaluation (Finset ι) A').obj s)]
    {P : E ⥤ CochainComplex E ℤ} [P.Additive] [P.PreservesMonomorphisms]
    {Γ : A ⥤ CochainComplex A' ℤ} [Γ.Additive] [(totalisation Γ).PreservesMonomorphisms]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) Γ]
    {Γ' : E ⥤ CochainComplex E' ℤ} [Γ'.Additive] [Γ'.PreservesMonomorphisms]
    {T : A ⥤ A'} [T.Additive] {T' : E ⥤ E'} [T'.Additive]
    (τ : Γ ⟶ T ⋙ HomologicalComplex.single A' (up ℤ) 0)
    (κ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ⟶ T' ⋙ Φ')
    (e : P ⋙ T'.mapHomologicalComplex (up ℤ) ≅ Γ')
    [HasDerivedCategory.{w₁} E] [HasDerivedCategory.{w₂} A] [HasDerivedCategory.{w₃} E']
    [HasDerivedCategory.{w₄} A'] (ε : totalisation P ⟶ 𝟭 _)
    (hε : (HomologicalComplex.quasiIso E (up ℤ)).functorCategory _ ε)
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (@totalisation A _ _ A' _ _ _ Γ (Functor.preservesZeroMorphisms_of_additive Γ) ⋙
        DerivedCategory.Q))
    (h' : (HomologicalComplex.quasiIso E (up ℤ)).IsInvertedBy
      (@totalisation E _ _ E' _ _ _ Γ' (Functor.preservesZeroMorphisms_of_additive Γ') ⋙
        DerivedCategory.Q))
    (hG : JointlyReflectIsomorphisms G) (b : ℤ)
    (hb : ∀ X n, b < n → IsZero (((P ⋙ totalOn Φ hU).obj X).X n))
    (hτ : ∀ X n, τ.IsQuasiIsoAt (((P ⋙ totalOn Φ hU).obj X).X n))
    (hκ : ∀ X, ∀ s ∈ U, ∀ p, IsIsoAt κ ((P.obj X).X p) s) :
    CochainComplex.descend (totalOn Φ hU) ⋙ derivedTotalisation Γ h ≅
      derivedTotalisation Γ' h' ⋙ CochainComplex.descend (totalOn Φ' hU) :=
  exchangeIsoOfApp hU ε (fun L => (HomologicalComplex.mem_quasiIso_iff _).1 (hε L)) h h' hG
    (exchangeMap hU τ κ e) fun X =>
    quasiIso_exchangeMap_app_of_columns hU τ κ e hG X b (hb X) (hτ X) (hκ X)

end KernelCalculus.CategoryTheory.AlternatingCech

namespace KernelCalculus.CategoryTheory.Linear.RightModule

open _root_.CategoryTheory.Linear _root_.CategoryTheory.Linear.RightModule

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {C' : Type v} [SmallCategory C'] [Preadditive C'] [Linear k C']
  {D' : Type v} [SmallCategory D'] [Preadditive D'] [Linear k D']
  {ι : Type} [LinearOrder ι] [Fintype ι] {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  (K : PreBimodule k C D) [IsLinearBimodule K] (K' : PreBimodule k C' D') [IsLinearBimodule K']
  {Φ : RightModule k C' ⥤ Finset ι ⥤ RightModule k C} [Φ.Additive]
  {Φ' : RightModule k D' ⥤ Finset ι ⥤ RightModule k D} [Φ'.Additive]
  (κ : Φ ⋙ (Functor.whiskeringRight _ _ _).obj (tensorWith K) ⟶ tensorWith K' ⋙ Φ')

omit [Fintype ι] in
/-- The terms of a resolution are free covers or zero. -/
theorem tailObj_cases (M : RightModule k C') (p : ℤ) :
    (∃ X, AugmentedResolution.tailObj (freeCover k C') M p = (freeCover k C').obj X) ∨
      IsZero (AugmentedResolution.tailObj (freeCover k C') M p) := by
  match p with
  | Int.negSucc n => exact .inl ⟨_, rfl⟩
  | Int.ofNat 0 => exact .inl ⟨_, rfl⟩
  | Int.ofNat (m + 1) => exact .inr (isZero_zero _)

variable
  (hexact : ∀ X, ∀ s ∈ U, ∀ i ≠ 0,
    ((bar K).obj ((Φ.obj ((freeCover k C').obj X)).obj s)).ExactAt i)
  (hκ : ∀ X, ∀ s ∈ U, IsIso ((κ.app ((freeCover k C').obj X)).app s))

omit [Fintype ι] in
include hexact in
/-- The bar complexes of the terms of the Čech complex of a resolution are exact away from degree
zero. -/
theorem exactAt_bar_totalOn_cover (M : RightModule k C') (n : ℤ) {i : ℤ} (hi : i ≠ 0) :
    ((bar K).obj (obj ((system Φ).obj ((coverComplex k C').obj M)) U n)).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  let H := bar K ⋙ HomologicalComplex.homologyFunctor (RightModule k D) (up ℤ) i
  refine (H.map_id _).symm.trans ((congrArg H.map (sum_proj_incl _ U n).symm).trans ?_)
  rw [Functor.map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Functor.map_comp]
  suffices h : IsZero (H.obj ((((system Φ).obj ((coverComplex k C').obj M)).obj s).X
      (n + 1 - (s.card : ℤ)))) from (congrArg (· ≫ _) (h.eq_of_tgt _ 0)).trans zero_comp
  rcases tailObj_cases M (n + 1 - (s.card : ℤ)) with ⟨X, hX⟩ | hX
  · exact (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hexact X s hs i hi))).of_iso
      (H.mapIso ((Φ.mapIso (eqToIso hX)).app s))
  · exact H.map_isZero ((Φ ⋙ (evaluation (Finset ι) _).obj s).map_isZero hX)

/-- The Čech complex of a resolution is bounded above. -/
theorem isZero_totalOn_cover (M : RightModule k C') {n : ℤ} (hn : (Fintype.card ι : ℤ) < n) :
    IsZero (obj ((system Φ).obj ((coverComplex k C').obj M)) U n) := by
  refine (IsZero.iff_id_eq_zero _).2 (AlternatingCech.hom_ext fun s _ p hp => ?_)
  have hs : (s.card : ℤ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ s
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = Int.ofNat (m + 1) := ⟨(p - 1).toNat, by simp; omega⟩
  exact ((Φ ⋙ (evaluation (Finset ι) _).obj s).map_isZero (isZero_zero _)).eq_of_tgt _ _

omit [LinearOrder ι] [Fintype ι] in
include hκ in
/-- The natural map is invertible at the terms of a resolution. -/
theorem isIso_app_cover (M : RightModule k C') {s : Finset ι} (hs : s ∈ U) (p : ℤ) :
    IsIsoAt κ (((coverComplex k C').obj M).X p) s := by
  rcases tailObj_cases M p with ⟨X, hX⟩ | hX
  · change IsIsoAt κ (AugmentedResolution.tailObj (freeCover k C') M p) s
    rw [hX]
    exact hκ X s hs
  · exact isIsoAt_of_isZero κ hX s

variable [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) _).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) _).obj s)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) _).obj s)]
  [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) _).obj s)]
  [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) _).obj s)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ' ⋙ (evaluation (Finset ι) _).obj s)]
  [HasDerivedCategory (RightModule k C)] [HasDerivedCategory (RightModule k D)]
  [HasDerivedCategory (RightModule k C')] [HasDerivedCategory (RightModule k D')]

/-- **Alternating Čech complexes commute with derived tensor products.** -/
def cechExchangeIso :
    CochainComplex.descend (totalOn Φ hU) ⋙
        derivedTotalisation (bar K) (isInvertedBy_totalisation_bar K) ≅
      derivedTotalisation (bar K') (isInvertedBy_totalisation_bar K') ⋙
        CochainComplex.descend (totalOn Φ' hU) :=
  exchangeIsoOfMap hU (barToTensor K) κ (coverBarIso K') (totalisationCoverAug k C')
    (quasiIso_functorCategory_totalisationCoverAug k C') _ _ jointlyReflectIsomorphisms_valueAt
    (Fintype.card ι) (fun M _ hn => isZero_totalOn_cover M hn)
    (fun M n => quasiIso_barToTensor_of_exactAt K
      fun _ hi => exactAt_bar_totalOn_cover (U := U) K hexact M n hi)
    fun M _ hs p => isIso_app_cover K K' κ hκ M hs p

end KernelCalculus.CategoryTheory.Linear.RightModule

end
