/-
The bar complex of a second bimodule on the bar complex of a first.
-/
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.FreeValues

/-!
# The bar complex of a second bimodule on the bar complex of a first

If tensoring the sums of tensor products with a bimodule `K` by a bimodule `L` gives those with a
bimodule `N`, compatibly with the multiplications, then the totalised bar complex of `L` on the
bar complex of `K` maps to the bar complex of `N`.  Where the bar complexes of those sums are
exact away from degree zero this is a quasi-isomorphism.

## Main results

* `KernelCalculus.HomologicalComplex₂.quasiIso_totalisationMap_app_of_le`
* `KernelCalculus.CategoryTheory.Linear.RightModule.barTensorIso`
* `KernelCalculus.CategoryTheory.Linear.RightModule.compositeAugmentation`,
  `quasiIso_compositeAugmentation`
-/

universe v u v' u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.HomologicalComplex₂

open _root_.HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Abelian A] {B : Type*} [Category* B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)] {R : Type u} [Ring R]
  [∀ L : HomologicalComplex₂ (ModuleCat.{v} R) (up ℤ) (up ℤ), L.HasTotal (up ℤ)] {σ : Type*}
  {G : σ → B ⥤ ModuleCat.{v} R} [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesFiniteColimits (G i)]
  [∀ (i : σ) (J : Type), PreservesColimitsOfShape (Discrete J) (G i)]

/-- A transformation that is a quasi-isomorphism on the terms of a complex bounded above totalises
to a quasi-isomorphism there. -/
theorem quasiIso_totalisationMap_app_of_le (hG : JointlyReflectIsomorphisms G)
    {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.Additive] [Φ'.Additive] (τ : Φ ⟶ Φ')
    (L : CochainComplex A ℤ) (b : ℤ) (hL : ∀ p, b < p → IsZero (L.X p))
    (h : ∀ p, p ≤ b → QuasiIso (τ.app (L.X p))) : QuasiIso ((totalisationMap τ).app L) := by
  rw [hG.quasiIso_iff]
  intro i
  let V := (G i).mapHomologicalComplex (up ℤ)
  refine quasiIso_map_totalMap (G i) ((NatTrans.mapHomologicalComplex τ (up ℤ)).app L)
    (quasiIso_totalMap_of_bounded _ b (fun p hp => ?_) (fun p hp => ?_) fun p => ?_)
  · exact Functor.map_isZero V (Functor.map_isZero Φ (hL p hp))
  · exact Functor.map_isZero V (Functor.map_isZero Φ' (hL p hp))
  · show QuasiIso (V.map (τ.app (L.X p)))
    by_cases hp : p ≤ b
    · have := h p hp
      exact (hG.quasiIso_iff (τ.app (L.X p))).1 this i
    · have : IsIso (V.map (τ.app (L.X p))) := IsZero.isIso
        (Functor.map_isZero V (Functor.map_isZero Φ (hL p (not_le.1 hp))))
        (Functor.map_isZero V (Functor.map_isZero Φ' (hL p (not_le.1 hp)))) _
      infer_instance

/-- The totalisation of an augmentation to a functor in degree zero. -/
def totalAugmentation {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {F : A ⥤ B} [F.Additive]
    (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0) :
    totalisation Φ ⟶ F.mapHomologicalComplex (up ℤ) :=
  totalisationMap τ ≫ (totalisationSingleIso F).hom

/-- A totalised augmentation, continued by an isomorphism out of the images of a family of
complexes. -/
def augmentComp {A₀ : Type*} [Category* A₀] (Γ : A₀ ⥤ CochainComplex A ℤ)
    {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {F : A ⥤ B} [F.Additive]
    (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0) {Δ : A₀ ⥤ CochainComplex B ℤ}
    (e : Γ ⋙ F.mapHomologicalComplex (up ℤ) ≅ Δ) : Γ ⋙ totalisation Φ ⟶ Δ :=
  Functor.whiskerLeft Γ (totalAugmentation τ) ≫ e.hom

/-- It is a quasi-isomorphism at complexes bounded above at whose terms the augmentation is one. -/
theorem quasiIso_augmentComp_app {A₀ : Type*} [Category* A₀]
    (hG : JointlyReflectIsomorphisms G) (Γ : A₀ ⥤ CochainComplex A ℤ)
    {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {F : A ⥤ B} [F.Additive]
    (τ : Φ ⟶ F ⋙ HomologicalComplex.single B (up ℤ) 0) {Δ : A₀ ⥤ CochainComplex B ℤ}
    (e : Γ ⋙ F.mapHomologicalComplex (up ℤ) ≅ Δ) (M : A₀) (b : ℤ)
    (hL : ∀ p, b < p → IsZero ((Γ.obj M).X p))
    (h : ∀ p, p ≤ b → QuasiIso (τ.app ((Γ.obj M).X p))) :
    QuasiIso ((augmentComp Γ τ e).app M) := by
  have := quasiIso_totalisationMap_app_of_le hG τ (Γ.obj M) b hL h
  show QuasiIso (((totalisationMap τ).app (Γ.obj M) ≫ (totalisationSingleIso F).hom.app (Γ.obj M)) ≫
    e.hom.app M)
  infer_instance

end KernelCalculus.HomologicalComplex₂

namespace KernelCalculus.CategoryTheory.Linear.RightModule

open _root_.CategoryTheory.Linear _root_.CategoryTheory.Linear.RightModule

open AugmentedResolution (power)

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]
  {E : Type v} [SmallCategory E] [Preadditive E] [Linear k E]

section Iso

variable {K : PreBimodule k C D} [IsLinearBimodule K] {T : RightModule k D ⥤ RightModule k E}
  [T.Additive] {N : PreBimodule k C E} [IsLinearBimodule N]
  (e : bimoduleSum K ⋙ T ≅ bimoduleSum N)
  (he : ∀ X, T.map (actMap K X) ≫ e.hom.app X = e.hom.app ((freeCover k C).obj X) ≫ actMap N X)

include he in
/-- The comparison commutes with the differentials. -/
theorem map_actMap_sub_comp {X : RightModule k C} (d : (freeCover k C).obj X ⟶ X) :
    T.map (actMap K X - (bimoduleSum K).map d) ≫ e.hom.app X =
      e.hom.app ((freeCover k C).obj X) ≫ (actMap N X - (bimoduleSum N).map d) := by
  have hd : T.map ((bimoduleSum K).map d) ≫ e.hom.app X =
      e.hom.app ((freeCover k C).obj X) ≫ (bimoduleSum N).map d := e.hom.naturality d
  rw [T.map_sub, Preadditive.comp_sub, ← he, ← hd]
  exact Preadditive.sub_comp _ _ _

/-- The comparison, degree by degree. -/
def barTensorX (M : RightModule k C) : ∀ p, T.obj (barObj K M p) ≅ barObj N M p
  | Int.negSucc n => e.app (power (freeCover k C) M (n + 1))
  | Int.ofNat 0 => e.app M
  | Int.ofNat (_ + 1) => (T.map_isZero (isZero_zero _)).iso (isZero_zero _)

include he in
theorem barTensorX_comm (M : RightModule k C) :
    ∀ p, (barTensorX e M p).hom ≫ barD N M p =
      T.map (barD K M p) ≫ (barTensorX e M (p + 1)).hom
  | Int.negSucc (n + 1) => (map_actMap_sub_comp e he (coverDiff M (n + 1))).symm
  | Int.negSucc 0 => (map_actMap_sub_comp e he (coverDiff M 0)).symm
  | Int.ofNat _ => (isZero_zero _).eq_of_tgt _ _

include he in
theorem barTensorX_comm_d (M : RightModule k C) (p : ℤ) :
    (barTensorX e M p).hom ≫ ((bar N).obj M).d p (p + 1) =
      T.map (((bar K).obj M).d p (p + 1)) ≫ (barTensorX e M (p + 1)).hom := by
  simp only [bar, CochainComplex.of_d]
  exact barTensorX_comm e he M p

omit [IsLinearBimodule K] [IsLinearBimodule N] in
theorem barTensorX_naturality {M M' : RightModule k C} (φ : M ⟶ M') :
    ∀ p, T.map (barHom K φ p) ≫ (barTensorX e M' p).hom =
      (barTensorX e M p).hom ≫ barHom N φ p
  | Int.negSucc n => e.hom.naturality (powerMap φ (n + 1))
  | Int.ofNat 0 => e.hom.naturality φ
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_tgt _ _

/-- The comparison at a module. -/
def barTensorAppIso (M : RightModule k C) :
    (T.mapHomologicalComplex (up ℤ)).obj ((bar K).obj M) ≅ (bar N).obj M :=
  HomologicalComplex.Hom.isoOfComponents (barTensorX e M) <| by
    rintro p _ rfl
    exact barTensorX_comm_d e he M p

/-- **A bar complex as the image of another.** -/
def barTensorIso : bar K ⋙ T.mapHomologicalComplex (up ℤ) ≅ bar N :=
  NatIso.ofComponents (barTensorAppIso e he) fun φ =>
    HomologicalComplex.hom_ext _ _ (barTensorX_naturality e φ)

end Iso

section Augmentation

variable {K : PreBimodule k C D} [IsLinearBimodule K] {L : PreBimodule k D E} [IsLinearBimodule L]
  {N : PreBimodule k C E} [IsLinearBimodule N]
  (e : bimoduleSum K ⋙ tensorWith L ≅ bimoduleSum N)
  (he : ∀ X, (tensorWith L).map (actMap K X) ≫ e.hom.app X =
    e.hom.app ((freeCover k C).obj X) ≫ actMap N X)

/-- **The bar complex of `L` on the bar complex of `K` maps to that of `N`.** -/
def compositeAugmentation : bar K ⋙ HomologicalComplex₂.totalisation (bar L) ⟶ bar N :=
  HomologicalComplex₂.augmentComp (bar K) (barToTensor L) (barTensorIso e he)

end Augmentation

section Exact

variable {K : PreBimodule k C D} [IsLinearBimodule K] {L : PreBimodule k D E} [IsLinearBimodule L]
  {N : PreBimodule k C E} [IsLinearBimodule N]

omit [IsLinearBimodule K] in
theorem exactAt_bar_barObj
    (hL : ∀ X, ∀ i ≠ 0, ((bar L).obj ((bimoduleSum K).obj X)).ExactAt i) (M : RightModule k C) :
    ∀ p, p ≤ 0 → ∀ i ≠ 0, ((bar L).obj (barObj K M p)).ExactAt i
  | Int.negSucc n, _ => hL (power (freeCover k C) M (n + 1))
  | Int.ofNat 0, _ => hL M
  | Int.ofNat (n + 1), h => absurd h (by rw [Int.ofNat_eq_natCast]; omega)

variable (e : bimoduleSum K ⋙ tensorWith L ≅ bimoduleSum N)
  (he : ∀ X, (tensorWith L).map (actMap K X) ≫ e.hom.app X =
    e.hom.app ((freeCover k C).obj X) ≫ actMap N X)

/-- **The comparison is a quasi-isomorphism.** -/
theorem quasiIso_compositeAugmentation
    (hL : ∀ X, ∀ i ≠ 0, ((bar L).obj ((bimoduleSum K).obj X)).ExactAt i) (M : RightModule k C) :
    QuasiIso ((compositeAugmentation e he).app M) :=
  have hG : JointlyReflectIsomorphisms fun B : E => valueAt k B :=
    ⟨fun {X Y} f h => by
      have : ∀ B, IsIso (f.hom.app B) := h
      have : IsIso f.hom := NatIso.isIso_of_isIso_app _
      exact (isIso_iff_of_reflects_iso f (IsLinearCopresheaf k E).ι).1 this⟩
  HomologicalComplex₂.quasiIso_augmentComp_app (G := fun B : E => valueAt k B)
    hG (bar K) (barToTensor L)
    (barTensorIso e he) M 0 (fun _ hp => isZero_bar_X K M hp)
    (fun p hp => quasiIso_barToTensor_of_exactAt L (exactAt_bar_barObj hL M p hp))

end Exact

end KernelCalculus.CategoryTheory.Linear.RightModule

end
