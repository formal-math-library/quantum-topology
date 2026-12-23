/-
Exchanges of dots along shifts of kernels, and across the layers and crossings.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowExchanges
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelShift.DotLifts
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelShift.Transform
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Exchanges of dots across the layers and crossings

An exchange of dots is kept by isomorphisms and shifts of the kernel, so the layers and the
crossings exchange dots as soon as sheaves with lifts do in degree zero.

## Main results

* `KernelCalculus.KhovanovStudies.KernelShift.exchangesDots_shiftTwist`
* `KernelCalculus.KhovanovStudies.KernelShift.hasDotExchanges_of_lifts`
* `KernelCalculus.KhovanovStudies.KernelShift.exchangesDots_crossing`
* `KernelCalculus.KhovanovStudies.KernelShift.exchangesDots_crossingKernel`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry KernelCalculus.AlgebraicGeometry GradedRingDiagram
  CautisKamnitzer KernelCalculus.CautisKamnitzer

open KhovanovStudies.KernelLift

open KernelCalculus.KhovanovStudies.KernelModels (ExchangesDots HasDotExchanges)

namespace KernelCalculus.KhovanovStudies.KernelShift

section Invariance

variable {w : Fin 2 → ℤ} {N n m : ℕ} {hn : n < N} {hm : m < N} {e : Fin n → ℂ} {e' : Fin m → ℂ}
  {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}

/-- The dot of a shift is the shift of the dot, up to the exchange of the shifts. -/
theorem deformedTheta_app_shift {N n : ℕ} (hn : n < N) (c : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)
    (y : ℤ) (X : DerivedCategory (chartDiagram hn.le d w).Modules) :
    (deformedTheta hn c d w).app (X⟦y⟧) =
      ((deformedTheta hn c d w).app X)⟦y⟧' ≫
        (shiftFunctorComm _ (2 : ℤ) y).hom.app
            (((chartDiagram hn.le d w).derivedTwist (-d)).obj X) ≫
          (shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).map
            ((((chartDiagram hn.le d w).derivedTwist (-d)).commShiftIso y).inv.app X) :=
  SquareZeroThickening.Cover.obstruction_shift (deformedThickening hn c d w)
    (deformedFreeCover hn c d w) (deformedThickening hn c d w).T.mapDerivedCategoryFactors y X

/-- **Exchanges do not see isomorphisms of kernels.** -/
theorem exchangesDots_of_iso
    {K L : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (h : ExchangesDots w hn hm K e e' A) (f : K ≅ L) : ExchangesDots w hn hm L e e' A := by
  let _ := wordOrder n
  let Φ := fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)
  let τ := fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)
  have h₁ := (Φ.map f.hom).naturality ((deformedTheta hn e 2 w).app A)
  have h₂ := NatTrans.congr_app (τ.hom.naturality f.hom) A
  have h₃ := (deformedTheta hm e' 2 w).naturality ((Φ.map f.hom).app A)
  dsimp [Φ, τ] at h₁ h₂ h₃
  unfold ExchangesDots kernelTransform at h ⊢
  simp only [Iso.app_hom] at h ⊢
  rw [← cancel_epi (((fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)).map f.hom).app
    A), ← reassoc_of% h₁, h₂, reassoc_of% h]
  exact h₃.symm

/-- An exchange of natural maps passes to a functor that is a shift of the given one. -/
private theorem exchange_of_shifted {D E : Type*} [Category* D] [Category* E] {F F' : D ⥤ E}
    {T : D ⥤ D} {T' : E ⥤ E} {S : E ⥤ E} (ι : F' ⟶ F ⋙ S) (θ' : 𝟭 E ⟶ T') {A : D}
    [IsIso (ι.app A)] (θ : A ⟶ T.obj A) {η : F.obj (T.obj A) ⟶ T'.obj (F.obj A)}
    {η' : F'.obj (T.obj A) ⟶ T'.obj (F'.obj A)}
    (c : T'.obj (S.obj (F.obj A)) ≅ S.obj (T'.obj (F.obj A)))
    (hc : θ'.app (S.obj (F.obj A)) ≫ c.hom = S.map (θ'.app (F.obj A)))
    (hη : η' ≫ T'.map (ι.app A) ≫ c.hom = ι.app (T.obj A) ≫ S.map η)
    (h : F.map θ ≫ η = θ'.app (F.obj A)) : F'.map θ ≫ η' = θ'.app (F'.obj A) := by
  have hθ' := θ'.naturality (ι.app A)
  dsimp at hθ'
  rw [← cancel_mono (T'.map (ι.app A) ≫ c.hom)]
  simp only [Category.assoc]
  rw [hη, NatTrans.naturality_assoc, ← reassoc_of% hθ', hc, Functor.comp_map, ← Functor.map_comp, h]

/-- **Exchanges are kept by shifts of kernels.** -/
theorem exchangesDots_shift
    {K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (h : ExchangesDots w hn hm K e e' A) (y : ℤ) : ExchangesDots w hn hm (K⟦y⟧) e e' A := by
  let _ := wordOrder n
  refine exchange_of_shifted (S := shiftFunctor _ y)
    ((kernelShiftIso (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w) y).hom.app K)
    (deformedTheta hm e' 2 w) ((deformedTheta hn e 2 w).app A)
    ((shiftFunctor _ (2 : ℤ)).mapIso
      ((((chartDiagram hm.le 2 w).derivedTwist (-2)).commShiftIso y).app _) ≪≫
      (shiftFunctorComm _ y (2 : ℤ)).app _) ?_
    (kernelShiftIso_exchange (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w) (-2) y
      K A) h
  dsimp
  rw [deformedTheta_app_shift, ← shiftFunctorComm_symm _ (2 : ℤ) y]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Iso.symm_hom]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

/-- **Exchanges pass to the shifts and twists of a sheaf**, once they hold for the twisted sheaf
in degree zero. -/
theorem exchangesDots_shiftTwist
    {M : ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules} (s t : ℤ)
    (h : ExchangesDots w hn hm ((DerivedCategory.singleFunctor _ 0).obj
      ((((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).twist t).obj M)) e e' A)
    {K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (f : K ≅ (shiftTwist _ s t).obj ((DerivedCategory.singleFunctor _ 0).obj M)) :
    ExchangesDots w hn hm K e e' A :=
  exchangesDots_of_iso (exchangesDots_shift h s) (f ≪≫
    ((((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).derivedTwist t).commShiftIso s).app
      _ ≪≫
    (shiftFunctor _ s).mapIso ((derivedTwistSingleIso _ t 0).app M)).symm

/-- The same for a diagram equal to the product, so that terms are never compared by unfolding. -/
private theorem exchangesDots_shiftTwist_cast {Z : GradedRingDiagram (ChartSet n × ChartSet m)}
    (hZ : Z = (chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)) {M : Z.Modules}
    {M₀ : ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules} (hM : HEq M M₀)
    (s t : ℤ) (h : ExchangesDots w hn hm ((DerivedCategory.singleFunctor _ 0).obj
      ((((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).twist t).obj M₀)) e e' A)
    {K : DerivedCategory Z.Modules}
    {K₀ : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (hK : HEq K K₀)
    (f : K ≅ (shiftTwist Z s t).obj ((DerivedCategory.singleFunctor Z.Modules 0).obj M)) :
    ExchangesDots w hn hm K₀ e e' A := by
  subst hZ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hK
  exact exchangesDots_shiftTwist s t h f

end Invariance

section Crossings

variable {N n : ℕ} (hn₂ : n + 2 < N) (i : Fin (n + 1)) (c : Fin (n + 2) → ℂ) (d : ℤ)
  (w : Fin 2 → ℤ)

/-- **The sheaf of a crossing has a lift**, swapping the crossed entries. -/
theorem isKernelLift_crossing :
    IsKernelLift hn₂ hn₂ c (swapDirection i c) d w (crossingSheafLift hn₂ d w c i) where
  surjective := surjective_crossingSheafLift hn₂ d w c i
  exists_map_eq U _ _ hj x hx := exists_map_eq_of_crossingSheafLift_eq_zero hn₂ d w c i U hj x hx
  smul_exact := smulExact_tot_crossingSheafLift hn₂ d w c i
  smul_eq := productEps_smul_eq_crossingSheafLift hn₂ d w c i

/-- **So has the twisted sheaf.** -/
theorem isKernelLift_twistedCrossing :
    IsKernelLift hn₂ hn₂ c (swapDirection i c) d w (twistedCrossingSheafLift hn₂ d w c i) where
  surjective := surjective_twistedCrossingSheafLift hn₂ d w c i
  exists_map_eq U _ _ hj x hx :=
    exists_map_eq_of_twistedCrossingSheafLift_eq_zero hn₂ d w c i U hj x hx
  smul_exact := smulExact_tot_twistedCrossingSheafLift hn₂ d w c i
  smul_eq := productEps_smul_eq_twistedCrossingSheafLift hn₂ d w c i

/-- Sheaves with lifts exchange the dots of the two directions of their lifts at bounded coherent
objects. -/
def LiftsExchange (w : Fin 2 → ℤ) (N : ℕ) : Prop :=
  ∀ {n m : ℕ} (hn : n < N) (hm : m < N) {c : Fin n → ℂ} {c' : Fin m → ℂ}
    {P : (chartPair hn hm 2 w).Modules} {Pt : (deformedPair hn hm c c' 2 w).Modules}
    {p : Pt ⟶ (deformedProductImage hn hm c c' 2 w).directImage.obj P},
    IsKernelLift hn hm c c' 2 w p →
      ∀ {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}, isBoundedCoherent _ A →
        ExchangesDots w hn hm ((DerivedCategory.singleFunctor _ 0).obj P) c c' A

variable {w}

/-- A shifted and twisted sheaf with a lift exchanges the dots, the bound being any proof. -/
private theorem exchangesDots_of_crossingLift
    (hlift : LiftsExchange w N)
    (hn : n + 2 < N) (hle : n + 2 ≤ N) {i : Fin (n + 1)} {s t : ℤ}
    {M : (crossingProduct hle 2 w).Modules} {K : DerivedCategory (crossingProduct hle 2 w).Modules}
    (f : K ≅ (shiftTwist _ s t).obj (inDegreeZero hle 2 w M)) {e : Fin (n + 2) → ℂ}
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules} (hA : isBoundedCoherent _ A)
    {Pt : (deformedPair hn hn e (swapDirection i e) 2 w).Modules}
    {p : Pt ⟶ (deformedProductImage hn hn e (swapDirection i e) 2 w).directImage.obj M}
    (hp : IsKernelLift hn hn e (swapDirection i e) 2 w p) :
    ExchangesDots w hn hn K e (swapDirection i e) A :=
  exchangesDots_shiftTwist_cast (Z := crossingProduct hle 2 w) rfl (M₀ := M) HEq.rfl s t
    (hlift hn hn (isKernelLift_twist hp t) hA) (K₀ := K) HEq.rfl f

/-- **The sheaves of crossings exchange the crossed entries if lifted sheaves exchange**, in
every shift and twist. -/
theorem exchangesDots_crossing (hlift : LiftsExchange w N) (hn : n + 2 < N) {i : Fin (n + 1)}
    {s t : ℤ} {M : (crossingProduct hn.le 2 w).Modules}
    (hM : M = crossingSheaf 2 w hn.le i ∨ M = twistedCrossingSheaf 2 w hn.le i)
    {K : DerivedCategory (crossingProduct hn.le 2 w).Modules}
    (f : K ≅ (shiftTwist _ s t).obj (inDegreeZero hn.le 2 w M)) (e : Fin (n + 2) → ℂ)
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w hn hn K e (swapDirection i e) A := by
  rcases hM with h | h <;> subst h
  · exact exchangesDots_of_crossingLift hlift hn _ f hA (isKernelLift_crossing hn i e 2 w)
  · exact exchangesDots_of_crossingLift hlift hn _ f hA (isKernelLift_twistedCrossing hn i e 2 w)

/-- **So does the sheaf of a crossing in degree zero.** -/
theorem exchangesDots_crossingSheaf (hlift : LiftsExchange w N) (hn : n + 2 < N)
    (i : Fin (n + 1)) (e : Fin (n + 2) → ℂ)
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w hn hn (inDegreeZero hn.le 2 w (crossingSheaf 2 w hn.le i)) e
      (swapDirection i e) A :=
  exchangesDots_crossing hlift hn (s := 0) (t := 0) (.inl rfl)
    ((shiftTwistZeroIso _).app _).symm e hA

/-- A shifted and twisted sheaf with a lift exchanges, in the form of the kernels of crossings. -/
private theorem exchangesDots_of_shiftedLift (hlift : LiftsExchange w N) (hn : n + 2 < N)
    (hle : n + 2 ≤ N) {i : Fin (n + 1)} {m k : ℤ} {M : (crossingProduct hle 2 w).Modules}
    {e : Fin (n + 2) → ℂ} {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}
    (hA : isBoundedCoherent _ A) {Pt : (deformedPair hn hn e (swapDirection i e) 2 w).Modules}
    {p : Pt ⟶ (deformedProductImage hn hn e (swapDirection i e) 2 w).directImage.obj M}
    (hp : IsKernelLift hn hn e (swapDirection i e) 2 w p) :
    ExchangesDots w hn hn (shiftedSheaf M m k) e (swapDirection i e) A := by
  obtain ⟨f⟩ := nonempty_shiftedSheaf_iso M (m := m) (k := k) (k' := 0) (s := -m) (t := k) rfl
    (zero_add k)
  exact exchangesDots_of_crossingLift hlift hn hle (f ≪≫
    (shiftTwist (crossingProduct hle 2 w) (-m) k).mapIso ((derivedTwistZeroIso _).app _)) hA hp

/-- **So do the kernels of crossings.** -/
theorem exchangesDots_crossingKernel (hlift : LiftsExchange w N) (hn : n + 2 < N) (l : Fin 4)
    (i : Fin (n + 1)) (e : Fin (n + 2) → ℂ)
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w hn hn (crossingKernel w hn.le l i) e (swapDirection i e) A :=
  match l with
  | 0 | 2 => exchangesDots_of_shiftedLift hlift hn _ hA (isKernelLift_crossing hn i e 2 w)
  | 1 | 3 => exchangesDots_of_shiftedLift hlift hn _ hA (isKernelLift_twistedCrossing hn i e 2 w)

/-- **So do the unoriented kernels of crossings.** -/
theorem exchangesDots_unorientedCrossingKernel (hlift : LiftsExchange w N) (hn : n + 2 < N)
    (l : Fin 4) (i : Fin (n + 1)) (e : Fin (n + 2) → ℂ)
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ExchangesDots w hn hn (unorientedCrossingKernel w hn.le l i) e (swapDirection i e) A :=
  match l with
  | 0 | 2 => exchangesDots_of_shiftedLift hlift hn _ hA (isKernelLift_crossing hn i e 2 w)
  | 1 | 3 => exchangesDots_of_shiftedLift hlift hn _ hA (isKernelLift_twistedCrossing hn i e 2 w)

end Crossings

variable {w : Fin 2 → ℤ} {N : ℕ}

/-- **The kernels of the layers exchange dots if lifted sheaves in degree zero do.** -/
theorem hasDotExchanges_of_lifts
    (hlift : LiftsExchange w N) :
    HasDotExchanges w N where
  cap {n} hn hn₂ i a e _ hA :=
    exchangesDots_shiftTwist 0 (-(i.val : ℤ))
      (hlift hn hn₂ (isKernelLift_twist (isKernelLift_cap hn hn₂ i a e 2 w) _) hA)
      (((chartPair hn hn₂ 2 w).derivedTwist _).mapIso ((shiftFunctorZero _ ℤ).app _).symm)
  cup {n} hn hn₂ i a e _ hA :=
    exchangesDots_shiftTwist 0 ((i.val : ℤ) + 1)
      (hlift hn₂ hn (isKernelLift_twist (isKernelLift_cup hn hn₂ i a e 2 w) _) hA)
      (((chartPair hn₂ hn 2 w).derivedTwist _).mapIso ((shiftFunctorZero _ ℤ).app _).symm)
  still {n} hn₂ i h e _ hA := by
    have k : resolutionKernel w hn₂.le false false i =
        (DerivedCategory.singleFunctor (crossingProduct hn₂.le 2 w).Modules 0).obj
          (diagonalSheaf hn₂.le 2 w) := rfl
    cases h
    · exact exchangesDots_shiftTwist_cast (Z := crossingProduct hn₂.le 2 w) rfl
        (M₀ := diagonalSheaf hn₂.le 2 w) HEq.rfl 0 0
        (hlift hn₂ hn₂ (isKernelLift_twist (isKernelLift_diagonal hn₂ e 2 w) 0) hA)
        (K₀ := resolutionKernel w hn₂.le false false i) HEq.rfl
        (eqToIso k ≪≫ (shiftTwistZeroIso _).symm.app _)
    · exact exchangesDots_shiftTwist_cast (Z := crossingProduct hn₂.le 2 w) rfl
        (M₀ := diagonalSheaf hn₂.le 2 w) HEq.rfl 1 (-1)
        (hlift hn₂ hn₂ (isKernelLift_twist (isKernelLift_diagonal hn₂ e 2 w) (-1)) hA)
        (K₀ := resolutionKernel w hn₂.le false true i) HEq.rfl
        (eqToIso ((resolutionKernel_height w hn₂.le false i).trans (congrArg _ k)))
  turn {n} hn₂ i h a e _ hA := by
    have k : resolutionKernel w hn₂.le true false i ≅
        (shiftTwist (crossingProduct hn₂.le 2 w) 0 1).obj ((DerivedCategory.singleFunctor
          (crossingProduct hn₂.le 2 w).Modules 0).obj (capComponentSheaf hn₂.le 2 w i)) :=
      eqToIso (show resolutionKernel w hn₂.le true false i =
          shiftedSheaf (capComponentSheaf hn₂.le 2 w i) 0 1 from rfl) ≪≫
        ((crossingProduct hn₂.le 2 w).derivedTwist 1).mapIso ((shiftFunctorZero _ ℤ).app _).symm
    cases h
    · exact exchangesDots_shiftTwist_cast (Z := crossingProduct hn₂.le 2 w) rfl
        (M₀ := capComponentSheaf hn₂.le 2 w i) HEq.rfl 0 1
        (hlift hn₂ hn₂ (isKernelLift_twist (isKernelLift_turn hn₂ i a e 2 w) 1) hA)
        (K₀ := resolutionKernel w hn₂.le true false i) HEq.rfl k
    · exact exchangesDots_shiftTwist_cast (Z := crossingProduct hn₂.le 2 w) rfl
        (M₀ := capComponentSheaf hn₂.le 2 w i) HEq.rfl 1 0
        (hlift hn₂ hn₂ (isKernelLift_twist (isKernelLift_turn hn₂ i a e 2 w) 0) hA)
        (K₀ := resolutionKernel w hn₂.le true true i) HEq.rfl
        (eqToIso (resolutionKernel_height w hn₂.le true i) ≪≫
          (GradedRingDiagram.shiftTwist (crossingProduct hn₂.le 2 w) 1 (-1)).mapIso k ≪≫
          (shiftTwistAddIso (crossingProduct hn₂.le 2 w) (show (0 : ℤ) + 1 = 1 by omega)
            (show (1 : ℤ) + -1 = 0 by omega)).app _)

end KernelCalculus.KhovanovStudies.KernelShift

end
