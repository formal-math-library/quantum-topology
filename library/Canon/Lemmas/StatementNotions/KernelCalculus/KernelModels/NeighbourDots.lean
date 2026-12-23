/-
The squares of neighbouring dots of a row, with short kernel checks.
-/
import Canon.Lemmas.Diagram.LayerSquares
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.DotSquares
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.BubbleDots
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.EdgeRows

/-!
# The squares of neighbouring dots at models

The kernel of a crossing exchanges the dots of the two places it crosses and the diagonal keeps
them, while the dot of a direction supported on the pair of a cap vanishes on what comes from that
cap.  So at a bounded coherent object of a row the dots of two neighbouring places have one square
in the value of every word of layers.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.dotEnd_sq_eq_succ`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer KhovanovStudies.KernelShift
  KernelCalculus.KhovanovStudies.KernelShift

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

open StateLayers

/-- An additive functor takes a multiple of a morphism to one of the operator. -/
theorem map_zsmul_comp_hom {C : Type*} [Category* C] [Preadditive C]
    (G : C ⥤ ModuleCat.{0} ℂ) [G.Additive] (z : ℤ) {X Y : C} (f : X ⟶ Y)
    (g : G.obj Y ⟶ G.obj X) : (G.map (z • f) ≫ g).hom = z • (G.map f ≫ g).hom := by
  simp

/-- Signs change neither commuting nor squares of operators. -/
theorem sq_eq_sq_of_signs {M : Type*} [AddCommGroup M] [Module ℂ M] {p q u v : Module.End ℂ M}
    {a b : ℕ} (hp : p = ((-1 : ℤ) ^ a) • u) (hq : q = ((-1 : ℤ) ^ b) • v) :
    (q * p = p * q → Commute u v) ∧ (u * u = v * v → p * p = q * q) := by
  subst hp hq
  rcases neg_one_pow_eq_or ℤ a with h | h <;> rcases neg_one_pow_eq_or ℤ b with h' | h' <;>
    simp [h, h', Commute, SemiconjBy, eq_comm]

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The vertical resolution at height zero has the diagonal for its kernel. -/
theorem exchangesDots_diagonal {n : ℕ} {hn : n + 2 < N} {i : Fin (n + 1)} {e : Fin (n + 2) → ℂ}
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}
    (h : ExchangesDots w hn hn (resolutionKernel w hn.le false false i) e e A) :
    ExchangesDots w hn hn (inDegreeZero hn.le 2 w (diagonalSheaf hn.le 2 w)) e e A :=
  (show resolutionKernel w hn.le false false i =
    inDegreeZero hn.le 2 w (diagonalSheaf hn.le 2 w) from rfl) ▸ h

/-- **The two dots at a crossing have one square**, with the proofs and the spellings of the kernel
of the diagonal left to the caller. -/
theorem dotOperator_sq_eq_of_eq {n : ℕ} {hn : n + 2 ≤ N} {d : ℤ} (hn₀ : n ≤ N) (i : Fin (n + 1))
    {θ θ' : 𝟭 (DerivedCategory (chartDiagram hn d w).Modules) ⟶ dotShift hn d w}
    {A : DerivedCategory (chartDiagram hn d w).Modules}
    (hZ : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ θ' A)
    (hZ' : TransformsDot hn d w (inDegreeZero hn d w (crossingSheaf d w hn i)) θ' θ A)
    (hΔ : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ θ A)
    (hΔ' : TransformsDot hn d w (inDegreeZero hn d w (diagonalSheaf hn d w)) θ' θ' A)
    (S : (crossingProduct hn d w).Modules ⥤ DerivedCategory (crossingProduct hn d w).Modules)
    (hS : S = DerivedCategory.singleFunctor (crossingProduct hn d w).Modules 0)
    (K : DerivedCategory (crossingProduct hn d w).Modules) (hK : K = S.obj (diagonalSheaf hn d w))
    (F : DerivedCategory (chartDiagram hn d w).Modules ⥤
      DerivedCategory (chartDiagram hn d w).Modules)
    (hF : F = (selfTransform hn d w).obj K) (u : F.obj A ≅ A)
    (hcap : letI := wordOrder n
      letI := wordOrder (n + 2)
      (θ + θ').app (((fourierMukai (chartDiagram hn₀ d w)
          (chartDiagram hn d w)).obj (capObject hn hn₀ d w i)).obj
        ((((fourierMukai (chartDiagram hn d w) (chartDiagram hn₀ d w)).obj
          (cupObject hn hn₀ d w i)).obj A)⟦(1 : ℤ)⟧)) = 0)
    (H : DerivedCategory (chartDiagram hn d w).Modules ⥤ ModuleCat.{0} ℂ) [H.Additive]
    (e : dotShift hn d w ⋙ H ⟶ H)
    (hcomm : Commute (dotOperator e θ A) (dotOperator e θ' A)) :
    dotOperator e θ A * dotOperator e θ A = dotOperator e θ' A * dotOperator e θ' A := by
  subst hS hK hF
  have key : ∀ p : n ≤ N, letI := wordOrder n
      letI := wordOrder (n + 2)
      (θ + θ').app (((fourierMukai (chartDiagram p d w)
          (chartDiagram hn d w)).obj (capObject hn p d w i)).obj
        ((((fourierMukai (chartDiagram hn d w) (chartDiagram p d w)).obj
          (cupObject hn p d w i)).obj A)⟦(1 : ℤ)⟧)) = 0 := fun p => proof_irrel hn₀ p ▸ hcap
  exact dotOperator_sq_eq i hZ hZ' hΔ hΔ' u (key _) H e hcomm

variable {w} in
attribute [local instance] wordOrder in
/-- **Two directions whose sum is supported evenly on the pair of a cap** have dots that cancel on
what comes from that cap. -/
theorem add_deformedTheta_app_capObject_eq_zero (hE : HasDotExchanges w N) {m : ℕ} (hm : m < N)
    (hn : m + 2 < N) (i : Fin (m + 1)) {Z : DerivedCategory (chartDiagram hm.le 2 w).Modules}
    (hZ : isBoundedCoherent _ Z) (c c' : ℕ → ℂ) (hc : (c + c') i = (c + c') (i + 1))
    (hoff : ∀ b : ℕ, b ≠ i → b ≠ i + 1 → (c + c') b = 0) :
    (deformedTheta hn (fun k => c k) 2 w + deformedTheta hn (fun k => c' k) 2 w).app
      (((fourierMukai (chartDiagram hm.le 2 w) (chartDiagram hn.le 2 w)).obj
        (capObject hn.le hm.le 2 w i)).obj Z) = 0 := by
  -- the cap sheaf alone is the kernel of the cap twisted by its place
  let v : capObject hn.le hm.le 2 w i ≅
      (shiftTwist _ 0 ((i : ℕ) : ℤ)).obj (capKernel w hm.le hn.le i) :=
    ((shiftTwistZeroIso _).app _).symm ≪≫
      ((shiftTwistAddIso _ (show (0 : ℤ) + 0 = 0 from rfl)
        (show -((i : ℕ) : ℤ) + (i : ℕ) = 0 by omega)).app _).symm ≪≫
      (shiftTwist _ 0 ((i : ℕ) : ℤ)).mapIso (capKernelIso w hn.le hm.le i).symm
  obtain ⟨g⟩ := nonempty_capTransform_shiftTwist w hm.le hn.le i 0 ((i : ℕ) : ℤ) Z
  have h := directionTheta_app_eq_zero (c := c + c') hm (Nat.le_of_lt_succ i.2)
    (fun b e => hE.cap hm hn i b e (isBoundedCoherent_shiftTwist w hZ 0 ((i : ℕ) : ℤ)))
    (((fourierMukai _ _).mapIso v).app Z ≪≫ fourierMukaiShiftTwistAppIso _ _ _ _ _ Z ≪≫ g.symm)
    hc hoff
  rw [map_add] at h
  exact h

variable (hN : 0 < N)

/-- **Neighbouring dots have one square at models.** -/
theorem dotEnd_sq_eq_succ (hE : HasDotExchanges w N)
    (hlift : LiftsExchange w N)
    {n : ℕ} {X : RowCategory w N n} (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) (a : ℕ)
    (ha : a + 1 < n) (B : List LayerStep) :
    (layerFunctors w hN).dotEnd B X (B.length, a) *
        (layerFunctors w hN).dotEnd B X (B.length, a) =
      (layerFunctors w hN).dotEnd B X (B.length, a + 1) *
        (layerFunctors w hN).dotEnd B X (B.length, a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_cases hn : m + 2 < N
  swap
  · exact LayerFunctors.dotEnd_sq_eq_of_comp_eq B (funext fun h => absurd h.down hn)
  let _ := wordOrder m
  let _ := wordOrder (m + 2)
  have hm : m < N := by omega
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hA := isBoundedCoherent_of_isModel w hN hX hn
  let c : ℕ → ℕ → ℂ := fun b => Pi.single b 1
  let θ := deformedTheta hn (fun k => c a k) 2 w
  let θ' := deformedTheta hn (fun k => c (a + 1) k) 2 w
  have swap₁ : swapDirection i (fun k => c a k) = fun k : Fin (m + 2) => c (a + 1) k :=
    swapDirection_unit i fun k => by simp only [i]; split_ifs <;> omega
  have swap₂ : swapDirection i (fun k => c (a + 1) k) = fun k : Fin (m + 2) => c a k :=
    swapDirection_unit i fun k => by simp only [i]; split_ifs <;> omega
  have hcap : (θ + θ').app (((fourierMukai (chartDiagram hm.le 2 w) (chartDiagram hn.le 2 w)).obj
      (capObject hn.le hm.le 2 w i)).obj
        ((((fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)).obj
          (cupObject hn.le hm.le 2 w i)).obj (X ⟨hn⟩))⟦(1 : ℤ)⟧)) = 0 :=
    add_deformedTheta_app_capObject_eq_zero hE hm hn i
      ((isBoundedCoherent _).le_shift 1 _ (isBoundedCoherent_fourierMukai hn.le 2 w
        (isPolynomialLocalization_chartDiagram hm.le 2 w)
        (isBoundedCoherent_singleFunctor (isCoherent_cupSheaf _ _ _ _ i) 0) hA))
      (c a) (c (a + 1)) (by simp [c, i]) (fun b h₁ h₂ => by
        have h₁' : b ≠ a := h₁
        have h₂' : b ≠ a + 1 := h₂
        simp [c, h₁', h₂'])
  obtain ⟨u⟩ := nonempty_stillTransform_obj w (hn := hn.le) hA
  let H : DerivedCategory (chartDiagram hn.le 2 w).Modules ⥤ ModuleCat.{0} ℂ :=
    rowLift w hn ⋙ (layerFunctors w hN).along B (m + 2)
  have : H.Additive :=
    have : (rowLift w hn).Additive := ⟨fun {_ _ _ _} => rfl⟩
    inferInstanceAs (_ ⋙ _).Additive
  let e : dotShift hn.le 2 w ⋙ H ⟶ H :=
    { app := fun Y => ((layerFunctors w hN).alongShift B (m + 2)).hom.app
        ((rowLift w hn).obj Y)
      naturality := fun _ _ f => ((layerFunctors w hN).alongShift B (m + 2)).hom.naturality
        ((rowLift w hn).map f) }
  have hdot : ∀ b, (layerFunctors w hN).dotEnd B X (B.length, b) =
      ((-1 : ℤ) ^ b) • dotOperator e (deformedTheta hn (fun k => c b k) 2 w) (X ⟨hn⟩) := fun b => by
    refine (congrArg ModuleCat.Hom.hom
      (StepFunctors.dotAt_bottom (F := layerFunctors w hN) B (m + 2) b X)).trans ?_
    exact map_zsmul_comp_hom (rowLift w hn ⋙ (layerFunctors w hN).along B (m + 2))
      ((-1 : ℤ) ^ b) ((deformedTheta hn (fun k => c b k) 2 w).app (X ⟨hn⟩)) (e.app (X ⟨hn⟩))
  have hcomm : Commute (dotOperator e θ (X ⟨hn⟩)) (dotOperator e θ' (X ⟨hn⟩)) := by
    have h := ((layerFunctors_isCompatible w hN).dot_comm (n := m + 2) a (a + 1) X)
    have hab := congrArg ModuleCat.Hom.hom
      (StepFunctors.dotAt_comp_bottom (F := layerFunctors w hN) B (m + 2) a (a + 1) X)
    have hba := congrArg ModuleCat.Hom.hom
      (StepFunctors.dotAt_comp_bottom (F := layerFunctors w hN) B (m + 2) (a + 1) a X)
    rw [h] at hab
    have hc : (layerFunctors w hN).dotEnd B X (B.length, a + 1) *
          (layerFunctors w hN).dotEnd B X (B.length, a) =
        (layerFunctors w hN).dotEnd B X (B.length, a) *
          (layerFunctors w hN).dotEnd B X (B.length, a + 1) := hab.trans hba.symm
    exact (sq_eq_sq_of_signs (M := H.obj (X ⟨hn⟩)) (hdot a) (hdot (a + 1))).1 hc
  have hZ₁ : ExchangesDots w hn hn (inDegreeZero hn.le 2 w (crossingSheaf 2 w hn.le i))
      (fun k : Fin (m + 2) => c a k) (fun k : Fin (m + 2) => c (a + 1) k) (X ⟨hn⟩) :=
    swap₁ ▸ exchangesDots_crossingSheaf hlift hn i (fun k => c a k) hA
  have hZ₂ : ExchangesDots w hn hn (inDegreeZero hn.le 2 w (crossingSheaf 2 w hn.le i))
      (fun k : Fin (m + 2) => c (a + 1) k) (fun k : Fin (m + 2) => c a k) (X ⟨hn⟩) :=
    swap₂ ▸ exchangesDots_crossingSheaf hlift hn i (fun k => c (a + 1) k) hA
  have key := dotOperator_sq_eq_of_eq w hm.le (θ := θ) (θ' := θ') i (A := X ⟨hn⟩) hZ₁ hZ₂
    (exchangesDots_diagonal w (hE.still hn i false (fun k => c a k) hA))
    (exchangesDots_diagonal w (hE.still hn i false (fun k => c (a + 1) k) hA))
    (DerivedCategory.singleFunctor ((chartDiagram hn.le 2 w).prod
      (chartDiagram hn.le 2 w)).Modules 0) rfl
    ((DerivedCategory.singleFunctor ((chartDiagram hn.le 2 w).prod
      (chartDiagram hn.le 2 w)).Modules 0).obj (diagonalSheaf hn.le 2 w)) rfl
    (kernelTransform w ((DerivedCategory.singleFunctor ((chartDiagram hn.le 2 w).prod
      (chartDiagram hn.le 2 w)).Modules 0).obj (diagonalSheaf hn.le 2 w))) rfl u hcap H e hcomm
  exact (sq_eq_sq_of_signs (M := H.obj (X ⟨hn⟩)) (hdot a) (hdot (a + 1))).2 key

end KernelCalculus.KhovanovStudies.KernelModels

end
