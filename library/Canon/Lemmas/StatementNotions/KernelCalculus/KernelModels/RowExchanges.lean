/-
The layers exchange the dots of related directions, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowMoves

/-!
# The layers exchange the dots of related directions

If the transforms of the kernels of caps, cups and resolved crossings exchange at bounded coherent
objects the dots of the directions that their lifts relate, then at models every layer exchanges
the dots of all related directions, so the dots next to a layer satisfy the relations of a state.
At a turn back the dots of directions supported on its pair vanish, its value being a value of the
cap.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.ExchangesDots`
* `KernelCalculus.KhovanovStudies.KernelModels.HasDotExchanges`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.layerFunctors_exchanges`
* `KernelCalculus.KhovanovStudies.KernelModels.layerFunctors_hasRelations`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry KernelCalculus.AlgebraicGeometry GradedRingDiagram
  Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer CautisKamnitzer.StateLayers

open ZeroObject

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The transform of `K` takes at `A` the dot of the direction `e` to that of `e'`. -/
def ExchangesDots {n m : ℕ} (hn : n < N) (hm : m < N)
    (K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules)
    (e : Fin n → ℂ) (e' : Fin m → ℂ) (A : DerivedCategory (chartDiagram hn.le 2 w).Modules) :
    Prop :=
  letI := wordOrder n
  (kernelTransform w K).map ((deformedTheta hn e 2 w).app A) ≫
      ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn.le 2 w)
        (chartDiagram hm.le 2 w)).app K).hom.app A =
    (deformedTheta hm e' 2 w).app ((kernelTransform w K).obj A)

variable (N) in
/-- The kernels of the layers exchange the dots at bounded coherent objects as their lifts relate
the directions. -/
structure HasDotExchanges : Prop where
  /-- A cap inserts two equal entries. -/
  cap {n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (i : Fin (n + 1)) (a : ℂ) (e : Fin n → ℂ) {A} :
    isBoundedCoherent _ A →
      ExchangesDots w hn hn₂ (capKernel w hn.le hn₂.le i) e (capInsert i a e) A
  /-- A cup deletes them. -/
  cup {n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (i : Fin (n + 1)) (a : ℂ) (e : Fin n → ℂ) {A} :
    isBoundedCoherent _ A →
      ExchangesDots w hn₂ hn (cupKernel w hn₂.le hn.le i) (capInsert i a e) e A
  /-- A vertical resolution keeps every direction. -/
  still {n : ℕ} (hn₂ : n + 2 < N) (i : Fin (n + 1)) (h : Bool) (e : Fin (n + 2) → ℂ) {A} :
    isBoundedCoherent _ A →
      ExchangesDots w hn₂ hn₂ (resolutionKernel w hn₂.le false h i) e e A
  /-- A turn back keeps the insertions. -/
  turn {n : ℕ} (hn₂ : n + 2 < N) (i : Fin (n + 1)) (h : Bool) (a : ℂ) (e : Fin n → ℂ) {A} :
    isBoundedCoherent _ A →
      ExchangesDots w hn₂ hn₂ (resolutionKernel w hn₂.le true h i)
        (capInsert i a e) (capInsert i a e) A

/-- An exchange passes from a functor to the one that it guards. -/
theorem map_comp_guardedFunctorCommIso {A B : Type*} [Category* A] [Category* B] [HasZeroObject B]
    [HasZeroMorphisms B] {S : A ⥤ A} {T : B ⥤ B} [T.PreservesZeroMorphisms] {p : Prop}
    [Decidable p] {F : p → A ⥤ B} (e : ∀ h, S ⋙ F h ≅ F h ⋙ T) (θ : 𝟭 B ⟶ T) {Y : A}
    (f : Y ⟶ S.obj Y) (hf : ∀ h, (F h).map f ≫ (e h).hom.app Y = θ.app ((F h).obj Y)) :
    (guardedFunctor p F).map f ≫ (guardedFunctorCommIso e).hom.app Y =
      θ.app ((guardedFunctor p F).obj Y) := by
  by_cases h : p
  · rw [guardedFunctorCommIso_eq e h]
    have hg := (guardedFunctorIso (F := F) h).hom.naturality f
    simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [← Category.assoc, ← Category.assoc, hg]
    simp only [Category.assoc]
    rw [← Category.assoc ((F h).map f), hf h]
    have hi := θ.naturality ((guardedFunctorIso (F := F) h).inv.app Y)
    simp only [Functor.id_map] at hi
    rw [← hi, ← Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
    exact Category.id_comp _
  · have hz : IsZero ((guardedFunctor p F).obj Y) := by
      rw [guardedFunctor, dif_neg h]
      exact isZero_zero B
    exact (T.map_isZero hz).eq_of_tgt _ _

/-- An exchange passes to an equal kernel. -/
theorem exchangesDots_of_eq {n m : ℕ} {hn : n < N} {hm : m < N}
    {K K' : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (h : K = K') {e : Fin n → ℂ} {e' : Fin m → ℂ}
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}
    (hE : ExchangesDots w hn hm K' e e' A) : ExchangesDots w hn hm K e e' A :=
  h ▸ hE

variable {w} (hN : 0 < N)

/-- An exchange at the components of an object is one of the transform between rows. -/
theorem rowTransform_exchanges {n m : ℕ} {K : ∀ (hn : n ≤ N) (hm : m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules}
    (Y : RowCategory w N n) (c c' : ℕ → ℂ)
    (h : ∀ (hn : n < N) (hm : m < N),
      ExchangesDots w hn hm (K hn.le hm.le) (fun k => c k) (fun k => c' k) (Y ⟨hn⟩)) :
    (rowTransform w N n m K).map ((rowTheta w N n c).app Y) ≫
        (rowTransformShiftIso K).hom.app Y =
      (rowTheta w N m c').app ((rowTransform w N n m K).obj Y) :=
  funext fun h' => map_comp_guardedFunctorCommIso (S := rowShift w N n)
    (T := rowDotShift w N m h') _ (directionTheta h'.down 2 w c')
    ((rowTheta w N n c).app Y) fun hn => h hn h'.down

/-- The value of a turn back is that of a cap. -/
theorem nonempty_turnKernel_iso_cap {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))
    (h : Bool) {A : DerivedCategory (chartDiagram hn₂ 2 w).Modules}
    (hA : isBoundedCoherent _ A) :
    ∃ Z, isBoundedCoherent _ Z ∧ Nonempty ((kernelTransform w
      (resolutionKernel w hn₂ true h i)).obj A ≅
      (capTransform w hn hn₂ i).obj Z) := by
  let _ := wordOrder n
  let _ := wordOrder (n + 2)
  have hU : isBoundedCoherent _ ((cupTransform w hn₂ hn i).obj A) :=
    isBoundedCoherent_fourierMukai hn₂ 2 w (isPolynomialLocalization_chartDiagram hn 2 w)
      (isBoundedCoherent_cupKernel w hn₂ hn i) hA
  let S := inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i)
  let k : resolutionKernel w hn₂ true false i ≅ (GradedRingDiagram.shiftTwist _ 0 1).obj S :=
    ((crossingProduct hn₂ 2 w).derivedTwist 1).mapIso ((shiftFunctorZero _ ℤ).app S).symm
  cases h
  · obtain ⟨e⟩ := nonempty_turnTransform_obj w hn hn₂ i (s := 0) (t := 1) (u := 0) (by omega) A
    obtain ⟨g⟩ := nonempty_capTransform_shiftTwist w hn hn₂ i 0 0 ((cupTransform w hn₂ hn i).obj A)
    exact ⟨_, isBoundedCoherent_shiftTwist w hU 0 0,
      ⟨((fourierMukai _ _).mapIso k).app A ≪≫ e ≪≫ g.symm⟩⟩
  · obtain ⟨e⟩ := nonempty_turnTransform_obj w hn hn₂ i (s := 1) (t := 0) (u := -1) (by omega) A
    obtain ⟨g⟩ := nonempty_capTransform_shiftTwist w hn hn₂ i 1 (-1)
      ((cupTransform w hn₂ hn i).obj A)
    let k' : resolutionKernel w hn₂ true true i ≅ (GradedRingDiagram.shiftTwist _ 1 0).obj S :=
      (GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso k ≪≫
        (shiftTwistAddIso _ (show (0 : ℤ) + 1 = 1 by omega)
          (show (1 : ℤ) + -1 = 0 by omega)).app S
    exact ⟨_, isBoundedCoherent_shiftTwist w hU 1 (-1),
      ⟨((fourierMukai _ _).mapIso k').app A ≪≫ e ≪≫ g.symm⟩⟩

/-- **Every layer exchanges the dots of related directions at models.** -/
theorem layerFunctors_exchanges (hE : HasDotExchanges w N) :
    Exchanges (layerFunctors w hN) (pointBase w hN) (rowTheta w N) := by
  intro s B k Y c c' hpath hY hrel
  refine rowTransform_exchanges Y c c' fun hn hm => ?_
  have hA := isBoundedCoherent_of_isModel w hN hY hn
  let _ := wordOrder k
  obtain ⟨_ | _, i⟩ | ⟨⟨_ | _, h⟩, i⟩ := s
  · have hi : i ≤ k := hpath.1.1
    exact exchangesDots_of_eq w (m := k + 2)
      (layerKernel_cap w hi hn.le (show k + 2 < N from hm).le)
      (exchange_cap hn hi (fun a e => hE.cap hn hm ⟨i, Nat.lt_succ_of_le hi⟩ a e hA) hrel)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by have : i + 2 ≤ k := hpath.1.1; omega⟩
    have hi : i ≤ n := by have : i + 2 ≤ n + 2 := hpath.1.1; omega
    have hn' : n < N := by omega
    exact exchangesDots_of_eq w (m := n) (hm := hn') (layerKernel_cup w hi hn.le hn'.le)
      (exchange_cup hn' hi (fun a e => hE.cup hn' hn ⟨i, Nat.lt_succ_of_le hi⟩ a e hA) hrel)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by have : i + 2 ≤ k := hpath.1; omega⟩
    have hi : i ≤ n := by have : i + 2 ≤ n + 2 := hpath.1; omega
    exact exchangesDots_of_eq w (m := n + 2) (hm := hn) (layerKernel_resolution w false h hi hn.le)
      (exchange_vertical hn
        (fun e => hE.still hn ⟨i, Nat.lt_succ_of_le hi⟩ h e hA) hrel)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by have : i + 2 ≤ k := hpath.1; omega⟩
    have hi : i ≤ n := by have : i + 2 ≤ n + 2 := hpath.1; omega
    have hn' : n < N := by omega
    refine exchangesDots_of_eq w (m := n + 2) (hm := hn)
      (layerKernel_resolution w true h hi hn.le) ?_
    refine exchange_turn_capInsert hi
      (fun a e => hE.turn hn ⟨i, Nat.lt_succ_of_le hi⟩ h a e hA) (fun e he hoff => ?_) hrel
    let _ := wordOrder n
    obtain ⟨Z, hZ, ⟨g⟩⟩ := nonempty_turnKernel_iso_cap (w := w) hn'.le hn.le
      ⟨i, Nat.lt_succ_of_le hi⟩ h hA
    exact directionTheta_app_eq_zero hn' hi
      (fun a e => hE.cap hn' hn ⟨i, Nat.lt_succ_of_le hi⟩ a e hZ) g he hoff

/-- **The relations of the dots next to a layer at models.** -/
theorem layerFunctors_hasRelations (hE : HasDotExchanges w N) :
    HasRelations (layerFunctors w hN) (pointBase w hN) :=
  hasRelations_of_exchanges (fun s n => layerStepFunctor_additive w s n) (fun _ _ _ => rfl)
    (layerFunctors_exchanges hN hE)

end KernelCalculus.KhovanovStudies.KernelModels

end
