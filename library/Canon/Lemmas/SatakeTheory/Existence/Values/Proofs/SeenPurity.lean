import Canon.Lemmas.SatakeTheory.Existence.Duals.PureValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.ClopenCrystals

/-!
# Purity of joins of values on a clopen locus

Let the objects over a colour be crystals on a prestack in groupoids, and let a second one be a part
of it that is open and closed.  Then joins of values of a functor of one label are pure there, along
the crystals that vanish over a set of points, as soon as joins of units are, when joining a value
after a crystal is exact and keeps vanishing.

## Main results

* `SatakeTheory.IsExactFunctor.isShift`: exact functors keep shifts.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.isPure_hoPullback`: joins of values.
-/

universe u w v₁ u₁ v₂ u₂

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory FactorisationOperad MonoidalCategory
open DerivedGeometry.ClassicalPrestack (dmodPullback classicalPointAt)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section Crystals

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S O M : Set P.obj}

/-- Crystals isomorphic to crystals that vanish over a set do so. -/
theorem mem_zeroCrystals_of_iso {N N' : HoCrystals P} (e : N ≅ N')
    (h : N.as.as ∈ zeroCrystals P M) : N'.as.as ∈ zeroCrystals P M :=
  Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
    (forall_homologyVanishes_iff_of_hoObj_iso e y n).1 (homologyVanishes_of_mem_zeroCrystals h hy n)

/-- Pullbacks of crystals vanish where the crystals do. -/
theorem hoPullback_mem_zeroCrystals {N : HoCrystals P} (hN : N.as.as ∈ zeroCrystals P M) :
    ((hoPullback D).obj N).as.as ∈ zeroCrystals E (D.obj ⁻¹' M) :=
  Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
    (OneLabel.homologyVanishes_crystalPullback_iff D N y n).2
      (homologyVanishes_of_mem_zeroCrystals hN ((classicalPointAt_dgPointsMap D y).symm ▸ hy) n)

/-- Crystals supported in a locus vanish where their pullbacks to the points of the locus do. -/
theorem mem_zeroCrystals_union (hS : CutOut P S O) (hex : ∀ a ∈ S, a ∈ O ∨ ∃ b, D.obj b = a)
    (hM : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ M → b ∈ M) {N : HoCrystals P}
    (hN : N.as.as ∈ zeroCrystals P O)
    (hN' : ((hoPullback D).obj N).as.as ∈ zeroCrystals E (D.obj ⁻¹' M)) :
    N.as.as ∈ zeroCrystals P (O ∪ M) := by
  have hO {y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} (hy : classicalPointAt y ∈ O) (n : ℤ) :=
    homologyVanishes_of_mem_zeroCrystals hN hy n
  refine Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n => ?_
  rcases hy with hy | hy
  · exact hO hy n
  refine hS.homologyVanishes_of_subset (𝟙 P.deRham) N.as.as (Q := Kashiwara.deRhamSet P M)
    (fun a b g ha => hM (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints P))) ha)
    (fun z hz hzS => ?_) (fun z _ hzO => hO hzO) (y := y) hy n
  rcases hex _ hzS with h | ⟨b, hb⟩
  · exact hO h
  · obtain ⟨q, rfl, hq⟩ := exists_dgPoint_lift D z hb
    refine (OneLabel.homologyVanishes_crystalPullback_iff D N q · |>.1
      (homologyVanishes_of_mem_zeroCrystals hN' ?_ _))
    rw [hq, Set.mem_preimage, hb]
    exact hz

end Crystals

/-- An exact functor commutes with shifts on objects. -/
theorem IsExactFunctor.nonempty_natShiftIso {A B : Type*} [Category* A] [Category* B]
    [Limits.HasZeroObject A] [HasShift A ℤ] [Preadditive A]
    [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] [Limits.HasZeroObject B]
    [HasShift B ℤ] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
    {G : A ⥤ B} (hG : IsExactFunctor G) (n : ℕ) (X : A) :
    Nonempty (G.obj (X⟦(n : ℤ)⟧) ≅ (G.obj X)⟦(n : ℤ)⟧) := by
  induction n with
  | zero => exact ⟨G.mapIso ((shiftFunctorZero' A _ Nat.cast_zero).app X) ≪≫
      ((shiftFunctorZero' B _ Nat.cast_zero).app _).symm⟩
  | succ n ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := hG.nonempty_shiftIso (X⟦(n : ℤ)⟧)
    exact ⟨G.mapIso ((shiftFunctorAdd' A _ _ _ (Nat.cast_succ n).symm).app X) ≪≫ j ≪≫
      (shiftFunctor B (1 : ℤ)).mapIso i ≪≫
        ((shiftFunctorAdd' B _ _ _ (Nat.cast_succ n).symm).app _).symm⟩

/-- Exact functors keep shifts. -/
theorem IsExactFunctor.isShift {C D : SSet.{u}} {hC : IsStableCategory C} {hD : IsStableCategory D}
    {G : StableHomotopy hC ⥤ StableHomotopy hD} (hG : IsExactFunctor G) {n : ℕ}
    {x y : StableHomotopy hC} (h : IsShift C n x.as.as y.as.as) :
    IsShift D n (G.obj x).as.as (G.obj y).as.as := by
  let := suspensionHasShift hC
  let := suspensionHasShift hD
  obtain ⟨e⟩ := (isShift_iff (suspensionShiftIso hC) hC n x.as.as y.as.as).1 h
  obtain ⟨i⟩ := hG.nonempty_natShiftIso n x
  exact (isShift_iff (suspensionShiftIso hD) hD n _ _).2 ⟨i.symm ≪≫ G.mapIso e⟩

section Purity

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S O M : Set P.obj} (hD : CoversLocus D S)
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (D.map : (a ⟶ b) → _))
  (hex : ∀ a ∈ S, a ∈ O ∨ ∃ b, D.obj b = a) (hS : CutOut P S O) (hO : CutOut P O S)
  (hM : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ M → b ∈ M) {β : E.baseCenter} {γ : P.baseCenter}
  (hβ : ∀ a, D.map (β.1.app a) = γ.1.app (D.obj a))
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{w}} {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C Q} {hQ : HasTuples Q}
  {c : FactorisationColour.{w}} (hc : c.isHecke = true) {T : SSet.{u + 1}} {hT : IsStableCategory T}
  {ι : StableHomotopy hT ⥤ 𝒳} (hι : Q.IsFibreModel (single c) ι) {𝒬 : ObjectProperty 𝒳}
  {Θ : StableHomotopy hT ⥤ StableHomotopy (isStableCategory_qcoh P.deRham)} [Θ.IsEquivalence]
  (hΘ : IsExactFunctor Θ)

include hD hff hex hS hO hM hβ hc hι hΘ in
/-- **Joins of values are pure on a part that is open and closed** as soon as joins of units are. -/
theorem OneLabelFunctor.IsValueJoin.isPure_hoPullback [RightRigidCategory C] [LeftRigidCategory C]
    (h𝒬 : IsTupleClass Q 𝒬) (hF : ∀ V, 𝒬 (F.toFunctor.obj V)) (hu : F.KeepsUnitsIn 𝒬 hQ)
    (hu' : F.KeepsUnitsFirst hQ)
    (hι𝒬 : ∀ N, 𝒬 (ι.obj N) ↔ negatedCrystals (P.hoCentre γ) (Θ.obj N))
    (hmem : ∀ {N J : StableHomotopy hT} {V : C} {j : c.Label} {i : F.add hQ (ι.obj N) V ⟶ ι.obj J},
      Q.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i →
        (Θ.obj N).as.as ∈ zeroCrystals P (O ∪ M) → (Θ.obj J).as.as ∈ zeroCrystals P (O ∪ M))
    (hrel : ∀ (V : C) (j : c.Label), ∃ G : StableHomotopy hT ⥤ StableHomotopy hT,
      IsExactFunctor G ∧ ∀ {N J : StableHomotopy hT} (i : F.add hQ (ι.obj N) V ⟶ ι.obj J),
        Q.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i → Nonempty (J ≅ G.obj N))
    (h₀ : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : StableHomotopy hT},
      F.IsValueJoin (fun _ => 𝟙_ C) f (ι.obj J) →
        IsPure (negatedCrystalsOff (E.hoCentre β) (D.obj ⁻¹' M))
          (fun G G' => IsShift (QCoh E.deRham : SSet.{u + 1}) 2 G.as.as G'.as.as)
            ((hoPullback D).obj (Θ.obj J)))
    {p : ℕ} {V : Fin p → C} {f : steps p ⟶ single c} {J : StableHomotopy hT}
    (hJ : F.IsValueJoin V f (ι.obj J)) :
    IsPure (negatedCrystalsOff (E.hoCentre β) (D.obj ⁻¹' M))
      (fun G G' => IsShift (QCoh E.deRham : SSet.{u + 1}) 2 G.as.as G'.as.as)
        ((hoPullback D).obj (Θ.obj J)) := by
  have hst := isStableCategory_qcoh P.deRham
  have hstE := isStableCategory_qcoh E.deRham
  let Φ : StableHomotopy hst ⥤ StableHomotopy hstE := StableHomotopy.map _ _ (dmodPullback D)
  have hΦ : IsExactFunctor Φ :=
    StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_underlyingPullback_field _)
  let 𝒵 : ObjectProperty (StableHomotopy hT) := fun N => (Θ.obj N).as.as ∈ zeroCrystals P (O ∪ M)
  have := quasicategory_qcoh P.deRham
  have := quasicategory_qcoh E.deRham
  have hmono {N : HoCrystals P} {A A' : Set P.obj} (hA : A' ⊆ A) (h : N.as.as ∈ zeroCrystals P A) :
      N.as.as ∈ zeroCrystals P A' :=
    Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
      homologyVanishes_of_mem_zeroCrystals h (hA hy) n
  have h𝒵 {N : StableHomotopy hT} (h : 𝒵 N) : (Θ.obj N).as.as ∈ zeroCrystals P O :=
    hmono Set.subset_union_left h
  have : 𝒵.IsClosedUnderIsomorphisms := ⟨fun i h => mem_zeroCrystals_of_iso (Θ.mapIso i) h⟩
  have hin {N : StableHomotopy hT} (G : StableHomotopy hT) (hN : 𝒵 N) :
      Function.Bijective ((Θ ⋙ Φ).map : (N ⟶ G) → _) :=
    (hD.bijective_hoPullback_map hff hS (h𝒵 hN)).comp
      ((Functor.FullyFaithful.ofFullyFaithful Θ).map_bijective _ _)
  have hout {N : StableHomotopy hT} (G : StableHomotopy hT) (hN : 𝒵 N) :
      Function.Bijective ((Θ ⋙ Φ).map : (G ⟶ N) → _) :=
    (hD.bijective_hoPullback_map_of_clopen hff hS hO (h𝒵 hN) _).comp
      ((Functor.FullyFaithful.ofFullyFaithful Θ).map_bijective _ _)
  refine hJ.isPure_map (hP := hQ) hc hι (𝒵 := 𝒵) (R := fun N N' => IsShift T 2 N.as.as N'.as.as)
    (Θ ⋙ Φ) h𝒬 hF hu hu' hmem (fun {N N' J J' V j i i'} hi hi' h => ?_) (fun N hN hN𝒬 => ?_)
      (fun N' hN' => ?_) (fun {G G' H H'} hG hG' e e' => ?_) hin hout h₀
  · obtain ⟨G, hG, hG'⟩ := hrel V j
    obtain ⟨a⟩ := hG' i hi
    obtain ⟨b⟩ := hG' i' hi'
    exact (hG.isShift (n := 2) h).of_iso hT a.symm b.symm
  · exact ⟨negatedCrystals_hoPullback D hβ ((hι𝒬 N).1 hN𝒬),
      hoPullback_mem_zeroCrystals (hmono Set.subset_union_right hN)⟩
  · obtain ⟨N, hN, ⟨e⟩⟩ := hD.exists_hoPullback_iso hff hS N'
    let i := Θ.objObjPreimageIso N
    have hz : ((hoPullback D).obj N).as.as ∈ zeroCrystals E (D.obj ⁻¹' M) :=
      mem_zeroCrystals_of_iso e.symm hN'.2
    have hn : negatedCrystals (P.hoCentre γ) N := negatedCrystals_of_hoPullback D hβ
      (hD.bijective_hoPullback_map hff hS hN).1 ((negatedCrystals _).prop_of_iso e.symm hN'.1)
    exact ⟨Θ.objPreimage N, mem_zeroCrystals_of_iso i.symm (mem_zeroCrystals_union hS hex hM hN hz),
      (hι𝒬 _).2 ((negatedCrystals _).prop_of_iso i.symm hn), ⟨Φ.mapIso i ≪≫ e⟩⟩
  · refine ⟨fun h => ?_, fun h => ((hΘ.comp hΦ).isShift (n := 2) h).of_iso hstE e e'⟩
    obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift hT 2 G.as.as
    have hy' := (hy y).2 ⟨Iso.refl _⟩
    let G₂ : StableHomotopy hT := hoObj y
    have hG₂ : 𝒵 G₂ := Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun z hz n =>
      (valueVanishes_iff_evaluation P _ z n).1 ((valueVanishes_iff_of_isShift P _
        (hΘ.isShift (n := 2) (y := G₂) hy') z n).2 ((valueVanishes_iff_evaluation P _ z _).2
          (homologyVanishes_of_mem_zeroCrystals hG hz _)))
    obtain ⟨d⟩ := IsShift.nonempty_iso hstE e ((hΘ.comp hΦ).isShift (n := 2) (y := G₂) hy') h
    let d' : (Θ ⋙ Φ).obj G₂ ≅ (Θ ⋙ Φ).obj G' := d ≪≫ e'.symm
    obtain ⟨a, ha⟩ := (hin G' hG₂).2 d'.hom
    obtain ⟨b, hb⟩ := (hin G₂ hG').2 d'.inv
    have hab : a ≫ b = 𝟙 G₂ := (hin G₂ hG₂).1 (((Θ ⋙ Φ).map_comp a b).trans
      (Eq.trans (by rw [ha, hb, d'.hom_inv_id]) ((Θ ⋙ Φ).map_id G₂).symm))
    have hba : b ≫ a = 𝟙 G' := (hin G' hG').1 (((Θ ⋙ Φ).map_comp b a).trans
      (Eq.trans (by rw [ha, hb, d'.inv_hom_id]) ((Θ ⋙ Φ).map_id G').symm))
    exact hy'.of_iso hT (Iso.refl _) (⟨a, b, hab, hba⟩ : G₂ ≅ G')

end Purity

end SatakeTheory
