import Canon.Lemmas.HigherCat.CoherentUnion
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.LoopedTransformations
import Canon.TangleGeneral.Assembly.Proofs.CoherentSubfunctor

/-!
# Transformations out of the looped part of a cell

Only the values at the multi-indices that are trivial in one of the first two directions matter for
the transformations out of the looped part of a cell.

## Main result

* `Supplements.isWeakEquivalence_postcomp_looped`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion Checks.FunctorSpace
open CobordismSingularities (UnitPart)
open TangleGeneral.Coherent (part)

noncomputable section

namespace HigherCat

/-- A map is a weak equivalence if a weak equivalence factors it up to weak equivalences. -/
theorem IsWeakEquivalence.of_factors {X M Z X' M' Z' : SSet.{u}} {r : X ⟶ M} {s : M ⟶ Z}
    {r' : X' ⟶ M'} {s' : M' ⟶ Z'} {a : X ⟶ X'} {m : M ⟶ M'} {c : Z ⟶ Z'}
    (hm : IsWeakEquivalence m) (h : IsWeakEquivalence (r ≫ s)) (h' : IsWeakEquivalence (r' ≫ s'))
    (w : a ≫ r' = r ≫ m) (w' : m ≫ s' = s ≫ c) : IsWeakEquivalence a := by
  intro W _
  have e₁ := h W
  have e₂ := h' W
  have k := congrFun (congrArg (HomotopyClass.precomp · W) w)
  have k' := congrFun (congrArg (HomotopyClass.precomp · W) w')
  simp only [HomotopyClass.precomp_comp, Function.comp_apply] at e₁ e₂ k k'
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := e₂.2 x
    obtain ⟨y, rfl⟩ := e₂.2 y
    refine congrArg (HomotopyClass.precomp r' W) ((hm W).1 ?_)
    rw [k', k', e₁.1 (a₁ := HomotopyClass.precomp c W x) (a₂ := HomotopyClass.precomp c W y) ?_]
    simpa only [Function.comp_apply, k, k'] using hxy
  · obtain ⟨x, rfl⟩ := e₁.2 x
    obtain ⟨y, hy⟩ := (hm W).2 (HomotopyClass.precomp s W x)
    exact ⟨HomotopyClass.precomp r' W y, (k y).trans (congrArg (HomotopyClass.precomp r W) hy)⟩

end HigherCat

namespace Supplements

section Transformations

variable {K : Type} [SmallCategory K] {F G G' : K ⥤ SSet.{u}}

/-- Let a functor `R` of shapes map to the identity.  If `F` takes these maps to weak equivalences
and `p` is a weak equivalence at the values of `R`, then composition with `p` is a weak equivalence
of the coherent transformations out of `F`. -/
theorem isWeakEquivalence_postcomp_of_natTrans (hG : ∀ k, SSet.KanComplex (G.obj k))
    (hG' : ∀ k, SSet.KanComplex (G'.obj k)) (p : G ⟶ G') {R : K ⥤ K} (τ : R ⟶ 𝟭 K)
    (hF : ∀ k, IsWeakEquivalence (F.map (τ.app k)))
    (h : ∀ k, IsWeakEquivalence (p.app (R.obj k))) :
    IsWeakEquivalence (coherentNat.postcomp F p) := by
  have e (H : K ⥤ SSet.{u}) (hH : ∀ k, SSet.KanComplex (H.obj k)) :
      IsWeakEquivalence (coherentNat.reindex R F H ≫
        coherentNat.postcomp (R ⋙ F) (Functor.whiskerRight τ H)) :=
    have h₂ : IsWeakEquivalence (coherentNat.precomp (Functor.whiskerRight τ F) H) :=
      HigherFusion.coherentNat.isWeakEquivalence_precomp _ hF hH
    h₂.of_homotopyClass_eq (Bridge.homotopyClass_reindex τ F H).symm
  have hm : IsWeakEquivalence (coherentNat.postcomp (R ⋙ F) (Functor.whiskerLeft R p)) :=
    coherentNat.isWeakEquivalence_postcomp (R ⋙ F) (Functor.whiskerLeft R p) h (fun _ => hG _)
      fun _ => hG' _
  exact hm.of_factors (e G hG) (e G' hG') (coherentNat.postcomp_reindex R F p)
    (c := coherentNat.postcomp (R ⋙ F) (Functor.whiskerLeft (𝟭 K) p)) (by
      rw [← coherentNat.postcomp_comp, ← coherentNat.postcomp_comp]
      exact congrArg (coherentNat.postcomp (R ⋙ F)) (NatTrans.ext (funext fun k =>
        (p.naturality _).symm)))

end Transformations

section Looped

variable {c : Fin 3 → SimplexCategory}

/-- The maps to a multi-index that are constant in the direction `i`. -/
def constantAlong (c : Fin 3 → SimplexCategory) (i : Fin 3) :
    Subfunctor (yoneda.obj c ⋙ uliftFunctor.{u}) where
  obj _ := {φ | ∃ a, ∀ x, (φ.down i).toOrderHom x = a}
  map θ _ h := ⟨h.choose, fun x => h.choose_spec ((θ.unop i).toOrderHom x)⟩

variable {E D : NUpleSimplicialSpace.{u} 3} (hE : ∀ k, SSet.KanComplex (E.obj k))
  (hD : ∀ k, SSet.KanComplex (D.obj k)) (p : E ⟶ D)

include hE hD

/-- Let `τ j` be split epimorphisms to functors `r j`, invertible unless the maps in a part of a
cell are constant in the direction `j`.  If `p` is a weak equivalence at the values of the `r j`,
then it is one of the transformations out of this part. -/
theorem isWeakEquivalence_postcomp_part {r : Fin 3 → SimplexCategory ⥤ SimplexCategory}
    (τ : ∀ j, 𝟭 _ ⟶ r j) [∀ j a, IsSplitEpi ((τ j).app a)]
    {A : Subfunctor (yoneda.obj c ⋙ uliftFunctor.{u})}
    (hA : ∀ j, (∀ a, IsIso ((τ j).app a)) ∨ A ≤ constantAlong c j)
    (h : ∀ k, IsWeakEquivalence (p.app (op ((Functor.pi r).obj k)))) :
    IsWeakEquivalence (coherentNat.postcomp (part A) p) := by
  let t : (Functor.pi r).op ⟶ 𝟭 _ := NatTrans.op (NatTrans.pi τ)
  let s (k : Fin 3 → SimplexCategory) : (Functor.pi r).obj k ⟶ k :=
    fun j => (section_ ((τ j).app (k j)) :)
  refine isWeakEquivalence_postcomp_of_natTrans hE hD p t (fun k => ?_) fun k => h k.unop
  have : IsIso (A.toFunctor.map (t.app k)) := (isIso_iff_bijective _).2
    ⟨fun ψ ψ' e => Subtype.ext (ULift.ext _ _ (funext fun j =>
      (cancel_epi ((τ j).app (k.unop j))).1 (congrFun (congrArg (fun φ => φ.1.down) e) j))),
      fun φ => ⟨⟨⟨s k.unop ≫ φ.1.down⟩, A.map (s k.unop).op φ.2⟩,
        Subtype.ext (ULift.ext _ _ (funext fun j => ?_))⟩⟩
  · exact isWeakEquivalence_of_isIso (discrete.map (A.toFunctor.map (t.app k)))
  · change (τ j).app (k.unop j) ≫ (section_ ((τ j).app (k.unop j)) :) ≫ φ.1.down j = φ.1.down j
    obtain hj | hj := hA j
    · have := hj (k.unop j)
      rw [← Category.assoc, (cancel_mono ((τ j).app (k.unop j))).1 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsSplitEpi.id _)).trans ((Category.comp_id _).trans
          (Category.id_comp _).symm))), Category.id_comp]
    · obtain ⟨a, ha⟩ := hj _ φ.2
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
        (ha _).trans (ha x).symm))

variable (h : ∀ k : Fin 3 → SimplexCategory, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ →
  IsWeakEquivalence (p.app (op k)))

include h

/-- A map that is a weak equivalence where one of the first two directions is trivial is one of the
transformations out of the looped part of a cell. -/
theorem isWeakEquivalence_postcomp_looped (c : Fin 3 → SimplexCategory) :
    IsWeakEquivalence (coherentNat.postcomp ((loopedCell ⋙ discreteCells).obj c) p) := by
  have s₀ (a) : IsSplitEpi (toTrivialEntry.app a) :=
    ⟨⟨⟨SimplexCategory.const ⦋0⦌ a 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩⟩⟩
  have s₁ (a : SimplexCategory) : IsSplitEpi (𝟙 a) := inferInstance
  have i₁ (a : SimplexCategory) : IsIso (𝟙 a) := inferInstance
  have h₀ {A : Subfunctor (yoneda.obj c ⋙ uliftFunctor.{u})} (hA : A ≤ constantAlong c 0) :
      IsWeakEquivalence (coherentNat.postcomp (part A) p) :=
    have : ∀ j a, IsSplitEpi ((toFirstFrozen j).app a) := Fin.cases s₀ fun _ => s₁
    isWeakEquivalence_postcomp_part hE hD p toFirstFrozen (Fin.cases (.inr hA) fun _ => .inl i₁)
      fun k => h _ (.inl rfl)
  have h₁ : IsWeakEquivalence (coherentNat.postcomp (part (constantAlong c 1)) p) :=
    have : ∀ j a, IsSplitEpi ((toSecondFrozen j).app a) := Fin.cases s₁ (Fin.cases s₀ fun _ => s₁)
    isWeakEquivalence_postcomp_part hE hD p toSecondFrozen
      (Fin.cases (.inl i₁) (Fin.cases (.inr le_rfl) fun _ => .inl i₁)) fun k => h _ (.inr rfl)
  have hU : IsWeakEquivalence
      (coherentNat.postcomp (part (constantAlong c 0 ⊔ constantAlong c 1)) p) :=
    (coherentNat.isHomotopyPullback_res_sup hE _ _).isWeakEquivalence_of_map
      (coherentNat.isHomotopyPullback_res_sup hD _ _) (h₀ le_rfl) h₁ (h₀ inf_le_left)
      (coherentNat.precomp_postcomp _ p) (coherentNat.precomp_postcomp _ p)
      (coherentNat.precomp_postcomp _ p) (coherentNat.precomp_postcomp _ p)
  have hmem (k) (φ : k ⟶ c) : (UnitPart.looped 2 c).Mem φ ↔
      ULift.up φ ∈ (constantAlong.{u} c 0 ⊔ constantAlong c 1).obj (op k) :=
    ⟨fun ⟨i, hi, h⟩ => ((by decide : ∀ i : Fin 3, i.val < 2 → i = 0 ∨ i = 1) i hi).elim
        (fun e => .inl (e ▸ h)) fun e => .inr (e ▸ h),
      fun hφ => hφ.elim (fun h => ⟨0, by decide, h⟩) fun h => ⟨1, by decide, h⟩⟩
  let ε : loopedCell.obj c ⋙ uliftFunctor.{u} ≅
      (constantAlong c 0 ⊔ constantAlong c 1).toFunctor :=
    NatIso.ofComponents (fun k =>
      { hom := ↾fun φ => ⟨⟨φ.down.1⟩, (hmem k.unop φ.down.1).1 φ.down.2⟩
        inv := ↾fun φ => ⟨⟨φ.1.down, (hmem k.unop φ.1.down).2 φ.2⟩⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) fun _ => rfl
  have hε (F : NUpleSimplicialSpace.{u} 3) :=
    isWeakEquivalence_of_isIso (coherentNat.precomp (Functor.isoWhiskerRight ε discrete).hom F)
  exact (hε E).of_comp_left ((congrArg IsWeakEquivalence
    (coherentNat.precomp_postcomp (Functor.isoWhiskerRight ε discrete).hom p)).mpr
      (hU.comp (hε D)))

end Looped

end Supplements

end
