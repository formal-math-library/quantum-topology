import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.Proofs.PointPerfect
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PerfectBaseChange
import Canon.Lemmas.MainEquivalence.Isogeny.SectionValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedPush

/-!
# Maps to the sheaf at a point, over a covering

Let `R : M ⟶ L` be a map of perfect stacks and `b : T ⟶ L` another.  Let the values of a functor
`e` at direct images from `T`, and those of `e'` at direct images from `M ×_L T`, depend on sections
alone, and let all functions on `M ×_L T` come from `T`.  Then the maps from the unit to the sheaf
at a point of `T` are told apart at one point of `M` over it.

## Main result

* `SatakeTheory.MainEquivalence.comp_app_eq_of_fibreProduct`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.Prestack SatakeTheory.CoarseFunctor
  LanglandsSpectral Opposite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps to the sheaf at a point are told apart at one point over it.**  The base of the square is
`L`, and `L₀` has the same sheaves. -/
theorem comp_app_eq_of_fibreProduct {L₀ L M T : Prestack k} {R : M ⟶ L₀} {E : L₀ ⟶ L}
    [(inverseImage E).IsEquivalence] {b : T ⟶ L}
    (hM : IsPerfectArtinStack M) (hT : IsPerfectArtinStack T) (hL : IsPerfectArtinStack L)
    {b₁} (adjb : inverseImage b ⊣ b₁) {f₁} (adjf : inverseImage (fibreProduct.fst (R ≫ E) b) ⊣ f₁)
    {Γ} (adj : inverseImage (toPoint T) ⊣ Γ)
    {Γ'} (adj' : inverseImage (toPoint (fibreProduct (R ≫ E) b)) ⊣ Γ')
    {p : point k ⟶ M} {p' : point k ⟶ T} (hp : p ≫ R ≫ E = p' ≫ b)
    {O : StableHomotopy (isStableCategory_qcoh (point k))}
    (hS : ∀ K, Function.Surjective fun x : (inverseImage (toPoint T)).obj K ⟶
      (inverseImage (toPoint T)).obj O => (inverseImage (fibreProduct.snd (R ≫ E) b)).map x)
    {C C' : Type*} [Category* C] [Category* C']
    {e : StableHomotopy (isStableCategory_qcoh L₀) ⥤ C}
    {e' : StableHomotopy (isStableCategory_qcoh M) ⥤ C'} {f₂ : C' ⥤ C}
    (s : e ⟶ inverseImage R ⋙ e' ⋙ f₂) (hs : ∀ E, f₂.IsUniversalArrowTo (s.app E))
    {A : StableHomotopy (isStableCategory_qcoh L₀)} {Φ Φ'}
    (α : (b₁ ⋙ inverseImage E) ⋙ e ⋙ coyoneda.obj (op (e.obj A)) ≅ Γ ⋙ Φ)
    (α' : f₁ ⋙ e' ⋙ coyoneda.obj (op (e'.obj ((inverseImage R).obj A))) ≅ Γ' ⋙ Φ')
    {W : StableHomotopy (isStableCategory_qcoh M)} {w : (inverseImage p).obj W ⟶ O}
    (hW : ∀ V, Function.Bijective fun φ : V ⟶ W => (inverseImage p).map φ ≫ w)
    {N : StableHomotopy (isStableCategory_qcoh L₀)} {v : (inverseImage R).obj N ⟶ W}
    (hN : ∀ V, Function.Bijective fun φ : V ⟶ N => (inverseImage R).map φ ≫ v)
    {x x' : e.obj A ⟶ e.obj N}
    (hx : x ≫ s.app N ≫ f₂.map (e'.map v) = x' ≫ s.app N ≫ f₂.map (e'.map v)) :
    x ≫ s.app N = x' ≫ s.app N := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hpt : IsPerfectArtinStack (point k) := isPerfectArtinStack_pointPrestack k
  have hid (X : Prestack k) : IsAffineMorphism (Hom.points (𝟙 X)) :=
    isAffineMorphism_of_isEquivalence (InfinityCat.isEquivalence_of_isIso (𝟙 _))
  let j : point k ⟶ fibreProduct (R ≫ E) b := fibreProduct.lift _ _ hp
  obtain ⟨J₁, ⟨adjJ⟩, -⟩ := exists_push_of_isAffineMorphism (hid (point k)) hpt
    (fibreProduct.isPerfectArtinStack hm (R ≫ E) b hM hT hL) j
  obtain ⟨J₂, ⟨adjJ₂⟩, -⟩ := exists_push_of_isAffineMorphism (hid (point k)) hpt hT p'
  obtain ⟨θ, hθ⟩ : ∃ θ : inverseImage b ⋙ inverseImage (fibreProduct.snd (R ≫ E) b) ≅
      inverseImage (R ≫ E) ⋙ inverseImage (fibreProduct.fst (R ≫ E) b), ∀ V, KeepsCounits θ V :=
    exists_keepsCounits_fibreProduct b (R ≫ E) hT hL
  have hE : inverseImage E ⋙ inverseImage R = inverseImage (R ≫ E) :=
    (sheafPullback_comp _ _).symm
  have hj : inverseImage (fibreProduct.snd (R ≫ E) b) ⋙ inverseImage j = inverseImage p' :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (fibreProduct.lift_snd _ _ hp))
  have hj' : inverseImage (toPoint T) ⋙ inverseImage p' = 𝟭 _ :=
    (sheafPullback_comp _ _).symm.trans
      ((congrArg sheafPullback (toPoint_ext _ _)).trans (sheafPullback_id _))
  have hp' : inverseImage (fibreProduct.fst (R ≫ E) b) ⋙ inverseImage j = inverseImage p :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (fibreProduct.lift_fst _ _ hp))
  have hq : inverseImage (toPoint T) ⋙ inverseImage (fibreProduct.snd (R ≫ E) b) =
      inverseImage (toPoint _) :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (toPoint_ext _ _))
  obtain ⟨θ', hθ'⟩ := exists_keepsCounits_inv (eqToIso hE) adjb hθ
  exact comp_app_eq_of_square ((inverseImage E).asEquivalence.symm.toAdjunction.comp adjb) adjf hθ'
    adj (adj'.ofNatIsoLeft (eqToIso hq.symm)) adjJ (adjJ₂.ofNatIsoLeft (eqToIso hj.symm))
    (eqToIso hp') (Functor.isoWhiskerLeft _ (eqToIso hj) ≪≫ eqToIso hj') hS s hs α α' hW hN hx

end SatakeTheory.MainEquivalence
