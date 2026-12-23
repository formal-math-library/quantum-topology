/-
Families of objects over families of objects are families of objects.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Lemmas.StratifiedFactorization.UnderlyingMember

/-!
# The colours of the operad over a `B`-manifold

Lifting the members of a family along `g ≫ f` is lifting them along `f` and then along `g`.  So the
operad `Mfld(B)_{/X}`, whose simplices are families of `B`-manifolds with lifts of their members to
the slice over `X`, consists of the families of objects of that slice, and its colours are the
objects of the slice.

## Main definitions and results

* `BManifold.flattenIso`: families over families are families.
* `BManifold.mfldOverIso`: `Mfld(B)_{/X}` consists of the families of objects of the slice over `X`.
* `BManifold.colourIso`: its underlying `∞`-category is that slice, and `BManifold.colourIso_comp`
  says that it has the same map to `Mfld(B)`.
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace BManifold

/-! ### Families over families -/

section Nested

variable {O M C E F : SSet.{1}} {π : M ⟶ O} {mem : M ⟶ C} {f : E ⟶ C} {g : F ⟶ E}
  {n k l : SimplexCategoryᵒᵖ}

/-- The lift over a marked family depends on the family and the mark alone. -/
theorem Members.lift_eq (x : Members (marked.forget π mem f) (marked.member π mem f) g n)
    {θ : n ⟶ k} {z z' : (marked π mem f).obj k} (h₁ : z.1.1 = z'.1.1) (h₂ : z.1.2 = z'.1.2)
    (h : (marked.forget π mem f).app k z = (alongMembers π mem f).map θ x.base)
    (h' : (marked.forget π mem f).app k z' = (alongMembers π mem f).map θ x.base) :
    x.lift θ z h = x.lift θ z' h' := by
  obtain rfl : z = z' := Subtype.ext (Prod.ext h₁ h₂)
  rfl

/-- Restriction twice is restriction along the composite. -/
theorem Members.restrict_restrict (x : Members π mem f n) (θ : n ⟶ k) (η : k ⟶ l) :
    (x.restrict θ).restrict η = x.restrict (θ ≫ η) :=
  (ConcreteCategory.congr_hom ((alongMembers π mem f).map_comp θ η) x).symm

/-- Objects of `F` over a family of objects of `E` are a family of objects of `F`. -/
def Members.flatten (x : Members (marked.forget π mem f) (marked.member π mem f) g n) :
    Members π mem (g ≫ f) n :=
  ⟨x.base.base, fun _ θ m h => x.lift θ ⟨(x.base.restrict θ, m), h⟩ rfl,
    fun _ _ θ η m h h' => by
      have e := x.base.restrict_restrict θ η
      exact (x.lift_eq (z := ⟨(x.base.restrict (θ ≫ η), M.map η m), h'⟩)
        (z' := (marked π mem f).map η ⟨(x.base.restrict θ, m), h⟩) e.symm rfl rfl e).trans
        (x.natural θ η ⟨(x.base.restrict θ, m), h⟩ rfl e),
    fun k θ m h => (congrArg (f.app k) (x.over θ ⟨(x.base.restrict θ, m), h⟩ rfl)).trans
      ((x.base.restrict θ).over (𝟙 k) m (h.trans (x.base.restrict θ).map_id_base.symm))⟩

/-- The family of objects of `E` below a family of objects of `F`. -/
def Members.push (y : Members π mem (g ≫ f) n) : Members π mem f n :=
  ⟨y.base, fun k θ m h => g.app k (y.lift θ m h), fun _ l θ η m h h' =>
    (congrArg (g.app l) (y.natural θ η m h h')).trans (NatTrans.naturality_apply g η _),
    fun _ θ m h => y.over θ m h⟩

/-- A family of objects of `F` lies over a family of objects of `E`. -/
def Members.unflatten (y : Members π mem (g ≫ f) n) :
    Members (marked.forget π mem f) (marked.member π mem f) g n :=
  ⟨y.push, fun _ θ z h => y.lift θ z.1.2 (z.2.trans (congrArg Members.base h)),
    fun _ _ θ η z _ _ => y.natural θ η z.1.2 _ _, fun k θ z h => by
      obtain ⟨⟨a, m⟩, hm⟩ := z
      obtain rfl : a = y.push.restrict θ := h
      exact congrArg (g.app k) (y.lift_congr (Category.comp_id θ).symm _ _ _)⟩

theorem Members.push_flatten (x : Members (marked.forget π mem f) (marked.member π mem f) g n) :
    x.flatten.push = x.base :=
  Members.ext' rfl fun _ θ m h _ => (x.over θ ⟨(x.base.restrict θ, m), h⟩ rfl).trans
    (x.base.lift_congr (Category.comp_id θ) _ _ _)

variable (π mem f g)

/-- **Families over families** are families. -/
def flattenIso :
    alongMembers (marked.forget π mem f) (marked.member π mem f) g ≅
      alongMembers π mem (g ≫ f) :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := Members.flatten
      invFun := Members.unflatten
      left_inv := fun x => Members.ext' x.push_flatten fun k θ z _ h =>
        x.lift_eq (z := ⟨(x.base.restrict θ, z.1.2), _⟩) h.symm rfl rfl h
      right_inv := fun _ => rfl }) fun {n l} η => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Members.ext' (x := (x.restrict η).flatten) (y := x.flatten.restrict η) rfl
      fun _ θ m _ _ => ?_
    exact x.lift_eq (z := ⟨((x.base.restrict η).restrict θ, m), _⟩)
      (z' := ⟨(x.base.restrict (η ≫ θ), m), _⟩) (x.base.restrict_restrict η θ) rfl _ rfl

end Nested

/-! ### The operad over a `B`-manifold -/

variable {B : CategoryOfBasics} (X : BManifold B)

/-- The map from the slice over `X` to all `B`-manifolds. -/
def sliceToOn : altSliceOver (Y := Δ[0]) (W := mfld B) (SSet.const X) ⟶ mfldOn B ⊤ :=
  Subcomplex.lift (sliceForget X) (by
    rintro n _ ⟨x, rfl⟩ v
    trivial)

/-- The colours of `Mfld(B)_{/X}` as objects over all `B`-manifolds. -/
def mfldOverOnIso : MfldOver X ≅ alongMembers
    (marked.forget snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B ⊤))
    (marked.member snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B ⊤)) (sliceToOn X) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, fun _ θ m h => Subtype.ext (x.over θ m h)⟩
      invFun := fun x => ⟨x.1, x.2.1, x.2.2.1, fun _ θ m h => congrArg Subtype.val (x.over θ m h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fun _ => rfl)

/-- `Mfld(B)_{/X}` consists of the families of objects of the slice over `X`. -/
def mfldOverIso : MfldOver X ≅ alongMembers snglrMarkedNerve.forget snglrMarkedNerve.member
    (sliceToOn X ≫ forgetOn B ⊤) :=
  mfldOverOnIso X ≪≫
    flattenIso snglrMarkedNerve.forget snglrMarkedNerve.member (forgetOn B ⊤) (sliceToOn X)

/-- A part of a simplicial set, taken along an isomorphism. -/
def preimageIso {K L : SSet.{1}} (e : K ≅ L) (A : L.Subcomplex) :
    (A.preimage e.hom : SSet.{1}) ≅ A :=
  NatIso.ofComponents (fun n => Equiv.toIso ((e.app n).toEquiv.subtypeEquiv fun _ => Iff.rfl))
    fun η => ConcreteCategory.hom_ext _ _ fun x =>
      Subtype.ext (NatTrans.naturality_apply e.hom η x.1)

instance isIso_theMember {E : SSet.{1}} (f : E ⟶ snglrNerve) : IsIso (theMember f) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun n => (isIso_iff_bijective _).2 ⟨theMember_injective f n, exists_theMember_eq f⟩

/-- The colours of `Mfld(B)_{/X}` are the objects of the slice over `X`. -/
def colourIso : (underlying (MfldOver.proj X) : SSet.{1}) ≅
    altSliceOver (Y := Δ[0]) (W := mfld B) (SSet.const X) :=
  preimageIso (mfldOverIso X) (fibre (familyProj (sliceToOn X ≫ forgetOn B ⊤)) (NFin.pt 1)) ≪≫
    asIso (theMember (sliceToOn X ≫ forgetOn B ⊤))

/-- The manifold of a colour is the member of its family. -/
theorem colourIso_apply {n : SimplexCategoryᵒᵖ}
    (x : (underlying (MfldOver.proj X) : SSet.{1}).obj n) :
    (sliceToOn X).app n ((colourIso X).hom.app n x) =
      (theMember (forgetOn B ⊤)).app n ⟨(MfldOver.toMfld X).app n x.1, x.2⟩ := by
  let m := markAt (isOverPt_base (forgetOn B ⊤) x.2) 0
  have hm : snglrMarkedNerve.forget.app n m = snglrTensorNerve.map (𝟙 n) x.1.base.base :=
    (forget_markAt _ _).trans x.1.base.map_id_base.symm
  exact Subtype.ext ((x.1.over (𝟙 n) ⟨(x.1.base.restrict (𝟙 n), m), hm⟩ rfl).trans
    (congrArg Subtype.val (x.1.base.lift_congr (Category.comp_id (𝟙 n)) m _ hm)))

/-- The map of the colours to `B`-manifolds is the projection of the slice. -/
theorem colourIso_comp : (colourIso X).hom ≫ sliceToOn X =
    (underlying (mfldTensor.proj B ⊤)).fromPreimage (MfldOver.toMfld X) ≫
      theMember (forgetOn B ⊤) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ (colourIso_apply X)

end BManifold

end
