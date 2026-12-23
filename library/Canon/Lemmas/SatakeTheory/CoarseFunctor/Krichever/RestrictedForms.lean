import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.MovedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionCoefficients

/-!
# Values of restricted forms

Let `T` be a space of parameters, and consider a form on the product of a bundle with the pullback
of an object `A` over a space.  Maps to the restriction of `A` to a chart give forms over the chart.
Their values at a point of the chart are those of the form, on the images of the vectors.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.restrictForm`: the form of a map over a chart, with
  `SatakeTheory.CoarseFunctor.vectorMul_restrictForm`.
* `SatakeTheory.CoarseFunctor.tensorForm`: the form of a map from the pullback of a tensor product,
  with `SatakeTheory.CoarseFunctor.vectorMul_tensorForm`,
  `SatakeTheory.CoarseFunctor.bijective_tensorForm`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)

theorem moveVector_congr {T A B Y : 𝒮} {a : T ⟶ A} {m : A ⟶ B} {n n' : T ⟶ B} {y : T ⟶ Y}
    {t : Y ⟶ B} (h : a ≫ m = n) (h' : y ≫ t = n) (h₁ : a ≫ m = n') (h₁' : y ≫ t = n') {K : 𝒜 B}
    (u : 𝟙_ _ ⟶ (F.map m).obj K) : moveVector F h h' u = moveVector F h₁ h₁' u := by
  subst h h₁
  rfl

section Chart

variable {T pt D Z SD SZ : 𝒮} {w : Z ⟶ D} {p : SD ⟶ D} {q : SZ ⟶ Z} {W : SZ ⟶ SD}
  (hW : W ≫ p = q ≫ w) {A P : 𝒜 D} {V M : 𝒜 SD}

/-- The restriction of a form to a chart, at a map over the chart. -/
def restrictForm (a : V ⊗ (F.map p).obj A ⟶ M) {K : 𝒜 Z} (v : K ⟶ (F.map w).obj A) :
    (F.map W).obj V ⊗ (F.map q).obj K ⟶ (F.map W).obj M :=
  (F.map W).obj V ◁ ((F.map q).map v ≫ (F.comp rfl).hom.app A ≫ (F.comp hW).inv.app A) ≫
    μ (F.map W) _ _ ≫ (F.map W).map a

variable {c : T ⟶ pt} {o : T ⟶ SZ} {z : pt ⟶ D} {y : pt ⟶ Z} (hy : y ≫ w = z) (hc : c ≫ y = o ≫ q)
  (hz : c ≫ z = o ≫ q ≫ w) (hz' : c ≫ z = (o ≫ W) ≫ p)

include hc in
/-- The value of a restricted form at a point. -/
theorem vectorMul_restrictForm (a : V ⊗ (F.map p).obj A ⟶ M) (v : (F.map w).obj P ⟶ (F.map w).obj A)
    (u : 𝟙_ _ ⟶ (F.map (o ≫ W)).obj V) (x : 𝟙_ _ ⟶ (F.map z).obj P) :
    vectorMul (F.map o) (u ≫ (F.comp rfl).inv.app V)
        (moveVector F hz rfl x ≫ (F.map o).map ((F.comp rfl).inv.app P)) ≫
          (F.map o).map (restrictForm F hW a v) =
      (vectorMul (F.map (o ≫ W)) u (moveVector F hz' rfl (x ≫ fibreMapOn (F.comp hy) v)) ≫
        (F.map (o ≫ W)).map a) ≫ (F.comp rfl).inv.app M := by
  have h₀ : NatTrans.IsMonoidal (F.comp (rfl : o ≫ W = _)).inv := inferInstance
  have h₁ := moveVector_comp F (h := hz) (h' := rfl) hy rfl hc rfl x
  have h₂ := moveVector_map F hc rfl (x ≫ (F.comp hy).inv.app P) v
  have h₃ : (x ≫ (F.comp hy).inv.app P) ≫ (F.map y).map v =
      (x ≫ fibreMapOn (F.comp hy) v) ≫ (F.comp hy).inv.app A := by
    simp [fibreMapOn]
  have h₄ := moveVector_comp F (h := hz) (h' := rfl) hy rfl hc rfl (x ≫ fibreMapOn (F.comp hy) v)
  have h₅ := moveVector_comp_inv F (h := hz') (h' := rfl) (rfl : o ≫ W = _) hW
    (hz.symm.trans hz') (x ≫ fibreMapOn (F.comp hy) v)
  have h₆ : (moveVector F hz rfl x ≫ (F.map o).map ((F.comp rfl).inv.app P)) ≫ (F.map o).map
      ((F.map q).map v ≫ (F.comp rfl).hom.app A ≫ (F.comp hW).inv.app A) =
        moveVector F hz' rfl (x ≫ fibreMapOn (F.comp hy) v) ≫
          (F.comp rfl).inv.app ((F.map p).obj A) := by
    rw [h₅, moveVector_congr F hz' (hz.symm.trans hz') hz rfl, ← h₁, Functor.map_comp,
      ← Category.assoc, ← h₂, h₃, h₄, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
  have h₇ {K L : 𝒜 SD} (b : 𝟙_ _ ⟶ (F.map W ⋙ F.map o).obj K)
      (b' : 𝟙_ _ ⟶ (F.map W ⋙ F.map o).obj L) : vectorMul (F.map W ⋙ F.map o) b b' =
        vectorMul (F.map o) b b' ≫ (F.map o).map (μ (F.map W) K L) := by
    simp [vectorMul]
  have h₈ := (F.comp (rfl : o ≫ W = _)).inv.naturality a
  rw [restrictForm, Functor.map_comp, Functor.map_comp, ← Category.assoc, vectorMul_whiskerLeft, h₆]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ((h₇ _ _).symm.trans
    (vectorMul_app (F.comp (rfl : o ≫ W = _)).inv _ _).symm)) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₈.symm).trans (Category.assoc _ _ _).symm)

/-- Restricted forms are additive. -/
theorem restrictForm_add [∀ A, Preadditive (𝒜 A)] [∀ A, MonoidalPreadditive (𝒜 A)]
    [∀ {A B : 𝒮} (f : A ⟶ B), (F.map f).Additive] (a : V ⊗ (F.map p).obj A ⟶ M) {K : 𝒜 Z}
    (v v' : K ⟶ (F.map w).obj A) :
    restrictForm F hW a (v + v') = restrictForm F hW a v + restrictForm F hW a v' := by
  simp [restrictForm, Functor.map_add, MonoidalPreadditive.whiskerLeft_add]

end Chart

section Tensor

variable {T pt D SD Q : 𝒮} {p : SD ⟶ D} {r : SD ⟶ Q} {π : Q ⟶ D} (hr : r ≫ π = p) {A : 𝒜 D}
  {V Φ : 𝒜 Q} {M : 𝒜 SD}

/-- A map from the pullback of a tensor product, as a map from the product of the pullbacks. -/
def tensorForm (θ : V ⊗ (F.map π).obj A ⟶ Φ) (e : (F.map r).obj Φ ⟶ M) :
    (F.map r).obj V ⊗ (F.map p).obj A ⟶ M :=
  (F.map r).obj V ◁ (F.comp hr).inv.app A ≫ μ (F.map r) _ _ ≫ (F.map r).map θ ≫ e

variable {c : T ⟶ pt} {o : T ⟶ SD} {oQ : pt ⟶ Q} {z : pt ⟶ D} (hz : oQ ≫ π = z)
  (hc : c ≫ oQ = o ≫ r) (hc' : c ≫ z = o ≫ p)

theorem vectorMul_tensorForm (θ : V ⊗ (F.map π).obj A ⟶ Φ) (e : (F.map r).obj Φ ⟶ M)
    (u : 𝟙_ _ ⟶ (F.map oQ).obj V) (x : 𝟙_ _ ⟶ (F.map z).obj A) :
    vectorMul (F.map o) (moveVector F hc rfl u) (moveVector F hc' rfl x) ≫
        (F.map o).map (tensorForm F hr θ e) =
      moveVector F hc rfl (vectorMul (F.map oQ) u (x ≫ (F.comp hz).inv.app A) ≫ (F.map oQ).map θ) ≫
        (F.map o).map e := by
  have h₁ := moveVector_comp F (h := hc') (h' := rfl) hz hr hc rfl x
  rw [moveVector_map, moveVector_vectorMul, h₁, tensorForm]
  simp only [Functor.map_comp]
  rw [← Category.assoc, vectorMul_whiskerLeft]
  simp only [Category.assoc]

variable {QD QQ QS : Type*} [Category* QD] [Category* QQ] [Category* QS] {tD : QD ⥤ 𝒜 D}
  [tD.IsEquivalence] {tQ : QQ ⥤ 𝒜 Q} {tS : QS ⥤ 𝒜 SD} [tS.Full] [tS.Faithful] {π' : QD ⥤ QQ}
  {r' : QQ ⥤ QS} (ωπ : π' ⋙ tQ ≅ tD ⋙ F.map π) (ωr : r' ⋙ tS ≅ tQ ⋙ F.map r) {Ψ : QD ⥤ QQ}
  (θ : Ψ ⋙ tQ ≅ (π' ⋙ tQ) ⋙ tensorLeft V) {C : QD} {N : QS} (b : tS.obj N ≅ M)
  {e : r'.obj (Ψ.obj C) ⟶ N}

/-- A universal map from a tensor product, as a form. -/
theorem bijective_tensorForm
    (he : ∀ Y, Function.Bijective fun g : Y ⟶ C => r'.map (Ψ.map g) ≫ e) (Y) :
    Function.Bijective fun g : Y ⟶ tD.obj C => (F.map r).obj V ◁ (F.map p).map g ≫
      tensorForm F hr (V ◁ ωπ.inv.app C ≫ θ.inv.app C)
        (ωr.inv.app (Ψ.obj C) ≫ tS.map e ≫ b.hom) := by
  let i := tD.objObjPreimageIso Y
  let Y₀ := tD.objPreimage Y
  let j : (F.map r).obj V ⊗ (F.map p).obj Y ≅ tS.obj (r'.obj (Ψ.obj Y₀)) :=
    (F.map r).obj V ◁ᵢ ((F.map p).mapIso i.symm ≪≫ (F.comp hr).symm.app _) ≪≫
      Functor.Monoidal.μIso (F.map r) _ _ ≪≫
        (F.map r).mapIso (V ◁ᵢ ωπ.symm.app Y₀ ≪≫ θ.symm.app Y₀) ≪≫ ωr.symm.app (Ψ.obj Y₀)
  refine (Function.Bijective.of_comp_iff _
    ((Functor.FullyFaithful.ofFullyFaithful tD).homEquiv.trans i.homFromEquiv).bijective).1 ?_
  convert ((j.symm.homCongr b).bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful tS).map_bijective _ _)).comp (he _) using 1
  funext φ
  have h₁ := (F.comp hr).inv.naturality (tD.map φ)
  have h₂ := ωπ.inv.naturality φ
  have h₃ : V ◁ tQ.map (π'.map φ) ≫ θ.inv.app C = θ.inv.app Y₀ ≫ tQ.map (Ψ.map φ) :=
    θ.inv.naturality φ
  have h₄ := ωr.inv.naturality (Ψ.map φ)
  dsimp only [Functor.comp_map] at h₁ h₂ h₄
  have h₅ : V ◁ (F.map π).map (tD.map φ) ≫ V ◁ ωπ.inv.app C ≫ θ.inv.app C =
      (V ◁ ωπ.inv.app Y₀ ≫ θ.inv.app Y₀) ≫ tQ.map (Ψ.map φ) := by
    rw [← whiskerLeft_comp_assoc, h₂, whiskerLeft_comp_assoc, h₃, Category.assoc]
  change (F.map r).obj V ◁ (F.map p).map (i.inv ≫ tD.map φ) ≫ _ =
    ((F.map r).obj V ◁ ((F.map p).map i.inv ≫ (F.comp hr).inv.app _) ≫ μ (F.map r) _ _ ≫
      (F.map r).map (V ◁ ωπ.inv.app Y₀ ≫ θ.inv.app Y₀) ≫ ωr.inv.app (Ψ.obj Y₀)) ≫
        tS.map (r'.map (Ψ.map φ) ≫ e) ≫ b.hom
  rw [tensorForm, Functor.map_comp (F.map p), whiskerLeft_comp, Category.assoc,
    ← whiskerLeft_comp_assoc (Z := (F.map r).obj ((F.map π).obj (tD.obj C))), h₁,
    whiskerLeft_comp_assoc, μ_natural_right_assoc, ← (F.map r).map_comp_assoc, h₅,
    Functor.map_comp (F.map r), Category.assoc, reassoc_of% h₄, Functor.map_comp tS]
  simp only [whiskerLeft_comp, Category.assoc]
  rfl

end Tensor

end SatakeTheory.CoarseFunctor

end
