import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.MainEquivalence.FacedProducts.Basic
import Canon.Lemmas.SatakeTheory.Existence.Eigen.CoendImage
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.SatakeLabels

/-!
# Products of the values of monoidal functors over one label

Let the values of a monoidal functor over one label be pullbacks of objects over a space of pairs.
Then its products are those of natural and associative products of these objects on triples, if
some products on triples are universal.

## Main definitions and results

* `SatakeTheory.PlacedValues.IsValueProduct`: the product on triples of one over one label.
* `SatakeTheory.PlacedValues.exists_product`: natural and associative products.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃ w

noncomputable section

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (toOperad)
open MainEquivalence SatakeTheory.OneLabel

namespace SatakeTheory

/-- A comparison of the two products of every triple is unique. -/
theorem StepPair.Associates.unique {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    (hP : HasStepTuples P) {x y z u v s s' : 𝒳} {p : StepPair P x y u} {q : StepPair P u z s}
    {p' : StepPair P y z v} {q' : StepPair P x v s'} [p.IsUniversal] [q.IsUniversal]
    [p'.IsUniversal] {e e' : s ⟶ s'} (he : p.Associates q p' q' e) (he' : p.Associates q p' q' e')
    (h : P.IsHomLift (𝟙 (steps 1)) e) (h' : P.IsHomLift (𝟙 (steps 1)) e') : e = e' := by
  have key := he.natural hP he' .refl .refl .refl .refl (by rwa [Category.id_comp])
    (by rwa [Category.comp_id])
  rwa [Category.id_comp, Category.comp_id, eq_comm] at key

namespace PlacedValues

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  {Q : ℕ → ℬ} {face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m)}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {E : PlacedValues hF face P}
  (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)
  (hface : ∀ {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (d : Fin (l + 2) ↪o Fin (m + 2)),
    face c ≫ face d = face (d.trans c))
  {𝒟 : Type u₃} [Category.{v₃} 𝒟]

section Pairs

variable {G : 𝒟 ⥤ 𝒳} (hG : ∀ {M N : 𝒟} (f : M ⟶ N),
    P.IsHomLift (𝟙 (steps 1)) (G.map f)) {L : ℬ} (q : Q 0 ⟶ L)
  {A : 𝒟 ⥤ Colours (isOperatorCategory_homotopyIndex (T L))}
  (κ₀ : E.colours hG (OrderIso.refl (Fin 2)).toOrderEmbedding ≅ A ⋙ colourMap (hF q))
  {M N O M' N' O' : 𝒟} {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
  (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃) {L' : ℬ} {q' : Q 1 ⟶ L'}
  {d₁ d₂ d₃ : L' ⟶ L} (w₁ : q' ≫ d₁ = face (m := 0) e₁ ≫ q) (w₂ : q' ≫ d₂ = face (m := 0) e₂ ≫ q)
  (w₃ : q' ≫ d₃ = face (m := 0) e₃ ≫ q)

/-- Maps of pairs are maps of their products of pullbacks. -/
theorem map_comp_pulledProduct {p : StepPair P (G.obj M) (G.obj N) (G.obj O)}
    {p' : StepPair P (G.obj M') (G.obj N') (G.obj O')} {f : M ⟶ M'} {g : N ⟶ N'} {d : O ⟶ O'}
    (h : p.Induces p' (G.map f) (G.map g) (G.map d)) :
    ((colourMap (hF (face (m := 0) e₁ ≫ q))).map (A.map f) ⊗ₘ
        (colourMap (hF (face (m := 0) e₂ ≫ q))).map (A.map g)) ≫
          E.pulledProduct hF' hG q κ₀ ht p' =
      E.pulledProduct hF' hG q κ₀ ht p ≫
        (colourMap (hF (face (m := 0) e₃ ≫ q))).map (A.map d) :=
  (tensor_comp_homCongr_iff (E.placeIso_naturality hF' hG q κ₀ e₁ f)
    (E.placeIso_naturality hF' hG q κ₀ e₂ g) (E.placeIso_naturality hF' hG q κ₀ e₃ d)).2
      (E.colourHom_comp_product p (obj_eq_steps hG M) (obj_eq_steps hG N) (obj_eq_steps hG O) ht
        (obj_eq_steps hG M') (obj_eq_steps hG N') (obj_eq_steps hG O') (hG f) (hG g) (hG d) h)

/-- The product of pullbacks of a pair that receives a map over the identities of its members. -/
theorem IsPairOf.of_induces {p : StepPair P (G.obj M) (G.obj N) (G.obj O)}
    {p' : StepPair P (G.obj M) (G.obj N) (G.obj O')} {y}
    (hp : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y) {d : O ⟶ O'}
    (h : p.Induces p' (𝟙 _) (𝟙 _) (G.map d)) :
    IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p' (y ≫ (colourMap (hF d₃)).map (A.map d)) := by
  have key := map_comp_pulledProduct hF' hG q κ₀ ht (p := p) (p' := p') (f := 𝟙 M) (g := 𝟙 N)
    (d := d) (by simpa using h)
  simp only [CategoryTheory.Functor.map_id, id_tensorHom_id, Category.id_comp] at key
  exact key.trans ((congrArg (· ≫ _) hp).trans
    ((PullbackComp.ofStrict T F hF hF').pullMul_comp_map w₁ w₂ w₃ y (A.map d)).symm)

end Pairs

section Functor

variable [MonoidalCategory 𝒟] {S : FacedSpaces ℬ} {q : Q 0 ⟶ S.pairs} {q' : Q 1 ⟶ S.triples}
  {q'' : Q 2 ⟶ S.quadruples}
  (hq : ∀ {i j : Fin 3} (h : i < j), q' ≫ S.pair i j = face (m := 0) (twoOf h) ≫ q)
  (hq' : ∀ {a b c : Fin 4} (h : a < b) (h' : b < c),
    q'' ≫ S.triple a b c = face (m := 1) (threeOf h h') ≫ q')
  {A : 𝒟 ⥤ Colours (isOperatorCategory_homotopyIndex (T S.pairs))} (R : OneLabelFunctor 𝒟 P)
  (κ₀ : E.colours (G := R.toFunctor) (fun f => R.isHomLift_map f)
    (OrderIso.refl (Fin 2)).toOrderEmbedding ≅ A ⋙ colourMap (hF q))

/-- A product of two values that is the product of the pair of a monoidal functor over one label. -/
def IsValueProduct (V W : 𝒟) (m : S.Mul (fun f => colourMap (hF f)) (A.obj V) (A.obj W)
    (A.obj (V ⊗ W))) : Prop :=
  IsPairOf (E := E) hF' (fun f => R.isHomLift_map f) q κ₀ isTriangle_refl
    (hq (by decide : (0 : Fin 3) < 1)) (hq (by decide : (1 : Fin 3) < 2))
    (hq (by decide : (0 : Fin 3) < 2)) (R.stepPair V W) m

/-- A product of two values that is universal for values on the outer pair, also on the spaces of
the values `E`. -/
def IsUniversalProduct (V W : 𝒟) (m : S.Mul (fun f => colourMap (hF f)) (A.obj V) (A.obj W)
    (A.obj (V ⊗ W))) : Prop :=
  (colourMap (hF (S.pair 0 2))).IsUniversalArrowTo m ∧
    (colourMap (hF (face (m := 0) (twoOf (by decide : (0 : Fin 3) < 2))))).IsUniversalArrowTo
      ((PullbackComp.ofStrict T F hF hF').pullMul (hq (by decide : (0 : Fin 3) < 1))
        (hq (by decide : (1 : Fin 3) < 2)) (hq (by decide : (0 : Fin 3) < 2)) m ≫
          ((PullbackComp.ofStrict T F hF hF').iso rfl (A.obj (V ⊗ W))).inv)

variable {𝒬 : ObjectProperty 𝒳} (hE : E.DetectsArrows 𝒬) (h𝒬 : IsTupleClass P 𝒬) (hP : HasTuples P)
  (hR : ∀ M, 𝒬 (R.toFunctor.obj M)) (hR' : R.IsFullyFaithful) [A.Full]

variable {R} in
include κ₀ hE hR hR' in
omit [A.Full] in
/-- Maps are known from the pullbacks of their values. -/
theorem eq_of_map_eq {V W : 𝒟} {f g : V ⟶ W}
    (h : (colourMap (hF q)).map (A.map f) = (colourMap (hF q)).map (A.map g)) : f = g := by
  have h' : (E.colours (G := R.toFunctor) (fun f => R.isHomLift_map f)
      (OrderIso.refl (Fin 2)).toOrderEmbedding).map f = (E.colours (G := R.toFunctor)
        (fun f => R.isHomLift_map f) (OrderIso.refl (Fin 2)).toOrderEmbedding).map g :=
    (cancel_mono (κ₀.hom.app W)).1 ((κ₀.hom.naturality f).trans
      ((congrArg (κ₀.hom.app _ ≫ ·) h).trans (κ₀.hom.naturality g).symm))
  exact hR'.map_injective (hE.eq_of_colourHom_eq _ _ (hR _) (hR _) h')

variable {R} in
include κ₀ hE hR hR' in
/-- Products of two values are known from their pullbacks. -/
theorem IsUniversalProduct.hom_ext {V W O : 𝒟}
    {m : S.Mul (fun f => colourMap (hF f)) (A.obj V) (A.obj W) (A.obj (V ⊗ W))}
    (hm : IsUniversalProduct hF' hq V W m)
    {y y' : S.Mul (fun f => colourMap (hF f)) (A.obj V) (A.obj W) (A.obj O)}
    (h : (PullbackComp.ofStrict T F hF hF').pullMul (hq (by decide : (0 : Fin 3) < 1))
        (hq (by decide : (1 : Fin 3) < 2)) (hq (by decide : (0 : Fin 3) < 2)) y =
      (PullbackComp.ofStrict T F hF hF').pullMul (hq (by decide : (0 : Fin 3) < 1))
        (hq (by decide : (1 : Fin 3) < 2)) (hq (by decide : (0 : Fin 3) < 2)) y') : y = y' := by
  obtain ⟨g, rfl⟩ := (hm.1 _).2 y
  obtain ⟨g', rfl⟩ := (hm.1 _).2 y'
  obtain ⟨f, rfl⟩ := A.map_surjective g
  obtain ⟨f', rfl⟩ := A.map_surjective g'
  let κ := PullbackComp.ofStrict T F hF hF'
  dsimp only at h
  rw [PullbackComp.pullMul_comp_map, PullbackComp.pullMul_comp_map] at h
  let e := face (m := 0) (twoOf (by decide : (0 : Fin 3) < 2))
  have key (a : A.obj (V ⊗ W) ⟶ A.obj O) : (κ.iso (rfl : e ≫ q = e ≫ q) _).inv ≫
      (colourMap (hF e)).map ((colourMap (hF q)).map a) =
        (colourMap (hF (e ≫ q))).map a ≫ (κ.iso (rfl : e ≫ q = e ≫ q) _).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact κ.naturality _ a
  rw [eq_of_map_eq κ₀ hE hR hR' ((hm.2 _).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (key _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key _).symm).trans
        (Category.assoc _ _ _).symm)))))))]

variable {R} in
include hE h𝒬 hP hR hR' in
omit [A.Full] in
/-- **The product of two values** of a monoidal functor over one label. -/
theorem IsUniversalProduct.exists_isValueProduct {V W : 𝒟}
    {m : S.Mul (fun f => colourMap (hF f)) (A.obj V) (A.obj W) (A.obj (V ⊗ W))}
    (hm : IsUniversalProduct hF' hq V W m) : ∃ m' : S.Mul (fun f => colourMap (hF f)) (A.obj V)
      (A.obj W) (A.obj (V ⊗ W)), (colourMap (hF (S.pair 0 2))).IsUniversalArrowTo m' ∧
        IsValueProduct hF' hq R κ₀ V W m' := by
  have hG {V W : 𝒟} (f : V ⟶ W) := R.isHomLift_map f
  obtain ⟨p, hp⟩ := exists_isPairOf hF' (fun f => R.isHomLift_map f) q κ₀ hE h𝒬 hP.hasStepTuples hR
    isTriangle_refl (hq (by decide : (0 : Fin 3) < 1)) (hq (by decide : (1 : Fin 3) < 2))
    (hq (by decide : (0 : Fin 3) < 2)) m
  have := hp.isUniversal hF' (fun f => R.isHomLift_map f) q κ₀ hE h𝒬 hP.hasStepTuples hR
    isTriangle_refl _ _ _ hm.2
  have := R.isUniversal_stepPair V W
  have h₁ := IsHomLift.id (obj_eq_steps hG V)
  have h₂ := IsHomLift.id (obj_eq_steps hG W)
  obtain ⟨d, hd, h⟩ := p.exists_induces (R.stepPair V W) hP.hasStepTuples (𝟙 _) (𝟙 _)
  obtain ⟨d', hd', h'⟩ := (R.stepPair V W).exists_induces p hP.hasStepTuples (𝟙 _) (𝟙 _)
  obtain ⟨f, rfl, -⟩ := hR' d hd
  obtain ⟨f', rfl, -⟩ := hR' d' hd'
  have key (r : StepPair P (R.toFunctor.obj V) (R.toFunctor.obj W) (R.toFunctor.obj (V ⊗ W)))
      [r.IsUniversal] {g g' : V ⊗ W ⟶ V ⊗ W}
      (h : r.Induces r (𝟙 _) (𝟙 _) (R.toFunctor.map g ≫ R.toFunctor.map g')) : g ≫ g' = 𝟙 _ := by
    rw [← R.toFunctor.map_comp] at h
    refine hR'.map_injective (h.eq hP.hasStepTuples (hG _) (hG _) ?_)
    rw [R.toFunctor.map_id]
    exact .refl
  have : IsIso f := ⟨f', key p (h.trans_id h'), key _ (h'.trans_id h)⟩
  exact ⟨_, (CategoryTheory.Functor.IsUniversalArrowTo.postcomp_iff (A.map f) m).2 hm.1,
    hp.of_induces hF' (fun f => R.isHomLift_map f) q κ₀ isTriangle_refl _ _ _ h⟩

variable {R κ₀} in
include hface hq' hE h𝒬 hP hR hR' in
omit [A.Full] in
/-- Maps out of the products of three values that agree after both products. -/
theorem eq_of_isValueProduct {U V W O : 𝒟}
    {m₁ : S.Mul (fun f => colourMap (hF f)) (A.obj U) (A.obj V) (A.obj (U ⊗ V))}
    {m₂ : S.Mul (fun f => colourMap (hF f)) (A.obj (U ⊗ V)) (A.obj W) (A.obj ((U ⊗ V) ⊗ W))}
    {m₃ : S.Mul (fun f => colourMap (hF f)) (A.obj V) (A.obj W) (A.obj (V ⊗ W))}
    {m₄ : S.Mul (fun f => colourMap (hF f)) (A.obj U) (A.obj (V ⊗ W)) (A.obj (U ⊗ V ⊗ W))}
    (h₁ : IsValueProduct hF' hq R κ₀ U V m₁) (h₂ : IsValueProduct hF' hq R κ₀ (U ⊗ V) W m₂)
    (h₃ : IsValueProduct hF' hq R κ₀ V W m₃) (h₄ : IsValueProduct hF' hq R κ₀ U (V ⊗ W) m₄)
    {c : (U ⊗ V) ⊗ W ⟶ O} {c' : U ⊗ V ⊗ W ⟶ O}
    (h : S.mulOn (PullbackComp.ofStrict T F hF hF') 0 1 2 m₁ ▷ _ ≫
        S.mulOn (PullbackComp.ofStrict T F hF hF') 0 2 3 m₂ ≫
          (colourMap (hF (S.edge 0 3))).map (A.map c) =
      (α_ _ _ _).hom ≫ _ ◁ S.mulOn (PullbackComp.ofStrict T F hF hF') 1 2 3 m₃ ≫
        S.mulOn (PullbackComp.ofStrict T F hF hF') 0 1 3 m₄ ≫
          (colourMap (hF (S.edge 0 3))).map (A.map c')) : c = (α_ U V W).hom ≫ c' := by
  let κ := PullbackComp.ofStrict T F hF hF'
  have h' := h₁.associates hF' hface (fun f => R.isHomLift_map f) q κ₀ hE h𝒬 hP.hasStepTuples hR
    isTriangle_refl _ _ _ (h₂.comp hF' (fun f => R.isHomLift_map f) q κ₀ isTriangle_refl _ _ _ c)
    h₃ (h₄.comp hF' (fun f => R.isHomLift_map f) q κ₀ isTriangle_refl _ _ _ c')
    (isTriangle_threeOf (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2))
    (isTriangle_threeOf (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3))
    (isTriangle_threeOf (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3))
    (isTriangle_threeOf (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3))
    (hq' _ _) (hq' _ _) (hq' _ _) (hq' _ _) (S.triple_pair₀₁ 0 1 2) (S.triple_pair₁₂ 0 1 2)
    (S.triple_pair₀₂ 0 1 2) (S.triple_pair₀₁ 0 2 3) (S.triple_pair₁₂ 0 2 3) (S.triple_pair₀₂ 0 2 3)
    (S.triple_pair₀₁ 1 2 3) (S.triple_pair₁₂ 1 2 3) (S.triple_pair₀₂ 1 2 3) (S.triple_pair₀₁ 0 1 3)
    (S.triple_pair₁₂ 0 1 3) (S.triple_pair₀₂ 0 1 3)
    ((congrArg (_ ≫ ·) (FacedSpaces.mulOn_comp_map κ 0 2 3 m₂ _)).trans (h.trans
      (congrArg (fun f => _ ≫ _ ≫ f) (FacedSpaces.mulOn_comp_map κ 0 1 3 m₄ _).symm)))
  have := R.isUniversal_stepPair
  refine hR'.map_injective (StepPair.Associates.unique hP.hasStepTuples (p := R.stepPair U V)
    (q := R.stepPair (U ⊗ V) W) (p' := R.stepPair V W)
    (q' := (R.stepPair U (V ⊗ W)).comp _ (R.isHomLift_map c')) ?_ ?_ (R.isHomLift_map _)
    (R.isHomLift_map _)) <;> intro T a b l r ha hb hl hr hab l₁ l₂ r₁ r₂
  · have := h' a b l r ha hb hl hr hab l₁ l₂ r₁ r₂
    rwa [Category.comp_id] at this
  · have := R.associates U V W a b l r ha hb hl hr hab l₁ l₂ r₁ r₂
    have := congrArg (· ≫ R.toFunctor.map c') this
    simp only [Category.assoc, ← R.toFunctor.map_comp] at this
    exact this.trans (Category.assoc _ _ _)

variable (hx : ∀ V W : 𝒟, ∃ m, IsUniversalProduct (hF := hF) hF' hq (A := A) V W m)

include hface hq' κ₀ hE h𝒬 hP hR hR' hx in
/-- **The products of a monoidal functor over one label** are natural and associative products of
its values. -/
theorem exists_product
    (hassoc : ∀ U V W, S.HasAssociativeProducts (PullbackComp.ofStrict T F hF hF') A U V W) :
    ∃ μ : S.Product (PullbackComp.ofStrict T F hF hF') A,
      (∀ V W, IsValueProduct hF' hq R κ₀ V W (μ.mul V W)) ∧ μ.IsUniversal ∧ μ.SeparatesTriples := by
  let κ := PullbackComp.ofStrict T F hF hF'
  have : A.Faithful := ⟨fun h => eq_of_map_eq κ₀ hE hR hR' (congrArg _ h)⟩
  choose m hm hm' using fun V W =>
    (hx V W).choose_spec.exists_isValueProduct hF' hq κ₀ hE h𝒬 hP hR hR'
  have hnat {V V' W W' : 𝒟} (f : V ⟶ V') (g : W ⟶ W') :
      ((colourMap (hF (S.pair 0 1))).map (A.map f) ⊗ₘ (colourMap (hF (S.pair 1 2))).map (A.map g)) ≫
        m V' W' = m V W ≫ (colourMap (hF (S.pair 0 2))).map (A.map (f ⊗ₘ g)) := by
    refine (hx V W).choose_spec.hom_ext hF' hq κ₀ hE hR hR' ?_
    rw [PullbackComp.map_comp_pullMul, PullbackComp.pullMul_comp_map]
    exact (congrArg (_ ≫ ·) (hm' V' W').symm).trans ((map_comp_pulledProduct hF' _ q κ₀
      isTriangle_refl (R.induces hP f g)).trans (congrArg (· ≫ _) (hm' V W)))
  have hnat' (a b c : Fin 4) {V V' W W' : 𝒟} (f : V ⟶ V') (g : W ⟶ W') :=
    FacedSpaces.Product.naturality_mulOn (κ := κ) a b c (hnat f g)
  have key {U V W O : 𝒟} {c : (U ⊗ V) ⊗ W ⟶ O} {c' : U ⊗ V ⊗ W ⟶ O} :=
    eq_of_isValueProduct hF' hface hq hq' hE h𝒬 hP hR hR' (hm' U V) (hm' (U ⊗ V) W) (hm' V W)
      (hm' U (V ⊗ W)) (c := c) (c' := c')
  have hassoc' (U V W : 𝒟) : S.mulOn κ 0 1 2 (m U V) ▷ _ ≫ S.mulOn κ 0 2 3 (m (U ⊗ V) W) ≫
      (colourMap (hF (S.edge 0 3))).map (A.map (α_ U V W).hom) =
        (α_ _ _ _).hom ≫ _ ◁ S.mulOn κ 1 2 3 (m V W) ≫ S.mulOn κ 0 1 3 (m U (V ⊗ W)) := by
    obtain ⟨m₁, m₂, m₃, m₄, h₃, h₄, h⟩ := hassoc U V W
    obtain ⟨φ₁, rfl⟩ := (hm _ _ _).2 m₁
    obtain ⟨φ₂, rfl⟩ := (hm _ _ _).2 m₂
    obtain ⟨φ₃, rfl⟩ := (hm _ _ _).2 m₃
    obtain ⟨φ₄, rfl⟩ := (hm _ _ _).2 m₄
    have i₃ := (hm _ _).isIso_of_comp h₃
    have i₄ := (hm _ _).isIso_of_comp h₄
    obtain ⟨φ₁, rfl⟩ := A.map_surjective φ₁
    obtain ⟨φ₂, rfl⟩ := A.map_surjective φ₂
    obtain ⟨φ₃, rfl⟩ := A.map_surjective φ₃
    obtain ⟨φ₄, rfl⟩ := A.map_surjective φ₄
    have := isIso_of_reflects_iso φ₃ A
    have := isIso_of_reflects_iso φ₄ A
    have h' := (FacedSpaces.Product.mulOn_comp_left (κ := κ) hnat φ₁ φ₂).symm.trans (h.trans
      (congrArg (_ ≫ ·) (FacedSpaces.Product.mulOn_comp_right (κ := κ) hnat φ₃ φ₄)))
    rw [key h', A.map_comp, Functor.map_comp] at h'
    refine (cancel_mono ((colourMap (hF (S.edge 0 3))).map (A.map (U ◁ φ₃ ≫ φ₄)))).1 ?_
    simpa only [Category.assoc] using h'
  refine ⟨⟨m, hnat, hassoc'⟩, hm', hm, fun V W Z O f g h => ?_⟩
  have e := congrArg (· ≫ (colourMap (hF (S.edge 0 3))).map (A.map ((α_ V W Z).inv ≫ g)))
    (hassoc' V W Z)
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc] at e
  exact (key (h.trans e)).trans (Iso.hom_inv_id_assoc _ _)

end Functor

end PlacedValues

end SatakeTheory
