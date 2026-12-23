import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.SheafPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.UniversalPairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValueProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows.UniversalLevels

/-!
# Monoidal functors over one label from products of pullbacks

Let the values of a functor over one step be pullbacks of objects over a space of pairs, and let the
spaces with faces map to spaces of triples and quadruples.  Products of pullbacks on triples, for
all levels, that are natural and associative up to constants make the functor monoidal over one
label, when they keep endomorphisms apart and when some product is universal.

## Main definitions and results

* `SatakeTheory.PlacedValues.IsPairOf`: the pair of a product of pullbacks on triples, with
  `SatakeTheory.PlacedValues.IsPairOf.induces`, `SatakeTheory.PlacedValues.IsPairOf.associates` and
  `SatakeTheory.PlacedValues.IsPairOf.isUniversal`.
* `SatakeTheory.PlacedValues.exists_oneLabelFunctor_of_products`: the monoidal functor.
-/

noncomputable section

universe w u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (toOperad)

namespace SatakeTheory

/-- Universal arrows as conjugates. -/
theorem isUniversalArrowTo_of_homCongr {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {R : D ⥤ C} {x x' y z : C} {a b : D} {i : x ≅ x'} {j : y ≅ R.obj a}
    {u : a ≅ b} {l : R.obj b ≅ z} {f : x ⟶ y}
    (h : R.IsUniversalArrowTo (i.homCongr (j ≪≫ R.mapIso u ≪≫ l) f ≫ l.inv)) :
    R.IsUniversalArrowTo (f ≫ j.hom) := by
  refine (Functor.IsUniversalArrowTo.postcomp_iff u.hom _).1
    ((Functor.IsUniversalArrowTo.precomp_iff i.inv _).1 ?_)
  simpa using h

namespace PlacedValues

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  {Q : ℕ → ℬ} {face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m)}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  (E : PlacedValues hF face P) {n m l : ℕ}
  (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f)
  (hface : ∀ {n m l : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) (d : Fin (l + 2) ↪o Fin (m + 2)),
    face c ≫ face d = face (d.trans c))
  {𝒟 : Type u₃} [Category.{v₃} 𝒟] {G : 𝒟 ⥤ 𝒳} (hG : ∀ {M N : 𝒟} (f : M ⟶ N),
    P.IsHomLift (𝟙 (steps 1)) (G.map f)) {L : ℬ} (q : Q 0 ⟶ L)
  {A : 𝒟 ⥤ Colours (isOperatorCategory_homotopyIndex (T L))}
  (κ₀ : E.colours hG (OrderIso.refl (Fin 2)).toOrderEmbedding ≅ A ⋙ colourMap (hF q))
  {M N O : 𝒟}

include hface in
/-- Products in a triangle. -/
theorem pullMul_pulledProduct_triangle {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
    (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃) {a : Fin 3 ↪o Fin (n + 2)}
    {f₁ f₂ f₃ : Fin 2 ↪o Fin (n + 2)} (ha : IsTriangle a f₁ f₂ f₃)
    (p : StepPair P (G.obj M) (G.obj N) (G.obj O))
    (w₁ : face (m := 1) a ≫ face (m := 0) e₁ ≫ q = face (m := 0) f₁ ≫ q)
    (w₂ : face (m := 1) a ≫ face (m := 0) e₂ ≫ q = face (m := 0) f₂ ≫ q)
    (w₃ : face (m := 1) a ≫ face (m := 0) e₃ ≫ q = face (m := 0) f₃ ≫ q) :
    (PullbackComp.ofStrict T F hF hF').pullMul w₁ w₂ w₃ (E.pulledProduct hF' hG q κ₀ ht p) =
      E.pulledProduct hF' hG q κ₀ ha p := by
  obtain rfl : f₁ = e₁.trans a := RelEmbedding.ext fun i => (ha.first i).trans
    (congrArg a (ht.first i)).symm
  obtain rfl : f₂ = e₂.trans a := RelEmbedding.ext fun i => (ha.last i).trans
    (congrArg a (ht.last i)).symm
  obtain rfl : f₃ = e₃.trans a := RelEmbedding.ext (Fin.forall_fin_two.2
    ⟨ha.start.trans (congrArg a ht.start).symm, ha.stop.trans (congrArg a ht.stop).symm⟩)
  exact E.pullMul_pulledProduct hF' hface hG q κ₀ a ht p fun e => by
    rw [← Category.assoc, hface (l := 0)]

section Products

variable {E} {𝒬 : ObjectProperty 𝒳} (hE : E.DetectsArrows 𝒬) (h𝒬 : IsTupleClass P 𝒬)
  (hP : HasStepTuples P) (hG' : ∀ M, 𝒬 (G.obj M)) {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
  (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃) {L' L'' : ℬ} {q' : Q 1 ⟶ L'}
  {d₁ d₂ d₃ : L' ⟶ L} (w₁ : q' ≫ d₁ = face (m := 0) e₁ ≫ q) (w₂ : q' ≫ d₂ = face (m := 0) e₂ ≫ q)
  (w₃ : q' ≫ d₃ = face (m := 0) e₃ ≫ q)

/-- The pair of a product of pullbacks. -/
def IsPairOf (p : StepPair P (G.obj M) (G.obj N) (G.obj O)) (y : (colourMap (hF d₁)).obj (A.obj M) ⊗
    (colourMap (hF d₂)).obj (A.obj N) ⟶ (colourMap (hF d₃)).obj (A.obj O)) : Prop :=
  E.pulledProduct hF' hG q κ₀ ht p = (PullbackComp.ofStrict T F hF hF').pullMul w₁ w₂ w₃ y

include hE h𝒬 hP hG'

/-- Every product of pullbacks has a pair. -/
theorem exists_isPairOf (y : (colourMap (hF d₁)).obj (A.obj M) ⊗ (colourMap (hF d₂)).obj (A.obj N) ⟶
    (colourMap (hF d₃)).obj (A.obj O)) : ∃ p, IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y :=
  exists_pulledProduct_eq hF' hG q κ₀ hE h𝒬 hP hG' ht _

/-- Natural products of pullbacks. -/
theorem IsPairOf.induces {M' N' O' : 𝒟} {p : StepPair P (G.obj M) (G.obj N) (G.obj O)}
    {p' : StepPair P (G.obj M') (G.obj N') (G.obj O')} {y y'}
    (hp : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y) (hp' : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p' y')
    {f : M ⟶ M'} {g : N ⟶ N'} {d : O ⟶ O'}
    (h : ((colourMap (hF d₁)).map (A.map f) ⊗ₘ (colourMap (hF d₂)).map (A.map g)) ≫ y' =
      y ≫ (colourMap (hF d₃)).map (A.map d)) : p.Induces p' (G.map f) (G.map g) (G.map d) := by
  let κ := PullbackComp.ofStrict T F hF hF'
  exact induces_of_pulledProduct hF' hG q κ₀ hE h𝒬 hP hG' ht ((congrArg (_ ≫ ·) hp').trans
    ((κ.map_comp_pullMul w₁ w₂ w₃ (A.map f) (A.map g) y').symm.trans
      ((congrArg (κ.pullMul w₁ w₂ w₃) h).trans ((κ.pullMul_comp_map w₁ w₂ w₃ y (A.map d)).trans
        (congrArg (· ≫ _) hp).symm))))

omit hE h𝒬 hP hG' in
include hface in
/-- The product of a pair over a triangle. -/
theorem IsPairOf.pullMul_eq {p : StepPair P (G.obj M) (G.obj N) (G.obj O)} {y}
    (hp : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y) {a : Fin 3 ↪o Fin (n + 2)}
    {f₁ f₂ f₃ : Fin 2 ↪o Fin (n + 2)} (ha : IsTriangle a f₁ f₂ f₃) {q'' : Q n ⟶ L''}
    {c : L'' ⟶ L'} (x : q'' ≫ c = face (m := 1) a ≫ q') {g₁ g₂ g₃ : L'' ⟶ L} (s₁ : c ≫ d₁ = g₁)
    (s₂ : c ≫ d₂ = g₂) (s₃ : c ≫ d₃ = g₃) (z₁ : q'' ≫ g₁ = face (m := 0) f₁ ≫ q)
    (z₂ : q'' ≫ g₂ = face (m := 0) f₂ ≫ q) (z₃ : q'' ≫ g₃ = face (m := 0) f₃ ≫ q) :
    (PullbackComp.ofStrict T F hF hF').pullMul z₁ z₂ z₃
      ((PullbackComp.ofStrict T F hF hF').pullMul s₁ s₂ s₃ y) =
        E.pulledProduct hF' hG q κ₀ ha p := by
  have h {d : L' ⟶ L} {g : L'' ⟶ L} {e : Fin 2 ↪o Fin 3} {f : Fin 2 ↪o Fin (n + 2)} (s : c ≫ d = g)
      (w : q' ≫ d = face (m := 0) e ≫ q) (z : q'' ≫ g = face (m := 0) f ≫ q) :
      face (m := 1) a ≫ face (m := 0) e ≫ q = face (m := 0) f ≫ q := by
    rw [← w, ← z, ← s, ← Category.assoc, ← x, Category.assoc]
  let κ := PullbackComp.ofStrict T F hF hF'
  have h₁ := κ.pullMul_square s₁ s₂ s₃ z₁ z₂ z₃ w₁ w₂ w₃ (h s₁ w₁ z₁) (h s₂ w₂ z₂) (h s₃ w₃ z₃) x y
  have h₂ := congrArg (κ.pullMul (h s₁ w₁ z₁) (h s₂ w₂ z₂) (h s₃ w₃ z₃)) hp
  have h₃ := E.pullMul_pulledProduct_triangle hF' hface hG q κ₀ ht ha p (h s₁ w₁ z₁) (h s₂ w₂ z₂)
    (h s₃ w₃ z₃)
  exact h₁.trans (h₂.symm.trans h₃)

omit hE h𝒬 hP hG' in
include hface in
/-- The loop over an edge of a triangle. -/
theorem comp_eq_face_comp {c : L'' ⟶ L'} {d : L' ⟶ L} {g : L'' ⟶ L} {a : Fin 3 ↪o Fin (n + 2)}
    {e : Fin 2 ↪o Fin 3} {f : Fin 2 ↪o Fin (n + 2)} {q'' : Q n ⟶ L''}
    (x : q'' ≫ c = face (m := 1) a ≫ q') (s : c ≫ d = g) (w : q' ≫ d = face (m := 0) e ≫ q)
    (hf : ∀ i, f i = a (e i)) : q'' ≫ g = face (m := 0) f ≫ q := by
  obtain rfl : f = e.trans a := RelEmbedding.ext hf
  rw [← s, ← Category.assoc, x, Category.assoc, w, ← Category.assoc, hface (l := 0)]

include hface in
/-- **Associative products of pullbacks** have associative pairs. -/
theorem IsPairOf.associates {U V S : 𝒟} {p : StepPair P (G.obj M) (G.obj N) (G.obj U)}
    {r : StepPair P (G.obj U) (G.obj O) (G.obj S)} {p' : StepPair P (G.obj N) (G.obj O) (G.obj V)}
    {r' : StepPair P (G.obj M) (G.obj V) (G.obj S)} {y y₁ y' y₁'}
    (hp : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y) (hr : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ r y₁)
    (hp' : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p' y') (hr' : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ r' y₁')
    {a a' b b' : Fin 3 ↪o Fin 4} {f₀₁ f₁₂ f₂₃ f₀₂ f₁₃ f₀₃ : Fin 2 ↪o Fin 4}
    (h₀₁₂ : IsTriangle a f₀₁ f₁₂ f₀₂) (h₁₂₃ : IsTriangle a' f₁₂ f₂₃ f₁₃)
    (h₀₂₃ : IsTriangle b f₀₂ f₂₃ f₀₃) (h₀₁₃ : IsTriangle b' f₀₁ f₁₃ f₀₃) {q'' : Q 2 ⟶ L''}
    {c₀ c₁ c₂ c₃ : L'' ⟶ L'} (x₀ : q'' ≫ c₀ = face (m := 1) a' ≫ q')
    (x₁ : q'' ≫ c₁ = face (m := 1) b ≫ q') (x₂ : q'' ≫ c₂ = face (m := 1) b' ≫ q')
    (x₃ : q'' ≫ c₃ = face (m := 1) a ≫ q') {g₀₁ g₁₂ g₂₃ g₀₂ g₁₃ g₀₃ : L'' ⟶ L}
    (s₁ : c₃ ≫ d₁ = g₀₁) (s₂ : c₃ ≫ d₂ = g₁₂) (s₃ : c₃ ≫ d₃ = g₀₂) (t₁ : c₁ ≫ d₁ = g₀₂)
    (t₂ : c₁ ≫ d₂ = g₂₃) (t₃ : c₁ ≫ d₃ = g₀₃) (u₁ : c₀ ≫ d₁ = g₁₂) (u₂ : c₀ ≫ d₂ = g₂₃)
    (u₃ : c₀ ≫ d₃ = g₁₃) (v₁ : c₂ ≫ d₁ = g₀₁) (v₂ : c₂ ≫ d₂ = g₁₃) (v₃ : c₂ ≫ d₃ = g₀₃)
    (h : (PullbackComp.ofStrict T F hF hF').pullMul s₁ s₂ s₃ y ▷ _ ≫
        (PullbackComp.ofStrict T F hF hF').pullMul t₁ t₂ t₃ y₁ =
      (α_ _ _ _).hom ≫ _ ◁ (PullbackComp.ofStrict T F hF hF').pullMul u₁ u₂ u₃ y' ≫
        (PullbackComp.ofStrict T F hF hF').pullMul v₁ v₂ v₃ y₁') : p.Associates r p' r' (𝟙 _) := by
  have z₀₁ : q'' ≫ g₀₁ = face (m := 0) f₀₁ ≫ q := comp_eq_face_comp hface q x₃ s₁ w₁ fun i =>
    (h₀₁₂.first i).trans (congrArg a (ht.first i)).symm
  have z₁₂ : q'' ≫ g₁₂ = face (m := 0) f₁₂ ≫ q := comp_eq_face_comp hface q x₃ s₂ w₂ fun i =>
    (h₀₁₂.last i).trans (congrArg a (ht.last i)).symm
  have z₀₂ : q'' ≫ g₀₂ = face (m := 0) f₀₂ ≫ q := comp_eq_face_comp hface q x₃ s₃ w₃
    (Fin.forall_fin_two.2 ⟨h₀₁₂.start.trans (congrArg a ht.start).symm,
      h₀₁₂.stop.trans (congrArg a ht.stop).symm⟩)
  have z₂₃ : q'' ≫ g₂₃ = face (m := 0) f₂₃ ≫ q := comp_eq_face_comp hface q x₀ u₂ w₂ fun i =>
    (h₁₂₃.last i).trans (congrArg a' (ht.last i)).symm
  have z₁₃ : q'' ≫ g₁₃ = face (m := 0) f₁₃ ≫ q := comp_eq_face_comp hface q x₀ u₃ w₃
    (Fin.forall_fin_two.2 ⟨h₁₂₃.start.trans (congrArg a' ht.start).symm,
      h₁₂₃.stop.trans (congrArg a' ht.stop).symm⟩)
  have z₀₃ : q'' ≫ g₀₃ = face (m := 0) f₀₃ ≫ q := comp_eq_face_comp hface q x₁ t₃ w₃
    (Fin.forall_fin_two.2 ⟨h₀₂₃.start.trans (congrArg b ht.start).symm,
      h₀₂₃.stop.trans (congrArg b ht.stop).symm⟩)
  refine associates_of_pulledProduct hF' hG q κ₀ hE h𝒬 hP hG' h₀₁₂ h₁₂₃ h₀₂₃ h₀₁₃ ?_
  rw [← hp.pullMul_eq hF' hface hG q κ₀ ht w₁ w₂ w₃ h₀₁₂ x₃ s₁ s₂ s₃ z₀₁ z₁₂ z₀₂,
    ← hr.pullMul_eq hF' hface hG q κ₀ ht w₁ w₂ w₃ h₀₂₃ x₁ t₁ t₂ t₃ z₀₂ z₂₃ z₀₃,
    ← hp'.pullMul_eq hF' hface hG q κ₀ ht w₁ w₂ w₃ h₁₂₃ x₀ u₁ u₂ u₃ z₁₂ z₂₃ z₁₃,
    ← hr'.pullMul_eq hF' hface hG q κ₀ ht w₁ w₂ w₃ h₀₁₃ x₂ v₁ v₂ v₃ z₀₁ z₁₃ z₀₃]
  exact PullbackComp.pullMul_assoc _ z₀₁ z₁₂ z₂₃ z₀₂ z₁₃ z₀₃ h

omit hE h𝒬 hP hG' in
/-- A product followed by a map. -/
theorem IsPairOf.comp {O' : 𝒟} {p : StepPair P (G.obj M) (G.obj N) (G.obj O)} {y}
    (hp : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y) (f : O ⟶ O') :
    IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ (p.comp (G.map f) (hG f))
      (y ≫ (colourMap (hF d₃)).map (A.map f)) := by
  have h := E.colourHom_comp_product p (obj_eq_steps hG M) (obj_eq_steps hG N) (obj_eq_steps hG O)
    ht (obj_eq_steps hG M) (obj_eq_steps hG N) (obj_eq_steps hG O')
    (IsHomLift.id (obj_eq_steps hG M)) (IsHomLift.id (obj_eq_steps hG N)) (hG f)
    (StepPair.induces_comp (p := p) (hG f))
  rw [colourHom_id, colourHom_id] at h
  have h' := (tensor_comp_homCongr_iff (a' := 𝟙 _) (b' := 𝟙 _) (i₁ := E.placeIso hF' hG q κ₀ e₁ M)
    (i₂ := E.placeIso hF' hG q κ₀ e₂ N) (k₁ := E.placeIso hF' hG q κ₀ e₁ M)
    (k₂ := E.placeIso hF' hG q κ₀ e₂ N) ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (E.placeIso_naturality hF' hG q κ₀ e₃ f)).2 h
  rw [id_tensorHom_id, Category.id_comp] at h'
  exact h'.trans ((congrArg (· ≫ _) hp).trans
    ((PullbackComp.ofStrict T F hF hF').pullMul_comp_map w₁ w₂ w₃ y (A.map f)).symm)

/-- **A pair is universal** when the pullback of its product is a universal arrow for the pullback
along the outer edge. -/
theorem IsPairOf.isUniversal {p : StepPair P (G.obj M) (G.obj N) (G.obj O)} {y}
    (hp : IsPairOf hF' hG q κ₀ ht w₁ w₂ w₃ p y)
    (hy : (colourMap (hF (face (m := 0) e₃))).IsUniversalArrowTo
      ((PullbackComp.ofStrict T F hF hF').pullMul w₁ w₂ w₃ y ≫
        ((PullbackComp.ofStrict T F hF hF').iso rfl (A.obj O)).inv)) : p.IsUniversal := by
  exact isUniversal_of_product hE h𝒬 hP (obj_eq_steps hG M) (obj_eq_steps hG N)
    (obj_eq_steps hG O) (hG' M) (hG' N) (hG' O) ht (isUniversalArrowTo_of_homCongr
      (i := tensorIso (E.placeIso hF' hG q κ₀ e₁ M) (E.placeIso hF' hG q κ₀ e₂ N))
      (u := κ₀.app O) (l := (PullbackComp.ofStrict T F hF hF').iso rfl (A.obj O))
      ((congrArg (fun f => (colourMap (hF (face (m := 0) e₃))).IsUniversalArrowTo (f ≫ Iso.inv _))
        hp).mpr hy))

end Products

section Functor

variable {E} {k : Type*} [Field k] [IsAlgClosed k] [Preadditive 𝒟] [Linear k 𝒟] [MonoidalCategory 𝒟]
  [MonoidalPreadditive 𝒟] [MonoidalLinear k 𝒟] [TensorCat.IsLocallyFinite k 𝒟]
  [TensorCat.IsSemisimple 𝒟] [Simple (𝟙_ 𝒟)]
  {𝒬 : ObjectProperty 𝒳} (hE : E.DetectsArrows 𝒬) (h𝒬 : IsTupleClass P 𝒬)
  (hP : HasStepTuples P) (hG' : ∀ M, 𝒬 (G.obj M)) {e₁ e₂ e₃ : Fin 2 ↪o Fin 3}
  (ht : IsTriangle (OrderIso.refl (Fin 3)).toOrderEmbedding e₁ e₂ e₃) {L' L'' : ℬ} {q' : Q 1 ⟶ L'}
  {d₁ d₂ d₃ : L' ⟶ L} (w₁ : q' ≫ d₁ = face (m := 0) e₁ ≫ q) (w₂ : q' ≫ d₂ = face (m := 0) e₂ ≫ q)
  (w₃ : q' ≫ d₃ = face (m := 0) e₃ ≫ q)
  {a a' b b' : Fin 3 ↪o Fin 4} {f₀₁ f₁₂ f₂₃ f₀₂ f₁₃ f₀₃ : Fin 2 ↪o Fin 4}
  (h₀₁₂ : IsTriangle a f₀₁ f₁₂ f₀₂) (h₁₂₃ : IsTriangle a' f₁₂ f₂₃ f₁₃)
  (h₀₂₃ : IsTriangle b f₀₂ f₂₃ f₀₃) (h₀₁₃ : IsTriangle b' f₀₁ f₁₃ f₀₃) {q'' : Q 2 ⟶ L''}
  {c₀ c₁ c₂ c₃ : L'' ⟶ L'} (x₀ : q'' ≫ c₀ = face (m := 1) a' ≫ q')
  (x₁ : q'' ≫ c₁ = face (m := 1) b ≫ q') (x₂ : q'' ≫ c₂ = face (m := 1) b' ≫ q')
  (x₃ : q'' ≫ c₃ = face (m := 1) a ≫ q') {g₀₁ g₁₂ g₂₃ g₀₂ g₁₃ g₀₃ : L'' ⟶ L}
  (s₁ : c₃ ≫ d₁ = g₀₁) (s₂ : c₃ ≫ d₂ = g₁₂) (s₃ : c₃ ≫ d₃ = g₀₂) (t₁ : c₁ ≫ d₁ = g₀₂)
  (t₂ : c₁ ≫ d₂ = g₂₃) (t₃ : c₁ ≫ d₃ = g₀₃) (u₁ : c₀ ≫ d₁ = g₁₂) (u₂ : c₀ ≫ d₂ = g₂₃)
  (u₃ : c₀ ≫ d₃ = g₁₃) (v₁ : c₂ ≫ d₁ = g₀₁) (v₂ : c₂ ≫ d₂ = g₁₃) (v₃ : c₂ ≫ d₃ = g₀₃)

include hface κ₀ hE h𝒬 hP hG' ht h₀₁₂ h₁₂₃ h₀₂₃ h₀₁₃ x₀ x₁ x₂ x₃ in
/-- **Products of pullbacks at all levels make a functor monoidal over one label.** -/
theorem exists_oneLabelFunctor_of_products
    (hG'' : ∀ {V W : 𝒟} (g : G.obj V ⟶ G.obj W), P.IsHomLift (𝟙 (steps 1)) g → ∃! f, G.map f = g)
    {μ : ℕ × ℕ × ℕ → ∀ V W : 𝒟, (colourMap (hF d₁)).obj (A.obj V) ⊗
      (colourMap (hF d₂)).obj (A.obj W) ⟶ (colourMap (hF d₃)).obj (A.obj (V ⊗ W))}
    (hμ : ∀ l {V V' W W' : 𝒟} (f : V ⟶ V') (g : W ⟶ W'),
      ((colourMap (hF d₁)).map (A.map f) ⊗ₘ (colourMap (hF d₂)).map (A.map g)) ≫ μ l V' W' =
        μ l V W ≫ (colourMap (hF d₃)).map (A.map (f ⊗ₘ g)))
    (t : ℕ → ℕ → ℕ → ℕ → k)
    (hassoc : ∀ U V W : 𝒟, ∃ n, ∀ i₀ i₁ i₂ i₃, i₀ + n ≤ i₁ ∧ i₁ + n ≤ i₂ ∧ i₂ + n ≤ i₃ →
      (PullbackComp.ofStrict T F hF hF').pullMul s₁ s₂ s₃ (μ (i₁, i₂, i₃) U V) ▷ _ ≫
        (PullbackComp.ofStrict T F hF hF').pullMul t₁ t₂ t₃ (μ (i₀, i₁, i₃) (U ⊗ V) W) ≫
          (colourMap (hF g₀₃)).map (A.map (t i₀ i₁ i₂ i₃ • (α_ U V W).hom)) =
      (α_ _ _ _).hom ≫
        _ ◁ (PullbackComp.ofStrict T F hF hF').pullMul u₁ u₂ u₃ (μ (i₀, i₁, i₂) V W) ≫
          (PullbackComp.ofStrict T F hF hF').pullMul v₁ v₂ v₃ (μ (i₀, i₂, i₃) U (V ⊗ W)))
    (hinj : ∀ V W : 𝒟, ∃ n, ∀ l ∈ wideTriples n, ∀ f : V ⊗ W ⟶ V ⊗ W,
      μ l V W ≫ (colourMap (hF d₃)).map (A.map f) = μ l V W ≫ (colourMap (hF d₃)).map (A.map 0) →
        f = 0)
    (huniv : ∀ V W : 𝒟, ∃ x : (colourMap (hF d₁)).obj (A.obj V) ⊗
        (colourMap (hF d₂)).obj (A.obj W) ⟶ (colourMap (hF d₃)).obj (A.obj (V ⊗ W)),
      (∀ y, ∃ f : V ⊗ W ⟶ V ⊗ W, x ≫ (colourMap (hF d₃)).map (A.map f) = y) ∧
        (colourMap (hF (face (m := 0) e₃))).IsUniversalArrowTo
          ((PullbackComp.ofStrict T F hF hF').pullMul w₁ w₂ w₃ x ≫
            ((PullbackComp.ofStrict T F hF hF').iso rfl (A.obj (V ⊗ W))).inv)) :
    ∃ S : OneLabelFunctor 𝒟 P, S.toFunctor = G := by
  choose p hp using fun l V W =>
    exists_isPairOf hF' hG q κ₀ hE h𝒬 hP hG' ht w₁ w₂ w₃ (μ l V W)
  refine exists_oneLabelFunctor_of_stepPairs hP hG hG'' p (fun V W => ?_)
    (fun V V' W W' => ⟨0, fun l _ f g => (hp l V W).induces hF' hG q κ₀ hE h𝒬 hP hG' ht w₁ w₂ w₃
      (hp l V' W') (hμ l f g)⟩) t fun U V W => (hassoc U V W).imp fun n h i₀ i₁ i₂ i₃ hi => ?_
  · obtain ⟨x, hx, hx'⟩ := huniv V W
    refine (hinj V W).imp fun n h l hl => ?_
    obtain ⟨f, hf⟩ := hx (μ l V W)
    have := TensorCat.IsLocallyFinite.finite_hom (k := k) (V ⊗ W) (V ⊗ W)
    have : IsIso f := isIso_of_comp_ne_zero k fun g hg => h l hl g (by
      simp only [← hf, Category.assoc, ← Functor.map_comp, hg, Limits.comp_zero])
    have hf' : μ l V W ≫ (colourMap (hF d₃)).map (A.map (inv f)) = x := by
      rw [← hf, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have hu := ((hp l V W).comp hF' hG q κ₀ ht w₁ w₂ w₃ (inv f)).isUniversal hF' hG q κ₀ hE h𝒬 hP
      hG' ht w₁ w₂ w₃ (hf' ▸ hx')
    have hm := (StepPair.isUniversal_comp (p := (p l V W).comp _ (hG (inv f)))
      (hG f)).isStronglyCocartesian_mul
    have e : ((p l V W).mul ≫ G.map (inv f)) ≫ G.map f = (p l V W).mul := by
      rw [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
    exact ⟨(congrArg (P.IsStronglyCocartesian (convolveSteps 1)) e).mp hm⟩
  · let κ := PullbackComp.ofStrict T F hF hF'
    have h' := (hp (i₁, i₂, i₃) U V).associates hF' hface hG q κ₀ hE h𝒬 hP hG' ht w₁ w₂ w₃
      ((hp (i₀, i₁, i₃) (U ⊗ V) W).comp hF' hG q κ₀ ht w₁ w₂ w₃ (t i₀ i₁ i₂ i₃ • (α_ U V W).hom))
      (hp (i₀, i₁, i₂) V W) (hp (i₀, i₂, i₃) U (V ⊗ W)) h₀₁₂ h₁₂₃ h₀₂₃ h₀₁₃ x₀ x₁ x₂ x₃ s₁ s₂ s₃ t₁
      t₂ t₃ u₁ u₂ u₃ v₁ v₂ v₃ ((congrArg (κ.pullMul s₁ s₂ s₃ (μ (i₁, i₂, i₃) U V) ▷ _ ≫ ·)
        (κ.pullMul_comp_map t₁ t₂ t₃ (μ (i₀, i₁, i₃) (U ⊗ V) W) _)).trans (h i₀ i₁ i₂ i₃ hi))
    intro T a b l r ha hb hl hr hab l₁ l₂ r₁ r₂
    have := h' a b l r ha hb hl hr hab l₁ l₂ r₁ r₂
    rwa [Category.comp_id] at this

end Functor

end PlacedValues

end SatakeTheory

end
