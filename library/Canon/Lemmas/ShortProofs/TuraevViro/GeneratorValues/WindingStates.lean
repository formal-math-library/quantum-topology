/-
The states of the tube with one or two edges, and the steps of the flip on them.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingFamilies
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingFlip

/-!
# The states of the tube under the steps of the flip

Over a labelling of the old decomposition with a vertex at each of its 2-cells, a colour of each
new edge and morphisms between the words of the two discs give states of the tube with one and
with two edges.  The steps of the flip carry these states to one another.

## Main definitions

* `tubeState`, `tubeStateTurned`: the states of the tube, linear in the vertex of the tube.
* `windState`, `windStateTurned`: the states of the tube with two edges.

## Main results

* `tubeInsertion_tprod`: the insertion of the tube on the states of a labelling.
* `rebaseState_tubeState`, `rebaseState_windStateTurned`: the two changes of first sides.
* `eraseEdgeState_windState`, `eraseEdgeState_windStateTurned`: the two erasures.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct
open TuraevViro.Excision (discWordTurn eraseEdgeState eraseEdgeState_tprod rebaseState
  rebaseState_tprod)

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A vertex of a tube through transports of the two words. -/
theorem bend_tensor_transport {A A' K B B' K' : C} (η : 𝟙_ C ⟶ K ⊗ K') (p : K ⟶ A ⊗ (K ⊗ B))
    (hA : A = A') (hB : B = B') (e : A ⊗ (K ⊗ (B ⊗ K')) = A' ⊗ (K ⊗ (B' ⊗ K'))) :
    (η ≫ p ▷ K' ≫ (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom) ≫ eqToHom e =
      η ≫ (p ≫ eqToHom (show A ⊗ (K ⊗ B) = A' ⊗ (K ⊗ B') by rw [hA, hB])) ▷ K' ≫
        (α_ _ _ _).hom ≫ A' ◁ (α_ _ _ _).hom := by
  subst hA hB
  simp

/-- The transports of the two words, as one transport. -/
theorem eqToHom_tensor_transport {A A' K B B' K' : C} (hA : A = A') (hB : B = B')
    (e : A ⊗ (K ⊗ (B ⊗ K')) = A' ⊗ (K ⊗ (B' ⊗ K'))) :
    (eqToHom hA ⊗ₘ K ◁ (eqToHom hB ▷ K')) = eqToHom e := by
  subst hA hB
  simp

/-- The flipped morphism of the tube through transports of the two words. -/
theorem flip_transport {A A' K L B B' : C} (hA : A = A') (hB : B = B') (gK : K ⟶ A ⊗ L)
    (β' : L ⟶ K ⊗ B) (eK : K ⊗ B = K ⊗ B') (e : A ⊗ (L ⊗ B) = A' ⊗ (L ⊗ B')) :
    (β' ≫ eqToHom eK) ≫ (gK ≫ eqToHom (congrArg (· ⊗ L) hA)) ▷ B' ≫ (α_ A' L B').hom =
      (β' ≫ gK ▷ B ≫ (α_ A L B).hom) ≫ eqToHom e := by
  subst hA hB
  simp

/-- The completed morphism of the tube through transports of the two words. -/
theorem complete_transport {A A' K L B B' : C} (hA : A = A') (hB : B = B')
    (s : K ⟶ A ⊗ (K ⊗ B)) (β : K ⊗ B ⟶ L) (β' : L ⟶ K ⊗ B) (eK : K ⊗ B = K ⊗ B') :
    (s ≫ eqToHom (show A ⊗ (K ⊗ B) = A' ⊗ (K ⊗ B') by rw [hA, hB])) ≫
        A' ◁ ((eqToHom eK.symm ≫ β) ≫ β' ≫ eqToHom eK) =
      (s ≫ A ◁ (β ≫ β')) ≫ eqToHom (show A ⊗ (K ⊗ B) = A' ⊗ (K ⊗ B') by rw [hA, hB]) := by
  subst hA hB
  simp

/-- The first morphism of the tube through transports of the two words. -/
theorem left_transport {A A' K L B B' : C} (hA : A = A') (hB : B = B') (s : K ⟶ A ⊗ (K ⊗ B))
    (β : K ⊗ B ⟶ L) (eK : K ⊗ B = K ⊗ B') :
    (s ≫ eqToHom (show A ⊗ (K ⊗ B) = A' ⊗ (K ⊗ B') by rw [hA, hB])) ≫
        A' ◁ (eqToHom eK.symm ≫ β) =
      (s ≫ A ◁ β) ≫ eqToHom (congrArg (· ⊗ L) hA) := by
  subst hA hB
  simp

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

variable (k) in
/-- The vertex bent from a morphism, linear in the morphism. -/
def bendLinear {K Kd W W' U Z Z' : C} (η : 𝟙_ C ⟶ Kd ⊗ K) (p : W ⟶ W') (q : W' ⟶ U)
    (r : Kd ⊗ U ⟶ Z) (r' : Z ⟶ Z') : (K ⟶ W) →ₗ[k] (𝟙_ C ⟶ Z') where
  toFun s := ((η ≫ Kd ◁ ((s ≫ p) ≫ q)) ≫ r) ≫ r'
  map_add' s s' := by simp
  map_smul' c s := by simp

end Transport

/-- A finite sum of scaled linear maps, applied. -/
theorem finsum_smul_linearMap_apply {R : Type*} [CommSemiring R] {A B : Type*} [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] {ι : Type*} [Fintype ι] (c : ι → R)
    (L : ι → A →ₗ[R] B) (x : A) : (∑ᶠ i, c i • L i) x = ∑ i, c i • L i x := by
  simp [finsum_eq_sum_of_fintype]

section States

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)
  (o : StringNet.Orientation M) {Y : F → Option (Center C)}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The first sides of the other 2-cells on the tube. -/
theorem tubeBase_of_ne (a : {a : F // a ≠ g}) (_ : a.1 ≠ f) :
    (tubeBase M base h).1 a = Sum.inl (base.1 a.1) :=
  rfl

/-- The first sides of the other 2-cells on the tube, read from the edge backwards. -/
theorem tubeBase'_of_ne (a : {a : F // a ≠ g}) (ha : a.1 ≠ f) :
    (tubeBase' M base h).1 a = Sum.inl (base.1 a.1) := by
  classical
  exact if_neg ha

/-- The first sides of the other 2-cells of the tube with two edges, first edge first. -/
theorem windBase₂_of_ne (a : F) (hf : a ≠ f) (hg : a ≠ g) :
    (windBase₂ M base h).1 a = Sum.inl (Sum.inl (base.1 a)) := by
  classical
  exact (if_neg hf).trans (if_neg hg)

/-- The first sides of the other 2-cells of the tube with two edges, second edge first. -/
theorem windBase₁_of_ne (a : F) (hf : a ≠ f) (hg : a ≠ g) :
    (windBase₁ M base h).1 a = Sum.inl (Sum.inl (base.1 a)) := by
  classical
  exact (if_neg hf).trans (if_neg hg)

variable (lT : E ⊕ PUnit.{t + 1} → SimpleClass C)
  (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
    (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) a))

open Classical in
/-- The states of the tube, linear in the vertex of the tube. -/
def tubeState : (𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
      ((lT (Sum.inr PUnit.unit)).out ⊗ (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g ⊗
        ((lT (Sum.inr PUnit.unit)).outᘁ : C)))) →ₗ[k]
    extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
      (tubeColours f g Y) :=
  discLabelIncl k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
      (tubeColours f g Y) lT ∘ₗ
    (PiTensorProduct.tprod k).toLinearMap
        (tubeFamily base h o (fun e => (lT e).out) (tubeBase M base h) (tubeBase_of_ne base h) ψ 0)
        ⟨f, h⟩ ∘ₗ
    Linear.rightComp k _ ((tubeWordIso o h fun e => (lT e).out).hom ≫
      eqToHom (discWord_tubeColours h Y _).symm)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The states of the tube on a vertex. -/
theorem tubeState_apply (c : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
      ((lT (Sum.inr PUnit.unit)).out ⊗ (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g ⊗
        ((lT (Sum.inr PUnit.unit)).outᘁ : C)))) :
    tubeState k base h o lT ψ c =
      discLabelIncl k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) lT (PiTensorProduct.tprod k
          (tubeFamily base h o (fun e => (lT e).out) (tubeBase M base h) (tubeBase_of_ne base h) ψ
            (c ≫ (tubeWordIso o h fun e => (lT e).out).hom))) := by
  classical
  rw [tubeFamily_eq_update base h o _ _ _ _ _ 0]
  simp [tubeState, MultilinearMap.toLinearMap_apply]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The word of an old 2-cell in the tube. -/
theorem boundaryWord_eq_tubeWord (T : E ⊕ PUnit.{t + 1} → C) (c : F) :
    boundaryWord M o base.1 (fun e => T (Sum.inl e)) c =
      listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
        ((walk M (base.1 c)).map Sum.inl) :=
  listObj_eq_of_map (P' := leg M o fun e => T (Sum.inl e))
    (P := leg (tubeMap M base h) (tubeOrientation base o h) T) (ι := Sum.inl) (fun _ => rfl) rfl

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The word of the tube from the edge backwards is that at its first side there. -/
theorem boundaryWord_tubeBase' (T : E ⊕ PUnit.{t + 1} → C) :
    listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
        (walk (tubeMap M base h) (Sum.inr true)) =
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h).1 T
        ⟨f, h⟩ := by
  classical
  exact congrArg (fun d => listObj (leg (tubeMap M base h) (tubeOrientation base o h) T)
    (walk (tubeMap M base h) d)) (if_pos rfl).symm

open Classical in
/-- The states of the tube read from the edge backwards, linear in the morphism of the tube. -/
def tubeStateTurned : ((lT (Sum.inr PUnit.unit)).out ⟶
      boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
        ((lT (Sum.inr PUnit.unit)).out ⊗
          boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g)) →ₗ[k]
    extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h)
      (tubeColours f g Y) :=
  discLabelIncl k (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h)
      (tubeColours f g Y) lT ∘ₗ
    (PiTensorProduct.tprod k).toLinearMap
        (tubeFamily base h o (fun e => (lT e).out) (tubeBase' M base h) (tubeBase'_of_ne base h)
          ψ 0) ⟨f, h⟩ ∘ₗ
    bendLinear k (pivotalCoevaluation (lT (Sum.inr PUnit.unit)).out)
      (eqToHom (congrArg₂ (fun A B => A ⊗ ((lT (Sum.inr PUnit.unit)).out ⊗ B))
        (boundaryWord_eq_tubeWord base h o (fun e => (lT e).out) f)
        (boundaryWord_eq_tubeWord base h o (fun e => (lT e).out) g)))
      (appIso (leg (tubeMap M base h) (tubeOrientation base o h) fun e => (lT e).out)
        ((walk M (base.1 f)).map Sum.inl)
        (Sum.inr false :: (walk M (base.1 g)).map Sum.inl)).inv
      (eqToHom (congrArg (listObj (leg (tubeMap M base h) (tubeOrientation base o h)
        fun e => (lT e).out)) (walk_tubeBase' M base h).symm))
      (eqToHom ((boundaryWord_tubeBase' base h o fun e => (lT e).out).trans
        (discWord_tubeColours h Y _).symm))

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The states of the tube read from the edge backwards, on a morphism. -/
theorem tubeStateTurned_apply (s : (lT (Sum.inr PUnit.unit)).out ⟶
      boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
        ((lT (Sum.inr PUnit.unit)).out ⊗
          boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g)) :
    tubeStateTurned k base h o lT ψ s =
      discLabelIncl k (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h)
        (tubeColours f g Y) lT (PiTensorProduct.tprod k
          (tubeFamily base h o (fun e => (lT e).out) (tubeBase' M base h) (tubeBase'_of_ne base h) ψ
            (tubeVertexTurned base h o (fun e => (lT e).out) (s ≫ eqToHom (congrArg₂
                (fun A B => A ⊗ ((lT (Sum.inr PUnit.unit)).out ⊗ B))
                (boundaryWord_eq_tubeWord base h o (fun e => (lT e).out) f)
                (boundaryWord_eq_tubeWord base h o (fun e => (lT e).out) g))) ≫
              eqToHom (boundaryWord_tubeBase' base h o fun e => (lT e).out)))) := by
  classical
  rw [tubeFamily_eq_update base h o _ _ _ _ _ 0]
  refine congrArg (fun χ => discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase' M base h) (tubeColours f g Y) lT (PiTensorProduct.tprod k
      (Function.update (tubeFamily base h o (fun e => (lT e).out) (tubeBase' M base h)
        (tubeBase'_of_ne base h) ψ 0) ⟨f, h⟩ χ))) ?_
  exact ((congrArg (_ ≫ ·) (eqToHom_trans _ _).symm).trans (Category.assoc _ _ _).symm)

variable (lW : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → SimpleClass C)
  (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
    (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) a))

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The first sides of the two 2-cells, first edge first. -/
theorem boundaryWord_windBase₂ (X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C) :
    listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inl (Sum.inr true))) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X f ∧
    listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inl (Sum.inr false))) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₂ M base h).1 X g := by
  classical
  constructor <;> refine congrArg (fun d => listObj
    (leg (windMap M base h) (windOrientation base h o) X) (walk (windMap M base h) d)) ?_
  · exact (if_pos rfl).symm
  · exact ((if_neg h.symm).trans (if_pos rfl)).symm

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The first sides of the two 2-cells, second edge first. -/
theorem boundaryWord_windBase₁ (X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C) :
    listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inr false)) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X f ∧
    listObj (leg (windMap M base h) (windOrientation base h o) X)
        (walk (windMap M base h) (Sum.inr true)) =
      boundaryWord (windMap M base h) (windOrientation base h o) (windBase₁ M base h).1 X g := by
  classical
  constructor <;> refine congrArg (fun d => listObj
    (leg (windMap M base h) (windOrientation base h o) X) (walk (windMap M base h) d)) ?_
  · exact (if_pos rfl).symm
  · exact ((if_neg h.symm).trans (if_pos rfl)).symm

variable {Yc : F → Option (Center C)} (hYc : ∀ a, Yc a = windColours f g Y a)
  (gK : (lW (Sum.inl (Sum.inr PUnit.unit))).out ⟶
    boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ⊗
      (lW (Sum.inr PUnit.unit)).out)
  (b' : (lW (Sum.inr PUnit.unit)).out ⟶ (lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
    boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g)

/-- The state of the tube with two edges, read from the first edge. -/
def windState :
    extendedStateSpace k C (windMap M base h) (windOrientation base h o) (windBase₂ M base h) Yc :=
  discLabelIncl k (windMap M base h) (windOrientation base h o) (windBase₂ M base h) Yc lW
    (PiTensorProduct.tprod k (windFamily base h o (fun e => (lW e).out) hYc (windBase₂ M base h)
      (windBase₂_of_ne base h) φ
      (windVertexLeft base h o (fun e => (lW e).out)
          (gK ≫ eqToHom (congrArg (· ⊗ (lW (Sum.inr PUnit.unit)).out)
            (boundaryWord_eq_windWord base h o (fun e => (lW e).out) f))) ≫
        eqToHom (boundaryWord_windBase₂ base h o fun e => (lW e).out).1)
      (windVertexRight base h o (fun e => (lW e).out)
          (b' ≫ eqToHom (congrArg ((lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗ ·)
            (boundaryWord_eq_windWord base h o (fun e => (lW e).out) g))) ≫
        eqToHom (boundaryWord_windBase₂ base h o fun e => (lW e).out).2)))

/-- The state of the tube with two edges, read from the second edge. -/
def windStateTurned :
    extendedStateSpace k C (windMap M base h) (windOrientation base h o) (windBase₁ M base h) Yc :=
  discLabelIncl k (windMap M base h) (windOrientation base h o) (windBase₁ M base h) Yc lW
    (PiTensorProduct.tprod k (windFamily base h o (fun e => (lW e).out) hYc (windBase₁ M base h)
      (windBase₁_of_ne base h) φ
      (windVertexLeftTurned base h o (fun e => (lW e).out)
          (gK ≫ eqToHom (congrArg (· ⊗ (lW (Sum.inr PUnit.unit)).out)
            (boundaryWord_eq_windWord base h o (fun e => (lW e).out) f))) ≫
        eqToHom (boundaryWord_windBase₁ base h o fun e => (lW e).out).1)
      (windVertexRightTurned base h o (fun e => (lW e).out)
          (b' ≫ eqToHom (congrArg ((lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗ ·)
            (boundaryWord_eq_windWord base h o (fun e => (lW e).out) g))) ≫
        eqToHom (boundaryWord_windBase₁ base h o fun e => (lW e).out).2)))

end States

section Steps

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)
  (o : StringNet.Orientation M) {Y : F → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [Preadditive C] [MonoidalPreadditive C] [IsSpherical C] in
/-- A turned vertex through a transport of its list. -/
theorem turnWalk_eqToHom {D₁ V₁ E₁ F₁ : Type t} [Finite D₁]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} (A : D₁ → C) {d d₁ d' d₁' : D₁} (e : d = d₁)
    (e' : d' = d₁') (hd₁ : M₁.face d₁ = M₁.face d₁') (hd : M₁.face d = M₁.face d')
    (χ : 𝟙_ C ⟶ listObj A (walk M₁ d)) :
    turnWalk M₁ A hd₁ (χ ≫ eqToHom (by rw [e])) = turnWalk M₁ A hd χ ≫ eqToHom (by rw [e']) := by
  subst e e'
  simp

omit [IsSpherical C] in
/-- **The states of the tube read from its edge, backwards.** -/
theorem rebaseState_tubeState (lT : E ⊕ PUnit.{t + 1} → SimpleClass C)
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) a))
    (s : (lT (Sum.inr PUnit.unit)).out ⟶
      boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
        ((lT (Sum.inr PUnit.unit)).out ⊗
          boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g))
    (hY : ∀ a, tubeColours f g Y a ≠ none → (tubeBase M base h).1 a = (tubeBase' M base h).1 a) :
    rebaseState k (base := tubeBase M base h) (base' := tubeBase' M base h)
        (tubeOrientation base o h) (tubeColours f g Y) hY r
        (tubeState k base h o lT ψ (η_ (lT (Sum.inr PUnit.unit)).out
            ((lT (Sum.inr PUnit.unit)).outᘁ : C) ≫ s ▷ ((lT (Sum.inr PUnit.unit)).outᘁ : C) ≫
          (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom)) =
      tubeStateTurned k base h o lT ψ s := by
  classical
  let T : E ⊕ PUnit.{t + 1} → C := fun e => (lT e).out
  have hA := boundaryWord_eq_tubeWord base h o T f
  have hB := boundaryWord_eq_tubeWord base h o T g
  rw [tubeState_apply, rebaseState_tprod, tubeStateTurned_apply]
  refine congrArg (fun φ' => discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase' M base h) (tubeColours f g Y) lT (PiTensorProduct.tprod k φ')) (funext fun a => ?_)
  refine discWordTurn_tubeFamily base h o T (tubeBase M base h) (tubeBase_of_ne base h) ψ _
    (tubeBase' M base h) (tubeBase'_of_ne base h) hY ?_ a
  have hd : (tubeBase' M base h).1 ⟨f, h⟩ = Sum.inr true := if_pos rfl
  have hw : (η_ (lT (Sum.inr PUnit.unit)).out ((lT (Sum.inr PUnit.unit)).outᘁ : C) ≫
      s ▷ ((lT (Sum.inr PUnit.unit)).outᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) ≫
        (tubeWordIso o h T).hom =
      ((η_ (lT (Sum.inr PUnit.unit)).out ((lT (Sum.inr PUnit.unit)).outᘁ : C) ≫
        (s ≫ eqToHom (congrArg₂ (fun A B => A ⊗ ((lT (Sum.inr PUnit.unit)).out ⊗ B)) hA hB)) ▷
            ((lT (Sum.inr PUnit.unit)).outᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) ≫
        (tubeListIso (leg (tubeMap M base h) (tubeOrientation base o h) T)
          (walk_tubeMap M base h)).hom) ≫ eqToHom rfl := by
    rw [← bend_tensor_transport _ s hA hB (congrArg₂ (fun A B =>
      A ⊗ ((lT (Sum.inr PUnit.unit)).out ⊗ (B ⊗ ((lT (Sum.inr PUnit.unit)).outᘁ : C)))) hA hB)]
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (congrArg (· ≫ _)
      (eqToHom_tensor_transport (K := (lT (Sum.inr PUnit.unit)).out)
        (K' := ((lT (Sum.inr PUnit.unit)).outᘁ : C)) hA hB _))
  refine (congrArg _ hw).trans ((turnWalk_eqToHom (M₁ := tubeMap M base h) _
    (d := (Sum.inl (base.1 f))) rfl hd.symm _ (((tubeBase M base h).2 ⟨f, h⟩).trans
      (((tubeBase' M base h).2 ⟨f, h⟩).symm.trans (congrArg _ hd))) _).trans ?_)
  exact congrArg (· ≫ eqToHom _) (turnWalk_tubeVertex base h o T _ _)

omit [IsSpherical C] in
/-- **The states of the tube with two edges read from the first edge.** -/
theorem rebaseState_windStateTurned (lW : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → SimpleClass C)
    (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) a))
    {Yc : F → Option (Center C)} (hYc : ∀ a, Yc a = windColours f g Y a)
    (gK : (lW (Sum.inl (Sum.inr PUnit.unit))).out ⟶
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ⊗
        (lW (Sum.inr PUnit.unit)).out)
    (b' : (lW (Sum.inr PUnit.unit)).out ⟶ (lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g)
    (hY : ∀ a, Yc a ≠ none → (windBase₁ M base h).1 a = (windBase₂ M base h).1 a) :
    rebaseState k (base := windBase₁ M base h) (base' := windBase₂ M base h)
        (windOrientation base h o) Yc hY r (windStateTurned k base h o lW φ hYc gK b') =
      windState k base h o lW φ hYc gK b' := by
  classical
  let X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C := fun e => (lW e).out
  have h1f : (windBase₁ M base h).1 f = Sum.inr false := if_pos rfl
  have h1g : (windBase₁ M base h).1 g = Sum.inr true := (if_neg h.symm).trans (if_pos rfl)
  have h2f : (windBase₂ M base h).1 f = Sum.inl (Sum.inr true) := if_pos rfl
  have h2g : (windBase₂ M base h).1 g = Sum.inl (Sum.inr false) :=
    (if_neg h.symm).trans (if_pos rfl)
  have hf : (windMap M base h).face (Sum.inl (Sum.inr true)) =
      (windMap M base h).face (Sum.inr false) := rfl
  have hg : (windMap M base h).face (Sum.inl (Sum.inr false)) =
      (windMap M base h).face (Sum.inr true) := rfl
  rw [windStateTurned, rebaseState_tprod, windState]
  refine congrArg (fun φ' => discLabelIncl k (windMap M base h) (windOrientation base h o)
    (windBase₂ M base h) Yc lW (PiTensorProduct.tprod k φ')) (funext fun a => ?_)
  refine discWordTurn_windFamily base h o X hYc (windBase₁ M base h) (windBase₁_of_ne base h) φ _ _
    (windBase₂ M base h) (windBase₂_of_ne base h) hY ?_ ?_ a
  · refine (turnWalk_eqToHom (M₁ := windMap M base h) _ h1f.symm h2f.symm _ hf.symm _).trans ?_
    refine congrArg (· ≫ eqToHom _) ?_
    refine (congrArg _ (turnWalk_windVertexLeft base h o X hf _).symm).trans ?_
    exact (turnWalk_trans (M := windMap M base h) _ hf hf.symm _).trans (turnWalk_self _ _ _)
  · refine (turnWalk_eqToHom (M₁ := windMap M base h) _ h1g.symm h2g.symm _ hg.symm _).trans ?_
    refine congrArg (· ≫ eqToHom _) ?_
    refine (congrArg _ (turnWalk_windVertexRight base h o X hg _).symm).trans ?_
    exact (turnWalk_trans (M := windMap M base h) _ hg hg.symm _).trans (turnWalk_self _ _ _)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- **The states of the tube with two edges with equal colours.** -/
theorem colourCast_windState (lW : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → SimpleClass C)
    (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) a))
    {Yc Yc' : F → Option (Center C)} (hYc : ∀ a, Yc a = windColours f g Y a)
    (hYc' : ∀ a, Yc' a = windColours f g Y a) (hY : ∀ a, Yc a = Yc' a)
    (gK : (lW (Sum.inl (Sum.inr PUnit.unit))).out ⟶
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ⊗
        (lW (Sum.inr PUnit.unit)).out)
    (b' : (lW (Sum.inr PUnit.unit)).out ⟶ (lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g) :
    colourCast k (windMap M base h) (windOrientation base h o) (windBase₂ M base h) hY
        (windState k base h o lW φ hYc gK b') =
      windState k base h o lW φ hYc' gK b' := by
  obtain rfl : Yc = Yc' := funext hY
  rfl

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The states of the tube with equal labels. -/
theorem tubeState_congr {lT lT' : E ⊕ PUnit.{t + 1} → SimpleClass C} (hl : lT = lT')
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) a))
    (c : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
      ((lT (Sum.inr PUnit.unit)).out ⊗ (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g ⊗
        ((lT (Sum.inr PUnit.unit)).outᘁ : C)))) :
    tubeState k base h o lT ψ c =
      tubeState k base h o lT' (fun a => ψ a ≫ eqToHom (by rw [hl]))
        (c ≫ eqToHom (by rw [hl])) := by
  subst hl
  simp

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **The insertion of the tube on the vertices of a labelling.** -/
theorem tubeInsertion_tprod [Fintype (SimpleClass C)] {z₁ z₂ : Center C} (hf : Y f = some z₁)
    (hg : Y g = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) (l : E → SimpleClass C)
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => (l e).out) a)) :
    tubeInsertion k o h Y hf hg π r.1
        (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      ∑ κ : SimpleClass C, r.1 κ • tubeState k base h o (Sum.elim l fun _ => κ) ψ
        (circleVertex z₂
          (contractLeg (A := z₁.1) (B := z₂.1) π.f
            (ψ f ≫ eqToHom (congrArg (discWord · _) hf)))
          (ψ g ≫ eqToHom (congrArg (discWord · _) hg)) κ.out) := by
  classical
  refine (DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
    ⨂[k] a : F, (𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => (l e).out) a)))
    k l (PiTensorProduct.tprod k ψ)).trans ?_
  refine (finsum_smul_linearMap_apply _ _ _).trans (Finset.sum_congr rfl fun κ _ => ?_)
  refine congrArg (r.1 κ • ·) ?_
  refine Eq.trans (LinearMap.comp_apply (DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
    (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
      (tubeBase M base h) (tubeColours f g Y) fun e => (l e).out) (Sum.elim l fun _ => κ)) _ _) ?_
  refine (congrArg _
    (tubeTensor_tprod k o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) hf hg π ψ)).trans ?_
  refine Eq.trans ?_ (tubeState_apply k base h o (Sum.elim l fun _ => κ) ψ _).symm
  refine congrArg (fun φ' => discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase M base h) (tubeColours f g Y) _ (PiTensorProduct.tprod k φ')) (funext fun a => ?_)
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    rw [Function.update_self]
    exact (Category.assoc _ _ _).symm.trans
      (tubeFamily_tube base h o (fun e => (Sum.elim l (fun _ => κ) e).out) (tubeBase M base h)
        (tubeBase_of_ne base h) ψ _).symm
  · have ha' : a.1 ≠ f := fun e => ha (Subtype.ext e)
    rw [Function.update_of_ne ha]
    refine (congrArg (ψ a.1 ≫ ·) (dif_neg ha')).trans ?_
    exact (tubeFamily_of_ne base h o (fun e => (Sum.elim l (fun _ => κ) e).out) (tubeBase M base h)
      (tubeBase_of_ne base h) ψ _ a ha').symm

omit [IsSpherical C] in
/-- **Erasing the first edge** of the tube with two edges. -/
theorem eraseEdgeState_windState (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))
    (lW : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → SimpleClass C)
    (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) a))
    (gK : (lW (Sum.inl (Sum.inr PUnit.unit))).out ⟶
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ⊗
        (lW (Sum.inr PUnit.unit)).out)
    (b' : (lW (Sum.inr PUnit.unit)).out ⟶ (lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g) :
    eraseEdgeState k (eraseCompatible_windMap_inclusion base h o hv) (tubeColours f g Y)
        (tubeColours_faceMap_inclusion_face base h hv Y) r
        (windState k base h o lW φ (tubeColours_faceMap_inclusion base h hv Y) gK b') =
      r.1 (lW (Sum.inl (Sum.inr PUnit.unit))) •
        tubeState k base h o (fun e => lW (Sum.map Sum.inl id e)) φ
          (η_ (lW (Sum.inr PUnit.unit)).out ((lW (Sum.inr PUnit.unit)).outᘁ : C) ≫
            (b' ≫ gK ▷ _ ≫ (α_ _ _ _).hom) ▷ ((lW (Sum.inr PUnit.unit)).outᘁ : C) ≫
            (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) := by
  classical
  let X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C := fun e => (lW e).out
  let T : E ⊕ PUnit.{t + 1} → C := fun e => X (Sum.map Sum.inl id e)
  have hA := boundaryWord_eq_windWord base h o X f
  have hB := boundaryWord_eq_windWord base h o X g
  have hA' := boundaryWord_eq_tubeWord base h o T f
  have hB' := boundaryWord_eq_tubeWord base h o T g
  have hl : (fun e => lW ((windMap_isEdgeErasure_inclusion M base h hv).edgeMap e)) =
      fun e => lW (Sum.map Sum.inl id e) := funext fun e => by
    obtain ⟨x, rfl⟩ := (tubeMap M base h).edge_surjective e
    refine congrArg lW (((windMap_isEdgeErasure_inclusion M base h hv).edgeMap_edge x).trans ?_)
    rcases x with x | (_ | _) <;> rfl
  refine (eraseEdgeState_tprod k (eraseCompatible_windMap_inclusion base h o hv)
    (tubeColours f g Y) (tubeColours_faceMap_inclusion_face base h hv Y) r lW _).trans ?_
  refine congrArg (r.1 (lW (Sum.inl (Sum.inr PUnit.unit))) • ·) ?_
  refine (discLabelIncl_congr k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
    (tubeColours f g Y) hl _).trans ?_
  refine Eq.trans ?_ (tubeState_apply k base h o (fun e => lW (Sum.map Sum.inl id e)) φ _).symm
  refine congrArg (fun φ' => discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase M base h) (tubeColours f g Y) _ (PiTensorProduct.tprod k φ')) (funext fun a => ?_)
  refine (congrArg (· ≫ eqToHom _) (discEraseVertex_windFamily_first base h o X φ hv
    (tubeColours_faceMap_inclusion base h hv Y) (windBase₂_of_ne base h) (tubeBase_of_ne base h) _ _
    (boundaryWord_windBase₂ base h o X).1 (boundaryWord_windBase₂ base h o X).2
    (congrArg₂ (fun A B => A ⊗ (X (Sum.inr PUnit.unit) ⊗
      (B ⊗ ((X (Sum.inr PUnit.unit))ᘁ : C)))) (hA.symm.trans hA') (hB.symm.trans hB'))
    a (congrArg (fun Z : E ⊕ PUnit.{t + 1} → SimpleClass C =>
      discWord (tubeColours f g Y a) (boundaryWord (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h).1 (fun e => (Z e).out) a)) hl.symm))).trans ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans
    (eqToHom_refl _ _))).trans (Category.comp_id _))).trans ?_
  refine congrArg (fun c => tubeFamily base h o T (tubeBase M base h) (tubeBase_of_ne base h) φ c
    a) ?_
  refine (congrArg (fun p => (η_ (X (Sum.inr PUnit.unit)) ((X (Sum.inr PUnit.unit))ᘁ : C) ≫
      p ▷ ((X (Sum.inr PUnit.unit))ᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ (α_ _ _ _).hom) ≫ _)
    (flip_transport hA hB gK b' _
      (congrArg₂ (fun A B => A ⊗ (X (Sum.inr PUnit.unit) ⊗ B)) hA hB))).trans ?_
  refine (congrArg (· ≫ _) (bend_tensor_transport _ _ hA hB
    (congrArg₂ (fun A B => A ⊗ (X (Sum.inr PUnit.unit) ⊗
      (B ⊗ ((X (Sum.inr PUnit.unit))ᘁ : C)))) hA hB)).symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))).trans ?_
  exact congrArg (· ≫ _) (eqToHom_tensor_transport hA' hB' _).symm

omit [IsSpherical C] in
/-- **Erasing the second edge** of the tube with two edges. -/
theorem eraseEdgeState_windStateTurned (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))
    (lW : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → SimpleClass C)
    (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) a))
    (s : (lW (Sum.inl (Sum.inr PUnit.unit))).out ⟶
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ⊗
        ((lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
          boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g))
    (β : (lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
        boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g ⟶
      (lW (Sum.inr PUnit.unit)).out)
    (β' : (lW (Sum.inr PUnit.unit)).out ⟶ (lW (Sum.inl (Sum.inr PUnit.unit))).out ⊗
      boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g) :
    eraseEdgeState k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
        (tubeColours_faceMap_face base h hv Y) r
        (windStateTurned k base h o lW φ (tubeColours_faceMap base h hv Y) (s ≫ _ ◁ β) β') =
      r.1 (lW (Sum.inr PUnit.unit)) •
        tubeStateTurned k base h o (fun e => lW (Sum.inl e)) φ (s ≫ _ ◁ (β ≫ β')) := by
  classical
  let X : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → C := fun e => (lW e).out
  let T : E ⊕ PUnit.{t + 1} → C := fun e => X (Sum.inl e)
  have hA := boundaryWord_eq_windWord base h o X f
  have hB := boundaryWord_eq_windWord base h o X g
  have hA' := boundaryWord_eq_tubeWord base h o T f
  have hB' := boundaryWord_eq_tubeWord base h o T g
  have hl : (fun e => lW ((windMap_isEdgeErasure M base h hv).edgeMap e)) =
      fun e => lW (Sum.inl e) := funext fun e => by
    obtain ⟨x, rfl⟩ := (tubeMap M base h).edge_surjective e
    exact congrArg lW ((windMap_isEdgeErasure M base h hv).edgeMap_edge x)
  refine (eraseEdgeState_tprod k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
    (tubeColours_faceMap_face base h hv Y) r lW _).trans ?_
  refine congrArg (r.1 (lW (Sum.inr PUnit.unit)) • ·) ?_
  refine (discLabelIncl_congr k (tubeMap M base h) (tubeOrientation base o h) (tubeBase' M base h)
    (tubeColours f g Y) hl _).trans ?_
  rw [tubeStateTurned_apply]
  refine congrArg (fun φ' => discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase' M base h) (tubeColours f g Y) _ (PiTensorProduct.tprod k φ')) (funext fun a => ?_)
  have hgK : (s ≫ boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ◁ β) ≫
      eqToHom (congrArg (· ⊗ X (Sum.inr PUnit.unit)) hA) =
      (s ≫ eqToHom (congrArg₂ (fun A B => A ⊗ (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ B)) hA hB)) ≫
        windWord base h o X f ◁
          (eqToHom (congrArg (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ ·) hB).symm ≫ β) :=
    (left_transport hA hB s β (congrArg (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ ·) hB)).symm
  rw [hgK]
  refine (congrArg (· ≫ eqToHom _) (discEraseVertex_windFamily_second base h o X φ hv
    (tubeColours_faceMap base h hv Y) (windBase₁_of_ne base h) (tubeBase'_of_ne base h) _ _ _
    (boundaryWord_windBase₁ base h o X).1 (boundaryWord_windBase₁ base h o X).2
    (congrArg₂ (fun A B => A ⊗ (X (Sum.inl (Sum.inr PUnit.unit)) ⊗ B)) (hA.symm.trans hA')
      (hB.symm.trans hB'))
    (boundaryWord_tubeBase' base h o T)
    a (congrArg (fun Z : E ⊕ PUnit.{t + 1} → SimpleClass C =>
      discWord (tubeColours f g Y a) (boundaryWord (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase' M base h).1 (fun e => (Z e).out) a)) hl.symm))).trans ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans
    (eqToHom_refl _ _))).trans (Category.comp_id _))).trans ?_
  refine congrArg (fun c => tubeFamily base h o T (tubeBase' M base h) (tubeBase'_of_ne base h) φ
    (tubeVertexTurned base h o T c ≫ eqToHom (boundaryWord_tubeBase' base h o T)) a) ?_
  refine (congrArg (· ≫ _) (complete_transport hA hB s β β' _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

end Steps

end ShortProofs.TuraevViroExtended
