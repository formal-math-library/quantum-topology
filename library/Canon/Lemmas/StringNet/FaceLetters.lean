import Canon.Lemmas.StringNet.WordPairing
import Canon.StringNet.FaceDuality

/-!
# The pairing of a face and its letters

The pairing of the two orientations of a face depends on the signs and labels of its sides alone.
Read backwards, with the opposite signs, the two factors change places.

## Main definitions

* `StringNet.faceLetters`: the signs and labels of the sides of a face.

## Main results

* `StringNet.faceDuality_congr`: faces with the same letters have the same pairing.
* `StringNet.faceDuality_reverse`: the pairing of the letters read backwards.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {C : Type u} {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : Orientation M)

/-- The letters of a face: the signs and the labels of its sides, from the first side onwards. -/
noncomputable def faceLetters (X : E → C) (base : F → D) (f : F) : List (Bool × C) :=
  (walk M (base f)).map fun d => (o.1 d, X (M.edge d))

/-- The letters of the face with the opposite orientation are read backwards, with the opposite
signs. -/
theorem faceLetters_mirror (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 f =
      (faceLetters M o X base.1 f).reverse.map fun p => (!p.1, p.2) := by
  change (walk M.mirror (M.rot (base.1 f))).map _ = _
  rw [walk_mirror_rot M (M' := M.mirror) rfl rfl, faceLetters, ← List.map_reverse, List.map_map,
    List.map_map]
  exact List.map_congr_left fun d _ => Prod.ext (o.2 d) (congrArg X (M.edge_flip_eq d))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The word of a face is the product of its letters. -/
theorem boundaryWord_eq_letters (X : E → C) (base : F → D) (f : F) :
    boundaryWord M o base X f = listObj (fun p => signed p.1 p.2) (faceLetters M o X base f) :=
  (listObj_map (fun p : Bool × C => signed p.1 p.2) (fun d => (o.1 d, X (M.edge d))) _).symm

/-- The word of a face with the opposite orientation is the product of its letters read backwards,
with the opposite signs. -/
theorem boundaryWord_mirror_eq_letters (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f})
    (f : F) : boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f =
      listObj (fun p => signed (!p.1) p.2) (faceLetters M o X base.1 f).reverse := by
  rw [boundaryWord_mirror, faceLetters, ← List.map_reverse, listObj_map]
  exact congrArg (fun g => listObj g _) (funext fun d =>
    congrArg₂ signed (o.2 d) (congrArg X (M.edge_flip_eq d)))

variable [PivotalCategoryB C]

/-- The evaluation of a face is the nested evaluation of its letters. -/
theorem heq_wordDuality_letters (X : E → C) (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    HEq (wordDuality M o X base f).evaluation
      (wordEval (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
        (fun p => signedDuality p.1 p.2) (faceLetters M o X base.1 f)) := by
  have key : ∀ {T T' B : C} (e : T = T') (ε : T' ⊗ B ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ B ≫ ε) ε := by
    rintro T T' B rfl ε
    simp
  have hg : ∀ d, leg M o X (M.flip d) = signed (!o.1 d) (X (M.edge d)) := fun d =>
    congrArg₂ signed (o.2 d) (congrArg X (M.edge_flip_eq d))
  refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
  have h₁ := heq_wordEval_congr id (legDuality M o X) rfl (funext hg)
    (p := fun d => signedDuality (o.1 d) (X (M.edge d))) (fun d => key _ _) (walk M (base.1 f))
  rw [List.map_id] at h₁
  exact h₁.trans (heq_wordEval_map (fun d => (o.1 d, X (M.edge d)))
    (h := fun p : Bool × C => signed p.1 p.2) (h' := fun p => signed (!p.1) p.2)
    (fun p => signedDuality p.1 p.2) (fun d => signedDuality (o.1 d) (X (M.edge d)))
    (fun _ => rfl) _).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]
  {M o} {D' V' E' F' : Type t'} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
  {o' : Orientation M'} {X : E → C} {X' : E' → C} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f : F} {f' : F'}
  {φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
  {ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f}
  {φ' : 𝟙_ C ⟶ boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1 X' f'}
  {ψ' : 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f'}

/-- Two faces with the same letters have the same pairing. -/
theorem faceDuality_congr (h : faceLetters M' o' X' base'.1 f' = faceLetters M o X base.1 f)
    (hφ : HEq φ' φ) (hψ : HEq ψ' ψ) :
    faceDuality M' o' k X' base' f' φ' ψ' = faceDuality M o k X base f φ ψ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec]
  refine pairing_congr ?_ ?_ ?_ hφ hψ
  · rw [boundaryWord_eq_letters, boundaryWord_eq_letters, h]
  · rw [boundaryWord_mirror_eq_letters, boundaryWord_mirror_eq_letters, h]
  · refine (heq_wordDuality_letters M' o' X' base' f').trans ?_
    rw [h]
    exact (heq_wordDuality_letters M o X base f).symm

/-- When the letters of a face are those of another one read backwards, with the opposite signs, the
two factors of the pairing change places. -/
theorem faceDuality_reverse [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : faceLetters M' o' X' base'.1 f' =
      (faceLetters M o X base.1 f).reverse.map fun p => (!p.1, p.2))
    (hφ : HEq φ' ψ) (hψ : HEq ψ' φ) :
    faceDuality M' o' k X' base' f' φ' ψ' = faceDuality M o k X base f φ ψ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec]
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  let l := faceLetters M o X base.1 f
  have hA := boundaryWord_eq_letters M o X base.1 f
  have hB := boundaryWord_mirror_eq_letters M o X base f
  have hA' : boundaryWord M' o' base'.1 X' f' =
      listObj (fun p : Bool × C => signed (!p.1) p.2) l.reverse := by
    rw [boundaryWord_eq_letters, h, listObj_map]
  have hB' : boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1 X' f' =
      listObj (fun p : Bool × C => signed p.1 p.2) l.reverse.reverse := by
    rw [boundaryWord_mirror_eq_letters, h, ← List.map_reverse, listObj_map]
    simp only [Bool.not_not]
    rfl
  have hb : ∀ (b : Bool) (Z : C), HEq (signedDuality (!b) Z).evaluation
      (signedDualityBack b Z).evaluation := by
    rintro (_ | _) Z <;> rfl
  have h' : HEq (wordDuality M' o' X' base' f').evaluation
      (wordEval (fun p : Bool × C => signed (!p.1) p.2) (fun p => signed p.1 p.2)
        (fun p => signedDualityBack p.1 p.2) l.reverse) := by
    refine (heq_wordDuality_letters M' o' X' base' f').trans ?_
    rw [h]
    exact heq_wordEval_congr (fun p : Bool × C => (!p.1, p.2)) _ rfl
      (funext fun p => by rw [Bool.not_not]) (fun p => hb _ _) _
  rw [pairing_congr hA' hB' h' (φ' := φ' ≫ eqToHom hB') (key _ _).symm (ψ' := ψ' ≫ eqToHom hA')
      (key _ _).symm,
    pairing_congr hA hB (heq_wordDuality_letters M o X base f) (φ' := φ ≫ eqToHom hB)
      (key _ _).symm (ψ' := ψ ≫ eqToHom hA) (key _ _).symm]
  have hψ' : ψ' ≫ eqToHom hA' = φ ≫ eqToHom hB :=
    eq_of_heq ((key _ _).trans (hψ.trans (key _ _).symm))
  rw [hψ']
  exact (signed_pairing_symm hunit Prod.fst Prod.snd l (φ ≫ eqToHom hB) (ψ ≫ eqToHom hA) _
    (((key _ _).trans hφ).trans (key _ _).symm)).symm

end StringNet
