/-
The letters of the faces when an edge is erased.
-/
import Canon.Lemmas.StringNet.EdgeAdd
import Canon.Lemmas.StringNet.SphereJoinMirror

/-!
# The letters of the faces when an edge is erased

When an edge is erased, the letters of the new face are those of the two faces at the edge without
the letters of the edge. The other faces keep their letters.

## Main results

* `StringNet.EraseCompatible.exists_letters`: the letters.
* `StringNet.EraseCompatible.exists_joinLast`: colours seen from outside, joined in the new face.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- **The letters of the faces when an edge is erased.** -/
theorem EraseCompatible.exists_letters (hc : EraseCompatible M M' ι d o o' base base')
    (X : E → C) : ∃ A B : List (Bool × C),
      faceLetters M o X base (M.face d) = (o.1 d, X (M.edge d)) :: A ∧
      faceLetters M o X base (M.face (M.flip d)) = (!o.1 d, X (M.edge d)) :: B ∧
      (∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d →
        faceLetters M' o' (fun e => X (hc.1.edgeMap e)) base' f = A ++ B) ∧
      ∀ f, ι (base' f) ≠ (M.rot⁻¹ * M.flip) d →
        faceLetters M' o' (fun e => X (hc.1.edgeMap e)) base' f =
          faceLetters M o X base (M.face (ι (base' f))) := by
  have hm {f : F'} {l : List D} (h : (walk M' (base' f)).map ι = l) :
      faceLetters M' o' (fun e => X (hc.1.edgeMap e)) base' f =
        l.map fun d => (o.1 d, X (M.edge d)) := by
    rw [← h, List.map_map]
    exact List.map_congr_left fun x _ =>
      Prod.ext (hc.2.1 x) (congrArg X (hc.1.edgeMap_edge x))
  refine ⟨(walk M d).tail.map fun d => (o.1 d, X (M.edge d)),
    (walk M (M.flip d)).tail.map fun d => (o.1 d, X (M.edge d)), ?_, ?_, fun f hf => ?_,
    fun f hf => hm (hc.map_walk_old f hf)⟩
  · rw [faceLetters, hc.walk_face]
    rfl
  · rw [faceLetters, hc.walk_face_flip, List.map_cons, o.2 d, M.edge_flip_eq]
  · rw [hm (hc.map_walk_new f hf), List.map_append]

/-- **Colours seen from outside are joined** in the new face when an edge is erased, along the last
legs of the two colours at the edge. -/
theorem EraseCompatible.exists_joinLast [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (hc : EraseCompatible M M' ι d o o' base.1 base'.1) (X : E → C)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) :
    ∃ (A B : List (Bool × C))
      (φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(!o.1 d, X (M.edge d))]))
      (φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ [(o.1 d, X (M.edge d))]))
      (φ' : ∀ f, 𝟙_ C ⟶ boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1
        (fun e => X (hc.1.edgeMap e)) f),
      faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 (M.face d) =
        A ++ [(!o.1 d, X (M.edge d))] ∧
      faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 (M.face (M.flip d)) =
        B ++ [(o.1 d, X (M.edge d))] ∧
      HEq φ₁ (φ (M.face d)) ∧ HEq φ₂ (φ (M.face (M.flip d))) ∧
      HEq (φ' (hc.1.faceMap (M.face d))) (joinLastWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂) ∧
      ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → HEq (φ' (hc.1.faceMap f)) (φ f) := by
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  obtain ⟨A, B, hA, hB, hnew, hold⟩ := hc.exists_letters X
  have hA' : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 (M.face d) =
      (A.reverse.map fun p => (!p.1, p.2)) ++ [(!o.1 d, X (M.edge d))] := by
    rw [faceLetters_mirror, hA, List.reverse_cons, List.map_append]
    rfl
  have hB' : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1
      (M.face (M.flip d)) = (B.reverse.map fun p => (!p.1, p.2)) ++ [(o.1 d, X (M.edge d))] := by
    rw [faceLetters_mirror, hB, List.reverse_cons, List.map_append, List.map_singleton,
      Bool.not_not]
  have h₁ := boundaryWord_eq_letters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1
    (M.face d)
  have h₂ := boundaryWord_eq_letters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1
    (M.face (M.flip d))
  rw [hA'] at h₁
  rw [hB'] at h₂
  have hφ : ∀ g : F', ∃ χ : 𝟙_ C ⟶ boundaryWord M'.mirror (mirrorOrientation M' o')
      (mirrorBase M' base').1 (fun e => X (hc.1.edgeMap e)) g,
      (g = hc.1.faceMap (M.face d) → HEq χ (joinLastWords (o.1 d) (X (M.edge d)) _ _
        (φ (M.face d) ≫ eqToHom h₁) (φ (M.face (M.flip d)) ≫ eqToHom h₂))) ∧
      ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → hc.1.faceMap f = g → HEq χ (φ f) := by
    intro g
    obtain ⟨f, rfl⟩ := hc.1.faceMap_surjective g
    by_cases hf : hc.1.faceMap f = hc.1.faceMap (M.face d)
    · refine ⟨joinLastWords (o.1 d) (X (M.edge d)) _ _ (φ (M.face d) ≫ eqToHom h₁)
        (φ (M.face (M.flip d)) ≫ eqToHom h₂) ≫ eqToHom ?_, fun _ => key _ _, fun f' h₁ h₂ e => ?_⟩
      · rw [boundaryWord_eq_letters, faceLetters_mirror, hf, hnew _ hc.new_faceMap,
          List.reverse_append, List.map_append]
      · rw [hf, hc.1.faceMap_eq_iff] at e
        exact (e.elim h₁ fun e => e.1.elim h₁ h₂).elim
    · have h₁ : f ≠ M.face d := fun e => hf (by rw [e])
      have h₂ : f ≠ M.face (M.flip d) := fun e => hf (by
        rw [e, hc.1.faceMap_flip_erased, hc.1.faceMap_erased])
      refine ⟨φ f ≫ eqToHom ?_, fun e => absurd e hf, fun f' h₃ h₄ e => ?_⟩
      · rw [boundaryWord_eq_letters, boundaryWord_eq_letters, faceLetters_mirror,
          faceLetters_mirror, hold _ (hc.not_new_faceMap f h₁ h₂), hc.face_base'_faceMap f h₁ h₂]
      · obtain rfl : f' = f := ((hc.1.faceMap_eq_iff _ _).1 e).elim id
          fun e => (e.1.elim h₃ h₄).elim
        exact key _ _
  choose φ' hφ₁ hφ₂ using hφ
  exact ⟨_, _, _, _, φ', hA', hB', key _ _, key _ _, hφ₁ _ rfl, fun f hf hf' => hφ₂ _ f hf hf' rfl⟩

end StringNet
