import Canon.Lemmas.StringNet.UnitPairing
import Canon.Lemmas.StringNet.WordPairing
import Canon.StringNet.FaceDuality

/-!
# The colours of the empty graph on the two orientations of a face

## Main results

* `StringNet.faceDuality_unit`: they pair to one.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour of the empty graph depends on the signs along the word alone. -/
theorem heq_unitWordIso_congr {D D' : Type*} {s : D → Bool} {s' : D' → Bool} {w : List D}
    {w' : List D'} (h : w.map s = w'.map s') :
    HEq (unitWordIso (C := C) s w).inv (unitWordIso (C := C) s' w').inv := by
  have h₁ := heq_unitWordIso_map (C := C) s (fun x : Bool => x) w
  have h₂ := heq_unitWordIso_map (C := C) s' (fun x : Bool => x) w'
  rw [h] at h₁
  exact h₁.symm.trans h₂

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- The colours of the empty graph on a map and on its mirror image pair to one. -/
theorem faceDuality_unit (base : {b : F → D // ∀ f, M.face (b f) = f}) (f : F) :
    faceDuality M o k (fun _ => 𝟙_ C) base f
      (unitWordIso (mirrorOrientation M o).1 (walk M.mirror ((mirrorBase M base).1 f))).inv
      (unitWordIso o.1 (walk M (base.1 f))).inv = 1 := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  refine smul_id_injective k h1 ?_
  change _ • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, one_smul]
  have key : ∀ {T T' A : C} (e : T = T') (ε : T' ⊗ A ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ A ≫ ε) ε := by
    rintro T T' A rfl ε
    simp
  have hsd : ∀ {b₁ : Bool} {T : C} (e : T = signed (!b₁) (𝟙_ C)),
      HEq ((eqToIso e).hom ▷ signed b₁ (𝟙_ C) ≫ (signedDuality b₁ (𝟙_ C)).evaluation)
        (signedDuality b₁ (𝟙_ C)).evaluation := by
    rintro b₁ T rfl
    simp
  have hg' : (fun d => leg M o (fun _ => 𝟙_ C) (M.flip d)) =
      fun d => signed (!o.1 d) (𝟙_ C) := funext fun d => congrArg (fun b => signed b _) (o.2 d)
  have he : HEq (wordDuality M o (fun _ => 𝟙_ C) base f).evaluation
      (wordEval (fun d => signed (o.1 d) (𝟙_ C)) (fun d => signed (!o.1 d) (𝟙_ C))
        (fun d => signedDuality (o.1 d) (𝟙_ C)) (walk M (base.1 f))) := by
    refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
    have h := heq_wordEval_congr id (legDuality M o fun _ => 𝟙_ C) rfl hg'
      (p := fun d => signedDuality (o.1 d) (𝟙_ C)) (fun d => hsd _) (walk M (base.1 f))
    rw [List.map_id] at h
    exact h
  have hw : (walk M.mirror ((mirrorBase M base).1 f)).map (mirrorOrientation M o).1 =
      (walk M (base.1 f)).reverse.map fun d => !o.1 d := by
    change (walk M.mirror (M.rot (base.1 f))).map o.1 = _
    rw [walk_mirror_rot M (M' := M.mirror) rfl rfl, List.map_map]
    exact congrArg (fun g => List.map g _) (funext o.2)
  have hB : boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 (fun _ => 𝟙_ C) f =
      listObj (fun d => signed (!o.1 d) (𝟙_ C)) (walk M (base.1 f)).reverse := by
    rw [boundaryWord_mirror, hg']
  rw [pairing_congr rfl hB he (heq_unitWordIso_congr hw) HEq.rfl]
  exact unitWord_pairing o.1 _

end StringNet
