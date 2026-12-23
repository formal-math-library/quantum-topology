import Canon.Lemmas.Supplements.IdentificationSpace.PathSimplices
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Join

/-!
# The extension of a simplex by the end of a cocone

A homotopy coherent simplex with a cocone to an object `Z` is extended by the vertex `Z`, and the
cocone by the projection of the resolution of `Z`.

## Main definitions

* `Supplements.IdentificationSpace.PathCocone.extend`: the extended simplex.
* `Supplements.IdentificationSpace.PathCocone.extendCocone`: the extended cocone.
-/

universe v u

open CategoryTheory FurtherProofs.MultifusionClassification

namespace Supplements.IdentificationSpace.PathCocone

variable {W : Type u} [Category.{v} W] {D : PathData W} {I : Type} [Preorder I]
  {σ : PathSimplex D I} {Z : W} (c : PathCocone σ Z)

theorem le_back : ∀ x : Join I Unit, x ≤ .back ()
  | .front _ => trivial
  | .back _ => le_rfl

variable (σ Z) in
/-- The objects of the extension. -/
abbrev extObj : Join I Unit → W
  | .front i => σ.obj i
  | .back _ => Z

/-- The morphisms of the extended cocone. -/
def extProj : ∀ x, D.Q (extObj σ Z x) ⟶ Z
  | .front i => c.hom i
  | .back _ => D.ε Z

/-- The morphisms to the last vertex. -/
noncomputable def lastHom : ∀ x : Join I Unit, D.Q (extObj σ Z x) ⟶ D.Q Z
  | .front i => (D.exists_lift (c.hom i)).choose
  | .back _ => 𝟙 _

@[reassoc (attr := simp)]
theorem lastHom_ε : ∀ x : Join I Unit, c.lastHom x ≫ D.ε Z = c.extProj x
  | .front i => (D.exists_lift (c.hom i)).choose_spec
  | .back _ => Category.id_comp _

/-- The morphisms of the extension. -/
noncomputable def extHom : ∀ {x y : Join I Unit}, x ≤ y → (D.Q (extObj σ Z x) ⟶ D.Q (extObj σ Z y))
  | .front _, .front _, p => σ.hom p
  | x, .back _, _ => c.lastHom x

/-- The paths of the extended cocone. -/
def extProjPath : ∀ {x y : Join I Unit}, x ≤ y → (D.Q (extObj σ Z x) ⟶ D.P.obj Z)
  | .front _, .front _, p => c.path p
  | x, .back _, _ => c.extProj x ≫ D.const Z

@[reassoc (attr := simp)]
theorem extProjPath_src : ∀ {x y : Join I Unit} (p : x ≤ y),
    c.extProjPath p ≫ D.src Z = c.extHom p ≫ c.extProj y
  | .front _, .front _, p => c.path_src p
  | .front _, .back _, _ | .back _, .back _, _ => by
    simp [extProjPath, extHom, extProj]

@[reassoc (attr := simp)]
theorem extProjPath_tgt : ∀ {x y : Join I Unit} (p : x ≤ y),
    c.extProjPath p ≫ D.tgt Z = c.extProj x
  | .front _, .front _, p => c.path_tgt p
  | .front _, .back _, _ | .back _, .back _, _ => by
    simp [extProjPath, extProj]

theorem exists_lastPath {x y : Join I Unit} (p : x ≤ y) :
    ∃ w : D.Q (extObj σ Z x) ⟶ D.P.obj (D.Q Z), w ≫ D.src _ = c.extHom p ≫ c.lastHom y ∧
      w ≫ D.tgt _ = c.lastHom x ∧ w ≫ D.P.map (D.ε Z) = c.extProjPath p ∧
      (c.extHom p ≫ c.lastHom y = c.lastHom x → c.extProjPath p = c.extProj x ≫ D.const Z →
        w = c.lastHom x ≫ D.const _) := by
  by_cases h : c.extHom p ≫ c.lastHom y = c.lastHom x ∧ c.extProjPath p = c.extProj x ≫ D.const Z
  · exact ⟨c.lastHom x ≫ D.const _, by simp [h.1], by simp, by simp [h.2], fun _ _ => rfl⟩
  · obtain ⟨w, h₁, h₂, h₃⟩ := D.exists_lift_path (c.extProjPath p) (c.extHom p ≫ c.lastHom y)
      (c.lastHom x) (by simp) (by simp)
    exact ⟨w, h₁, h₂, h₃, fun h₄ h₅ => absurd ⟨h₄, h₅⟩ h⟩

/-- The paths to the last vertex. -/
noncomputable def lastPath {x y : Join I Unit} (p : x ≤ y) :
    D.Q (extObj σ Z x) ⟶ D.P.obj (D.Q Z) :=
  (c.exists_lastPath p).choose

section

variable {x y : Join I Unit} (p : x ≤ y)

@[reassoc (attr := simp)]
theorem lastPath_src : c.lastPath p ≫ D.src _ = c.extHom p ≫ c.lastHom y :=
  (c.exists_lastPath p).choose_spec.1

@[reassoc (attr := simp)]
theorem lastPath_tgt : c.lastPath p ≫ D.tgt _ = c.lastHom x :=
  (c.exists_lastPath p).choose_spec.2.1

@[reassoc (attr := simp)]
theorem lastPath_ε : c.lastPath p ≫ D.P.map (D.ε Z) = c.extProjPath p :=
  (c.exists_lastPath p).choose_spec.2.2.1

theorem extHom_refl : ∀ x : Join I Unit, c.extHom (le_refl x) = 𝟙 _
  | .front i => σ.hom_refl i
  | .back _ => rfl

theorem extProjPath_refl : ∀ x : Join I Unit, c.extProjPath (le_refl x) = c.extProj x ≫ D.const Z
  | .front i => c.path_refl i
  | .back _ => rfl

theorem lastPath_refl : c.lastPath (le_refl x) = c.lastHom x ≫ D.const _ :=
  (c.exists_lastPath (le_refl x)).choose_spec.2.2.2 (by simp [extHom_refl]) (c.extProjPath_refl x)

theorem lastPath_back : ∀ {x : Join I Unit} (p : x ≤ .back ()),
    c.lastPath p = c.lastHom x ≫ D.const _
  | .front _, p | .back _, p =>
    (c.exists_lastPath p).choose_spec.2.2.2 (Category.comp_id _) rfl

end

/-- The paths of the extension. -/
noncomputable def extPath : ∀ {x y z : Join I Unit}, x ≤ y → y ≤ z →
    (D.Q (extObj σ Z x) ⟶ D.P.obj (D.Q (extObj σ Z z)))
  | .front _, .front _, .front _, p, q => σ.path p q
  | .front _, .front _, .back _, p, _ | .front _, .back _, .back _, p, _
  | .back _, .back _, .back _, p, _ => c.lastPath p

@[reassoc (attr := simp)]
theorem extPath_src : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extPath p q ≫ D.src _ = c.extHom p ≫ c.extHom q
  | .front _, .front _, .front _, p, q => σ.path_src p q
  | .front _, .front _, .back _, p, _ | .front _, .back _, .back _, p, _
  | .back _, .back _, .back _, p, _ => c.lastPath_src p

@[reassoc (attr := simp)]
theorem extPath_tgt : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extPath p q ≫ D.tgt _ = c.extHom (p.trans q)
  | .front _, .front _, .front _, p, q => σ.path_tgt p q
  | .front _, .front _, .back _, p, _ | .front _, .back _, .back _, p, _
  | .back _, .back _, .back _, p, _ => c.lastPath_tgt p

/-- The squares of the extended cocone. -/
noncomputable def extProjSquare : ∀ {x y z : Join I Unit}, x ≤ y → y ≤ z →
    (D.Q (extObj σ Z x) ⟶ D.P.obj (D.P.obj Z))
  | .front _, .front _, .front _, p, q => c.square p q
  | .front _, .front _, .back _, p, _ | .front _, .back _, .back _, p, _
  | .back _, .back _, .back _, p, _ => c.extProjPath p ≫ D.P.map (D.const Z)

theorem extProjPath_back : ∀ {x : Join I Unit} (p : x ≤ .back ()),
    c.extProjPath p = c.extProj x ≫ D.const Z
  | .front _, _ | .back _, _ => rfl

theorem extPath_back : ∀ {x y : Join I Unit} (p : x ≤ y) (q : y ≤ .back ()),
    c.extPath p q = c.lastPath p
  | .front _, .front _, _, _ | .front _, .back _, _, _ | .back _, .back _, _, _ => rfl

theorem extProjSquare_back : ∀ {x y : Join I Unit} (p : x ≤ y) (q : y ≤ .back ()),
    c.extProjSquare p q = c.extProjPath p ≫ D.P.map (D.const Z)
  | .front _, .front _, _, _ | .front _, .back _, _, _ | .back _, .back _, _, _ => rfl

@[reassoc (attr := simp)]
theorem extProjSquare_src : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extProjSquare p q ≫ D.src _ = c.extHom p ≫ c.extProjPath q
  | .front _, .front _, .front _, p, q => c.square_src p q
  | .front _, .front _, .back _, p, q | .front _, .back _, .back _, p, q
  | .back _, .back _, .back _, p, q => by
    rw [extProjSquare_back, Category.assoc, D.map_src, extProjPath_src_assoc, extProjPath_back]

@[reassoc (attr := simp)]
theorem extProjSquare_tgt : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extProjSquare p q ≫ D.tgt _ = c.extProjPath (p.trans q)
  | .front _, .front _, .front _, p, q => c.square_tgt p q
  | .front _, .front _, .back _, p, q | .front _, .back _, .back _, p, q
  | .back _, .back _, .back _, p, q => by
    simp [extProjSquare_back, extProjPath_back]

@[reassoc (attr := simp)]
theorem extProjSquare_map_src : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extProjSquare p q ≫ D.P.map (D.src _) = c.extPath p q ≫ D.P.map (c.extProj z)
  | .front _, .front _, .front _, p, q => c.square_map_src p q
  | .front _, .front _, .back _, p, q | .front _, .back _, .back _, p, q
  | .back _, .back _, .back _, p, q => by
    simp [extProjSquare_back, extPath_back, extProj, ← D.P.map_comp]

@[reassoc (attr := simp)]
theorem extProjSquare_map_tgt : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extProjSquare p q ≫ D.P.map (D.tgt _) = c.extProjPath p
  | .front _, .front _, .front _, p, q => c.square_map_tgt p q
  | .front _, .front _, .back _, p, q | .front _, .back _, .back _, p, q
  | .back _, .back _, .back _, p, q => by
    simp [extProjSquare_back, ← D.P.map_comp]

theorem exists_lastSquare {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z) :
    ∃ w : D.Q (extObj σ Z x) ⟶ D.P.obj (D.P.obj (D.Q Z)), w ≫ D.src _ = c.extHom p ≫ c.lastPath q ∧
      w ≫ D.tgt _ = c.lastPath (p.trans q) ∧
      w ≫ D.P.map (D.src _) = c.extPath p q ≫ D.P.map (c.lastHom z) ∧
      w ≫ D.P.map (D.tgt _) = c.lastPath p ∧
      w ≫ D.P.map (D.P.map (D.ε Z)) = c.extProjSquare p q :=
  (D.existsUnique_lift_square _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp [← D.P.map_comp]) (by simp)).exists

/-- The squares to the last vertex. -/
noncomputable def lastSquare {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z) :
    D.Q (extObj σ Z x) ⟶ D.P.obj (D.P.obj (D.Q Z)) :=
  (c.exists_lastSquare p q).choose

section

variable {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z)

@[reassoc (attr := simp)]
theorem lastSquare_src : c.lastSquare p q ≫ D.src _ = c.extHom p ≫ c.lastPath q :=
  (c.exists_lastSquare p q).choose_spec.1

@[reassoc (attr := simp)]
theorem lastSquare_tgt : c.lastSquare p q ≫ D.tgt _ = c.lastPath (p.trans q) :=
  (c.exists_lastSquare p q).choose_spec.2.1

@[reassoc (attr := simp)]
theorem lastSquare_map_src :
    c.lastSquare p q ≫ D.P.map (D.src _) = c.extPath p q ≫ D.P.map (c.lastHom z) :=
  (c.exists_lastSquare p q).choose_spec.2.2.1

@[reassoc (attr := simp)]
theorem lastSquare_map_tgt : c.lastSquare p q ≫ D.P.map (D.tgt _) = c.lastPath p :=
  (c.exists_lastSquare p q).choose_spec.2.2.2.1

@[reassoc (attr := simp)]
theorem lastSquare_ε : c.lastSquare p q ≫ D.P.map (D.P.map (D.ε Z)) = c.extProjSquare p q :=
  (c.exists_lastSquare p q).choose_spec.2.2.2.2

end

theorem extProjSquare_refl : ∀ {x y : Join I Unit} (p : x ≤ y),
    c.extProjSquare (le_refl x) p = c.extProjPath p ≫ D.const _
  | .front _, .front _, p => c.square_refl p
  | .front _, .back _, p | .back _, .back _, p => by
    simp [extProjSquare_back, extProjPath_back, extProjPath_refl]

theorem extPath_refl_left : ∀ {x y : Join I Unit} (p : x ≤ y),
    c.extPath (le_refl x) p = c.extHom p ≫ D.const _
  | .front _, .front _, p => σ.path_refl_left p
  | .front _, .back _, _ | .back _, .back _, _ => c.lastPath_refl

theorem extPath_refl_right : ∀ {x y : Join I Unit} (p : x ≤ y),
    c.extPath p (le_refl y) = c.extHom p ≫ D.const _
  | .front _, .front _, p => σ.path_refl_right p
  | .front _, .back _, p | .back _, .back _, p => c.lastPath_back p

theorem lastSquare_refl {x y : Join I Unit} (p : x ≤ y) :
    c.lastSquare (le_refl x) p = c.lastPath p ≫ D.const _ := by
  refine PathData.square_ext (D.ε Z) ?_ ?_ ?_ ?_ ?_
  all_goals simp [extHom_refl, extPath_refl_left, lastPath_refl, extProjSquare_refl]

theorem lastSquare_back {x y : Join I Unit} (p : x ≤ y) (q : y ≤ .back ()) :
    c.lastSquare p q = c.lastPath p ≫ D.P.map (D.const _) := by
  refine PathData.square_ext (D.ε Z) ?_ ?_ ?_ ?_ ?_
  · simp [lastPath_back]
  · simp [lastPath_back]
  · simp [extPath_back, lastHom, ← D.P.map_comp]
  · simp [← D.P.map_comp]
  · rw [lastSquare_ε, extProjSquare_back, Category.assoc, ← D.P.map_comp, D.const_map,
      D.P.map_comp, lastPath_ε_assoc]

/-- The squares of the extension. -/
noncomputable def extSquare : ∀ {x y z w : Join I Unit}, x ≤ y → y ≤ z → z ≤ w →
    (D.Q (extObj σ Z x) ⟶ D.P.obj (D.P.obj (D.Q (extObj σ Z w))))
  | .front _, .front _, .front _, .front _, p, q, r => σ.square p q r
  | .front _, .front _, .front _, .back _, p, q, _ | .front _, .front _, .back _, .back _, p, q, _
  | .front _, .back _, .back _, .back _, p, q, _ | .back _, .back _, .back _, .back _, p, q, _ =>
    c.lastSquare p q

theorem extSquare_back : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ .back ()),
    c.extSquare p q r = c.lastSquare p q
  | .front _, .front _, .front _, _, _, _ | .front _, .front _, .back _, _, _, _
  | .front _, .back _, .back _, _, _, _ | .back _, .back _, .back _, _, _, _ => rfl

theorem extHom_back : ∀ {x : Join I Unit} (p : x ≤ .back ()), c.extHom p = c.lastHom x
  | .front _, _ | .back _, _ => rfl

theorem extProj_cube_back {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ .back ()) :
    D.IsCube (c.extHom p ≫ c.extProjSquare q r) (c.extProjSquare (p.trans q) r)
      (c.extPath p q ≫ D.P.map (c.extProjPath r)) (c.extProjSquare p (q.trans r))
      (c.extSquare p q r ≫ D.P.map (D.P.map (D.ε Z))) (c.extProjSquare p q) := by
  refine ⟨c.extProjSquare p q ≫ D.P.map (D.P.map (D.const Z)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, D.map_src, extProjSquare_src_assoc, extProjSquare_back]
  · rw [Category.assoc, D.map_tgt, extProjSquare_tgt_assoc, extProjSquare_back]
  · rw [Category.assoc, D.map_map_src, extProjSquare_map_src_assoc, extProjPath_back,
      D.P.map_comp]
  · rw [Category.assoc, D.map_map_tgt, extProjSquare_map_tgt_assoc, extProjSquare_back]
  · rw [extSquare_back, lastSquare_ε, Category.assoc, ← D.P.map_comp, ← D.P.map_comp, D.const_src,
      D.P.map_id, D.P.map_id, Category.comp_id]
  · rw [Category.assoc, ← D.P.map_comp, ← D.P.map_comp, D.const_tgt, D.P.map_id, D.P.map_id,
      Category.comp_id]

theorem extProj_cube : ∀ {x y z w : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ w),
    D.IsCube (c.extHom p ≫ c.extProjSquare q r) (c.extProjSquare (p.trans q) r)
      (c.extPath p q ≫ D.P.map (c.extProjPath r)) (c.extProjSquare p (q.trans r))
      (c.extSquare p q r ≫ D.P.map (D.P.map (c.extProj w))) (c.extProjSquare p q)
  | .front _, .front _, .front _, .front _, p, q, r => c.cube p q r
  | .front _, .front _, .front _, .back _, p, q, r | .front _, .front _, .back _, .back _, p, q, r
  | .front _, .back _, .back _, .back _, p, q, r | .back _, .back _, .back _, .back _, p, q, r =>
    c.extProj_cube_back p q r

@[reassoc (attr := simp)]
theorem extSquare_src : ∀ {x y z w : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ w),
    c.extSquare p q r ≫ D.src _ = c.extHom p ≫ c.extPath q r
  | .front _, .front _, .front _, .front _, p, q, r => σ.square_src p q r
  | .front _, .front _, .front _, .back _, p, q, _ | .front _, .front _, .back _, .back _, p, q, _
  | .front _, .back _, .back _, .back _, p, q, _ | .back _, .back _, .back _, .back _, p, q, _ =>
    c.lastSquare_src p q

@[reassoc (attr := simp)]
theorem extSquare_tgt : ∀ {x y z w : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ w),
    c.extSquare p q r ≫ D.tgt _ = c.extPath (p.trans q) r
  | .front _, .front _, .front _, .front _, p, q, r => σ.square_tgt p q r
  | .front _, .front _, .front _, .back _, p, q, _ | .front _, .front _, .back _, .back _, p, q, _
  | .front _, .back _, .back _, .back _, p, q, _ | .back _, .back _, .back _, .back _, p, q, _ =>
    c.lastSquare_tgt p q

@[reassoc (attr := simp)]
theorem extSquare_map_src : ∀ {x y z w : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ w),
    c.extSquare p q r ≫ D.P.map (D.src _) = c.extPath p q ≫ D.P.map (c.extHom r)
  | .front _, .front _, .front _, .front _, p, q, r => σ.square_map_src p q r
  | .front _, .front _, .front _, .back _, p, q, _ | .front _, .front _, .back _, .back _, p, q, _
  | .front _, .back _, .back _, .back _, p, q, _ | .back _, .back _, .back _, .back _, p, q, _ =>
    c.lastSquare_map_src p q

@[reassoc (attr := simp)]
theorem extSquare_map_tgt : ∀ {x y z w : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ w),
    c.extSquare p q r ≫ D.P.map (D.tgt _) = c.extPath p (q.trans r)
  | .front _, .front _, .front _, .front _, p, q, r => σ.square_map_tgt p q r
  | .front _, .front _, .front _, .back _, p, q, _ | .front _, .front _, .back _, .back _, p, q, _
  | .front _, .back _, .back _, .back _, p, q, _ | .back _, .back _, .back _, .back _, p, q, _ =>
    c.lastSquare_map_tgt p q

theorem extSquare_refl_left : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extSquare (le_refl x) p q = c.extPath p q ≫ D.const _
  | .front _, .front _, .front _, p, q => σ.square_refl_left p q
  | .front _, .front _, .back _, p, _ | .front _, .back _, .back _, p, _
  | .back _, .back _, .back _, p, _ => c.lastSquare_refl p

theorem extSquare_refl_right : ∀ {x y z : Join I Unit} (p : x ≤ y) (q : y ≤ z),
    c.extSquare p q (le_refl z) = c.extPath p q ≫ D.P.map (D.const _)
  | .front _, .front _, .front _, p, q => σ.square_refl_right p q
  | .front _, .front _, .back _, p, q | .front _, .back _, .back _, p, q
  | .back _, .back _, .back _, p, q => c.lastSquare_back p q

theorem last_cube {x y z w : Join I Unit} (p : x ≤ y) (q : y ≤ z) (r : z ≤ w) :
    D.IsCube (c.extHom p ≫ c.lastSquare q r) (c.lastSquare (p.trans q) r)
      (c.extPath p q ≫ D.P.map (c.lastPath r)) (c.lastSquare p (q.trans r))
      (c.extSquare p q r ≫ D.P.map (D.P.map (c.lastHom w))) (c.lastSquare p q) := by
  refine PathData.IsBoundary.isCube ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (D.ε Z) ?_
  case refine_7 => simp [D.map_eq (c.lastPath_src r)]
  case refine_11 => simp [← D.P.map_comp]
  case refine_13 =>
    simpa [← D.P.map_comp] using c.extProj_cube p q r
  all_goals simp

/-- The extended simplex. -/
noncomputable def extend : PathSimplex D (Join I Unit) where
  obj := extObj σ Z
  hom := c.extHom
  path := c.extPath
  path_src := c.extPath_src
  path_tgt := c.extPath_tgt
  square := c.extSquare
  square_src := c.extSquare_src
  square_tgt := c.extSquare_tgt
  square_map_src := c.extSquare_map_src
  square_map_tgt := c.extSquare_map_tgt
  cube {x y z w v} p q r s := match x, y, z, w, v, p, q, r, s with
    | .front _, .front _, .front _, .front _, .front _, p, q, r, s => σ.cube p q r s
    | .front _, .front _, .front _, .front _, .back _, p, q, r, _
    | .front _, .front _, .front _, .back _, .back _, p, q, r, _
    | .front _, .front _, .back _, .back _, .back _, p, q, r, _
    | .front _, .back _, .back _, .back _, .back _, p, q, r, _
    | .back _, .back _, .back _, .back _, .back _, p, q, r, _ => c.last_cube p q r
  hom_refl := c.extHom_refl
  path_refl_left := c.extPath_refl_left
  path_refl_right := c.extPath_refl_right
  square_refl_left := c.extSquare_refl_left
  square_refl_right := c.extSquare_refl_right

/-- The extended cocone. -/
noncomputable def extendCocone : PathCocone c.extend Z where
  hom := c.extProj
  path := c.extProjPath
  path_src := c.extProjPath_src
  path_tgt := c.extProjPath_tgt
  square := c.extProjSquare
  square_src := c.extProjSquare_src
  square_tgt := c.extProjSquare_tgt
  square_map_src := c.extProjSquare_map_src
  square_map_tgt := c.extProjSquare_map_tgt
  cube := c.extProj_cube
  path_refl := c.extProjPath_refl
  square_refl := c.extProjSquare_refl

end Supplements.IdentificationSpace.PathCocone
