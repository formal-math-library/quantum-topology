/-
The evaluation of a graph on the connected sum of two spheres.
-/
import Canon.Lemmas.StringNet.EdgeMoveChoices
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.FaceSum
import Canon.Lemmas.StringNet.Planar.Disc
import Canon.Lemmas.StringNet.Planar.Rebase
import Canon.Lemmas.StringNet.Planar.RingEvaluation
import Canon.Lemmas.StringNet.Planar.Stages

/-!
# The evaluation on the connected sum of two spheres

Two graphs on the sphere are cut open around a vertex each and joined along the strands that end
there.  The part of the second graph outside its vertex is contracted to a vertex, which takes the
place of the vertex of the first graph; and the second graph is the pairing of this vertex with the
one that was taken away.

## Main results

* `StringNet.exists_graphEvaluation_sum`: the evaluations of the three graphs.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Heq

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} {D' V' E' F' : Type t'} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- The pairing of the two ends of a strand depends on its sign and colour alone. -/
theorem heq_legPairing {o : Orientation M} {o' : Orientation M'} {X : E → C} {X' : E' → C} {x : D'}
    {y : D} (ho : o'.1 x = o.1 y) (hX : X' (M'.edge x) = X (M.edge y)) :
    HEq (legPairing o' X' x) (legPairing o X y) := by
  have key : ∀ {A B : C} (h : A = B) (f : B ⟶ 𝟙_ C), HEq (eqToHom h ≫ f) f := by
    rintro A _ rfl f
    simp
  refine (key _ _).trans (HEq.trans ?_ (key _ _).symm)
  rw [ho, hX]

/-- A vertex that is not turned. -/
theorem heq_turnWalk_self {A : D → C} {d d' : D} (hd : d = d') (h : M.face d = M.face d')
    (ψ : 𝟙_ C ⟶ listObj A (walk M d)) : HEq (turnWalk M A h ψ) ψ := by
  subst hd
  rw [turnWalk_self]

end Heq

/-- The vertices of two faces with corresponding sides turn together. -/
theorem heq_turnWalk_map {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {κ : D' → D} {A : D' → C}
    {B : D → C} (hA : ∀ x, A x = B (κ x)) {a a' : D'} {c c' : D} (hc : κ a = c) (hc' : κ a' = c')
    (hf : M'.face a = M'.face a') (hf' : M.face c = M.face c') (h₁ : (walk M' a).map κ = walk M c)
    (h₂ : (walk M' a').map κ = walk M c') {φ : 𝟙_ C ⟶ listObj B (walk M c)}
    {ψ : 𝟙_ C ⟶ listObj A (walk M' a)} (h : HEq ψ φ) :
    HEq (turnWalk M' A hf ψ) (turnWalk M B hf' φ) := by
  subst hc hc'
  have cast_heq {X Y : C} (e : X = Y) (f : 𝟙_ C ⟶ X) : HEq f (f ≫ eqToHom e) := by
    subst e
    simp
  have e := listObj_eq_of_map hA h₁
  rw [eq_of_heq (h.symm.trans (cast_heq e ψ)), turnWalk_map hA hf hf' h₁ h₂]
  exact cast_heq _ _

/-- Colours of the faces of a map that are carried to faces of another one. -/
theorem exists_colours_map {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [Preadditive C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {κ : D' → D}
    {o : Orientation M} {o' : Orientation M'} {X : E → C} {X' : E' → C} {base : F → D}
    {base' : F' → D'} (hl : ∀ x, leg M' o' X' x = leg M o X (κ x)) {A : Set F'}
    (hw : ∀ x, M'.face x ∈ A →
      walk M (base (M.face (κ x))) = (walk M' (base' (M'.face x))).map κ)
    (hb : ∀ f, M.face (base f) = f) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    ∃ χ : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base' X' f,
      ∀ x, M'.face x ∈ A → HEq (χ (M'.face x)) (ψ (M.face (κ x))) := by
  have cast_heq {A B K : C} (e : A = B) (f : K ⟶ A) : HEq (f ≫ eqToHom e) f := by
    subst e
    simp
  have hχ (f : F') : ∃ φ : 𝟙_ C ⟶ boundaryWord M' o' base' X' f,
      ∀ x, M'.face x = f → f ∈ A → HEq φ (ψ (M.face (κ x))) := by
    by_cases hf : f ∈ A
    · obtain ⟨y, rfl⟩ := M'.face_surjective f
      have e : boundaryWord M o base X (M.face (κ y)) =
          boundaryWord M' o' base' X' (M'.face y) := by
        rw [boundaryWord, hw y hf, listObj_map]
        exact congrArg (fun L => listObj L _) (funext fun x => (hl x).symm)
      refine ⟨ψ (M.face (κ y)) ≫ eqToHom e, fun x hx _ => (cast_heq e _).trans ?_⟩
      have hxy : walk M (base (M.face (κ x))) = walk M (base (M.face (κ y))) := by
        rw [hw x (by rwa [hx]), hx, hw y hf]
      have hx' := (mem_walk_iff M (base (M.face (κ x))) _).2 rfl
      rw [hxy, mem_walk_iff, hb, hb] at hx'
      rw [hx']
    · exact ⟨0, fun _ _ h => absurd h hf⟩
  choose χ hχ using hχ
  exact ⟨χ, fun x hx => hχ _ x rfl hx⟩

namespace Contraction

section Close

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : F → D} {L : D → C}
  {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C} {ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))}
  (p : ∀ d, ExactPairing (L d) (L (M.flip d)))

omit [Finite D] in
private theorem heq_close_aux {A A' B Y : C} (h₁ : A = A') (h₂ : A' = B) {m : A ⟶ A'}
    (hm : m = eqToHom h₁) {i : A' ⊗ 𝟙_ C ⟶ B} (hi : i = (ρ_ A').hom ≫ eqToHom h₂)
    (φ : 𝟙_ C ⟶ Y) (w : A ⊗ Y ⟶ 𝟙_ C) {c : B ⟶ 𝟙_ C} (h : m ▷ 𝟙_ C ≫ i ≫ c =
      A ◁ ((λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C) ≫ (α_ _ _ _).inv ≫ w ▷ 𝟙_ C ≫ (λ_ _).hom) :
    HEq c ((ρ_ A).inv ≫ A ◁ φ ≫ w) := by
  subst h₁ h₂ hm hi
  refine heq_of_eq ((cancel_epi (ρ_ A).hom).1 ?_)
  have h' : A ◁ ((λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C) ≫ (α_ _ _ _).inv ≫ w ▷ 𝟙_ C ≫ (λ_ _).hom =
    A ◁ φ ≫ w := by monoidal
  rw [h'] at h
  simpa using h

/-- The last vertex of all closes the word. -/
theorem heq_eval_close (hp : ∀ d, (p d).evaluation = e d) (f : F) (d : D) (w : List D)
    (hf : walk M (base f) = d :: w) :
    HEq ((close f d w [] hf).eval L e ψ) (closing p ψ f hf) := by
  have h := reverseIso_comp_eval_close (e := e) (ψ := ψ) L p hp f d w [] hf
  rw [reverseIso_hom, Category.assoc] at h
  refine heq_close_aux (listObj_map _ _ _).symm ?_ ?_ ?_ _ _ h
  · rw [List.reverseAux_eq, List.append_nil, List.map_reverse]
  · rw [mapIso_eq]
    rfl
  · rw [Iso.inv_comp_eq, appIso_nil_right]
    simp [castIso]

end Close

/-- The value of a contraction that begins with a word that is the word of a face. -/
theorem graphEvaluation_smul_id_of_eq (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
    (hM : M.HasGenus 0) (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) {f₀ : F}
    {w : List D} (hw : walk M (base.1 f₀) = w) (s : Contraction M base.1 w [])
    (hs : (f₀ :: s.faces).Nodup) (hs' : ∀ f, f ∈ f₀ :: s.faces) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o base X ψ • 𝟙 (𝟙_ C) =
      ψ f₀ ≫ (castIso _ hw).hom ≫ s.eval (leg M o X) (legPairing o X) ψ := by
  subst hw
  rw [castIso_refl, Iso.refl_hom, Category.id_comp]
  exact s.graphEvaluation_smul_id k hM o base hs hs' X ψ

end Contraction

section Sum

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type} [Finite D₁] [Finite D₂] [Finite D]
  {P : CombinatorialMapB D₁ V₁ E₁ F₁} {Q : CombinatorialMapB D₂ V₂ E₂ F₂}
  {R : CombinatorialMapB D V E F} {κ₁ : D₁ → D} {κ₂ : D₂ → D} {c₁ : D₁} {c₂ : D₂}
  (h : P.IsFaceSum Q R κ₁ κ₂ c₁ c₂) (hP : P.HasGenus 0) (hQ : Q.HasGenus 0) (hR : R.HasGenus 0)
  {o₁ : Orientation P} {o₂ : Orientation Q} {o : Orientation R}
  (ho₁ : ∀ x, o₁.1 x = o.1 (κ₁ x)) (ho₂ : ∀ x, o₂.1 x = o.1 (κ₂ x))
  {X₁ : E₁ → C} {X₂ : E₂ → C} {X : E → C}
  (hX₁ : ∀ x, X₁ (P.edge x) = X (R.edge (κ₁ x))) (hX₂ : ∀ x, X₂ (Q.edge x) = X (R.edge (κ₂ x)))
  {base₁ : {b : F₁ → D₁ // ∀ f, P.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, Q.face (b f) = f}} {base : {b : F → D // ∀ f, R.face (b f) = f}}
  (hb₁ : base₁.1 (P.face c₁) = c₁) (hb₂ : base₂.1 (Q.face c₂) = c₂)
  (hbase₁ : ∀ x, P.face x ≠ P.face c₁ → base.1 (R.face (κ₁ x)) = κ₁ (base₁.1 (P.face x)))
  (hbase₂ : ∀ x, Q.face x ≠ Q.face c₂ → base.1 (R.face (κ₂ x)) = κ₂ (base₂.1 (Q.face x)))
  (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord R o base.1 X f)

include h hP hQ hR ho₁ ho₂ hX₁ hX₂ hb₁ hb₂ hbase₁ hbase₂ in
/-- The evaluations on a connected sum, when the vertices are written with the legs along which
they are contracted. -/
theorem exists_value_of_contraction {d : D₂} (s : Contraction P base₁.1 (walk P c₁) [])
    (hs : (P.face c₁ :: s.faces).Nodup) (hs' : ∀ f, f ∈ P.face c₁ :: s.faces)
    (t : Contraction Q base₂.1 (walk Q d) ((walk Q c₂).reverse.map Q.flip))
    (hd : base₂.1 (Q.face d) = d) (ht : (Q.face d :: t.faces).Nodup)
    (ht' : ∀ f, f ∈ Q.face d :: t.faces ↔ f ≠ Q.face c₂) :
    ∃ z : 𝟙_ C ⟶ boundaryWord P o₁ base₁.1 X₁ (P.face c₁),
      (∀ χ : ∀ f, 𝟙_ C ⟶ boundaryWord P o₁ base₁.1 X₁ f, χ (P.face c₁) = z →
        (∀ x, P.face x ≠ P.face c₁ → HEq (χ (P.face x)) (ψ (R.face (κ₁ x)))) →
          graphEvaluation k P hP o₁ base₁ X₁ χ = graphEvaluation k R hR o base X ψ) ∧
      ∀ (χ : ∀ f, 𝟙_ C ⟶ boundaryWord Q o₂ base₂.1 X₂ f)
        (z' : 𝟙_ C ⟶ boundaryWord Q.mirror (mirrorOrientation Q o₂) (mirrorBase Q base₂).1 X₂
          (Q.face c₂)), HEq z' z →
        (∀ x, Q.face x ≠ Q.face c₂ → HEq (χ (Q.face x)) (ψ (R.face (κ₂ x)))) →
          graphEvaluation k Q hQ o₂ base₂ X₂ χ =
            faceDuality Q o₂ k X₂ base₂ (Q.face c₂) z' (χ (Q.face c₂)) := by
  have hl₁ (x : D₁) : leg P o₁ X₁ x = leg R o X (κ₁ x) := congrArg₂ signed (ho₁ x) (hX₁ x)
  have hl₂ (x : D₂) : leg Q o₂ X₂ x = leg R o X (κ₂ x) := congrArg₂ signed (ho₂ x) (hX₂ x)
  have hw₁ {x : D₁} (hx : P.face x ≠ P.face c₁) :
      walk R (base.1 (R.face (κ₁ x))) = (walk P (base₁.1 (P.face x))).map κ₁ := by
    rw [hbase₁ x hx, h.map_walk_left (by rwa [base₁.2])]
  have hw₂ {x : D₂} (hx : Q.face x ≠ Q.face c₂) :
      walk R (base.1 (R.face (κ₂ x))) = (walk Q (base₂.1 (Q.face x))).map κ₂ := by
    rw [hbase₂ x hx, h.map_walk_right (by rwa [base₂.2])]
  have hm₁ (l : List D₁) : listObj (leg R o X) (l.map κ₁) = listObj (leg P o₁ X₁) l := by
    rw [listObj_map]
    exact congrArg (fun L => listObj L l) (funext fun x => (hl₁ x).symm)
  have hm₂ (l : List D₂) : listObj (leg R o X) (l.map κ₂) = listObj (leg Q o₂ X₂) l := by
    rw [listObj_map]
    exact congrArg (fun L => listObj L l) (funext fun x => (hl₂ x).symm)
  have hdc : Q.face d ≠ Q.face c₂ := (ht' _).1 List.mem_cons_self
  have cast_heq {A B K : C} (e : A = B) (f : K ⟶ A) : HEq (f ≫ eqToHom e) f := by
    subst e
    simp
  obtain ⟨ψ₂, hψ₂⟩ := exists_colours_map (M := R) (M' := Q) hl₂ (A := {f | f ≠ Q.face c₂})
    (fun x hx => hw₂ hx) base.2 ψ
  have hg₂ {f : F₂} (hf : f ≠ Q.face c₂) :
      walk R (base.1 (R.face (κ₂ (base₂.1 f)))) = (walk Q (base₂.1 f)).map κ₂ ∧
        HEq (ψ₂ f) (ψ (R.face (κ₂ (base₂.1 f)))) := by
    have hf' : Q.face (base₂.1 f) ≠ Q.face c₂ := by rwa [base₂.2]
    have := hψ₂ _ hf'
    rw [base₂.2] at this
    refine ⟨?_, this⟩
    rw [hw₂ hf', base₂.2]
  obtain ⟨t', ht₁, ht₂⟩ := Contraction.exists_map (M := R) (base := base.1)
    (e := legPairing o X) (ψ := ψ) κ₂ h.flip_right hl₂ (e' := legPairing o₂ X₂)
    (fun x => heq_legPairing (ho₂ x) (hX₂ x)) (ψ' := ψ₂) (G := fun f => [R.face (κ₂ (base₂.1 f))]) t
    fun f hf d w hw => by
      have hf' := hg₂ ((ht' f).1 (List.mem_cons_of_mem _ hf))
      exact Contraction.exists_join_map κ₂ h.flip_right hl₂
        (fun x => heq_legPairing (ho₂ x) (hX₂ x)) hf'.1 hf'.2 d w hw
  have hw₀ : walk R (base.1 (R.face (κ₂ d))) = (walk Q d).map κ₂ := by rw [hw₂ hdc, hd]
  let ζ := ψ (R.face (κ₂ d)) ≫ (castIso _ hw₀).hom ≫ t'.eval (leg R o X) (legPairing o X) ψ
  have hz : listObj (leg R o X) (((walk Q c₂).reverse.map Q.flip).map κ₂) =
      boundaryWord P o₁ base₁.1 X₁ (P.face c₁) := by
    rw [← h.map_walk_rim, hm₁, boundaryWord, hb₁]
  have hunit := id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  refine ⟨ζ ≫ eqToHom hz, fun χ hχ hχ' => ?_, fun χ z' hz' hχ => ?_⟩
  · have hg₁ {f : F₁} (hf : f ∈ s.faces) : f ≠ P.face c₁ := fun e =>
      (List.nodup_cons.1 hs).1 (e ▸ hf)
    obtain ⟨s', hs₁, hs₂⟩ : ∃ s' : Contraction R base.1
        (((walk Q c₂).reverse.map Q.flip).map κ₂) [],
        s'.faces = s.faces.flatMap (fun f => [R.face (κ₁ (base₁.1 f))]) ∧
          HEq (s'.eval (leg R o X) (legPairing o X) ψ)
            (s.eval (leg P o₁ X₁) (legPairing o₁ X₁) χ) := by
      rw [← h.map_walk_rim]
      refine Contraction.exists_map κ₁ h.flip_left hl₁ (fun x => heq_legPairing (ho₁ x) (hX₁ x)) s
        fun f hf d w hw => ?_
      have hf' : P.face (base₁.1 f) ≠ P.face c₁ := by rw [base₁.2]; exact hg₁ hf
      refine Contraction.exists_join_map κ₁ h.flip_left hl₁
        (fun x => heq_legPairing (ho₁ x) (hX₁ x)) ?_ ?_ d w hw
      · rw [hw₁ hf', base₁.2]
      · have := hχ' _ hf'
        rwa [base₁.2] at this
    have hfaces : R.face (κ₂ d) :: (t'.trans s').faces =
        (Q.face d :: t.faces).map (fun f => R.face (κ₂ (base₂.1 f))) ++
          s.faces.map fun f => R.face (κ₁ (base₁.1 f)) := by
      rw [Contraction.faces, ht₁, hs₁, ← List.map_eq_flatMap, ← List.map_eq_flatMap, List.map_cons,
        hd, List.cons_append]
    have hall := h.nodup_faces base₁.2 base₂.2 (List.nodup_cons.1 hs).2 ht (fun f => ⟨hg₁, fun hf =>
      (List.mem_cons.1 (hs' f)).resolve_left hf⟩) ht'
    refine smul_id_injective k hunit ?_
    change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
    rw [Contraction.graphEvaluation_smul_id_of_eq k hP o₁ base₁ (congrArg (walk P) hb₁) s hs hs',
      Contraction.graphEvaluation_smul_id_of_eq k hR o base hw₀ (t'.trans s')]
    · have h₁ : HEq (χ (P.face c₁) ≫ (castIso (leg P o₁ X₁) (congrArg (walk P) hb₁)).hom) ζ := by
        rw [hχ, Category.assoc]
        simp only [castIso, eqToIso.hom, eqToHom_trans]
        exact cast_heq _ _
      have hY : listObj (leg P o₁ X₁) (walk P c₁) =
          listObj (leg R o X) (((walk Q c₂).reverse.map Q.flip).map κ₂) := by
        rw [← h.map_walk_rim, hm₁]
      refine (Category.assoc _ _ _).symm.trans
        ((eq_of_heq (heq_comp rfl hY rfl h₁ hs₂.symm)).trans ?_)
      simp only [ζ, Contraction.eval, Category.assoc]
    · exact hfaces ▸ hall.1
    · exact hfaces ▸ hall.2
  · have hχψ (f : F₂) (hf : f ≠ Q.face c₂) : χ f = ψ₂ f := by
      obtain ⟨x, rfl⟩ := Q.face_surjective f
      exact eq_of_heq ((hχ x hf).trans (hψ₂ x hf).symm)
    obtain ⟨w, hw, -⟩ := exists_walk_eq_cons Q (base₂.1 (Q.face c₂))
    have hrev : (walk Q c₂).reverse.map Q.flip =
        (((base₂.1 (Q.face c₂)) :: w).map Q.flip).reverseAux [] := by
      rw [List.reverseAux_eq, List.append_nil, ← hw, hb₂, List.map_reverse]
    let v : Contraction Q base₂.1 (walk Q d) [] :=
      t.trans ((Contraction.ofEq hrev).trans (.close (Q.face c₂) _ w [] hw))
    have hv : v.faces = t.faces ++ [Q.face c₂] := by
      simp only [v, Contraction.faces, Contraction.faces_ofEq, Contraction.faces_close,
        List.nil_append]
    refine smul_id_injective k hunit ?_
    change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
    rw [Contraction.graphEvaluation_smul_id_of_eq k hQ o₂ base₂ (congrArg (walk Q) hd) v]
    · have ht₃ := t.eval_congr (L := leg Q o₂ X₂) (e := legPairing o₂ X₂)
        fun f hf => hχψ f ((ht' f).1 (List.mem_cons_of_mem _ hf))
      let θ := χ (Q.face d) ≫ (castIso (leg Q o₂ X₂) (congrArg (walk Q) hd)).hom ≫
        t.eval (leg Q o₂ X₂) (legPairing o₂ X₂) χ
      have hθ : HEq θ ζ := by
        have e : boundaryWord Q o₂ base₂.1 X₂ (Q.face d) =
            boundaryWord R o base.1 X (R.face (κ₂ d)) := by
          rw [boundaryWord, boundaryWord, hw₂ hdc, hm₂]
        refine heq_comp rfl e (hm₂ _).symm (hχ d hdc) (heq_comp e (hm₂ _).symm (hm₂ _).symm ?_ ?_)
        · exact heq_eqToHom e (hm₂ _).symm (congrArg (listObj _) (congrArg (walk Q) hd))
            (congrArg (listObj _) hw₀)
        · rw [ht₃]
          exact ht₂.symm
      have hm₃ : listObj (leg Q o₂ X₂) ((walk Q c₂).reverse.map Q.flip) =
          listObj (fun x => leg Q o₂ X₂ (Q.flip x)) (base₂.1 (Q.face c₂) :: w).reverse := by
        rw [← hw, hb₂, listObj_map]
      refine Eq.trans ?_ (Contraction.comp_closing o₂ X₂ k base₂ χ (Q.face c₂) hw
        (θ ≫ eqToHom hm₃) z' (hz'.trans ((cast_heq hz ζ).trans (hθ.symm.trans
          (cast_heq hm₃ θ).symm))))
      have h₁ : θ ≫ (castIso (leg Q o₂ X₂) hrev).hom ≫
          (Contraction.close (Q.face c₂) _ w [] hw).eval (leg Q o₂ X₂) (legPairing o₂ X₂) χ =
            (θ ≫ eqToHom hm₃) ≫ Contraction.closing (legDuality Q o₂ X₂) χ (Q.face c₂) hw := by
        rw [← Category.assoc]
        refine eq_of_heq (heq_comp rfl ((congrArg (listObj _) hrev).symm.trans hm₃) rfl ?_
          (Contraction.heq_eval_close (legDuality Q o₂ X₂)
            (Contraction.legDuality_evaluation o₂ X₂) _ _ _ hw))
        exact (cast_heq (congrArg (listObj _) hrev) θ).trans (cast_heq hm₃ θ).symm
      refine Eq.trans ?_ h₁
      simp only [θ, v, Contraction.eval, Contraction.eval_ofEq, Category.assoc]
    · rw [hv, ← List.cons_append, List.nodup_append']
      exact ⟨ht, List.nodup_singleton _, fun f hf hf' => (ht' f).1 hf (List.mem_singleton.1 hf')⟩
    · rw [hv, ← List.cons_append]
      exact fun f => List.mem_append.2 ((em (f = Q.face c₂)).symm.imp (ht' f).2
        List.mem_singleton.2)

include h hP hQ hR ho₁ ho₂ hX₁ hX₂ hb₁ hb₂ hbase₁ hbase₂ in
/-- **The evaluation on a connected sum of two spheres.**  For a coloured graph on the sum there is
a colour `z` of the removed vertex of the first graph such that the first graph with this colour has
the same evaluation as the sum, and the evaluation of the second graph with any colour of its
removed vertex is the pairing of `z` with this colour. -/
theorem exists_graphEvaluation_sum (hinj : Set.InjOn Q.vert {x | Q.face x = Q.face c₂})
    (hrim : ∀ x, Q.face x = Q.face c₂ → Q.face (Q.flip x) ≠ Q.face c₂) :
    ∃ z : 𝟙_ C ⟶ boundaryWord P o₁ base₁.1 X₁ (P.face c₁),
      (∀ χ : ∀ f, 𝟙_ C ⟶ boundaryWord P o₁ base₁.1 X₁ f, χ (P.face c₁) = z →
        (∀ x, P.face x ≠ P.face c₁ → HEq (χ (P.face x)) (ψ (R.face (κ₁ x)))) →
          graphEvaluation k P hP o₁ base₁ X₁ χ = graphEvaluation k R hR o base X ψ) ∧
      ∀ (χ : ∀ f, 𝟙_ C ⟶ boundaryWord Q o₂ base₂.1 X₂ f)
        (z' : 𝟙_ C ⟶ boundaryWord Q.mirror (mirrorOrientation Q o₂) (mirrorBase Q base₂).1 X₂
          (Q.face c₂)), HEq z' z →
        (∀ x, Q.face x ≠ Q.face c₂ → HEq (χ (Q.face x)) (ψ (R.face (κ₂ x)))) →
          graphEvaluation k Q hQ o₂ base₂ X₂ χ =
            faceDuality Q o₂ k X₂ base₂ (Q.face c₂) z' (χ (Q.face c₂)) := by
  classical
  have hl₁ (x : D₁) : leg P o₁ X₁ x = leg R o X (κ₁ x) := congrArg₂ signed (ho₁ x) (hX₁ x)
  have hl₂ (x : D₂) : leg Q o₂ X₂ x = leg R o X (κ₂ x) := congrArg₂ signed (ho₂ x) (hX₂ x)
  -- contractions of the two graphs
  obtain ⟨l₁, q₁, hn₁, ha₁, hq₁, hs⟩ := exists_contraction hP c₁
  obtain ⟨d, b, hdb⟩ : ∃ d b, (walk Q c₂).reverse.map Q.flip = d :: b := by
    refine List.exists_cons_of_ne_nil fun e => ?_
    obtain ⟨w, hw, -⟩ := exists_walk_eq_cons Q c₂
    rw [List.map_eq_nil_iff, List.reverse_eq_nil_iff, hw] at e
    exact nomatch e
  obtain ⟨l₂, q₂, hn₂, ha₂, hq₂, ht⟩ := exists_contraction_disc hinj hrim hQ hdb
  have hdc : Q.face d ≠ Q.face c₂ := (ha₂ _).1 List.mem_cons_self
  -- the first sides with which they are written
  have hc₁ : P.face c₁ ∉ l₁ := (List.nodup_cons.1 hn₁).1
  have hc₂ : Q.face c₂ ∉ l₂ := fun hf => (ha₂ _).1 (List.mem_cons_of_mem _ hf) rfl
  have hd₂ : Q.face d ∉ l₂ := (List.nodup_cons.1 hn₂).1
  have hβ₁ (f : F₁) : ∃ b, P.face b = f ∧ (f ∈ l₁ → b = q₁ f) ∧ (f = P.face c₁ → b = c₁) := by
    by_cases hf : f ∈ l₁
    · exact ⟨q₁ f, hq₁ f hf, fun _ => rfl, fun e => absurd (e ▸ hf) hc₁⟩
    · exact ⟨c₁, ((List.mem_cons.1 (ha₁ f)).resolve_right hf).symm, fun h => absurd h hf,
        fun _ => rfl⟩
  choose β₁ hβ₁ hβq₁ hβc₁ using hβ₁
  have hβ₂ (f : F₂) : ∃ b, Q.face b = f ∧ (f ∈ l₂ → b = q₂ f) ∧ (f = Q.face d → b = d) ∧
      (f = Q.face c₂ → b = c₂) := by
    by_cases hf : f ∈ l₂
    · exact ⟨q₂ f, hq₂ f hf, fun _ => rfl, fun e => absurd (e ▸ hf) hd₂,
        fun e => absurd (e ▸ hf) hc₂⟩
    · by_cases hf' : f = Q.face c₂
      · exact ⟨c₂, hf'.symm, fun h => absurd h hf, fun e => absurd (e.symm.trans hf') hdc,
          fun _ => rfl⟩
      · exact ⟨d, ((List.mem_cons.1 ((ha₂ f).2 hf')).resolve_right hf).symm, fun h => absurd h hf,
          fun _ => rfl, fun h => absurd h hf'⟩
  choose β₂ hβ₂ hβq₂ hβd₂ hβc₂ using hβ₂
  have hβ (f : F) : ∃ b, R.face b = f ∧
      (∀ x, P.face x ≠ P.face c₁ → R.face (κ₁ x) = f → b = κ₁ (β₁ (P.face x))) ∧
        ∀ x, Q.face x ≠ Q.face c₂ → R.face (κ₂ x) = f → b = κ₂ (β₂ (Q.face x)) := by
    obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := h.exists_face f
    · refine ⟨κ₁ (β₁ (P.face y)), (h.face_left_eq_iff ((hβ₁ _).trans_ne hy) hy).2 (hβ₁ _),
        fun x hx e => ?_, fun x hx e => absurd e.symm (h.face_left_ne_face_right hy hx)⟩
      rw [(h.face_left_eq_iff hx hy).1 e]
    · refine ⟨κ₂ (β₂ (Q.face y)), (h.face_right_eq_iff ((hβ₂ _).trans_ne hy) hy).2 (hβ₂ _),
        fun x hx e => absurd e (h.face_left_ne_face_right hx hy), fun x hx e => ?_⟩
      rw [(h.face_right_eq_iff hx hy).1 e]
  choose β hβ hβP hβQ using hβ
  obtain ⟨s, rfl⟩ := hs β₁ hβq₁
  obtain ⟨t, rfl⟩ : ∃ t : Contraction Q β₂ (walk Q d) ((walk Q c₂).reverse.map Q.flip),
    t.faces = l₂ := hdb ▸ ht β₂ hβq₂
  have cast_heq {A B K : C} (e : A = B) (f : K ⟶ A) : HEq (f ≫ eqToHom e) f := by
    subst e
    simp
  obtain ⟨z, hz₁, hz₂⟩ := exists_value_of_contraction k h hP hQ hR ho₁ ho₂ hX₁ hX₂
    (base₁ := ⟨β₁, hβ₁⟩) (base₂ := ⟨β₂, hβ₂⟩) (base := ⟨β, hβ⟩) (hβc₁ _ rfl) (hβc₂ _ rfl)
    (fun x hx => hβP _ x hx rfl) (fun x hx => hβQ _ x hx rfl)
    (fun f => turnWalk R (leg R o X) ((base.2 f).trans (hβ f).symm) (ψ f)) s hn₁ ha₁ t (hβd₂ _ rfl)
    hn₂ ha₂
  have hwP : boundaryWord P o₁ β₁ X₁ (P.face c₁) = boundaryWord P o₁ base₁.1 X₁ (P.face c₁) := by
    rw [boundaryWord, boundaryWord, hb₁, hβc₁ _ rfl]
  refine ⟨z ≫ eqToHom hwP, fun χ hχ hχ' => ?_, fun χ z' hz' hχ => ?_⟩
  · rw [← graphEvaluation_turnWalk k hP o₁ base₁ ⟨β₁, hβ₁⟩ X₁ χ,
      ← graphEvaluation_turnWalk k hR o base ⟨β, hβ⟩ X ψ]
    refine hz₁ _ ?_ fun x hx => ?_
    · refine eq_of_heq ((heq_turnWalk_self (hb₁.trans (hβc₁ _ rfl).symm) _ _).trans ?_)
      rw [hχ]
      exact cast_heq _ _
    · have hx₁ : P.face (base₁.1 (P.face x)) ≠ P.face c₁ := (base₁.2 _).trans_ne hx
      have hx₂ : P.face (β₁ (P.face x)) ≠ P.face c₁ := (hβ₁ _).trans_ne hx
      exact heq_turnWalk_map hl₁ (hbase₁ x hx).symm (hβP _ x hx rfl).symm _ _
        (by rw [hbase₁ x hx, h.map_walk_left hx₁]) (by rw [hβP _ x hx rfl, h.map_walk_left hx₂])
        (hχ' x hx)
  · rw [← graphEvaluation_turnWalk k hQ o₂ base₂ ⟨β₂, hβ₂⟩ X₂ χ]
    have hc : base₂.1 (Q.face c₂) = β₂ (Q.face c₂) := hb₂.trans (hβc₂ _ rfl).symm
    have hwQ : boundaryWord Q.mirror (mirrorOrientation Q o₂) (mirrorBase Q base₂).1 X₂
        (Q.face c₂) = boundaryWord Q.mirror (mirrorOrientation Q o₂) (mirrorBase Q ⟨β₂, hβ₂⟩).1 X₂
          (Q.face c₂) :=
      congrArg (fun b => listObj (leg Q.mirror (mirrorOrientation Q o₂) X₂)
        (walk Q.mirror (Q.rot b))) hc
    rw [hz₂ _ (z' ≫ eqToHom hwQ) ((cast_heq _ _).trans (hz'.trans (cast_heq hwP z))) fun x hx => ?_]
    · refine faceDuality_congr k ?_ (cast_heq _ _) (heq_turnWalk_self hc _ _)
      rw [faceLetters, faceLetters, hc]
    · have hx₁ : Q.face (base₂.1 (Q.face x)) ≠ Q.face c₂ := (base₂.2 _).trans_ne hx
      have hx₂ : Q.face (β₂ (Q.face x)) ≠ Q.face c₂ := (hβ₂ _).trans_ne hx
      exact heq_turnWalk_map hl₂ (hbase₂ x hx).symm (hβQ _ x hx rfl).symm _ _
        (by rw [hbase₂ x hx, h.map_walk_right hx₁]) (by rw [hβQ _ x hx rfl, h.map_walk_right hx₂])
        (hχ x hx)

end Sum

end StringNet
