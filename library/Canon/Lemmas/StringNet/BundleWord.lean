import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.StringNet.SphereSubdivision

/-!
# Words of bundles of strands

Colours of a face whose sides are crossed by bundles of parallel strands become colours of the face
in which every bundle is one strand.  The pairing of the two orientations of the face and the
evaluation of graphs on the sphere are kept.

## Main definitions

* `StringNet.Bundle.merge`: the product of the strands as the product of the bundles.

## Main results

* `StringNet.faceDuality_merge`: the pairing of a face.
* `StringNet.graphEvaluation_merge`: the evaluation of graphs on the sphere.
-/

universe w v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L L' P K : Type*} (lam : L → P)
  (κ : L' → K) {A : L → C} {B : L' → C} {A' : P → C} {B' : K → C} {s : L' → List L}
  {g : ∀ x, listObj A (s x) ⟶ B x} (s' : K → List P) (g' : ∀ x, listObj A' (s' x) ⟶ B' x)

/-- A product over blocks whose letters and blocks are named otherwise. -/
theorem heq_blockMap_map (hs : ∀ x, s' (κ x) = (s x).map lam) (hA : ∀ y, A' (lam y) = A y)
    (hB : ∀ x, B' (κ x) = B x) (hg : ∀ x, HEq (g' (κ x)) (g x)) :
    ∀ w : List L', HEq (blockMap s' g' (w.map κ)) (blockMap s g w)
  | [] => HEq.rfl
  | x :: w => by
    have ih := heq_blockMap_map hs hA hB hg w
    obtain rfl : (fun y => A' (lam y)) = A := funext hA
    have hw : (w.map κ).flatMap s' = (w.flatMap s).map lam := by
      rw [List.flatMap_map, List.map_flatMap]
      exact congrArg (fun s => List.flatMap s w) (funext hs)
    have key : ∀ {S : List P} {T : List P} (hS : S = (s x).map lam) (hT : T = (w.flatMap s).map lam)
        {Z Z' W W' : C} (_ : Z = Z') (_ : W = W') {a : listObj A' S ⟶ Z}
        {a' : listObj (fun y => A' (lam y)) (s x) ⟶ Z'} (_ : HEq a a') {b : listObj A' T ⟶ W}
        {b' : listObj (fun y => A' (lam y)) (w.flatMap s) ⟶ W'} (_ : HEq b b'),
        HEq ((appIso A' S T).hom ≫ (a ⊗ₘ b))
          ((appIso (fun y => A' (lam y)) (s x) (w.flatMap s)).hom ≫ (a' ⊗ₘ b')) := by
      rintro _ _ rfl rfl Z _ W _ rfl rfl a a' ha b b' hb
      have h₁ := listObj_map A' lam (s x)
      have h₂ := listObj_map A' lam (w.flatMap s)
      refine heq_comp ?_ (by rw [h₁, h₂]) rfl (heq_appIso_map lam A' _ _) ?_
      · rw [← List.map_append, listObj_map]
      · have k : ∀ {X X' Y Y' : C} (_ : X = X') (_ : Y = Y') {a : X ⟶ Z} {a' : X' ⟶ Z}
            (_ : HEq a a') {b : Y ⟶ W} {b' : Y' ⟶ W} (_ : HEq b b'),
            HEq (a ⊗ₘ b) (a' ⊗ₘ b') := by
          rintro X _ Y _ rfl rfl a a' ha b b' hb
          rw [eq_of_heq ha, eq_of_heq hb]
        exact k h₁ h₂ ha hb
    refine key (hs x) hw (hB x) ?_ (hg x) ih
    rw [listObj_map]
    exact congrArg (fun B => listObj B w) (funext hB)

end Blocks

namespace Bundle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The product of the signed colours of the strands of a word of bundles is the product of the
signed colours of the bundles. -/
noncomputable def merge {A B : C} (L : List (Bundle C))
    (hA : A = listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) (L.map strand) = B) : A ≅ B :=
  eqToIso hA ≪≫ blockIso strands iso L ≪≫ eqToIso ((listObj_map _ strand L).symm.trans hB)

theorem heq_merge_hom {A B : C} (L : List (Bundle C))
    (hA : A = listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) (L.map strand) = B) :
    HEq (merge L hA hB).hom
      (blockMap (B := fun β : Bundle C => signed β.strand.1 β.strand.2) strands
        (fun β => β.iso.hom) L) := by
  rw [← blockIso_hom]
  have key : ∀ {A' B' : C} (hA : A = A') (hB : B' = B) (f : A' ⟶ B'),
      HEq (eqToHom hA ≫ f ≫ eqToHom hB) f := by
    rintro _ _ rfl rfl f
    simp
  exact key hA ((listObj_map _ strand L).symm.trans hB) _

/-- The words seen from the other side. -/
theorem heq_merge_opposite {A B : C} (L : List (Bundle C))
    (hA : A = listObj (fun p : Bool × C => signed p.1 p.2)
      ((L.reverse.map opposite).flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) ((L.reverse.map opposite).map strand) = B) :
    HEq (merge (L.reverse.map opposite) hA hB).hom
      (blockMap (A := fun p : Bool × C => signed (!p.1) p.2)
        (B := fun β : Bundle C => signed (!β.strand.1) β.strand.2) (fun β => β.strands.reverse)
          (fun β => β.coIso.hom) L.reverse) :=
  (heq_merge_hom _ hA hB).trans (heq_blockMap_map (fun p : Bool × C => (!p.1, p.2)) opposite _ _
    strands_opposite (fun _ => rfl) (fun β => by rw [strand_opposite]) heq_iso_opposite _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The strands of a word seen from the other side. -/
theorem flatMap_strands_opposite (L : List (Bundle C)) :
    (L.reverse.map opposite).flatMap strands =
      (L.flatMap strands).reverse.map fun p => (!p.1, p.2) := by
  rw [List.flatMap_map, List.reverse_flatMap, List.map_flatMap]
  exact congrArg (fun s => List.flatMap s L.reverse) (funext strands_opposite)

omit [RightRigidCategory C] in
/-- The bundles of a word seen from the other side. -/
theorem map_strand_opposite (L : List (Bundle C)) : (L.reverse.map opposite).map strand =
    (L.map strand).reverse.map fun p => (!p.1, p.2) := by
  rw [List.map_map, ← List.map_reverse, List.map_map]
  exact List.map_congr_left fun β _ => strand_opposite β

/-- Words with the same bundles. -/
theorem heq_comp_merge {Z A A' B B' : C} {L L' : List (Bundle C)} (hL : L = L')
    (hA : A = listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) (L.map strand) = B)
    (hA' : A' = listObj (fun p : Bool × C => signed p.1 p.2) (L'.flatMap strands))
    (hB' : listObj (fun p : Bool × C => signed p.1 p.2) (L'.map strand) = B') {x : Z ⟶ A}
    {x' : Z ⟶ A'} (hx : HEq x x') :
    HEq (x ≫ (merge L hA hB).hom) (x' ≫ (merge L' hA' hB').hom) := by
  subst hL hB hB' hA hA'
  rw [eq_of_heq hx]

/-- Words with the same bundles, split and merged again. -/
theorem heq_inv_comp_merge {Z A B B' : C} {L L' : List (Bundle C)} (hL : L = L')
    (hA : A = listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) (L.map strand) = B)
    (hA' : A = listObj (fun p : Bool × C => signed p.1 p.2) (L'.flatMap strands))
    (hB' : listObj (fun p : Bool × C => signed p.1 p.2) (L'.map strand) = B') (x : Z ⟶ B) :
    HEq ((x ≫ (merge L hA hB).inv) ≫ (merge L' hA' hB').hom) x := by
  subst hL hB hB'
  simp

end Bundle

section Pairing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {X : E → C}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f : F}
  {D' V' E' F' : Type t'} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
  {X' : E' → C} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f' : F'}

open Bundle in
/-- **Bundles and the pairing of a face.**  When the bundles that cross the sides of a face are
taken as single strands, the pairing of the two orientations is kept. -/
theorem faceDuality_merge (L : List (Bundle C))
    (h : faceLetters M o X base.1 f = L.flatMap strands)
    (h' : faceLetters M' o' X' base'.1 f' = L.map strand)
    (hA : boundaryWord M o base.1 X f = listObj (fun p : Bool × C => signed p.1 p.2)
      (L.flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) (L.map strand) =
      boundaryWord M' o' base'.1 X' f')
    (hA' : boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f =
      listObj (fun p : Bool × C => signed p.1 p.2) ((L.reverse.map opposite).flatMap strands))
    (hB' : listObj (fun p : Bool × C => signed p.1 p.2) ((L.reverse.map opposite).map strand) =
      boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1 X' f')
    (φ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M' o' k X' base' f' (φ ≫ (merge _ hA' hB').hom) (ψ ≫ (merge L hA hB).hom) =
      faceDuality M o k X base f φ ψ := by
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap
    (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec, ← tensorHom_comp_tensorHom, Category.assoc]
  refine congrArg (fun e => (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ e) (eq_of_heq ?_)
  have hcomp : ∀ {A B A₁ B₁ Z Z₁ W W₁ : C} (_ : A = A₁) (_ : B = B₁) (_ : Z = Z₁) (_ : W = W₁)
      {a : A ⟶ Z} {a₁ : A₁ ⟶ Z₁} (_ : HEq a a₁) {b : B ⟶ W} {b₁ : B₁ ⟶ W₁} (_ : HEq b b₁)
      {e : Z ⊗ W ⟶ 𝟙_ C} {e₁ : Z₁ ⊗ W₁ ⟶ 𝟙_ C} (_ : HEq e e₁),
      HEq ((a ⊗ₘ b) ≫ e) ((a₁ ⊗ₘ b₁) ≫ e₁) := by
    rintro A B _ _ Z _ W _ rfl rfl rfl rfl a a₁ ha b b₁ hb e e₁ he
    rw [eq_of_heq ha, eq_of_heq hb, eq_of_heq he]
  have hcast : ∀ {S T : List (Bool × C)} (e : S = T) {Z : C}
      (f : listObj (fun p : Bool × C => signed (!p.1) p.2) T ⟶ Z),
      HEq ((castIso _ e).hom ≫ f) f := by
    rintro _ _ rfl Z f
    simp
  have h₁ := blockMap_wordEval (fun p : Bool × C => signedDuality p.1 p.2)
    (fun β : Bundle C => signedDuality β.strand.1 β.strand.2) strands (fun β => β.iso.hom)
    (fun β => β.coIso.hom) coIso_iso_evaluation L
  have h₂ := heq_wordDuality_letters M o X base f
  have h₃ := heq_wordDuality_letters M' o' X' base' f'
  rw [h] at h₂
  rw [h'] at h₃
  refine HEq.trans ?_ ((heq_of_eq h₁).trans h₂.symm)
  refine hcomp ?_ hA ?_ ?_ ((heq_merge_opposite L hA' hB').trans (hcast _ _).symm)
    (heq_merge_hom L hA hB) (h₃.trans (heq_wordEval_map strand _ _ (fun _ => rfl) L))
  · rw [boundaryWord_mirror_eq_letters, h]
  · rw [boundaryWord_mirror_eq_letters, h', ← List.map_reverse, listObj_map]
  · exact hB.symm.trans (listObj_map _ strand L)

end Pairing

section Evaluation

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Bundle in
/-- **Bundles and the evaluation on the sphere.**  When edges are cut in two, the two strands across
a cut edge may be taken as one. -/
theorem graphEvaluation_merge {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
    {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsSubdivision M' ι) (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    {X : E → C} {X' : E' → C} (β : D' → Bundle C)
    (hβ : ∀ x, (β x).strands =
      (sides M (isCutSide M ι x) (ι x)).map fun d => (o.1 d, X (M.edge d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.edge x)))
    (hA : ∀ f, boundaryWord M o base.1 X (M.face (ι (base'.1 f))) =
      listObj (fun p : Bool × C => signed p.1 p.2)
        (((walk M' (base'.1 f)).map β).flatMap strands))
    (hB : ∀ f, listObj (fun p : Bool × C => signed p.1 p.2)
      (((walk M' (base'.1 f)).map β).map strand) = boundaryWord M' o' base'.1 X' f)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M' hM' o' base' X'
        (fun f => φ (M.face (ι (base'.1 f))) ≫ (merge _ (hA f) (hB f)).hom) =
      graphEvaluation k M hM o base X φ := by
  have hl : ∀ x, listObj (leg M o X) (sides M (isCutSide M ι x) (ι x)) =
      listObj (fun p : Bool × C => signed p.1 p.2) (β x).strands := fun x => by
    rw [hβ, listObj_map]
  have hs : ∀ x, signed (β x).strand.1 (β x).strand.2 = leg M' o' X' x := fun x => by rw [hβ']
  have key : ∀ {A A' B B' : C} (e : A = A') (f : A' ⟶ B) (e' : B = B'),
      HEq (eqToHom e ≫ f ≫ eqToHom e') f := by
    rintro A _ B _ rfl f rfl
    simp
  have hcast : ∀ {S T : List D} (e : S = T) {Z : C} (f : listObj (leg M o X) T ⟶ Z),
      HEq ((castIso _ e).hom ≫ f) f := by
    rintro _ _ rfl Z f
    simp
  let g := fun x => eqToHom (hl x) ≫ (β x).iso.hom ≫ eqToHom (hs x)
  refine Eq.trans (congrArg (graphEvaluation k M' hM' o' base' X') (funext fun f => ?_))
    (graphEvaluation_subdivision k hM hM' h hb β hβ hβ' g (fun x => key _ _ _) φ)
  refine congrArg (φ (M.face (ι (base'.1 f))) ≫ ·) (eq_of_heq ?_)
  refine (heq_merge_hom _ (hA f) (hB f)).trans (HEq.trans ?_ (hcast _ _).symm)
  exact heq_blockMap_map (fun d => (o.1 d, X (M.edge d))) β strands _ hβ (fun _ => rfl) hs
    (fun x => (key _ _ _).symm) _

end Evaluation

end StringNet
