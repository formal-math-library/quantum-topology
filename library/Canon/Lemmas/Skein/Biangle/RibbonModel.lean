/-
The biangle invariant on the words of the presented ribbon category.
-/
import Canon.Lemmas.Skein.Biangle.TypedRelations
import Canon.Lemmas.Tangle.Ribbon.Word
import Canon.Lemmas.Autonomous.StrictEval

/-!
# The biangle invariant is an invariant of the presented ribbon category

The presented ribbon category `TangleB.RibbonCat` has the sign words as objects and the words of
slabs (crossings, cups and caps between passive strands) modulo the ribbon relations as
morphisms.  Forgetting the signs, a word of slabs is a picture of a biangle: the passive strands
on the left of a generator are the through strands below the piece, a cup is an arc returning
to the right edge and a cap an arc returning to the left edge.

The main result, `Skein.Biangle.eval_ofSlabs_eq_of_ofWord_eq`, says that two words of slabs
with the same morphism in the presented ribbon category have the same biangle invariant.  The
proof evaluates the free autonomous category on the crossings in the strict model of typed
operators (`Skein.Biangle.model`) and checks the ribbon relations there.

## Main definitions

* `Skein.Biangle.ofGen b`, `Skein.Biangle.ofSlab b`, `Skein.Biangle.ofSlabs b`: the piece of a
  generator, the slice of a slab and the picture of a word of slabs; the Boolean `b` says
  whether the crossing of sign `true` is `Skein.Biangle.Piece.cross`.
* `Skein.Biangle.TypedHom R v v'`: the typed operators between two sign words.
* `Skein.Biangle.model w b`: the strict model of the crossings, cups and caps in typed
  operators.
-/

open Autonomous.WordCat TangleB CategoryTheory MonoidalCategory

noncomputable section

namespace Skein

namespace Biangle

variable {R : Type*} [CommRing R]

/-! ### Words of slabs as pictures -/

/-- The piece of a generator of the presented ribbon category, signs forgotten: a cup is an arc
returning to the right edge, a cap is an arc returning to the left edge, and the crossing of
sign `true` is `Skein.Biangle.Piece.cross` if `b` is `true` and
`Skein.Biangle.Piece.crossInv` otherwise. -/
def ofGen (b : Bool) : Gen RibbonCat.sig → Piece
  | .box g => if g.1 = b then .cross else .crossInv
  | .cup _ => .returnRight
  | .cap _ => .returnLeft

/-- The slice of a slab: the passive strands on the left of the generator are the through
strands below the piece. -/
def ofSlab (b : Bool) (x : Slab RibbonCat.sig) : Slice :=
  ⟨x.left.length, ofGen b x.gen⟩

/-- The picture of a word of slabs. -/
def ofSlabs (b : Bool) (W : List (Slab RibbonCat.sig)) : List Slice :=
  W.map (ofSlab b)

@[simp] theorem ofSlabs_nil (b : Bool) : ofSlabs b [] = [] := rfl

@[simp] theorem ofSlabs_cons (b : Bool) (x : Slab RibbonCat.sig)
    (W : List (Slab RibbonCat.sig)) : ofSlabs b (x :: W) = ofSlab b x :: ofSlabs b W := rfl

theorem source_ofGen (b : Bool) (g : Gen RibbonCat.sig) : (ofGen b g).source = g.dom.length := by
  rcases g with g | x | x
  · simp only [ofGen]
    split_ifs <;> rfl
  · rfl
  · rfl

theorem target_ofGen (b : Bool) (g : Gen RibbonCat.sig) : (ofGen b g).target = g.cod.length := by
  rcases g with g | x | x
  · simp only [ofGen]
    split_ifs <;> rfl
  · rfl
  · rfl

/-- A path of slabs fits on the ends of its source. -/
theorem fits_ofSlabs (b : Bool) {v v' : List Bool} (W : List (Slab RibbonCat.sig))
    (h : IsPath v W v') : Fits v.length (ofSlabs b W) := by
  induction W generalizing v with
  | nil => trivial
  | cons x W ih =>
    obtain ⟨rfl, h2⟩ := h
    refine ⟨?_, ?_⟩
    · simp [ofSlab, source_ofGen, Slab.src]
    · have e : x.src.length - (ofSlab b x).piece.source + (ofSlab b x).piece.target =
          x.tgt.length := by
        simp [ofSlab, source_ofGen, target_ofGen, Slab.src, Slab.tgt]
        omega
      rw [e]
      exact ih h2

/-- The number of ends changes along a path of slabs as along its picture. -/
theorem shift_ofSlabs (b : Bool) {v v' : List Bool} (W : List (Slab RibbonCat.sig))
    (h : IsPath v W v') : (v'.length : ℤ) = v.length + shift (ofSlabs b W) := by
  induction W generalizing v with
  | nil =>
    obtain rfl : v = v' := h
    simp
  | cons x W ih =>
    obtain ⟨rfl, h2⟩ := h
    rw [ih h2]
    simp [ofSlab, source_ofGen, target_ofGen, Slab.src, Slab.tgt]
    ring

/-! ### The strict model of typed operators -/

/-- The typed operators between two sign words: the operators from the lists of signs of the
length of the first word to those of the length of the second. -/
def TypedHom (R : Type*) [CommRing R] (v v' : List Bool) : Type _ :=
  {f : (List ℤˣ →₀ R) →ₗ[R] (List ℤˣ →₀ R) // IsTyped v.length v'.length f}

theorem TypedHom.heq {u u' v v' : List Bool} (hu : u = u') (hv : v = v') (f : TypedHom R u v)
    (g : TypedHom R u' v') (h : f.1 = g.1) : HEq f g := by
  subst hu hv
  exact heq_of_eq (Subtype.ext h)

/-- The operator of a generator: its piece on the lists of the length of its source. -/
def genOp (w : Rˣ) (b : Bool) (g : Gen RibbonCat.sig) : TypedHom R g.dom g.cod :=
  ⟨Slice.op w ⟨0, ofGen b g⟩ ∘ₗ lengthProj g.dom.length, by
    have h := isTyped_sliceOp_comp_lengthProj (R := R) w ⟨0, ofGen b g⟩ g.dom.length
    have e : g.dom.length - (ofGen b g).source + (ofGen b g).target = g.cod.length := by
      rw [source_ofGen, target_ofGen]
      omega
    simpa only [e] using h⟩

/-- The operator of a generator below `j` through strands is the operator of its slice. -/
theorem tensorMap_genOp_right (w : Rˣ) (b : Bool) (g : Gen RibbonCat.sig) (j : ℕ) :
    tensorMap g.dom.length (genOp (R := R) w b g).1 (lengthProj j) =
      Slice.op w ⟨0, ofGen b g⟩ ∘ₗ lengthProj (g.dom.length + j) := by
  have h := sliceOp_comp_lengthProj (R := R) w 0 j (ofGen b g)
  rw [tensorMap_zero_left, Nat.zero_add, source_ofGen] at h
  exact h.symm

/-- The operator of a generator above `k` through strands is the operator of its slice. -/
theorem tensorMap_genOp_left (w : Rˣ) (b : Bool) (g : Gen RibbonCat.sig) (k : ℕ) :
    tensorMap k (lengthProj k) (genOp (R := R) w b g).1 =
      Slice.op w ⟨k, ofGen b g⟩ ∘ₗ lengthProj (k + g.dom.length) := by
  have h := sliceOp_comp_lengthProj (R := R) w k 0 (ofGen b g)
  have h0 : tensorMap g.dom.length (Slice.op (R := R) w ⟨0, ofGen b g⟩ ∘ₗ lengthProj g.dom.length)
      (lengthProj 0) = Slice.op w ⟨0, ofGen b g⟩ ∘ₗ lengthProj g.dom.length :=
    tensorMap_zero_right (genOp (R := R) w b g).2
  rw [source_ofGen, h0, Nat.add_zero] at h
  exact h.symm

/-- The operator of a generator between through strands is the operator of its slice. -/
theorem tensorMap_tensorMap_genOp (w : Rˣ) (b : Bool) (g : Gen RibbonCat.sig) (k j : ℕ) :
    tensorMap k (lengthProj k) (tensorMap g.dom.length (genOp (R := R) w b g).1 (lengthProj j)) =
      Slice.op w ⟨k, ofGen b g⟩ ∘ₗ lengthProj (k + (g.dom.length + j)) := by
  have h := sliceOp_comp_lengthProj (R := R) w k j (ofGen b g)
  rw [source_ofGen] at h
  exact h.symm

/-- The first zig-zag identity for the arcs returning to the two edges. -/
theorem zig_aux (w : Rˣ) (b : Bool) (x : Bool) :
    tensorMap 1 (lengthProj 1) (genOp (R := R) w b (.cap x)).1 ∘ₗ
        tensorMap 0 (genOp w b (.cup x)).1 (lengthProj 1) = lengthProj 1 := by
  have h1 : tensorMap 0 (genOp (R := R) w b (.cup x)).1 (lengthProj 1) =
      Slice.op w ⟨0, .returnRight⟩ ∘ₗ lengthProj 1 := tensorMap_genOp_right w b (.cup x) 1
  have h2 : tensorMap 1 (lengthProj 1) (genOp (R := R) w b (.cap x)).1 =
      Slice.op w ⟨1, .returnLeft⟩ ∘ₗ lengthProj 3 := tensorMap_genOp_left w b (.cap x) 1
  have h3 := op_append_comp_lengthProj (R := R) w [⟨0, .returnRight⟩] [⟨1, .returnLeft⟩] 1 3
    (by simp)
  simp only [op_singleton] at h3
  rw [h1, h2, ← h3]
  exact (op_comp_lengthProj_eq w 1 _ []
    (fun s t hs => eval_snake w 0 [] s t (by omega))).trans (by simp)

/-- The second zig-zag identity for the arcs returning to the two edges. -/
theorem zag_aux (w : Rˣ) (b : Bool) (x : Bool) :
    tensorMap 2 (genOp (R := R) w b (.cap x)).1 (lengthProj 1) ∘ₗ
        tensorMap 1 (lengthProj 1) (genOp w b (.cup x)).1 = lengthProj 1 := by
  have h1 : tensorMap 1 (lengthProj 1) (genOp (R := R) w b (.cup x)).1 =
      Slice.op w ⟨1, .returnRight⟩ ∘ₗ lengthProj 1 := tensorMap_genOp_left w b (.cup x) 1
  have h2 : tensorMap 2 (genOp (R := R) w b (.cap x)).1 (lengthProj 1) =
      Slice.op w ⟨0, .returnLeft⟩ ∘ₗ lengthProj 3 := tensorMap_genOp_right w b (.cap x) 1
  have h3 := op_append_comp_lengthProj (R := R) w [⟨1, .returnRight⟩] [⟨0, .returnLeft⟩] 1 3
    (by simp)
  simp only [op_singleton] at h3
  rw [h1, h2, ← h3]
  exact (op_comp_lengthProj_eq w 1 _ []
    (fun s t hs => eval_snake' w 0 [] s t (by omega))).trans (by simp)

/-- The strict model of the crossings, cups and caps of the presented ribbon category in typed
operators: the identities are the projections onto the lists of the length of a sign word, the
composition is the composition of operators, the juxtaposition lets the first operator act on
the lowest ends, and the generators act by their pieces. -/
def model (w : Rˣ) (b : Bool) : StrictModel RibbonCat.sig (TypedHom R) where
  id v := ⟨lengthProj v.length, isTyped_lengthProj _⟩
  comp f g := ⟨g.1 ∘ₗ f.1, f.2.comp g.2⟩
  tensor {u v x z} f g := ⟨tensorMap u.length f.1 g.1, by
    simpa only [List.length_append] using f.2.tensorMap g.2⟩
  id_comp f := Subtype.ext f.2.1
  comp_id f := Subtype.ext f.2.2
  assoc f g h := Subtype.ext (LinearMap.comp_assoc _ _ _).symm
  tensor_id u v := Subtype.ext (by
    simp only [List.length_append]
    exact tensorMap_lengthProj u.length v.length)
  tensor_comp f f' g g' := Subtype.ext (tensorMap_comp f.2 _ _ _)
  tensor_assoc f g h := TypedHom.heq (List.append_assoc _ _ _) (List.append_assoc _ _ _) _ _ (by
    simp only [List.length_append]
    exact tensorMap_assoc _ _ _ _ _)
  id_nil_tensor f := Subtype.ext (tensorMap_zero_left f.1)
  tensor_id_nil f := TypedHom.heq (List.append_nil _) (List.append_nil _) _ _
    (tensorMap_zero_right f.2)
  gen := genOp w b
  zig x := Subtype.ext (zig_aux w b x)
  zag x := Subtype.ext (zag_aux w b x)

/-- The operator of a slab in the model is the operator of its slice, on the lists of the
length of its source. -/
theorem model_slab_val (w : Rˣ) (b : Bool) (x : Slab RibbonCat.sig) :
    ((model (R := R) w b).slab x).1 = Slice.op w (ofSlab b x) ∘ₗ lengthProj x.src.length := by
  have h := tensorMap_tensorMap_genOp (R := R) w b x.gen x.left.length x.right.length
  have e : x.src.length = x.left.length + (x.gen.dom.length + x.right.length) := by
    simp [Slab.src]
  refine h.trans ?_
  rw [e]
  rfl

/-- The operator of a path of slabs in the model is the operator of its picture, on the lists
of the length of its source. -/
theorem model_path_val (w : Rˣ) (b : Bool) {v v' : List Bool} (W : List (Slab RibbonCat.sig))
    (h : IsPath v W v') :
    ((model (R := R) w b).path W h).1 = op w (ofSlabs b W) ∘ₗ lengthProj v.length := by
  induction W generalizing v with
  | nil =>
    obtain rfl : v = v' := h
    exact (LinearMap.id_comp _).symm
  | cons x W ih =>
    obtain ⟨rfl, h2⟩ := h
    change ((model (R := R) w b).path W h2).1 ∘ₗ ((model (R := R) w b).slab x).1 = _
    rw [ih h2, ofSlabs_cons, op_cons, LinearMap.comp_assoc, LinearMap.comp_assoc]
    congr 1
    rw [← model_slab_val]
    exact ((model (R := R) w b).slab x).2.2

/-! ### The ribbon relations in the model -/

theorem ofGen_box (b p s t : Bool) :
    ofGen b (Gen.box (S := RibbonCat.sig) (p, s, t)) = crossPiece (p == b) := by
  cases p <;> cases b <;> rfl

/-- Two typed words whose pictures have the same operator on the lists of the length of their
source have the same value in the model. -/
theorem model_eval_homMk_eq (w : Rˣ) (b : Bool) {A B : RibbonCat.Diag} (W W' : Word A B)
    (h : op (R := R) w (ofSlabs b W.slabs) ∘ₗ lengthProj A.as.length =
      op w (ofSlabs b W'.slabs) ∘ₗ lengthProj A.as.length) :
    (model (R := R) w b).eval (homMk W) = (model w b).eval (homMk W') := by
  rw [StrictModel.eval_mk, StrictModel.eval_mk]
  refine Subtype.ext ?_
  rw [model_path_val, model_path_val]
  exact h

open RibbonCat in
/-- The model identifies the two sides of every relation of the presented ribbon category. -/
theorem model_eval_eq_of_rel (w : Rˣ) (b : Bool) {A B : RibbonCat.Diag} {f g : A ⟶ B}
    (h : RibbonCat.Rel f g) : (model (R := R) w b).eval f = (model w b).eval g := by
  cases h with
  | inv p s t =>
    refine model_eval_homMk_eq w b
      ⟨[⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩], ⟨rfl, rfl, rfl⟩⟩ ⟨[], rfl⟩ ?_
    cases p <;> cases b
    · exact (op_cross_cross_not w true 2 0 le_rfl).trans (LinearMap.id_comp _).symm
    · exact (op_cross_cross_not w false 2 0 le_rfl).trans (LinearMap.id_comp _).symm
    · exact (op_cross_cross_not w false 2 0 le_rfl).trans (LinearMap.id_comp _).symm
    · exact (op_cross_cross_not w true 2 0 le_rfl).trans (LinearMap.id_comp _).symm
  | yangBaxter s t u =>
    refine model_eval_homMk_eq w b
      ⟨[⟨[], .box (true, s, t), [u]⟩, ⟨[t], .box (true, s, u), []⟩,
        ⟨[], .box (true, t, u), [s]⟩], ⟨rfl, rfl, rfl, rfl⟩⟩
      ⟨[⟨[s], .box (true, t, u), []⟩, ⟨[], .box (true, s, u), [t]⟩,
        ⟨[u], .box (true, s, t), []⟩], ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
    cases b
    · exact op_braid w false
    · exact op_braid w true
  | cupRight s t =>
    refine model_eval_homMk_eq w b
      ⟨[⟨[t], .cup s, []⟩, ⟨[], .box (true, t, s), [!s]⟩, ⟨[s], .box (true, t, !s), []⟩],
        ⟨rfl, rfl, rfl, rfl⟩⟩
      ⟨[⟨[], .cup s, [t]⟩], ⟨rfl, rfl⟩⟩ ?_
    cases b
    · exact op_cupRight w false
    · exact op_cupRight w true
  | cupLeft s t =>
    refine model_eval_homMk_eq w b
      ⟨[⟨[], .cup s, [t]⟩, ⟨[s], .box (true, !s, t), []⟩, ⟨[], .box (true, s, t), [!s]⟩],
        ⟨rfl, rfl, rfl, rfl⟩⟩
      ⟨[⟨[t], .cup s, []⟩], ⟨rfl, rfl⟩⟩ ?_
    cases b
    · exact op_cupLeft w false
    · exact op_cupLeft w true
  | capRight s t =>
    refine model_eval_homMk_eq w b
      ⟨[⟨[], .box (true, t, !s), [s]⟩, ⟨[!s], .box (true, t, s), []⟩, ⟨[], .cap s, [t]⟩],
        ⟨rfl, rfl, rfl, rfl⟩⟩
      ⟨[⟨[t], .cap s, []⟩], ⟨rfl, rfl⟩⟩ ?_
    cases b
    · exact op_capRight w false
    · exact op_capRight w true
  | capLeft s t =>
    refine model_eval_homMk_eq w b
      ⟨[⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩, ⟨[t], .cap s, []⟩],
        ⟨rfl, rfl, rfl, rfl⟩⟩
      ⟨[⟨[], .cap s, [t]⟩], ⟨rfl, rfl⟩⟩ ?_
    cases b
    · exact op_capLeft w false
    · exact op_capLeft w true
  | curlL_pos s =>
    cases s
    · refine model_eval_homMk_eq w b
        ⟨[⟨[], .cup true, [false]⟩, ⟨[true], .box (true, false, false), []⟩, ⟨[], .cap false, [false]⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩
        ⟨[⟨[false], .cup false, []⟩, ⟨[], .box (true, false, false), [true]⟩, ⟨[false], .cap true, []⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      cases b
      · exact (op_curl_below w false).trans (op_curl w false 1 0 Nat.one_pos).symm
      · exact (op_curl_below w true).trans (op_curl w true 1 0 Nat.one_pos).symm
    · refine model_eval_homMk_eq w b
        ⟨[⟨[], .cup false, [true]⟩, ⟨[false], .box (true, true, true), []⟩, ⟨[], .cap true, [true]⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩
        ⟨[⟨[true], .cup true, []⟩, ⟨[], .box (true, true, true), [false]⟩, ⟨[true], .cap false, []⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      cases b
      · exact (op_curl_below w false).trans (op_curl w false 1 0 Nat.one_pos).symm
      · exact (op_curl_below w true).trans (op_curl w true 1 0 Nat.one_pos).symm
  | curlL_neg s =>
    cases s
    · refine model_eval_homMk_eq w b
        ⟨[⟨[], .cup true, [false]⟩, ⟨[true], .box (false, false, false), []⟩, ⟨[], .cap false, [false]⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩
        ⟨[⟨[false], .cup false, []⟩, ⟨[], .box (false, false, false), [true]⟩, ⟨[false], .cap true, []⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      cases b
      · exact (op_curl_below w true).trans (op_curl w true 1 0 Nat.one_pos).symm
      · exact (op_curl_below w false).trans (op_curl w false 1 0 Nat.one_pos).symm
    · refine model_eval_homMk_eq w b
        ⟨[⟨[], .cup false, [true]⟩, ⟨[false], .box (false, true, true), []⟩, ⟨[], .cap true, [true]⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩
        ⟨[⟨[true], .cup true, []⟩, ⟨[], .box (false, true, true), [false]⟩, ⟨[true], .cap false, []⟩],
          ⟨rfl, rfl, rfl, rfl⟩⟩ ?_
      cases b
      · exact (op_curl_below w true).trans (op_curl w true 1 0 Nat.one_pos).symm
      · exact (op_curl_below w false).trans (op_curl w false 1 0 Nat.one_pos).symm
  | curlR_pos_neg s =>
    cases s
    · refine model_eval_homMk_eq w b
        ⟨[⟨[false], .cup false, []⟩, ⟨[], .box (true, false, false), [true]⟩, ⟨[false], .cap true, []⟩,
          ⟨[false], .cup false, []⟩, ⟨[], .box (false, false, false), [true]⟩, ⟨[false], .cap true, []⟩],
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ ⟨[], rfl⟩ ?_
      cases b
      · exact (op_curl_curl w false).trans (LinearMap.id_comp _).symm
      · exact (op_curl_curl w true).trans (LinearMap.id_comp _).symm
    · refine model_eval_homMk_eq w b
        ⟨[⟨[true], .cup true, []⟩, ⟨[], .box (true, true, true), [false]⟩, ⟨[true], .cap false, []⟩,
          ⟨[true], .cup true, []⟩, ⟨[], .box (false, true, true), [false]⟩, ⟨[true], .cap false, []⟩],
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ ⟨[], rfl⟩ ?_
      cases b
      · exact (op_curl_curl w false).trans (LinearMap.id_comp _).symm
      · exact (op_curl_curl w true).trans (LinearMap.id_comp _).symm
  | curlR_neg_pos s =>
    cases s
    · refine model_eval_homMk_eq w b
        ⟨[⟨[false], .cup false, []⟩, ⟨[], .box (false, false, false), [true]⟩, ⟨[false], .cap true, []⟩,
          ⟨[false], .cup false, []⟩, ⟨[], .box (true, false, false), [true]⟩, ⟨[false], .cap true, []⟩],
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ ⟨[], rfl⟩ ?_
      cases b
      · exact (op_curl_curl w true).trans (LinearMap.id_comp _).symm
      · exact (op_curl_curl w false).trans (LinearMap.id_comp _).symm
    · refine model_eval_homMk_eq w b
        ⟨[⟨[true], .cup true, []⟩, ⟨[], .box (false, true, true), [false]⟩, ⟨[true], .cap false, []⟩,
          ⟨[true], .cup true, []⟩, ⟨[], .box (true, true, true), [false]⟩, ⟨[true], .cap false, []⟩],
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ ⟨[], rfl⟩ ?_
      cases b
      · exact (op_curl_curl w true).trans (LinearMap.id_comp _).symm
      · exact (op_curl_curl w false).trans (LinearMap.id_comp _).symm

/-- The model identifies the planar diagrams that are related by the ribbon relations under
composition and whiskering. -/
theorem model_eval_eq_of_closure (w : Rˣ) (b : Bool) {A B : RibbonCat.Diag} {f g : A ⟶ B}
    (h : MonoidalQuotient.Closure RibbonCat.Rel f g) :
    (model (R := R) w b).eval f = (model w b).eval g := by
  induction h with
  | of h => exact model_eval_eq_of_rel w b h
  | whiskerLeft X _ ih => rw [StrictModel.eval_whiskerLeft, StrictModel.eval_whiskerLeft, ih]
  | whiskerRight Z _ ih => rw [StrictModel.eval_whiskerRight, StrictModel.eval_whiskerRight, ih]
  | comp_left f _ ih => rw [StrictModel.eval_comp, StrictModel.eval_comp, ih]
  | comp_right g _ ih => rw [StrictModel.eval_comp, StrictModel.eval_comp, ih]

theorem model_eval_eq_of_eqvGen (w : Rˣ) (b : Bool) {A B : RibbonCat.Diag} {f g : A ⟶ B}
    (h : Relation.EqvGen (@MonoidalQuotient.Closure _ _ _ RibbonCat.Rel A B) f g) :
    (model (R := R) w b).eval f = (model w b).eval g := by
  induction h with
  | rel _ _ h => exact model_eval_eq_of_closure w b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Two words of slabs with the same morphism in the presented ribbon category have the same
operator on the lists of the length of their source. -/
theorem op_ofSlabs_eq_of_ofWord_eq (w : Rˣ) (b : Bool) {v v' : List Bool}
    (W W' : List (Slab RibbonCat.sig)) (h : IsPath v W v') (h' : IsPath v W' v')
    (e : RibbonCat.ofWord W h = RibbonCat.ofWord W' h') :
    op (R := R) w (ofSlabs b W) ∘ₗ lengthProj v.length =
      op w (ofSlabs b W') ∘ₗ lengthProj v.length := by
  have h1 : Relation.EqvGen
      (@MonoidalQuotient.Closure _ _ _ RibbonCat.Rel (Obj.mk v : RibbonCat.Diag) (Obj.mk v'))
      (homMk ⟨W, h⟩) (homMk ⟨W', h'⟩) :=
    Quot.eqvGen_exact e
  have h2 := congrArg Subtype.val (model_eval_eq_of_eqvGen (R := R) w b h1)
  rw [StrictModel.eval_mk, StrictModel.eval_mk, model_path_val, model_path_val] at h2
  exact h2

/-- **The biangle invariant is an invariant of the presented ribbon category.**  Two words of
slabs with the same morphism in the presented ribbon category have the same biangle invariant,
for all states of the two edges. -/
theorem eval_ofSlabs_eq_of_ofWord_eq (w : Rˣ) (b : Bool) {v v' : List Bool}
    (W W' : List (Slab RibbonCat.sig)) (h : IsPath v W v') (h' : IsPath v W' v')
    (e : RibbonCat.ofWord W h = RibbonCat.ofWord W' h') (s t : List ℤˣ)
    (hs : s.length = v.length) :
    eval (R := R) w (ofSlabs b W) s t = eval w (ofSlabs b W') s t := by
  have h1 := LinearMap.congr_fun (op_ofSlabs_eq_of_ofWord_eq (R := R) w b W W' h h' e)
    (Finsupp.single s 1)
  simp only [LinearMap.comp_apply, lengthProj_single_of_length _ s (1 : R) hs] at h1
  exact DFunLike.congr_fun h1 t

end Biangle

end Skein
