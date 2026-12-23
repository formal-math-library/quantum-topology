/-
The combination of G2 webs that stands for a double edge.
-/
import Canon.Lemmas.Skein.Spider.G2.Pieces
import Canon.Lemmas.Skein.Spider.G2.SingleRelations
import Canon.Lemmas.Skein.Spider.G2.Slices
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Skein.Spider.G2Spider
import Canon.Lemmas.WebCategory.SliceScript
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The double edge of the G2 spider

On two single strands the combination of the strands, the H-shaped piece, the two arcs and the
two vertices joined by a strand that is killed by every arc and every vertex above or below it is
a multiple of an idempotent.  It takes the place of a double edge: it is the expansion of a double
edge into single strands, up to sign, with the denominators cleared by
`(q + 1 + q⁻¹) * (q² - 1 + q⁻²)`, in `q = v ^ 2`.
Its closure gives the value of a loop of a double edge.

## Main definitions

* `Skein.G2.sliceHom`: the morphism of a list of slices.
* `Skein.G2.doubleEdge`: the combination on two strands.

## Main results

* `Skein.G2.cup_doubleEdge`, `Skein.G2.doubleEdge_cap`, `Skein.G2.fork_doubleEdge`,
  `Skein.G2.doubleEdge_join`: arcs and vertices kill it.
* `Skein.G2.doubleEdge_comp_doubleEdge`: it is a multiple of an idempotent.
* `Skein.G2.closeStrands_doubleEdge`: the value of a loop of a double edge.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.G2

open PlanarWebSignature PlanarWebCategory G2Layers

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The object of `n` strands. -/
abbrev strandsObj (n : ℕ) : Spider v :=
  ⟨strands n⟩

/-- The diagram of a list of slices on `n` strands. -/
abbrev sliceDiagram (n : ℕ) (l : List Layer) : singleSignature.Diagram K :=
  layerProd K (layersOf (strands n) l)

/-- The diagram of slices that fit is a web. -/
theorem sliceDiagram_mem {n m : ℕ} {l : List Layer} (h : exec n l = some m) :
    sliceDiagram n l ∈ webSpan K (strands n) (strands m) :=
  prod_mem_cells (isWeb_layersOf (runs_of_exec h))

/-- The diagram of slices put after others. -/
theorem sliceDiagram_append {n m : ℕ} {a : List Layer} (h : exec n a = some m) (b : List Layer) :
    (sliceDiagram n (a ++ b) : singleSignature.Diagram K) =
        sliceDiagram n a * sliceDiagram m b := by
  simp [sliceDiagram, layerProd, layersOf_append (runs_of_exec h)]

/-- The layers of slices that fit have these slices. -/
theorem slicesOf_layersOf {S : PlanarWebSignature} [DecidableEq S.Colour] :
    ∀ {w t : List S.Colour} {l : List S.Slice}, run w l = some t → slicesOf (layersOf w l) = l
  | _, _, [], _ => rfl
  | _, _, (i, p) :: l, h => by
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, y, rfl, rfl, rfl⟩ := exists_of_step hr
    rw [layersOf_cons]
    exact congrArg _ (slicesOf_layersOf hl)

/-- The diagram of slices beside further strands. -/
theorem whisk_sliceDiagram {n m : ℕ} {l : List Layer} (h : exec n l = some m) (a b : ℕ) :
    whisk K (strands a) (strands b) (sliceDiagram n l) =
      (sliceDiagram (a + n + b) (shift a l) : singleSignature.Diagram K) := by
  have e := layersOf_shift (strands a) (strands b) (isWeb_layersOf (runs_of_exec h))
  rw [slicesOf_layersOf (runs_of_exec h), List.length_replicate, ← strands_add,
    ← strands_add] at e
  simp only [sliceDiagram, layerProd, e, whisk_prod, whiskLayers]

variable {v} in
/-- The morphism of a list of slices. -/
abbrev sliceHom {n m : ℕ} (l : List Layer) (h : exec n l = some m) :
    strandsObj v n ⟶ strandsObj v m :=
  homMk (sliceDiagram n l) (sliceDiagram_mem h)

/-- The composite of two morphisms of slices. -/
theorem sliceHom_comp {n m t : ℕ} {a b : List Layer} (ha : exec n a = some m)
    (hb : exec m b = some t) :
    (sliceHom a ha : strandsObj v n ⟶ _) ≫ sliceHom b hb =
      sliceHom (a ++ b) (exec_append_some ha hb) :=
  homMk_congr (sliceDiagram_append ha b).symm

/-- The empty list of slices is the identity. -/
theorem sliceHom_nil (n : ℕ) :
    (sliceHom [] rfl : strandsObj v n ⟶ strandsObj v n) = 𝟙 _ :=
  rfl

/-- Isotopic lists of slices give one morphism. -/
theorem sliceHom_eq_of_iso {n m : ℕ} {a b : List Layer} (i : Iso n a b) (ha : exec n a = some m)
    (hb : exec n b = some m) :
    (sliceHom a ha : strandsObj v n ⟶ _) = sliceHom b hb :=
  congrArg (ofWebClass (rel := singleRelations v) (s := strandsObj v n) (t := strandsObj v m))
    (i.class_eq (runs_of_exec ha) (runs_of_exec hb))

/-- An equation between morphisms of slices holds inside further slices. -/
theorem sliceHom_replace {n m k j a b : ℕ} {A B p q : List Layer} (r : K)
    {hA : exec k A = some j} {hB : exec k B = some j}
    (e : (sliceHom A hA : strandsObj v k ⟶ _) = r • sliceHom B hB)
    (hp : exec n p = some (a + k + b)) (hq : exec (a + j + b) q = some m) :
    (sliceHom (p ++ shift a A ++ q)
        (exec_append_some (exec_append_some hp (exec_shift hA a b)) hq) : strandsObj v n ⟶ _) =
      r • sliceHom (p ++ shift a B ++ q)
        (exec_append_some (exec_append_some hp (exec_shift hB a b)) hq) := by
  have h : DiagEq (singleRelations v) (strands k) (strands j) (sliceDiagram k A)
      (r • sliceDiagram k B) :=
    ⟨sliceDiagram_mem hA, Submodule.smul_mem _ r (sliceDiagram_mem hB), Hom₂.mk_eq_mk_iff.1 e⟩
  have h' := ((DiagEq.refl (rel := singleRelations v) (sliceDiagram_mem hp)).mul
    ((h.whisk (strands a) (strands b)).cast (x' := strands (a + k + b))
      (y' := strands (a + j + b)) (by simp [strands_add]) (by simp [strands_add]))).mul
    (DiagEq.refl (rel := singleRelations v) (sliceDiagram_mem hq))
  refine Eq.trans ?_ (h'.mk_eq.trans ?_)
  · exact homMk_congr (by
      rw [sliceDiagram_append (exec_append_some hp (exec_shift hA a b)), sliceDiagram_append hp,
        whisk_sliceDiagram hA])
  · refine Eq.trans ?_ (Hom₂.mk_smul r _)
    exact homMk_congr (by
      rw [sliceDiagram_append (exec_append_some hp (exec_shift hB a b)), sliceDiagram_append hp,
        map_smul, whisk_sliceDiagram hB, mul_smul_comm, smul_mul_assoc])

/-! ### The relations on slices -/

/-- The value of a loop. -/
abbrev loopValue : K :=
  power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)

/-- The value of a face with two sides. -/
abbrev bigonValue : K :=
  -(power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6))

/-- A relation between two lists of slices gives an equation between their morphisms. -/
theorem sliceHom_eq_smul_of_relation {n m : ℕ} {a b : List Layer} {ha : exec n a = some m}
    {hb : exec n b = some m} (r : K)
    (h : sliceDiagram n a - r • sliceDiagram n b ∈ singleRelations v (strands n) (strands m)) :
    (sliceHom a ha : strandsObj v n ⟶ _) = r • sliceHom b hb :=
  (diagEq_of_rel (rel := singleRelations v) h (sliceDiagram_mem ha)
    (Submodule.smul_mem _ r (sliceDiagram_mem hb))).mk_eq

/-- The loop is a scalar. -/
theorem sliceHom_loop :
    (sliceHom [(0, .cup ()), (0, .cap ())] rfl : strandsObj v 0 ⟶ strandsObj v 0) =
      loopValue v • sliceHom [] rfl :=
  sliceHom_eq_smul_of_relation v _ Relation.loop

/-- The monogon vanishes. -/
theorem sliceHom_monogon :
    (sliceHom (slicesOf monogonLayers) rfl : strandsObj v 0 ⟶ strandsObj v 1) =
      (0 : K) • sliceHom (slicesOf monogonLayers) rfl :=
  sliceHom_eq_smul_of_relation v _ (by rw [zero_smul, sub_zero]; exact Relation.monogon)

/-- The bigon is a scalar. -/
theorem sliceHom_bigon :
    (sliceHom (slicesOf bigonLayers) rfl :
        strandsObj v 1 ⟶ strandsObj v 1) =
      bigonValue v • sliceHom [] rfl := by
  have e : layersOf (strands 1) (slicesOf bigonLayers) = bigonLayers := rfl
  have e₀ : (sliceDiagram 1 [] : singleSignature.Diagram K) = 1 := rfl
  refine sliceHom_eq_smul_of_relation v _ ?_
  rw [e₀, bigonValue, neg_smul, sub_neg_eq_add, sliceDiagram, e]
  exact Relation.bigon

/-- The triangle is a scalar times a vertex. -/
theorem sliceHom_triangle :
    (sliceHom (slicesOf (polygonLayers 1)) rfl : strandsObj v 0 ⟶ strandsObj v 3) =
      (power v 4 + 1 + power v (-4)) • sliceHom [(0, .vertex ())] rfl := by
  refine sliceHom_eq_smul_of_relation v _ ?_
  have e : layersOf (strands 0) (slicesOf (polygonLayers 1)) = polygonLayers 1 := rfl
  rw [sliceDiagram, e]
  exact Relation.triangle

/-! ### Webs of forks, joins and H-shaped pieces -/

/-- A script of isotopies gives equal morphisms. -/
theorem sliceHom_eq_of_script {n m : ℕ} {a b : List Layer} {ha : exec n a = some m}
    {hb : exec n b = some m} (os : List (ℕ × singleSignature.Instr))
    (h : execScript (strands n) os a = some b) :
    (sliceHom a ha : strandsObj v n ⟶ _) = sliceHom b hb :=
  sliceHom_eq_of_iso v (SliceIso.of_execScript h) ha hb

/-- A join on an arc is a monogon, so it vanishes. -/
theorem cup_join_eq_zero :
    (sliceHom ((0, .cup ()) :: join 0) rfl : strandsObj v 0 ⟶ strandsObj v 1) = 0 :=
  ((sliceHom_eq_of_script v (b := (slicesOf monogonLayers)) (hb := rfl)
    [(0, .fromRight), (0, .twist ()), (3, .straightRight), (1, .twist ()),
    (4, .fromLeft), (3, .fromLeft), (2, .fromLeft), (1, .straightLeft), (0, .fromLeft),
    (1, .straightLeft)] (by decide +kernel)).trans (sliceHom_monogon v)).trans (zero_smul _ _)

/-- A fork under an arc is a monogon, so it vanishes. -/
theorem fork_cap_eq_zero :
    (sliceHom (fork 0 ++ [(0, .cap ())]) rfl : strandsObj v 1 ⟶ strandsObj v 0) = 0 :=
  ((sliceHom_eq_of_script v (b := [] ++ PlanarWebSignature.shift 1
      (slicesOf monogonLayers) ++ [(0, .cap ())]) (hb := rfl)
    [(0, .twist ()), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
    (1, .fromLeft), (0, .twist ()), (2, .fromLeft), (1, .twist ()), (3, .fromLeft), (2, .fromLeft),
    (1, .straightLeft), (0, .fromLeft), (1, .straightLeft)] (by decide +kernel)).trans
    (sliceHom_replace v (a := 1) (b := 0) (p := []) (q := [(0, .cap ())]) 0
      (sliceHom_monogon v) rfl rfl)).trans (zero_smul _ _)

/-- A join on a fork is a bigon. -/
theorem fork_join_eq :
    (sliceHom (fork 0 ++ join 0) rfl : strandsObj v 1 ⟶ strandsObj v 1) = bigonValue v • 𝟙 _ :=
  (sliceHom_eq_of_script v (b := (slicesOf bigonLayers)) (hb := rfl)
    [(2, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft),
    (2, .twist ()), (5, .fromLeft), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft),
    (0, .twist ()), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft)] (by decide +kernel)).trans
    (sliceHom_bigon v)

/-- An H-shaped piece on an arc has a bigon. -/
theorem cup_hPiece_eq :
    (sliceHom ((0, .cup ()) :: hPiece 0) rfl : strandsObj v 0 ⟶ strandsObj v 2) =
      bigonValue v • sliceHom [(0, .cup ())] rfl :=
  (sliceHom_eq_of_script v (b := [(0, .cup ())] ++ PlanarWebSignature.shift 1
      (slicesOf bigonLayers) ++ []) (hb := rfl)
    [(0, .fromRight), (1, .straightRight), (1, .twist ()), (3, .fromLeft),
    (2, .fromLeft), (1, .straightLeft), (1, .twist ()), (4, .fromLeft), (3, .fromLeft),
    (2, .fromLeft), (1, .straightLeft), (1, .bendLeft 0), (0, .fromRight)]
    (by decide +kernel)).trans
    (sliceHom_replace v (a := 1) (b := 0) (p := [(0, .cup ())]) (q := []) _
      (sliceHom_bigon v) rfl rfl)

/-- An H-shaped piece under an arc has a bigon. -/
theorem hPiece_cap_eq :
    (sliceHom (hPiece 0 ++ [(0, .cap ())]) rfl : strandsObj v 2 ⟶ strandsObj v 0) =
      bigonValue v • sliceHom [(0, .cap ())] rfl :=
  (sliceHom_eq_of_script v (b := [] ++ PlanarWebSignature.shift 0
      (slicesOf bigonLayers) ++ [(0, .cap ())]) (hb := rfl)
    [(0, .twist ()), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
    (2, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft), (4, .fromRight)]
    (by decide +kernel)).trans
    (sliceHom_replace v (a := 0) (b := 1) (p := []) (q := [(0, .cap ())]) _
      (sliceHom_bigon v) rfl rfl)

/-- An H-shaped piece on a fork has a triangle. -/
theorem fork_hPiece_eq :
    (sliceHom (fork 0 ++ hPiece 0) rfl : strandsObj v 1 ⟶ strandsObj v 2) =
      (power v 4 + 1 + power v (-4)) • sliceHom (fork 0) rfl :=
  ((sliceHom_eq_of_script v (b := [] ++ PlanarWebSignature.shift 1 (slicesOf
      (polygonLayers 1)) ++ [(0, .cap ())]) (hb := rfl)
    [(2, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft),
    (4, .twist ()), (6, .fromLeft), (5, .fromLeft), (4, .straightLeft), (4, .twist ()),
    (7, .fromLeft), (6, .fromLeft), (5, .fromLeft), (4, .straightLeft), (0, .twist ()),
    (2, .fromLeft), (1, .fromLeft), (0, .straightLeft), (1, .fromLeft), (2, .fromLeft),
    (3, .fromLeft), (4, .fromLeft), (5, .fromLeft), (2, .fromLeft), (3, .fromLeft), (1, .fromLeft),
    (2, .fromLeft)] (by decide +kernel)).trans
    (sliceHom_replace v (a := 1) (b := 0) (p := []) (q := [(0, .cap ())]) _
      (sliceHom_triangle v) rfl rfl)).trans
    (congrArg _ (sliceHom_eq_of_script v [(0, .bendLeft 0), (1, .fromRight), (2, .fromRight),
      (0, .untwist)] (by decide +kernel)))

/-- A join on an H-shaped piece has a triangle. -/
theorem hPiece_join_eq :
    (sliceHom (hPiece 0 ++ join 0) rfl : strandsObj v 2 ⟶ strandsObj v 1) =
      (power v 4 + 1 + power v (-4)) • sliceHom (join 0) rfl :=
  ((sliceHom_eq_of_script v (b := [] ++ PlanarWebSignature.shift 1 (slicesOf
      (polygonLayers 1)) ++ [(0, .cap ()), (1, .cap ())]) (hb := rfl)
    [(0, .twist ()), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
    (1, .fromLeft), (1, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .fromLeft),
    (1, .straightLeft), (4, .fromRight), (3, .fromLeft), (5, .fromRight), (4, .fromLeft),
    (3, .twist ()), (5, .fromLeft), (4, .fromLeft), (3, .straightLeft), (6, .fromRight),
    (5, .fromLeft)] (by decide +kernel)).trans
    (sliceHom_replace v (a := 1) (b := 1) (p := []) (q := [(0, .cap ()), (1, .cap ())]) _
      (sliceHom_triangle v) rfl rfl)).trans
    (congrArg _ (sliceHom_eq_of_script v [(0, .bendLeft 0), (1, .fromRight), (2, .fromRight),
      (0, .untwist)] (by decide +kernel)))

/-- The square, with a leg bent down at either end, in two terms of two vertices and two of
none. -/
theorem hPiece_hPiece_eq :
    (sliceHom (hPiece 0 ++ hPiece 0) rfl : strandsObj v 2 ⟶ strandsObj v 2) =
      -(power v 2 + power v (-2)) • (sliceHom (hPiece 0) rfl + sliceHom (join 0 ++ fork 0) rfl) +
        (power v 2 + 1 + power v (-2)) •
          (𝟙 _ + sliceHom [(0, .cap ()), (0, .cup ())] rfl) := by
  let q : List Layer := [(0, .cap ()), (2, .cap ())]
  let T : List Layer := slicesOf treeLayers
  let R : List Layer := (0, .cup ()) :: PlanarWebSignature.shift 1 T ++ [(0, .cap ())]
  let A : List Layer := [(0, .cup ()), (2, .cup ())]
  let N : List Layer := [(0, .cup ()), (1, .cup ())]
  have hT : (sliceDiagram 0 T : singleSignature.Diagram K) = layerProd K treeLayers := rfl
  have hR : (sliceDiagram 0 R : singleSignature.Diagram K) =
      rotated 4 (layerProd K treeLayers) := by
    rw [show R = [(0, .cup ())] ++ PlanarWebSignature.shift 1 T ++ [(0, .cap ())] from rfl,
      sliceDiagram_append (n := 0) (m := 6) rfl, sliceDiagram_append (n := 0) (m := 2) rfl,
      ← whisk_sliceDiagram (n := 0) (m := 4) (l := T) rfl 1 1, hT]
    simp [rotated, sliceDiagram, layerProd, layersOf, layer]
    rfl
  have hP : (sliceDiagram 0 (slicesOf (polygonLayers 2)) : singleSignature.Diagram K) =
      layerProd K (polygonLayers 2) := rfl
  have mem : ∀ {l : List Layer}, exec 0 l = some 4 →
      (sliceDiagram 0 l : singleSignature.Diagram K) ∈ webSpan K (strands 0) (strands 4) :=
    sliceDiagram_mem
  have h : DiagEq (singleRelations v) (strands 0) (strands 4)
      (sliceDiagram 0 (slicesOf (polygonLayers 2)))
      (-(power v 2 + power v (-2)) • (sliceDiagram 0 T + sliceDiagram 0 R) +
        (power v 2 + 1 + power v (-2)) • (sliceDiagram 0 A + sliceDiagram 0 N)) := by
    refine diagEq_of_rel ?_ (mem rfl) (add_mem (Submodule.smul_mem _ _ (add_mem (mem rfl)
        (mem rfl)))
      (Submodule.smul_mem _ _ (add_mem (mem rfl) (mem rfl))))
    rw [hP, hT, hR, neg_smul, neg_add_eq_sub, sub_sub_eq_add_sub]
    exact Relation.square
  have h' := (((h.whisk (strands 1) (strands 1)).cast (x' := strands 2) (y' := strands 6)
    rfl rfl)).mul (DiagEq.refl (rel := singleRelations v) (sliceDiagram_mem (n := 6) (m := 2)
        (l := q) rfl))
  have step : ∀ {l : List Layer} (hl : exec 0 l = some 4),
      whisk K (strands 1) (strands 1) (sliceDiagram 0 l) * sliceDiagram 6 q =
        (sliceDiagram 2 (PlanarWebSignature.shift 1 l ++ q) : singleSignature.Diagram K) :=
            fun hl => by
    rw [sliceDiagram_append (exec_shift hl 1 1), whisk_sliceDiagram hl]
  refine (sliceHom_eq_of_script v (b := PlanarWebSignature.shift 1 (slicesOf
      (polygonLayers 2)) ++ q)
    (hb := rfl)
    [(4, .fromRight), (5, .fromRight), (6, .fromRight), (7, .fromRight), (8, .fromRight),
      (2, .twist ()), (4, .fromLeft), (3, .fromLeft), (2, .straightLeft), (4, .twist ()),
      (6, .fromLeft), (5, .fromLeft), (4, .straightLeft), (6, .twist ()), (8, .fromLeft),
      (7, .fromLeft), (6, .straightLeft), (0, .twist ()), (2, .fromLeft), (1, .fromLeft),
      (0, .straightLeft), (1, .fromLeft), (2, .fromLeft), (3, .fromLeft), (4, .fromLeft),
      (5, .fromLeft), (6, .fromLeft), (7, .fromLeft)] (by decide +kernel)).trans ?_
  refine (homMk_congr (step rfl).symm).trans (h'.mk_eq.trans ?_)
  rw [← sliceHom_eq_of_script v (a := PlanarWebSignature.shift 1 T ++ q) (ha := rfl)
      (b := hPiece 0) (hb := rfl)
      [(1, .bendLeft 3), (2, .fromRight), (3, .fromRight), (4, .fromRight), (1, .untwist),
        (1, .fromRight), (0, .bendLeft 0), (1, .fromRight), (2, .fromRight), (0, .untwist)]
      (by decide +kernel),
    ← sliceHom_eq_of_script v (a := PlanarWebSignature.shift 1 R ++ q) (ha := rfl)
        (b := join 0 ++ fork 0) (hb := rfl)
      [(3, .fromRight), (2, .fromRight), (3, .bendLeft 2), (4, .fromRight), (5, .fromRight),
        (3, .untwist), (4, .fromRight), (5, .fromLeft), (3, .fromRight), (4, .fromLeft),
        (0, .untwist), (0, .bendLeft 0), (1, .fromRight), (2, .fromRight), (0, .untwist)]
      (by decide +kernel),
    ← sliceHom_nil (v := v), ← sliceHom_eq_of_script v (a := PlanarWebSignature.shift 1 A ++ q)
        (ha := rfl) (b := []) (hb := rfl) [(2, .fromLeft), (1, .straightLeft),
        (0, .straightRight)] (by decide +kernel),
    ← sliceHom_eq_of_script v (a := PlanarWebSignature.shift 1 N ++ q) (ha := rfl)
        (b := [(0, .cap ()), (0, .cup ())]) (hb := rfl)
      [(1, .fromRight), (0, .straightRight), (0, .fromLeft)] (by decide +kernel)]
  refine Eq.trans (Hom₂.mk_congr (m' := -(power v 2 + power v (-2)) •
      (sliceDiagram 2 (PlanarWebSignature.shift 1 T ++ q) +
        sliceDiagram 2 (PlanarWebSignature.shift 1 R ++ q)) +
      (power v 2 + 1 + power v (-2)) •
        (sliceDiagram 2 (PlanarWebSignature.shift 1 A ++ q) +
          sliceDiagram 2 (PlanarWebSignature.shift 1 N ++ q))) ?_) rfl
  rw [map_add, map_smul, map_smul, map_add, map_add, add_mul, smul_mul_assoc, smul_mul_assoc,
    add_mul, add_mul, step rfl, step rfl, step rfl, step rfl]

/-! ### The double edge -/

/-- An arc from the empty word to two strands. -/
abbrev arcAbove : strandsObj v 0 ⟶ strandsObj v 2 :=
  sliceHom [(0, .cup ())] rfl

/-- An arc from two strands to the empty word. -/
abbrev arcBelow : strandsObj v 2 ⟶ strandsObj v 0 :=
  sliceHom [(0, .cap ())] rfl

/-- A vertex with one strand below and two above. -/
abbrev forkHom : strandsObj v 1 ⟶ strandsObj v 2 :=
  sliceHom (fork 0) rfl

/-- A vertex with two strands below and one above. -/
abbrev joinHom : strandsObj v 2 ⟶ strandsObj v 1 :=
  sliceHom (join 0) rfl

/-- Two strands joined by a rung. -/
abbrev rungHom : strandsObj v 2 ⟶ strandsObj v 2 :=
  sliceHom (hPiece 0) rfl

/-- `(q + 1 + q⁻¹) * (q² - 1 + q⁻²)` times the combination of single strands that a double edge
stands for, in `q = v ^ 2`: the multiple of the idempotent on two strands that is killed by arcs
and vertices. -/
def doubleEdge : strandsObj v 2 ⟶ strandsObj v 2 :=
  ((power v 2 + 1 + power v (-2)) * (power v 4 - 1 + power v (-4))) • (𝟙 _ - rungHom v) -
    (power v 2 + 1 + power v (-2)) • (arcBelow v ≫ arcAbove v) -
    (power v 4 - 1 + power v (-4)) • (joinHom v ≫ forkHom v)

/-- Two arcs form a loop. -/
theorem arcAbove_comp_arcBelow : arcAbove v ≫ arcBelow v = loopValue v • 𝟙 _ :=
  (sliceHom_comp v _ _).trans (sliceHom_loop v)

/-- An arc joined at a vertex is a monogon. -/
theorem arcAbove_comp_joinHom : arcAbove v ≫ joinHom v = 0 :=
  (sliceHom_comp v _ _).trans (cup_join_eq_zero v)

/-- An arc on both branches of a vertex is a monogon. -/
theorem forkHom_comp_arcBelow : forkHom v ≫ arcBelow v = 0 :=
  (sliceHom_comp v _ _).trans (fork_cap_eq_zero v)

/-- Two vertices joined by two strands form a bigon. -/
theorem forkHom_comp_joinHom : forkHom v ≫ joinHom v = bigonValue v • 𝟙 _ :=
  (sliceHom_comp v _ _).trans (fork_join_eq v)

/-- A rung on an arc closes a bigon. -/
theorem arcAbove_comp_rungHom : arcAbove v ≫ rungHom v = bigonValue v • arcAbove v :=
  (sliceHom_comp v _ _).trans (cup_hPiece_eq v)

/-- A rung under an arc closes a bigon. -/
theorem rungHom_comp_arcBelow : rungHom v ≫ arcBelow v = bigonValue v • arcBelow v :=
  (sliceHom_comp v _ _).trans (hPiece_cap_eq v)

/-- A rung on a vertex closes a triangle. -/
theorem forkHom_comp_rungHom :
    forkHom v ≫ rungHom v = (power v 4 + 1 + power v (-4)) • forkHom v :=
  (sliceHom_comp v _ _).trans (fork_hPiece_eq v)

/-- A vertex on a rung closes a triangle. -/
theorem rungHom_comp_joinHom :
    rungHom v ≫ joinHom v = (power v 4 + 1 + power v (-4)) • joinHom v :=
  (sliceHom_comp v _ _).trans (hPiece_join_eq v)

/-- Two rungs close a square. -/
theorem rungHom_comp_rungHom :
    rungHom v ≫ rungHom v =
      -(power v 2 + power v (-2)) • (rungHom v + joinHom v ≫ forkHom v) +
        (power v 2 + 1 + power v (-2)) • (𝟙 _ + arcBelow v ≫ arcAbove v) := by
  rw [show joinHom v ≫ forkHom v = sliceHom (join 0 ++ fork 0) rfl from sliceHom_comp v _ _,
    show arcBelow v ≫ arcAbove v = sliceHom [(0, .cap ()), (0, .cup ())] rfl from
      sliceHom_comp v _ _]
  exact (sliceHom_comp v _ _).trans (hPiece_hPiece_eq v)

/-- An even power of `v` as a power of `v ^ 2`. -/
theorem power_two_mul (a : ℕ) :
    power v (2 * a : ℕ) = power v 2 ^ a ∧ power v (-(2 * a : ℕ)) = power v (-2) ^ a := by
  constructor <;>
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (v ^ _), ← zpow_mul] <;> push_cast <;> ring_nf

/-- The powers of `v` in the relations, in `v ^ 2` and its inverse. -/
theorem power_eqs :
    power v 4 = power v 2 ^ 2 ∧ power v 6 = power v 2 ^ 3 ∧ power v 8 = power v 2 ^ 4 ∧
      power v 10 = power v 2 ^ 5 ∧ power v 12 = power v 2 ^ 6 ∧ power v 18 = power v 2 ^ 9 ∧
      power v (-4) = power v (-2) ^ 2 ∧ power v (-6) = power v (-2) ^ 3 ∧
      power v (-8) = power v (-2) ^ 4 ∧ power v (-10) = power v (-2) ^ 5 ∧
      power v (-12) = power v (-2) ^ 6 ∧ power v (-18) = power v (-2) ^ 9 :=
  ⟨(power_two_mul v 2).1, (power_two_mul v 3).1, (power_two_mul v 4).1, (power_two_mul v 5).1,
    (power_two_mul v 6).1, (power_two_mul v 9).1, (power_two_mul v 2).2, (power_two_mul v 3).2,
    (power_two_mul v 4).2, (power_two_mul v 5).2, (power_two_mul v 6).2, (power_two_mul v 9).2⟩

/-- The power of `v ^ 2` times that of its inverse. -/
theorem power_two_mul_neg_two : power v 2 * power v (-2) = 1 := by
  rw [← Units.val_mul, ← zpow_add]; simp

/-- An arc above kills the double edge. -/
theorem cup_doubleEdge : arcAbove v ≫ doubleEdge v = 0 := by
  obtain ⟨h4, h6, h8, h10, -, -, g4, g6, g8, g10, -, -⟩ := power_eqs v
  have hab := power_two_mul_neg_two v
  simp only [doubleEdge, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id,
    ← Category.assoc, arcAbove_comp_rungHom, arcAbove_comp_arcBelow, arcAbove_comp_joinHom,
    Linear.smul_comp, Category.id_comp, Limits.zero_comp, smul_zero, sub_zero]
  match_scalars
  simp only [loopValue, bigonValue, h4, h6, h8, h10, g4, g6, g8, g10]
  grind

/-- An arc below kills the double edge. -/
theorem doubleEdge_cap : doubleEdge v ≫ arcBelow v = 0 := by
  obtain ⟨h4, h6, h8, h10, -, -, g4, g6, g8, g10, -, -⟩ := power_eqs v
  have hab := power_two_mul_neg_two v
  simp only [doubleEdge, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    Category.assoc, rungHom_comp_arcBelow, arcAbove_comp_arcBelow, forkHom_comp_arcBelow,
    Linear.comp_smul, Category.comp_id, Limits.comp_zero, smul_zero, sub_zero]
  match_scalars
  simp only [loopValue, bigonValue, h4, h6, h8, h10, g4, g6, g8, g10]
  grind

/-- A vertex below kills the double edge. -/
theorem fork_doubleEdge : forkHom v ≫ doubleEdge v = 0 := by
  obtain ⟨h4, h6, -, -, -, -, g4, g6, -, -, -, -⟩ := power_eqs v
  have hab := power_two_mul_neg_two v
  simp only [doubleEdge, Preadditive.comp_sub, Linear.comp_smul, Category.comp_id,
    ← Category.assoc, forkHom_comp_rungHom, forkHom_comp_arcBelow, forkHom_comp_joinHom,
    Linear.smul_comp, Category.id_comp, Limits.zero_comp, smul_zero, sub_zero]
  match_scalars
  simp only [bigonValue, h4, h6, g4, g6]
  grind

/-- A vertex above kills the double edge. -/
theorem doubleEdge_join : doubleEdge v ≫ joinHom v = 0 := by
  obtain ⟨h4, h6, -, -, -, -, g4, g6, -, -, -, -⟩ := power_eqs v
  have hab := power_two_mul_neg_two v
  simp only [doubleEdge, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    Category.assoc, rungHom_comp_joinHom, arcAbove_comp_joinHom, forkHom_comp_joinHom,
    Linear.comp_smul, Category.comp_id, Limits.comp_zero, smul_zero, sub_zero]
  match_scalars
  simp only [bigonValue, h4, h6, g4, g6]
  grind

/-- A rung on the double edge multiplies it by `-(q + 1 + q⁻¹)`. -/
theorem doubleEdge_comp_rungHom :
    doubleEdge v ≫ rungHom v = -(power v 2 + 1 + power v (-2)) • doubleEdge v := by
  obtain ⟨h4, h6, -, -, -, -, g4, g6, -, -, -, -⟩ := power_eqs v
  have hab := power_two_mul_neg_two v
  simp only [doubleEdge, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    Category.assoc, rungHom_comp_rungHom, arcAbove_comp_rungHom, forkHom_comp_rungHom,
    Linear.comp_smul]
  match_scalars <;> simp only [bigonValue, h4, h6, g4, g6] <;> grind

/-- The double edge is a multiple of an idempotent. -/
theorem doubleEdge_comp_doubleEdge :
    doubleEdge v ≫ doubleEdge v =
      ((power v 2 + 1 + power v (-2)) * (power v 4 - 1 + power v (-4)) *
        (power v 2 + 2 + power v (-2))) • doubleEdge v := by
  conv_lhs => arg 2; rw [doubleEdge]
  simp only [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, ← Category.assoc,
    doubleEdge_comp_rungHom, doubleEdge_cap, doubleEdge_join, Limits.zero_comp, smul_zero,
    sub_zero]
  match_scalars
  ring

/-- The source's expansion of a double edge: where `q + 1 + q⁻¹` and `q² - 1 + q⁻²` are units,
the double edge over their product is the two strands less the rung, less the arcs over
`q² - 1 + q⁻²` and less the two vertices over `q + 1 + q⁻¹`, in `q = v ^ 2`. -/
theorem doubleEdge_expansion {d e : Kˣ} (hd : (d : K) = power v 2 + 1 + power v (-2))
    (he : (e : K) = power v 4 - 1 + power v (-4)) :
    ((d * e)⁻¹ : Kˣ).val • doubleEdge v =
      𝟙 _ - rungHom v - (e⁻¹ : Kˣ).val • (arcBelow v ≫ arcAbove v) -
        (d⁻¹ : Kˣ).val • (joinHom v ≫ forkHom v) := by
  simp only [doubleEdge, ← hd, ← he, smul_sub, smul_smul]
  simp [mul_inv_rev, mul_assoc, mul_left_comm ((e⁻¹ : Kˣ) : K)]

/-- Two nested arcs from the empty word. -/
abbrev arcsAbove : strandsObj v 0 ⟶ strandsObj v 4 :=
  sliceHom [(0, .cup ()), (1, .cup ())] rfl

/-- Two nested arcs to the empty word. -/
abbrev arcsBelow : strandsObj v 4 ⟶ strandsObj v 0 :=
  sliceHom [(1, .cap ()), (0, .cap ())] rfl

/-- A morphism on two strands beside two further strands on the right. -/
abbrev besideTwo (f : strandsObj v 2 ⟶ strandsObj v 2) : strandsObj v 4 ⟶ strandsObj v 4 :=
  Hom₂.whisker (x' := strands 4) (y' := strands 4) [] (strands 2) rfl rfl rfl f

/-- The closure of a morphism on two strands: both strands are joined to their lower ends around
the right. -/
def closeStrands :
    (strandsObj v 2 ⟶ strandsObj v 2) →ₗ[K] (strandsObj v 0 ⟶ strandsObj v 0) where
  toFun f := arcsAbove v ≫ besideTwo v f ≫ arcsBelow v
  map_add' f g := by
    rw [← Preadditive.comp_add, ← Preadditive.add_comp]
    exact congrArg (fun z => _ ≫ z ≫ _) (Hom₂.whisker_add _ _ _ _ _ f g)
  map_smul' r f := by
    rw [RingHom.id_apply, ← Linear.comp_smul, ← Linear.smul_comp]
    exact congrArg (fun z => _ ≫ z ≫ _) (Hom₂.whisker_smul _ _ _ _ _ r f)

/-- The closure of a morphism of slices. -/
theorem closeStrands_sliceHom {l : List Layer} (hl : exec 2 l = some 2)
    (h : exec 0 ([(0, .cup ()), (1, .cup ())] ++ l ++ [(1, .cap ()), (0, .cap ())]) = some 0) :
    closeStrands v (sliceHom l hl) =
      sliceHom ([(0, .cup ()), (1, .cup ())] ++ l ++ [(1, .cap ()), (0, .cap ())]) h := by
  refine (homMk_congr (?_ : _ = _) : _ = (homMk _ _ : strandsObj v 0 ⟶ strandsObj v 0))
  have e := whisk_sliceDiagram (K := K) hl 0 2
  rw [sliceDiagram_append (exec_append_some (n := 0) (m := 4) rfl
      (by simpa using exec_shift hl 0 2)), sliceDiagram_append (n := 0) (m := 4) rfl]
  simp only [mul_assoc]
  congr 2
  simpa using e

/-- The closure of two strands is two loops. -/
theorem closeStrands_id : closeStrands v (𝟙 _) = loopValue v ^ 2 • 𝟙 _ := by
  rw [← sliceHom_nil, closeStrands_sliceHom v rfl rfl, sq, ← smul_smul]
  exact (sliceHom_replace v (a := 1) (b := 1) (p := [(0, .cup ())]) (q := [(0, .cap ())]) _
    (sliceHom_loop v) rfl rfl).trans (congrArg _ (sliceHom_loop v))

/-- The closure of two arcs is a loop. -/
theorem closeStrands_arcs : closeStrands v (arcBelow v ≫ arcAbove v) = loopValue v • 𝟙 _ := by
  rw [show arcBelow v ≫ arcAbove v = sliceHom [(0, .cap ()), (0, .cup ())] rfl from
      sliceHom_comp v _ _, closeStrands_sliceHom v (l := [(0, .cap ()), (0, .cup ())]) rfl rfl]
  exact (sliceHom_eq_of_script v (b := [(0, .cup ()), (0, .cap ())]) (hb := rfl)
    [(1, .straightRight), (1, .straightLeft)] (by decide +kernel)).trans (sliceHom_loop v)

/-- The closure of two vertices joined by a strand is a bigon on a loop. -/
theorem closeStrands_vertices :
    closeStrands v (joinHom v ≫ forkHom v) = (bigonValue v * loopValue v) • 𝟙 _ := by
  rw [show joinHom v ≫ forkHom v = sliceHom (join 0 ++ fork 0) rfl from sliceHom_comp v _ _,
    closeStrands_sliceHom v (l := join 0 ++ fork 0) rfl rfl, ← smul_smul]
  exact ((sliceHom_eq_of_script v
    (b := [(0, .cup ())] ++ PlanarWebSignature.shift 0 (fork 0 ++ join 0) ++ [(0, .cap ())])
    (hb := rfl) [(1, .fromRight), (2, .fromRight), (3, .straightRight)]
    (by decide +kernel)).trans
    (sliceHom_replace v (a := 0) (b := 1) (p := [(0, .cup ())]) (q := [(0, .cap ())]) _
      (B := []) (hB := rfl) (fork_join_eq v) rfl rfl)).trans (congrArg _ (sliceHom_loop v))

/-- The closure of a rung has a monogon. -/
theorem closeStrands_rung : closeStrands v (rungHom v) = 0 := by
  rw [rungHom, closeStrands_sliceHom v (l := hPiece 0) rfl rfl]
  refine (sliceHom_eq_of_script v
    (b := [(0, .cup ())] ++ PlanarWebSignature.shift 1 (slicesOf monogonLayers) ++
      (join 0 ++ [(0, .cap ())])) (hb := rfl)
    [(1, .fromRight), (0, .fromRight), (2, .fromRight), (1, .straightRight), (1, .fromRight),
      (1, .twist ()), (4, .fromRight), (3, .fromLeft), (2, .fromLeft), (5, .straightRight),
      (1, .straightLeft), (2, .fromLeft), (1, .twist ()), (3, .fromLeft), (2, .twist ()),
      (4, .fromLeft), (3, .fromLeft), (2, .straightLeft), (1, .fromLeft), (2, .straightLeft),
      (1, .bendRight 2), (2, .fromLeft), (3, .fromLeft), (0, .fromLeft), (1, .fromLeft),
      (2, .fromLeft)] (by decide +kernel)).trans ?_
  rw [sliceHom_replace v (n := 0) (m := 0) (k := 0) (j := 1) (a := 1) (b := 1)
    (p := [(0, .cup ())]) (q := join 0 ++ [((0 : ℕ), (Piece.cap () : singleSignature.Piece))]) 0
        (sliceHom_monogon v) rfl rfl]
  exact zero_smul _ _

/-- The closed double edge is the source's value of a loop of a double edge, times the scalar of
the idempotent. -/
theorem closeStrands_doubleEdge :
    closeStrands v (doubleEdge v) =
      ((power v 2 + 1 + power v (-2)) * (power v 4 - 1 + power v (-4)) *
        (power v 2 + 2 + power v (-2)) *
        (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
          power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
          power v (-18))) • 𝟙 _ := by
  obtain ⟨h4, h6, h8, h10, h12, h18, g4, g6, g8, g10, g12, g18⟩ := power_eqs v
  have hab := power_two_mul_neg_two v
  rw [doubleEdge]
  simp only [map_sub, map_smul, closeStrands_id, closeStrands_arcs, closeStrands_vertices,
    closeStrands_rung, sub_zero]
  match_scalars
  simp only [loopValue, bigonValue, h4, h6, h8, h10, h12, h18, g4, g6, g8, g10, g12, g18]
  grind

end Skein.G2
