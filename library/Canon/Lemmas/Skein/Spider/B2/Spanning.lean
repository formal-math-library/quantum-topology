/-
Non-elliptic webs span the B2 spider.
-/
import Canon.Lemmas.Skein.Spider.B2.Corners
import Canon.Lemmas.Skein.Spider.Reduction

/-!
# Non-elliptic B2 webs span

A double edge between two vertices is a tetravalent vertex plus a pair of strands, a loop is a
scalar, and every face with at most three corners is a combination of webs with fewer vertices.
So the webs without these features, each tetravalent vertex read as `H - A`, span the morphisms
of the spider.

* `Skein.B2.bigon_mem_fewVertices`, `Skein.B2.triangle_mem_fewVertices`: the small faces.
* `Skein.B2.span_basisWeb_eq_top`: the spanning statement.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.B2

open PlanarWebSignature PlanarWebCategory QuantumGroup Strand

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The combinations, modulo relations, of webs with the ends `t` and fewer than `n` vertices,
tetravalent vertices allowed. -/
def fewVertices (t : List Strand) (n : ℕ) : Submodule K (signature.Diagram K) :=
  Submodule.span K ((fun x : extendedSignature.Web [] t => expand K x.1) ''
    {x | numVertices x.1 < n}) ⊔ relSpan (relations v) [] t

variable {v} {t u : List Strand} {m n : ℕ} {a b : signature.Diagram K}

/-- Having few vertices passes to equal webs. -/
theorem mem_fewVertices_of_diagEq (h : DiagEq (relations v) [] t a b)
    (hb : b ∈ fewVertices v t n) : a ∈ fewVertices v t n := by
  have e := Submodule.add_mem (fewVertices v t n) (Submodule.mem_sup_right h.sub_mem) hb
  rwa [sub_add_cancel] at e

/-- A web equal to zero has few vertices. -/
theorem mem_fewVertices_of_diagEq_zero (h : DiagEq (relations v) [] t a 0) :
    a ∈ fewVertices v t n :=
  mem_fewVertices_of_diagEq h (zero_mem _)

/-- A web with few vertices has few vertices. -/
theorem expand_mem_fewVertices {x : List extendedSignature.Layer}
    (h : extendedSignature.IsWeb [] t x) (hn : numVertices x < n) :
    expand K x ∈ fewVertices v t n :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨⟨x, h⟩, hn, rfl⟩)

/-- The bound may grow. -/
theorem fewVertices_mono (h : m ≤ n) : fewVertices v t m ≤ fewVertices v t n :=
  sup_le_sup_right (Submodule.span_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)) _

/-- Stacking a web on top. -/
theorem mul_expand_mem_fewVertices {y : List extendedSignature.Layer}
    (hy : extendedSignature.IsWeb t u y) (ha : a ∈ fewVertices v t n)
    (h : n + numVertices y ≤ m) : a * expand K y ∈ fewVertices v u m := by
  have key : fewVertices v t n ≤
      (fewVertices v u m).comap (LinearMap.mulRight K (expand K y)) := by
    refine sup_le (Submodule.span_le.2 ?_) fun x hx =>
      Submodule.mem_sup_right (mul_mem_ideal_of_mem_cells hx (expand_mem hy))
    rintro _ ⟨x, hx, rfl⟩
    show expand K x.1 * expand K y ∈ fewVertices v u m
    rw [← expand_append]
    refine expand_mem_fewVertices (x.2.append hy) ?_
    rw [numVertices_append]
    have : numVertices x.1 < n := hx
    omega
  exact key ha

/-- A cup on the left. -/
theorem cup_mul_mem_fewVertices (ha : a ∈ fewVertices v t n) :
    slab K [] (.cup single) [] * whisk K [single, single] [] a ∈
      fewVertices v ([single, single] ++ t) n := by
  have hc : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have key : fewVertices v t n ≤ (fewVertices v ([single, single] ++ t) n).comap
      ((LinearMap.mulLeft K (slab K [] (.cup single) [])).comp
        (whisk K [single, single] []).toLinearMap) := by
    refine sup_le (Submodule.span_le.2 ?_) fun x hx =>
      Submodule.mem_sup_right (mul_mem_ideal_of_mem_cells' hc ?_)
    · rintro _ ⟨x, hx, rfl⟩
      show slab K [] (.cup single) [] * whisk K [single, single] [] (expand K x.1) ∈
        fewVertices v ([single, single] ++ t) n
      have e : slab K [] (.cup single) [] * whisk K [single, single] [] (expand K x.1) =
          expand K (([], .cup single, []) :: whiskLayers [single, single] [] x.1) := by
        rw [← expand_whiskLayers]
        simp [expand, expandPiece]
      rw [e]
      refine expand_mem_fewVertices ⟨rfl, rfl, rfl, ?_⟩ ?_
      · have := x.2.whisk (a := ()) [single, single] []
        simpa [Piece.cod, whiskLayers] using this
      · simpa [numVertices, Piece.numVertices, whiskLayers, Function.comp_def] using hx
    · have := whisk_mem_ideal (a := ()) [single, single] [] hx
      simpa using this
  exact key ha

/-- A fork on the last strand. -/
theorem forkRight_mem_fewVertices (l : List Strand) (ha : a ∈ fewVertices v (l ++ [double]) n)
    (h : n + 1 ≤ m) :
    a * whisk K l [] (forkRight K) ∈ fewVertices v (l ++ [single, single]) m := by
  have e : whisk K l [] (forkRight K) = expand K (whiskLayers l []
      [([double], .vertex (some 2), []), ([], .cap double, [single, single])]) := by
    rw [expand_whiskLayers]
    simp [expand, expandPiece, forkRight, layer]
  rw [e]
  refine mul_expand_mem_fewVertices ?_ ha (by
    rw [numVertices_whiskLayers]; simpa [numVertices, Piece.numVertices] using h)
  have hw : extendedSignature.IsWeb [double] [single, single]
      [([double], .vertex (some 2), []), ([], .cap double, [single, single])] := by
    repeat' constructor
  simpa [whiskLayers] using hw.whisk (a := ()) l []

/-- A fork on the first strand. -/
theorem forkLeft_mem_fewVertices (r : List Strand) (ha : a ∈ fewVertices v (double :: r) n)
    (h : n + 1 ≤ m) :
    a * whisk K [] r (forkLeft K) ∈ fewVertices v ([single, single] ++ r) m := by
  have e : whisk K [] r (forkLeft K) = expand K (whiskLayers [] r
      [([], .vertex (some 0), [double]), ([single, single], .cap double, [])]) := by
    rw [expand_whiskLayers]
    simp [expand, expandPiece, forkLeft, layer]
  rw [e]
  refine mul_expand_mem_fewVertices ?_ ha (by
    rw [numVertices_whiskLayers]; simpa [numVertices, Piece.numVertices] using h)
  have hw : extendedSignature.IsWeb [double] [single, single]
      [([], .vertex (some 0), [double]), ([single, single], .cap double, [])] := by
    repeat' constructor
  simpa [whiskLayers] using hw.whisk (a := ()) [] r

/-- A cup after a web. -/
theorem mul_cup_mem_fewVertices (l r : List Strand) (ha : a ∈ fewVertices v (l ++ r) n) :
    a * slab K l (.cup single) r ∈ fewVertices v (l ++ [single, single] ++ r) n := by
  have e : slab K l (.cup single) r = expand K [(l, .cup single, r)] := by
    simp [expand, expandPiece, layer]
  rw [e]
  refine mul_expand_mem_fewVertices ?_ ha (by simp [numVertices, Piece.numVertices])
  refine ⟨rfl, rfl, ?_, rfl⟩
  show l ++ r = l ++ [] ++ r
  rw [List.append_nil]

variable (v)

/-- The vertex of a corner, read as a combination of webs. -/
abbrev cornerWeb (a : Bool) (i : Fin 3) : signature.Diagram K :=
  expandPiece K (.vertex (cornerVertex a i))

/-- `H` is `H - A` plus `A`. -/
theorem hLayers_mem_fewVertices :
    layerProd K hLayers ∈ fewVertices v [single, single, single, single] 2 := by
  have e : layerProd K hLayers = expand K [([], .vertex none, [])] +
      expand K [([], .cup single, []), ([single, single], .cup single, [])] := by
    simp [expand, expandPiece, crossWeb, layerProd, aLayers, layer]
  rw [e]
  exact add_mem (expand_mem_fewVertices (by repeat' constructor)
      (by simp [numVertices, Piece.numVertices]))
    (expand_mem_fewVertices (by repeat' constructor) (by simp [numVertices, Piece.numVertices]))

/-- A monogon is zero or a multiple of a cup. -/
theorem monogon_mem_fewVertices (a : Bool) :
    expand K (monogonLayers a) ∈ fewVertices v (cornerOuter a) 1 := by
  have hl : DiagEq (relations v) [] [double]
      (slab K [] (.vertex 0) [] * slab K [] (.cap single) [double]) 0 := by
    refine diagEq_of_rel (rel := relations v) ?_ ?_ (zero_mem _)
    · show Relation v _ _ _
      rw [sub_zero, show slab K [] (.vertex 0) [] * slab K [] (.cap single) [double] =
        layerProd K lollipopLayers by simp [lollipopLayers, layerProd, layer]]
      exact .lollipop
    · exact mul_mem_cells (y := [single, single, double]) (layer_mem_webSpan rfl rfl)
        (layer_mem_webSpan rfl rfl)
  cases a with
  | false =>
    refine mem_fewVertices_of_diagEq_zero (DiagEq.trans (DiagEq.of_eq
      (expand_mem (monogonLayers_isWeb false)) ?_) hl)
    simp [expand, monogonLayers, expandPiece, cornerVertex, cornerOuter, layer]
  | true =>
    refine mem_fewVertices_of_diagEq ((DiagEq.of_eq
      (expand_mem (monogonLayers_isWeb true)) ?_).trans (crossWeb_cap v))
      (Submodule.smul_mem _ _ ?_)
    · simp [expand, monogonLayers, expandPiece, cornerVertex, cornerOuter, layer]
    · rw [show slab K [] (.cup single) [] = expand K [([], .cup single, [])] by
        simp [expand, expandPiece, layer]]
      exact expand_mem_fewVertices (by repeat' constructor)
        (by simp [numVertices, Piece.numVertices])

/-- The webs of a corner. -/
theorem cornerWeb_mem (a : Bool) :
    cornerWeb (K := K) a 2 ∈ webSpan K (S := signature) [] (cornerOuter a ++ [single, single]) ∧
      cornerWeb (K := K) a 0 ∈ webSpan K (S := signature) [] ([single, single] ++ cornerOuter a) ∧
      cornerWeb (K := K) a 1 ∈ webSpan K (S := signature) []
          ([single] ++ cornerOuter a ++ [single]) := by
  have h := fun i => expandPiece_mem (K := K) (.vertex (cornerVertex a i))
  cases a <;> exact ⟨h 2, h 0, h 1⟩

/-- A bigon face has fewer than two vertices, tetravalent vertices allowed. -/
theorem bigon_mem_fewVertices (a c : Bool) :
    face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
        (slab K [] (.cap single) []) ∈
      fewVertices v (cornerOuter a ++ cornerOuter c) 2 := by
  have hcap : slab K [] (.cap single) [] ∈ webSpan K (S := signature) [single, single] [] :=
    layer_mem_webSpan rfl rfl
  have hf : forkRight K ∈ webSpan K [double] [single, single] :=
    mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
      (layer_mem_webSpan rfl rfl)
  have hcupD : slab K [] (.cup double) [] ∈ fewVertices v [double, double] 1 := by
    rw [show slab K [] (.cup double) [] = expand K [([], .cup double, [])] by
      simp [expand, expandPiece, layer]]
    exact expand_mem_fewVertices (by repeat' constructor)
      (by simp [numVertices, Piece.numVertices])
  have htt : face K [double] [double] (slab K [] (.vertex 2) []) (slab K [] (.vertex 0) [])
      (slab K [] (.cap single) []) ∈ fewVertices v [double, double] 1 :=
    mem_fewVertices_of_diagEq (face_bigon v) (Submodule.smul_mem _ _ hcupD)
  -- a tetravalent right corner
  have hX : DiagEq (relations v) [] [double, single, single]
      (face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K)
        (slab K [] (.cap single) []))
      (-(qInt v 2 ^ 2) • slab K [] (.cup double) [] * whisk K [double] [] (forkRight K) -
        0 * whisk K [double] [] (slab K [] (.cup single) [])) := by
    have h := face_double_cross v hcap
    refine ((h.cast (y' := [double, single, single]) rfl rfl).trans ((DiagEq.of_eq
      (h.cast (y' := [double, single, single]) rfl rfl).mem_right ?_).trans
      (((face_bigon v).mul ((DiagEq.refl (rel := relations v) hf).whisk [double] [] |>.cast
        (x' := [double, double]) (y' := [double, single, single]) rfl rfl)).sub
        ((lollipop_left v).mul ((DiagEq.refl (rel := relations v)
          (layer_mem_webSpan (K := K) (S := signature) (x := []) (y := [single, single])
            (l := []) (r := []) (p := .cup single) rfl rfl)).whisk [double] [] |>.cast
          (x' := [double]) (y' := [double, single, single]) rfl rfl)))))
    simp [layer]
  cases a <;> cases c
  · exact fewVertices_mono one_le_two htt
  · refine mem_fewVertices_of_diagEq hX ?_
    rw [zero_mul, sub_zero, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (forkRight_mem_fewVertices [double] hcupD le_rfl)
  · refine mem_fewVertices_of_diagEq (face_cross v (oc := [double]) (w := [])
      (layer_mem_webSpan rfl rfl) hcap) (Submodule.sub_mem _
        (forkLeft_mem_fewVertices [double] htt le_rfl) (cup_mul_mem_fewVertices ?_))
    have h := fewVertices_mono (v := v) (show 1 ≤ 2 from one_le_two)
      (monogon_mem_fewVertices v false)
    simpa [expand, cornerWeb, monogonLayers, expandPiece, cornerVertex, cornerOuter,
      layer] using h
  · refine mem_fewVertices_of_diagEq (face_cross v (oc := [single, single]) (w := [])
      (expandPiece_mem (.vertex none)) hcap) (Submodule.sub_mem _ ?_ (cup_mul_mem_fewVertices ?_))
    · have hg : forkLeft K ∈ webSpan K [double] [single, single] :=
        mul_mem_cells (y := [single, single, double, double]) (layer_mem_webSpan rfl rfl)
          (layer_mem_webSpan rfl rfl)
      have h1 := hX.mul ((DiagEq.refl (rel := relations v) hg).whisk [] [single, single] |>.cast
        (x' := [double, single, single]) (y' := [single, single, single, single]) rfl rfl)
      refine mem_fewVertices_of_diagEq h1 ?_
      rw [zero_mul, sub_zero, smul_mul_assoc, smul_mul_assoc]
      exact Submodule.smul_mem _ _
        (mem_fewVertices_of_diagEq (cup_forks v) (hLayers_mem_fewVertices v))
    · have h := fewVertices_mono (v := v) (show 1 ≤ 2 from one_le_two)
        (monogon_mem_fewVertices v true)
      simpa [expand, cornerWeb, monogonLayers, expandPiece, cornerVertex, cornerOuter,
        layer] using h

/-- A triangle face has fewer than three vertices, tetravalent vertices allowed. -/
theorem triangle_mem_fewVertices (a b c : Bool) :
    face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
        (side K (cornerOuter b) (cornerWeb b 1)) ∈
      fewVertices v (cornerOuter a ++ cornerOuter b ++ cornerOuter c) 3 := by
  have hz : slab K [] (.vertex 1) [] ∈ webSpan K (S := signature) [] [single, double, single] :=
    layer_mem_webSpan rfl rfl
  have hr := side_mem (om := [double]) hz
  have hC : slab K [] (.cup single) [] ∈ webSpan K (S := signature) [] [single, single] :=
    layer_mem_webSpan rfl rfl
  have hv2 : slab K [] (.vertex 2) [] ∈ webSpan K (S := signature) [] [double, single, single] :=
    layer_mem_webSpan rfl rfl
  have hT := face_triangle v
  -- cutting off the right corner leaves a bigon
  have hS : DiagEq (relations v) [] [double, double]
      (slab K [] (.vertex 2) [] * whisk K [double] [] (side K [double] (slab K [] (.vertex 1) [])))
      (face K [double] [double] (slab K [] (.vertex 2) []) (slab K [] (.vertex 0) [])
        (slab K [] (.cap single) [])) := by
    have h := (DiagEq.refl (rel := relations v) hv2).mul
      ((side_vertex v).whisk [double] [] |>.cast (x' := [double, single, single])
        (y' := [double, double]) rfl rfl)
    refine h.trans (DiagEq.of_eq h.mem_right ?_)
    simp [face]
  -- a trivalent third corner
  have hmid : ∀ a c : Bool, face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
      (side K [double] (slab K [] (.vertex 1) [])) ∈
        fewVertices v (cornerOuter a ++ [double] ++ cornerOuter c) 2 := by
    have htX : face K [double] [single, single] (slab K [] (.vertex 2) []) (crossWeb K)
        (side K [double] (slab K [] (.vertex 1) [])) ∈
          fewVertices v [double, double, single, single] 1 := by
      refine mem_fewVertices_of_diagEq (face_double_cross v hr) (Submodule.sub_mem _ ?_ ?_)
      · have hf : forkRight K ∈ webSpan K [double] [single, single] :=
          mul_mem_cells (y := [double, double, single, single]) (layer_mem_webSpan rfl rfl)
            (layer_mem_webSpan rfl rfl)
        have h := hT.mul ((DiagEq.refl (rel := relations v) hf).whisk [double, double] [] |>.cast
          (x' := [double, double, double]) (y' := [double, double, single, single]) rfl rfl)
        rw [zero_mul] at h
        exact mem_fewVertices_of_diagEq_zero h
      · have h := mul_cup_mem_fewVertices [double, double] []
          (mem_fewVertices_of_diagEq hS (mem_fewVertices_of_diagEq (face_bigon v)
            (Submodule.smul_mem (fewVertices v [double, double] 1) (-(qInt v 2 ^ 2))
              (by
                rw [show slab K [] (.cup double) [] = expand K [([], .cup double, [])] by
                  simp [expand, expandPiece, layer]]
                exact expand_mem_fewVertices (by repeat' constructor)
                  (by simp [numVertices, Piece.numVertices])))))
        simpa [layer] using h
    intro a c
    cases a <;> cases c
    · exact mem_fewVertices_of_diagEq_zero hT
    · exact fewVertices_mono one_le_two htX
    · refine mem_fewVertices_of_diagEq (face_cross v (oc := [double]) (layer_mem_webSpan rfl rfl)
        hr) (Submodule.sub_mem _ (forkLeft_mem_fewVertices [double, double]
          (mem_fewVertices_of_diagEq_zero (n := 1) hT) le_rfl) (cup_mul_mem_fewVertices ?_))
      exact mem_fewVertices_of_diagEq (face_double_cap v (layer_mem_webSpan rfl rfl))
        (bigon_mem_fewVertices v false false)
    · refine mem_fewVertices_of_diagEq (face_cross v (oc := [single, single])
        (expandPiece_mem (.vertex none)) hr) (Submodule.sub_mem _
          (forkLeft_mem_fewVertices [double, single, single] htX le_rfl)
          (cup_mul_mem_fewVertices ?_))
      exact mem_fewVertices_of_diagEq (face_double_cap v (expandPiece_mem (.vertex none)))
        (bigon_mem_fewVertices v false true)
  cases b with
  | false => exact fewVertices_mono (Nat.le_succ 2) (hmid a c)
  | true =>
    obtain ⟨hx, -, -⟩ := cornerWeb_mem (K := K) a
    obtain ⟨-, hy, -⟩ := cornerWeb_mem (K := K) c
    have hd := face_congr v (DiagEq.refl hx) (DiagEq.refl hy) (side_cross v)
    refine mem_fewVertices_of_diagEq hd ?_
    have hfork : extendedSignature.IsWeb [double] [single, single]
        [([double], .vertex (some 2), []), ([], .cap double, [single, single])] := by
      repeat' constructor
    have e : face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
        (side K [double] (slab K [] (.vertex 1) []) * forkRight K -
          slab K [] (.cap single) [] * slab K [] (.cup single) []) =
        face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
            (side K [double] (slab K [] (.vertex 1) [])) *
          expand K (whiskLayers (cornerOuter a) (cornerOuter c)
            [([double], .vertex (some 2), []), ([], .cap double, [single, single])]) -
        face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
            (slab K [] (.cap single) []) *
          slab K (cornerOuter a) (.cup single) (cornerOuter c) := by
      rw [expand_whiskLayers]
      simp [face, forkRight, expand, expandPiece, layer, map_mul, map_sub, whisk_whisk, mul_sub,
        mul_assoc]
    rw [e]
    refine Submodule.sub_mem _ (mul_expand_mem_fewVertices ?_ (hmid a c) ?_)
      (fewVertices_mono (Nat.le_succ 2)
        (mul_cup_mem_fewVertices (cornerOuter a) (cornerOuter c) (bigon_mem_fewVertices v a c)))
    · exact hfork.whisk (a := ()) (cornerOuter a) (cornerOuter c)
    · simp [numVertices, Piece.numVertices, whiskLayers]

/-- The pictures that a basis web does not contain. -/
inductive Elliptic :
    ∀ {s t : List extendedSignature.Colour}, extendedSignature.Web s t → Prop
  /-- An internal double edge. -/
  | doubleEdge : Elliptic (⟨doubleEdgeLayers, doubleEdgeLayers_isWeb⟩ :
      extendedSignature.Web [] [single, single, single, single])
  /-- A loop. -/
  | loop (l : Strand) : Elliptic (⟨_, loop_isWeb l⟩ : extendedSignature.Web [] [])
  /-- A monogon. -/
  | monogon (a : Bool) :
      Elliptic (⟨_, monogonLayers_isWeb a⟩ : extendedSignature.Web [] (cornerOuter a))
  /-- A bigon. -/
  | bigon (a b : Bool) :
      Elliptic
          (⟨_, bigonFaceLayers_isWeb a b⟩ : extendedSignature.Web []
              (cornerOuter a ++ cornerOuter b))
  /-- A triangle. -/
  | triangle (a b c : Bool) : Elliptic (⟨_, triangleFaceLayers_isWeb a b c⟩ :
      extendedSignature.Web [] (cornerOuter a ++ cornerOuter b ++ cornerOuter c))

/-- Every picture that a basis web avoids is a scalar, for a loop, or has a representative with
fewer vertices. -/
theorem elliptic_reduces {s t : List extendedSignature.Colour} {w : extendedSignature.Web s t}
    (hw : Elliptic w) :
    (∃ (c : Strand) (a : K), s = [] ∧ t = [] ∧ w.1 = [([], .cup c, []), ([], .cap c, [])] ∧
        expand K w.1 - a • expand K [] ∈ relSpan (relations v) s t) ∨
      expand K w.1 ∈ Submodule.span K ((fun x : extendedSignature.Web s t => expand K x.1) ''
        {x | numVertices x.1 < numVertices w.1}) ⊔ relSpan (relations v) s t := by
  cases hw with
  | doubleEdge =>
    refine Or.inr ?_
    have e : expand K doubleEdgeLayers = layerProd K hLayers := by
      simp [expand, expandPiece, doubleEdgeLayers, hLayers, layerProd, layer]
    show expand K doubleEdgeLayers ∈ fewVertices v [single, single, single, single] 2
    rw [e]
    exact hLayers_mem_fewVertices v
  | loop l =>
    have hmem : ∀ c : Strand, layer K [] (.cup c) [] * layer K [] (.cap c) [] ∈
        webSpan K (S := signature) [] [] := fun c =>
      mul_mem_cells (y := [c, c]) (layer_mem_webSpan rfl rfl) (layer_mem_webSpan rfl rfl)
    have hex : ∀ c : Strand, ∃ a : K,
        layer K [] (.cup c) [] * layer K [] (.cap c) [] - a • 1 ∈
          relSpan (relations v) [] [] := by
      intro c
      cases c
      · refine ⟨-(((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) +
          ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)), ?_⟩
        refine mem_ideal_of_mem (Or.inr ?_) (Submodule.sub_mem _ (hmem single)
          (Submodule.smul_mem _ _ (one_mem_cells () _)))
        show Relation v _ _ _
        rw [neg_smul, sub_neg_eq_add]
        exact .singleLoop
      · exact ⟨_, mem_ideal_of_mem (Or.inr Relation.doubleLoop) (Submodule.sub_mem _ (hmem double)
          (Submodule.smul_mem _ _ (one_mem_cells () _)))⟩
    obtain ⟨a, ha⟩ := hex l
    refine Or.inl ⟨l, a, rfl, rfl, rfl, ?_⟩
    simpa [expand, expandPiece, layer] using ha
  | monogon a =>
    refine Or.inr ?_
    have h := monogon_mem_fewVertices v (K := K) a
    have hn : numVertices (monogonLayers a) = 1 := by cases a <;> rfl
    rw [hn]
    exact h
  | bigon a b =>
    refine Or.inr ?_
    have hn : numVertices (bigonFaceLayers a b) = 2 := by cases a <;> cases b <;> rfl
    rw [hn]
    show expand K (bigonFaceLayers a b) ∈ fewVertices v (cornerOuter a ++ cornerOuter b) 2
    have e : expand K (bigonFaceLayers a b) =
        face K (cornerOuter a) (cornerOuter b) (cornerWeb a 2) (cornerWeb b 0)
            (slab K [] (.cap single) []) := by
      simp [expand, cornerWeb, bigonFaceLayers, face, expandPiece, layer, map_mul, whisk_whisk]
    rw [e]
    exact bigon_mem_fewVertices v a b
  | triangle a b c =>
    refine Or.inr ?_
    have hn : numVertices (triangleFaceLayers a b c) = 3 := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [hn]
    show expand K (triangleFaceLayers a b c) ∈ fewVertices v
        (cornerOuter a ++ cornerOuter b ++ cornerOuter c) 3
    have e : expand K (triangleFaceLayers a b c) =
        face K (cornerOuter a) (cornerOuter c) (cornerWeb a 2) (cornerWeb c 0)
          (side K (cornerOuter b) (cornerWeb b 1)) := by
      simp [expand, cornerWeb, triangleFaceLayers, face, side, expandPiece, layer, map_mul,
        whisk_whisk, mul_assoc]
    rw [e]
    exact triangle_mem_fewVertices v a b c

/-- Every web is an extended web without tetravalent vertices. -/
theorem exists_extended {s t : List Strand} :
    ∀ {d : List signature.Layer}, signature.IsWeb s t d →
      ∃ d' : List extendedSignature.Layer, extendedSignature.IsWeb s t d' ∧
        expand K d' = layerProd K d
  | [], h => ⟨[], h, by simp [expand, layerProd]⟩
  | (l, p, r) :: d, ⟨_, _, hs, hd⟩ => by
    obtain ⟨d', h', e⟩ := exists_extended hd
    have htail : expand K d' = (d.map (FreeAlgebra.ι K)).prod := e
    rcases p with c | c | i
    · refine ⟨(l, .cup c, r) :: d', ⟨rfl, rfl, hs, h'⟩, ?_⟩
      simp only [expand, List.map_cons, List.prod_cons, layerProd] at htail ⊢
      rw [htail]; simp [expandPiece, layer]
    · refine ⟨(l, .cap c, r) :: d', ⟨rfl, rfl, hs, h'⟩, ?_⟩
      simp only [expand, List.map_cons, List.prod_cons, layerProd] at htail ⊢
      rw [htail]; simp [expandPiece, layer]
    · refine ⟨(l, .vertex (some i), r) :: d', ⟨rfl, rfl, hs, h'⟩, ?_⟩
      simp only [expand, List.map_cons, List.prod_cons, layerProd] at htail ⊢
      rw [htail]; simp [expandPiece, layer]

/-- The expanded non-elliptic webs span the morphisms of the B2 spider. -/
theorem span_expandClass_eq_top (s t : List Strand) :
    Submodule.span K (Set.range fun c : {c : extendedSignature.WebClass s t // IsNonElliptic c} =>
      (expandClass v c.1 : (⟨s⟩ : Spider v) ⟶ ⟨t⟩)) = ⊤ := by
  let good : Set (extendedSignature.Web s t) := {x | IsNonElliptic (Quot.mk _ x)}
  have h := span_eq_top_of_layerProd_mem (rel := relations v) (s := s) (t := t)
    (fun x : good => expand K x.1.1) (fun x => expand_mem x.1.2) fun d => by
    obtain ⟨d', hd', e⟩ := exists_extended (K := K) d.2
    rw [← e]
    refine SetLike.le_def.1 (sup_le_sup_right (α := Submodule K (signature.Diagram K))
        (Submodule.span_mono ?_) (relSpan (relations v) s t))
      (mem_span_irreducible_sup (S := extendedSignature) (expand K)
        (fun l r => (whisk K l r).toLinearMap) (relSpan (relations v))
        expand_append expand_whiskLayers
        (fun hx ha => mul_mem_ideal_of_mem_cells' (expand_mem hx) ha)
        (fun ha hx => mul_mem_ideal_of_mem_cells ha (expand_mem hx))
        (fun l r ha => whisk_mem_ideal l r ha) ?_ Elliptic
        (fun w hw => elliptic_reduces v hw) ⟨d', hd'⟩)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, fun x' hx' => ?_⟩, rfl⟩
      have hiso : Isotopic x' x := Quot.eqvGen_exact hx'
      exact ⟨hx x' _ _ _ hiso .doubleEdge, fun l => hx x' _ _ _ hiso (.loop l),
        fun a => hx x' _ _ _ hiso (.monogon a), fun a b => hx x' _ _ _ hiso (.bigon a b),
        fun a b c => hx x' _ _ _ hiso (.triangle a b c)⟩
    · intro s' t' x x' hstep
      exact Hom₂.mk_eq_mk_iff.1 (congrArg (fun c => expandClass v c) (Quot.sound hstep))
  refine eq_top_iff.2 (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨⟨_, x.2⟩, rfl⟩

/-- The basis webs with ends `s` span the web space of `s`. -/
theorem span_basisWeb_eq_top (s : List Strand) :
    Submodule.span K (Set.range (basisWeb v (s := s))) = ⊤ :=
  span_expandClass_eq_top v [] s

end Skein.B2
