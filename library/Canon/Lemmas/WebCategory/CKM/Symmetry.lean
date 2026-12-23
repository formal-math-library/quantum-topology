/-
Mirror images and arrow reversals of SL_n webs are involutions between webs of the image words.
-/
import Canon.Skein.Spider.CKMWeb

/-!
# Mirror images and arrow reversals of webs

* `Skein.CKM.mirror_mirror`, `Skein.CKM.reverseArrows_reverseArrows`: both are involutions.
* `Skein.CKM.mirror_mem`, `Skein.CKM.reverseArrows_mem`: the boundary words of the images.
-/

universe u

open PresentedBicategory Skein.PlanarWebSignature

namespace Skein.CKM

variable {n : ℕ}

/-- The legs of a vertex in a mirror are its legs from right to left. -/
theorem legs_mirrorVertex (x : Vertex n) :
    (signature n).legs (mirrorVertex x) = ((signature n).legs x).reverse := by
  obtain ⟨x, i⟩ := x
  cases x <;> fin_cases i <;>
    simp [signature, mirrorVertex, VertexKind.baseLegs, VertexKind.arity, List.rotate, Fin.sub,
      Label.compl_compl]
  all_goals exact Subtype.ext (Nat.add_comm _ _)

/-- The legs of a vertex with all arrows reversed are the duals of its legs. -/
theorem legs_reverseVertex (x : Vertex n) :
    (signature n).legs (reverseVertex x) = ((signature n).legs x).map (signature n).dual := by
  obtain ⟨x, i⟩ := x
  cases x <;> fin_cases i <;>
    simp [signature, reverseVertex, VertexKind.baseLegs, VertexKind.arity, List.rotate, Fin.add]
  all_goals exact Subtype.ext (Nat.add_comm _ _)

/-- Reversing the arrows of a word twice gives it back. -/
theorem map_dual_map_dual (x : List (signature n).Colour) :
    (x.map (signature n).dual).map (signature n).dual = x := by
  rw [List.map_map]
  exact (List.map_congr_left fun c _ => (signature n).dual_dual c).trans (List.map_id x)

/-- The lower side of a piece in a mirror. -/
theorem dom_mirrorPiece (p : (signature n).Piece) : (mirrorPiece p).dom = p.dom.reverse := by
  cases p <;> simp [mirrorPiece, Piece.dom, (signature n).dual_dual]

/-- The upper side of a piece in a mirror. -/
theorem cod_mirrorPiece (p : (signature n).Piece) : (mirrorPiece p).cod = p.cod.reverse := by
  cases p with
  | vertex x => simpa [mirrorPiece, Piece.cod] using legs_mirrorVertex x
  | cup c => simp [mirrorPiece, Piece.cod, (signature n).dual_dual]
  | cap c => simp [mirrorPiece, Piece.cod]

/-- The lower side of a piece with all arrows reversed. -/
theorem dom_reversePiece (p : (signature n).Piece) :
    (reversePiece p).dom = p.dom.map (signature n).dual := by
  cases p <;> simp [reversePiece, Piece.dom]

/-- The upper side of a piece with all arrows reversed. -/
theorem cod_reversePiece (p : (signature n).Piece) :
    (reversePiece p).cod = p.cod.map (signature n).dual := by
  cases p with
  | vertex x => simpa [reversePiece, Piece.cod] using legs_reverseVertex x
  | cup c => simp [reversePiece, Piece.cod]
  | cap c => simp [reversePiece, Piece.cod]

/-- A vertex in two mirrors is the vertex. -/
theorem mirrorVertex_mirrorVertex (x : Vertex n) : mirrorVertex (mirrorVertex x) = x := by
  obtain ⟨x, i⟩ := x
  cases x with
  | merge k l h => fin_cases i <;> simp [mirrorVertex, Fin.sub, VertexKind.arity] <;> rfl
  | split k l h => fin_cases i <;> simp [mirrorVertex, Fin.sub, VertexKind.arity] <;> rfl
  | tagIn k | tagOut k =>
    simp only [mirrorVertex]
    generalize hk : k.compl.compl = a
    rw [k.compl_compl] at hk
    subst hk
    rfl

/-- A vertex with its arrows reversed twice is the vertex. -/
theorem reverseVertex_reverseVertex (x : Vertex n) : reverseVertex (reverseVertex x) = x := by
  obtain ⟨x, i⟩ := x
  cases x <;> fin_cases i <;> simp [reverseVertex, Fin.add, VertexKind.arity]
  all_goals rfl

variable {K : Type u} [CommRing K]

/-- The mirror image of the mirror image of a combination of webs. -/
theorem mirror_mirror (m : (signature n).Diagram K) : mirror K (mirror K m) = m := by
  suffices h : (mirror K).comp (mirror K) = AlgHom.id K ((signature n).Diagram K) from
    AlgHom.congr_fun h m
  refine FreeAlgebra.hom_ext (funext fun ⟨l, p, r⟩ => ?_)
  simp only [Function.comp_apply, AlgHom.coe_comp, mirror, FreeAlgebra.lift_ι_apply,
    AlgHom.coe_id, id_eq, List.reverse_reverse]
  cases p with
  | vertex x => simp only [mirrorPiece]; erw [mirrorVertex_mirrorVertex]
  | cup c => simp [mirrorPiece, (signature n).dual_dual]
  | cap c => simp [mirrorPiece, (signature n).dual_dual]

/-- Reversing all arrows twice gives back a combination of webs. -/
theorem reverseArrows_reverseArrows (m : (signature n).Diagram K) :
    reverseArrows K (reverseArrows K m) = m := by
  suffices h : (reverseArrows K).comp (reverseArrows K) =
      AlgHom.id K ((signature n).Diagram K) from AlgHom.congr_fun h m
  refine FreeAlgebra.hom_ext (funext fun ⟨l, p, r⟩ => ?_)
  simp only [Function.comp_apply, AlgHom.coe_comp, reverseArrows, FreeAlgebra.lift_ι_apply,
    AlgHom.coe_id, id_eq, map_dual_map_dual]
  cases p with
  | vertex x => simp only [reversePiece]; erw [reverseVertex_reverseVertex]
  | cup c => simp [reversePiece, (signature n).dual_dual]
  | cap c => simp [reversePiece, (signature n).dual_dual]

/-- An algebra map that sends layers to layers between the image words sends webs to webs. -/
theorem map_mem_webSpan (F : (signature n).Diagram K →ₐ[K] (signature n).Diagram K)
    (f : List (signature n).Colour → List (signature n).Colour)
    (hF : ∀ l p r, F (layer K l p r) ∈
      webSpan K (f (l ++ p.dom ++ r)) (f (l ++ p.cod ++ r)))
    {x y : List (signature n).Colour} {m : (signature n).Diagram K} (hm : m ∈ webSpan K x y) :
    F m ∈ webSpan K (f x) (f y) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simpa using one_mem_cells_of_eq (k := K) (act := fun _ _ => ()) (reg := fun _ => ())
        (dom := Piece.dom (S := signature n)) (cod := Piece.cod) () rfl
    | cons l d ih =>
      obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, map_mul]
      exact mul_mem_cells (hF l.1 l.2.1 l.2.2) (ih h4)
  | zero => simp
  | add m m' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c m _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- The boundary words of a mirror image. -/
theorem mirror_mem {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y) : mirror K m ∈ webSpan K x.reverse y.reverse := by
  refine map_mem_webSpan (mirror K) List.reverse (fun l p r => ?_) hm
  rw [show mirror K (layer K l p r) = layer K r.reverse (mirrorPiece p) l.reverse from
    FreeAlgebra.lift_ι_apply _ _]
  refine ι_mem_cells ⟨rfl, rfl, ?_, ?_⟩
  · simp [dom_mirrorPiece, List.append_assoc]
  · simp [cod_mirrorPiece, List.append_assoc, isDiag_nil_iff]

/-- The boundary words of an arrow reversal. -/
theorem reverseArrows_mem {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y) :
    reverseArrows K m ∈
      webSpan K (x.map (signature n).dual) (y.map (signature n).dual) := by
  refine map_mem_webSpan (reverseArrows K) (List.map (signature n).dual) (fun l p r => ?_) hm
  rw [show reverseArrows K (layer K l p r) =
      layer K (l.map (signature n).dual) (reversePiece p) (r.map (signature n).dual) from
    FreeAlgebra.lift_ι_apply _ _]
  refine ι_mem_cells ⟨rfl, rfl, ?_, ?_⟩
  · simp [dom_reversePiece]
  · simp [cod_reversePiece, isDiag_nil_iff]

end Skein.CKM
