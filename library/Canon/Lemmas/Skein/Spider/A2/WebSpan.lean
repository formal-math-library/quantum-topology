/-
The non-elliptic A2 webs span the web spaces of the spider.
-/
import Canon.Lemmas.Skein.Spider.A2.Bridge
import Canon.Lemmas.Skein.Spider.A2.Spanning
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Lemmas.WebCategory.StateSum

/-!
# The spanning of web spaces by non-elliptic webs

The loop, bigon and square relations rewrite every web from the empty word as a combination of
grown webs, which are the non-elliptic ones.

## Main definitions

* `Skein.A2Layers.diag`: the diagram of a list of positioned pieces.

## Main results

* `Skein.A2Layers.span_basisWeb`: the non-elliptic webs span.
-/

noncomputable section

namespace Skein.A2Layers

open PresentedBicategory PlanarWebSignature PlanarWebCategory

variable {K : Type*} [CommRing K]

/-- The diagram of a list of positioned pieces on a word. -/
def diag (K : Type*) [CommRing K] (w : List Bool) (l : List Layer) : A2.signature.Diagram K :=
  layerProd K (dress w l)

/-- The diagram of pieces that fit is a web. -/
theorem diag_mem {w t : List Bool} {l : List Layer} (h : exec w l = some t) :
    diag K w l ∈ webSpan K (signs w) (signs t) :=
  prod_mem_cells (isWeb_dress h)

/-- The diagram of a concatenation. -/
theorem diag_append {w m : List Bool} {a : List Layer} (h : exec w a = some m) (b : List Layer) :
    diag K w (a ++ b) = diag K w a * diag K m b := by
  simp [diag, dress_append h, layerProd]

/-- Dressing pieces beside straight strands. -/
theorem dress_shift {d d' : List Bool} {B : List Layer} (h : exec d B = some d')
    (u v : List Bool) : dress (u ++ d ++ v) (shift u.length B) =
      whiskLayers (signs u) (signs v) (dress d B) := by
  have hw : A2.signature.IsWeb (signs u ++ signs d ++ signs v) (signs u ++ signs d' ++ signs v)
      (whiskLayers (signs u) (signs v) (dress d B)) := IsDiag.whisk _ _ (isWeb_dress h)
  have e := dress_strip hw
  have hu : ups (signs u ++ signs d ++ signs v) = u ++ d ++ v := by
    simp only [List.map_append, ups_signs]
  rwa [strip_whiskLayers, strip_dress h, ups_signs, hu] at e

/-- The diagram of pieces beside straight strands. -/
theorem diag_shift {d d' : List Bool} {B : List Layer} (h : exec d B = some d')
    (u v : List Bool) : diag K (u ++ d ++ v) (shift u.length B) =
      whisk K (signs u) (signs v) (diag K d B) := by
  rw [diag, diag, dress_shift h]
  simp [layerProd, whiskLayers, whisk_prod]

/-- The diagram of the pieces of a web is the diagram of the web. -/
theorem diag_strip {s t : List A2.signature.Colour} {d : List A2.signature.Layer}
    (h : A2.signature.IsWeb s t d) : diag K (ups s) (strip d) = layerProd K d := by
  rw [diag, dress_strip h]

variable (v : Kˣ)

/-- Isotopic pieces give one morphism. -/
theorem diagEq_of_iso {w t : List Bool} {a b : List Layer} (h : Iso w a b)
    (ha : exec w a = some t) :
    DiagEq (A2.relations v) (signs w) (signs t) (diag K w a) (diag K w b) := by
  have hb : exec w b = some t := h.exec_eq.symm.trans ha
  refine ⟨diag_mem ha, diag_mem hb,
    (Hom₂.mk_eq_mk_iff (hm := diag_mem ha) (hm' := diag_mem hb)).1 ?_⟩
  refine homMk_eq_of_isotopic (s := (⟨signs w⟩ : A2.Spider v)) (t := ⟨signs t⟩)
    (d := ⟨dress w a, isWeb_dress ha⟩) (d' := ⟨dress w b, isWeb_dress hb⟩)
    (isotopic_iff_iso.2 ?_)
  simpa [strip_dress ha, strip_dress hb] using h

/-- A loop is the quantum integer `3`. -/
theorem diagEq_loop (x : Bool) :
    DiagEq (A2.relations v) [] [] (diag K [] (loopWeb x)) (QuantumGroup.qInt v 3 • 1) := by
  have e : diag K [] (loopWeb x) = layerProd K (A2.loopLayers (signOf x)) := by
    rw [← diag_strip (A2.loopLayers_isWeb (signOf x)), strip_loopLayers, upOf_signOf]
    rfl
  rw [e]
  exact diagEq_of_rel (A2.Relation.loop _) (prod_mem_cells (A2.loopLayers_isWeb _))
    (Submodule.smul_mem _ _ (one_mem_cells_of_eq () rfl))

/-- A feature is a combination of simpler pieces. -/
theorem exists_diagEq_bad {d : List Bool} {B : List Layer} (h : Bad d B) :
    ∃ m ∈ Submodule.span K (diag K d '' {C | exec d C = some d ∧ vertices C < vertices B}),
      DiagEq (A2.relations v) (signs d) (signs d) (diag K d B) m := by
  cases h with
  | bigon x =>
    refine ⟨(-QuantumGroup.qInt v 2) • diag K [!x] [],
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], ⟨rfl, by simp [vertices, Kind.vertices,
        fork, join]⟩, rfl⟩), ?_⟩
    have e : diag K [!x] (bigonTop x) = layerProd K (A2.bigonLayers (signOf (!x))) := by
      rw [← diag_strip (A2.bigonLayers_isWeb (signOf (!x))), strip_bigonLayers]
      simp
    refine (diagEq_of_iso v (bigonTop_iso x) (t := [!x]) (by cases x <;> rfl)).trans ?_
    rw [e]
    refine diagEq_of_rel ?_ ?_ (Submodule.smul_mem _ _ (diag_mem rfl))
    · change A2.Relation v _ _ _
      simpa [diag, dress, layerProd] using A2.Relation.bigon (v := v) (signOf (!x))
    · exact prod_mem_cells (by simpa using A2.bigonLayers_isWeb (signOf (!x)))
  | square x =>
    set caps : List Layer := [(0, .cap (!x)), (2, .cap (!x))] with hcaps
    set P₁ : List Layer := [(0, .cup x), (2, .cup x)] with hP₁
    set P₂ : List Layer := [(0, .cup x), (1, .cup (!x))] with hP₂
    have h₁ : exec [] P₁ = some [x, !x, x, !x] := by cases x <;> rfl
    have h₂ : exec [] P₂ = some [x, !x, x, !x] := by cases x <;> rfl
    have h₀ : exec [] (squareTop x) = some [x, !x, x, !x] := by cases x <;> rfl
    have hc : exec ([!x] ++ [x, !x, x, !x] ++ [x]) caps = some [!x, x] := by cases x <;> rfl
    have he : ∀ P, exec [] P = some [x, !x, x, !x] →
        exec [!x, x] (shift 1 P ++ caps) = some [!x, x] := fun P hP => by
      rw [exec_append]
      have hs := exec_shift hP [!x] [x]
      simp only [List.singleton_append, List.length_singleton] at hs hc ⊢
      rw [hs, Option.bind_some, hc]
    refine ⟨diag K [!x, x] (shift 1 P₁ ++ caps) + diag K [!x, x] (shift 1 P₂ ++ caps),
      add_mem (Submodule.subset_span ⟨_, ⟨he _ h₁, by simp [vertices, shift, Kind.vertices,
        hPiece, fork, join, hP₁, hcaps]⟩, rfl⟩) (Submodule.subset_span ⟨_, ⟨he _ h₂, by
        simp [vertices, shift, Kind.vertices, hPiece, fork, join, hP₂, hcaps]⟩, rfl⟩), ?_⟩
    have hsplit : ∀ P, exec [] P = some [x, !x, x, !x] → diag K [!x, x] (shift 1 P ++ caps) =
        whisk K (signs [!x]) (signs [x]) (diag K [] P) *
          diag K ([!x] ++ [x, !x, x, !x] ++ [x]) caps := fun P hP => by
      rw [← diag_shift hP, ← diag_append (exec_shift hP [!x] [x])]
      rfl
    refine (diagEq_of_iso v (square_iso_squareTop x) (t := [!x, x]) (by cases x <;> rfl)).trans ?_
    rw [hsplit _ h₀, hsplit _ h₁, hsplit _ h₂, ← add_mul, ← map_add]
    refine (DiagEq.whisk (x := ([] : List A2.signature.Colour)) (y := signs [x, !x, x, !x]) ?_
      (signs [!x]) (signs [x])).mul (DiagEq.refl ?_)
    swap
    · simpa using diag_mem (K := K) hc
    have e : diag K [] (squareTop x) = layerProd K (A2.squareLayers (signOf x)) := by
      rw [← diag_strip (A2.squareLayers_isWeb (signOf x)), strip_squareLayers, upOf_signOf]
      rfl
    rw [e]
    refine diagEq_of_rel ?_ ?_ (by
      simpa using add_mem (diag_mem (K := K) h₁) (diag_mem (K := K) h₂))
    · change A2.Relation v _ _ _
      simpa [diag, dress, dressPiece, Kind.dom, Kind.cod, layerProd, layer, sub_add_eq_sub_sub,
        hP₁, hP₂] using A2.Relation.square (v := v) (signOf x)
    · exact prod_mem_cells (by simpa using A2.squareLayers_isWeb (signOf x))

variable {v}

/-- The morphism of a diagram of pieces that fit. -/
abbrev piecesHom (s : List A2.signature.Colour) (l : List Layer)
    (h : exec [] l = some (ups s)) : (⟨[]⟩ : A2.Spider v) ⟶ ⟨s⟩ :=
  homMk (diag K [] l) (by simpa using diag_mem h)

/-- Replacing a slab by a combination gives a combination. -/
theorem homMk_slab_mem {s : List A2.signature.Colour} {p q : List Layer} {u w d : List Bool}
    (hp : exec [] p = some (u ++ d ++ w)) (hq : exec (u ++ d ++ w) q = some (ups s))
    {S : Set (List Layer)} (hS : ∀ C ∈ S, exec d C = some d)
    (N : Submodule K ((⟨[]⟩ : A2.Spider v) ⟶ ⟨s⟩))
    (hN : ∀ C ∈ S, ∀ h, piecesHom s (p ++ shift u.length C ++ q) h ∈ N)
    {m : A2.signature.Diagram K} (hm : m ∈ Submodule.span K (diag K d '' S))
    (hX : diag K [] p * whisk K (signs u) (signs w) m * diag K (u ++ d ++ w) q ∈
      webSpan K ([] : List A2.signature.Colour) s) :
    homMk (s := (⟨[]⟩ : A2.Spider v)) (t := ⟨s⟩)
      (diag K [] p * whisk K (signs u) (signs w) m * diag K (u ++ d ++ w) q) hX ∈ N := by
  have hmem : ∀ m ∈ Submodule.span K (diag K d '' S),
      diag K [] p * whisk K (signs u) (signs w) m * diag K (u ++ d ++ w) q ∈
        webSpan K ([] : List A2.signature.Colour) s := by
    intro m hm
    have hmd : m ∈ webSpan K (signs d) (signs d) := by
      refine Submodule.span_le.2 ?_ hm
      rintro _ ⟨C, hC, rfl⟩
      exact diag_mem (hS C hC)
    have h₁ : diag K [] p ∈ webSpan K ([] : List A2.signature.Colour)
        (signs u ++ signs d ++ signs w) := by simpa using diag_mem (K := K) hp
    have h₂ : diag K (u ++ d ++ w) q ∈ webSpan K (signs u ++ signs d ++ signs w) s := by
      simpa using diag_mem (K := K) hq
    exact mul_mem_cells (mul_mem_cells h₁ (whisk_mem_cells _ _ hmd)) h₂
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨C, hC, rfl⟩ := hm
    have hC' := exec_shift (hS C hC) u w
    have h : exec [] (p ++ shift u.length C ++ q) = some (ups s) := by
      rw [exec_append, exec_append, hp, Option.bind_some, hC', Option.bind_some, hq]
    refine Eq.subst (motive := (· ∈ N)) (homMk_congr ?_) (hN C hC h)
    rw [List.append_assoc, diag_append hp, diag_append hC', diag_shift (hS C hC), mul_assoc]
  | zero =>
    refine Eq.subst (motive := (· ∈ N)) ?_ N.zero_mem
    exact (homMk_congr (by simp) (hm := zero_mem _) :
      homMk (s := (⟨[]⟩ : A2.Spider v)) (t := ⟨s⟩) (0 : A2.signature.Diagram K) _ = homMk _ hX)
  | add a b ha hb iha ihb =>
    refine Eq.subst (motive := (· ∈ N)) ?_
      (N.add_mem (iha (hmem a ha)) (ihb (hmem b hb)))
    exact homMk_congr (by simp only [map_add, mul_add, add_mul])
      (hm := add_mem (hmem a ha) (hmem b hb)) (hn := hX)
  | smul r a ha iha =>
    refine Eq.subst (motive := (· ∈ N)) ?_ (N.smul_mem r (iha (hmem a ha)))
    exact homMk_congr (by simp only [map_smul, mul_smul_comm, smul_mul_assoc])
      (hm := Submodule.smul_mem _ r (hmem a ha)) (hn := hX)

variable (v)

/-- The value of a list of pieces in the web space of a word. -/
def webValue (s : List A2.signature.Colour) (l : List Layer) : (⟨[]⟩ : A2.Spider v) ⟶ ⟨s⟩ :=
  if h : exec [] l = some (ups s) then piecesHom s l h else 0

/-- The value of pieces that fit. -/
theorem webValue_of_exec {s : List A2.signature.Colour} {l : List Layer}
    (h : exec [] l = some (ups s)) : webValue v s l = piecesHom s l h :=
  dif_pos h

/-- The value of every list of pieces is a combination of the values of grown webs. -/
theorem webValue_mem_span (s : List A2.signature.Colour) {l : List Layer}
    (hl : exec [] l = some (ups s)) :
    webValue v s l ∈ Submodule.span K
      (webValue v s '' {g | (∃ π, Grow π g) ∧ exec [] g = some (ups s)}) := by
  refine Submodule.span_mono ?_ (mem_span_grown (R := K) (webValue v s) (w := ups s) ?_ ?_ ?_ l hl)
  · exact Set.image_mono fun g hg => ⟨hg.1, hg.2.1⟩
  · intro a b ha h
    have hb : exec [] b = some (ups s) := h.exec_eq.symm.trans ha
    rw [webValue_of_exec v ha, webValue_of_exec v hb]
    exact ((diagEq_of_iso v h ha).cast rfl (signs_ups s)).mk_eq
  · intro p q u w x hp hq
    have hp' : exec [] p = some (u ++ [] ++ w) := by simpa using hp
    have hq' : exec (u ++ [] ++ w) q = some (ups s) := by simpa using hq
    have hfull : exec [] (p ++ shift u.length (loopWeb x) ++ q) = some (ups s) := by
      rw [exec_append, exec_append, hp', Option.bind_some, exec_shift (exec_loopWeb x) u w,
        Option.bind_some, hq']
    have hpq : exec [] (p ++ q) = some (ups s) := by
      rw [exec_append, hp, Option.bind_some, hq]
    refine Submodule.mem_span_singleton.2 ⟨QuantumGroup.qInt v 3, ?_⟩
    rw [webValue_of_exec v hfull, webValue_of_exec v hpq]
    have hp'' := DiagEq.refl (rel := A2.relations v) (diag_mem (K := K) hp')
    have hq'' := (DiagEq.refl (rel := A2.relations v) (diag_mem (K := K) hq')).cast rfl (signs_ups s)
    simp only [List.map_append] at hp'' hq''
    have h' := (hp''.mul ((diagEq_loop v x).whisk (signs u) (signs w))).mul hq''
    refine ((homMk_congr ?_).trans (h'.mk_eq.symm.trans (homMk_congr ?_)))
    · change QuantumGroup.qInt v 3 • diag K [] (p ++ q) = _
      rw [diag_append hp, map_smul, map_one, List.append_nil]
      simp
    · rw [List.append_assoc p _ q, diag_append hp', diag_append (exec_shift (exec_loopWeb x) u w),
        diag_shift (exec_loopWeb x), mul_assoc]
  · intro p q u w d B hB hp hq
    have hfull : exec [] (p ++ shift u.length B ++ q) = some (ups s) := by
      rw [exec_append, exec_append, hp, Option.bind_some, exec_shift hB.exec_eq u w,
        Option.bind_some, hq]
    obtain ⟨m, hm, hd⟩ := exists_diagEq_bad v hB
    have hp'' := DiagEq.refl (rel := A2.relations v) (diag_mem (K := K) hp)
    have hq'' := (DiagEq.refl (rel := A2.relations v) (diag_mem (K := K) hq)).cast rfl (signs_ups s)
    simp only [List.map_append] at hp'' hq''
    have h' := (hp''.mul (hd.whisk (signs u) (signs w))).mul hq''
    rw [webValue_of_exec v hfull]
    have e : piecesHom (v := v) s (p ++ shift u.length B ++ q) hfull =
        homMk (s := (⟨[]⟩ : A2.Spider v)) (t := ⟨s⟩) _ h'.mem_right := by
      refine (homMk_congr ?_).trans h'.mk_eq
      rw [List.append_assoc, diag_append hp, diag_append (exec_shift hB.exec_eq u w),
        diag_shift hB.exec_eq, mul_assoc]
    rw [e]
    refine homMk_slab_mem hp hq (fun C hC => hC.1) _ (fun C hC h => ?_) hm _
    refine Submodule.subset_span ⟨p ++ shift u.length C ++ q, ⟨h, ?_⟩, webValue_of_exec v h⟩
    simpa using hC.2

/-- The non-elliptic webs span the web space of a word. -/
theorem span_basisWeb (s : List A2.signature.Colour) :
    Submodule.span K (Set.range (A2.basisWeb v (s := s))) = ⊤ := by
  have hgen : ∀ g, (∃ π, Grow π g) → exec [] g = some (ups s) →
      webValue v s g ∈ Submodule.span K (Set.range (A2.basisWeb v (s := s))) := by
    rintro g ⟨π, hπ⟩ hg
    have hg' : exec (ups ([] : List A2.signature.Colour)) g = some (ups s) := hg
    refine Submodule.subset_span ⟨⟨Quot.mk _ (webOf g hg'), (isNonElliptic_iff _).2
      ⟨π, g, hπ, ?_⟩⟩, ?_⟩
    · rw [show (webOf g hg').1 = dress [] g from rfl, strip_dress hg]
      exact .refl _ _
    · rw [webValue_of_exec v hg]
      rfl
  rw [eq_top_iff]
  rintro f -
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    have hl := exec_strip hd
    have h := Submodule.span_le.2 (Set.image_subset_iff.2 fun g hg => hgen g hg.1 hg.2)
      (webValue_mem_span v s hl)
    rw [webValue_of_exec v hl] at h
    exact Eq.subst (motive := (· ∈ _)) (homMk_congr (diag_strip hd)) h
  | zero => exact zero_mem _
  | add a b ha hb iha ihb => exact add_mem iha ihb
  | smul r a ha iha => exact Submodule.smul_mem _ r iha

end Skein.A2Layers
