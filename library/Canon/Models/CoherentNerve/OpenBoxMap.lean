import Canon.Models.CoherentNerve.Split
import Canon.Models.CoherentNerve.Thickening

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory SSet MonoidalCategory Simplicial

variable {n : ℕ}

/-- The vertex `a` of the simplicial thickening of `[n + 2]`. -/
abbrev thickVertex (a : Fin (n + 3)) : SimplicialThickening (ULift.{v} (Fin (n + 3))) :=
  SimplicialThickening.mk (ULift.up a)

/-- The face `{b ∉ S}` of `Map(0, n + 2)`: the chains of paths whose largest path misses `b`. -/
def faceOut (b : Fin (n + 3)) : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))).Subcomplex where
  obj _ := {x | ULift.up b ∉ (x.obj (Fin.last _)).I}
  map _ x hx h' := hx ((x.map (homOfLE (Fin.le_last _))).hom.1.1 h')

/-- The face `{c ∈ S}` of `Map(0, n + 2)`: the chains of paths through `c`. -/
abbrev faceIn (c : Fin (n + 3)) : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))).Subcomplex :=
  pathsThrough _ _ (ULift.up c)

/-- The faces of the open box at `i`: `{b ∉ S}` for inner `b ≠ i`, `{c ∈ S}` for inner `c`. -/
abbrev BoxFace (i : Fin (n + 3)) : Type :=
  {b : Fin (n + 3) // b ≠ i ∧ 0 < b ∧ b < Fin.last (n + 2)} ⊕
    {c : Fin (n + 3) // 0 < c ∧ c < Fin.last (n + 2)}

/-- The face of the open box named by `k : BoxFace i`. -/
def boxFace (i : Fin (n + 3)) :
    BoxFace i → (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))).Subcomplex
  | .inl b => faceOut b.1
  | .inr c => faceIn c.1

/-- The open box at `i` in `Map(0, n + 2)` is the union of its faces (HTT 1.1.5.10). -/
theorem thickeningOpenBox_eq_iSup (i : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    thickeningOpenBox.{v} i h0 hn = ⨆ k, boxFace.{v} i k := by
  ext d x
  induction d using Opposite.rec with | op d => ?_
  induction d using SimplexCategory.rec with | _ m => ?_
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  rw [mem_thickeningOpenBox_iff]
  constructor
  · rintro (h | ⟨⟨⟨b⟩, hb0, hbn⟩, hb, h | h⟩)
    · exact ⟨.inr ⟨i, h0, hn⟩, h⟩
    · refine ⟨.inl ⟨b, fun e => hb ?_, hb0, hbn⟩, h⟩
      subst e
      rfl
    · exact ⟨.inr ⟨b, hb0, hbn⟩, h⟩
  · rintro ⟨⟨b, hb, hb0, hbn⟩ | ⟨c, hc0, hcn⟩, h⟩
    · refine Or.inr ⟨⟨ULift.up b, hb0, hbn⟩, fun e => hb ?_, Or.inl h⟩
      exact congrArg (fun t => t.1.down) e
    · by_cases e : c = i
      · subst e
        exact Or.inl h
      · refine Or.inr ⟨⟨ULift.up c, hc0, hcn⟩, fun e' => e ?_, Or.inr h⟩
        exact congrArg (fun t => t.1.down) e'

/-- Every face of the open box lies in it. -/
lemma boxFace_le (i : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (k : BoxFace i) :
    boxFace.{v} i k ≤ thickeningOpenBox i h0 hn := by
  rw [thickeningOpenBox_eq_iSup]
  exact le_iSup _ k

/-- The map on the chains of paths through `b` that composes the given maps on the two halves. -/
noncomputable def throughMap {D : Type u} [Category.{v} D] [SimplicialCategory D]
    {J : Type v} [LinearOrder J] (a b c : SimplicialThickening J) {X Y W : D}
    (f : sHom a b ⟶ sHom X Y) (g : sHom b c ⟶ sHom Y W) :
    (pathsThrough a c b.as : SSet.{v}) ⟶ sHom X W :=
  splitAt a c b ≫ (f ⊗ₘ g) ≫ eComp SSet X Y W

/-- `0 < a` rules out the pair `(0, n + 2)`. -/
lemma not_zero_last_of_pos {a : Fin (n + 3)} (b : Fin (n + 3)) (ha : 0 < a) :
    ¬ (a = 0 ∧ b = Fin.last (n + 2)) :=
  fun h => ha.ne' h.1

/-- `b < n + 2` rules out the pair `(0, n + 2)`. -/
lemma not_zero_last_of_lt (a : Fin (n + 3)) {b : Fin (n + 3)} (hb : b < Fin.last (n + 2)) :
    ¬ (a = 0 ∧ b = Fin.last (n + 2)) :=
  fun h => hb.ne h.2

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Associativity of composition in a simplicial category, on simplices. -/
lemma eComp_assoc_apply {W X Y Z : C} {m : ℕ} (p : sHom W X _⦋m⦌) (q : sHom X Y _⦋m⦌)
    (r : sHom Y Z _⦋m⦌) :
    (eComp SSet W Y Z).app _ ((eComp SSet W X Y).app _ (p, q), r) =
      (eComp SSet W X Z).app _ (p, (eComp SSet X Y Z).app _ (q, r)) := by
  have := congrArg (fun φ => φ.app (Opposite.op ⦋m⦌) (p, (q, r))) (e_assoc SSet W X Y Z)
  exact this

/-- The faces `{b ∉ S}` and `{b ∈ S}` of `Map(0, n + 2)` do not meet. -/
lemma not_mem_faceOut_of_mem_faceIn (b : Fin (n + 3)) {m : ℕ}
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : x ∈ (faceOut b).obj _) (hx' : x ∈ (faceIn b).obj _) : False :=
  hx ((x.map (homOfLE (Fin.zero_le _))).hom.1.1 hx')

variable (C)

/-- What the map on the open box at `i` is glued from: objects `obj`, maps
`map a b` on every mapping space other than `Map(0, n + 2)`, compatible with composition, and
the maps `faceMap b` on the faces `{b ∉ S}` (from the face `b` of the horn), which agree with
each other and with composition through `c ≠ b`. -/
structure BoxData (n : ℕ) (i : Fin (n + 3)) where
  /-- The objects: the vertex `a` goes to `obj a`. -/
  obj : Fin (n + 3) → C
  /-- The maps on the mapping spaces other than `Map(0, n + 2)`. -/
  map (a b : Fin (n + 3)) : ¬ (a = 0 ∧ b = Fin.last (n + 2)) →
    (sHom (thickVertex.{v} a) (thickVertex b) ⟶ sHom (obj a) (obj b))
  map_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (h₁ h₂ h₃) :
    eComp SSet (thickVertex.{v} a) (thickVertex b) (thickVertex c) ≫ map a c h₃ =
      (map a b h₁ ⊗ₘ map b c h₂) ≫ eComp SSet (obj a) (obj b) (obj c)
  /-- The maps on the faces `{b ∉ S}` of the open box. -/
  faceMap (b : Fin (n + 3)) (hb : b ≠ i) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2)) :
    (faceOut.{v} b : SSet.{v}) ⟶ sHom (obj 0) (obj (Fin.last (n + 2)))
  faceMap_agree (b b' : Fin (n + 3)) (hb hb0 hbn hb' hb0' hbn') (m : ℕ)
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : x ∈ (faceOut b).obj _) (hx' : x ∈ (faceOut b').obj _) :
    (faceMap b hb hb0 hbn).app _ ⟨x, hx⟩ = (faceMap b' hb' hb0' hbn').app _ ⟨x, hx'⟩
  faceMap_through (b c : Fin (n + 3)) (hb hb0 hbn) (hc0 : 0 < c)
    (hcn : c < Fin.last (n + 2)) (hbc : b ≠ c) (m : ℕ)
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : x ∈ (faceOut b).obj _) (hx' : x ∈ (faceIn c).obj _) :
    (faceMap b hb hb0 hbn).app _ ⟨x, hx⟩ =
      (throughMap (thick0 (n + 2)) (thickVertex c) (thickLast (n + 2))
        (map 0 c (not_zero_last_of_lt 0 hcn))
        (map c (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0))).app _ ⟨x, hx'⟩

namespace BoxData

variable {C} {i : Fin (n + 3)} (D : BoxData C n i)

/-- The map on the face `{c ∈ S}`: composition of the maps on `Map(0, c)` and
`Map(c, n + 2)`. -/
noncomputable def inMap (c : Fin (n + 3)) (hc0 : 0 < c) (hcn : c < Fin.last (n + 2)) :
    (faceIn.{v} c : SSet.{v}) ⟶ sHom (D.obj 0) (D.obj (Fin.last (n + 2))) :=
  throughMap (thick0 (n + 2)) (thickVertex c) (thickLast (n + 2))
    (D.map 0 c (not_zero_last_of_lt 0 hcn))
    (D.map c (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0))

/-- `BoxData.map_comp` on simplices. -/
lemma map_comp_apply (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (h₁ h₂ h₃) {m : ℕ}
    (p : sHom (thickVertex.{v} a) (thickVertex b) _⦋m⦌)
    (q : sHom (thickVertex.{v} b) (thickVertex c) _⦋m⦌) :
    (D.map a c h₃).app _
        ((eComp SSet (thickVertex.{v} a) (thickVertex b) (thickVertex c)).app _ (p, q)) =
      (eComp SSet (D.obj a) (D.obj b) (D.obj c)).app _
        ((D.map a b h₁).app _ p, (D.map b c h₂).app _ q) := by
  have := congrArg (fun φ => φ.app (Opposite.op ⦋m⦌) (p, q)) (D.map_comp a b c hab hbc h₁ h₂ h₃)
  exact this

/-- On chains through two inner vertices `c < c'`, composing through `c` and through `c'`
agree: this is `map_comp` on `(0, c, c')` and `(c, c', n + 2)` and associativity in `C`. -/
lemma inMap_agree (c c' : Fin (n + 3)) (hc0 : 0 < c) (hcn : c < Fin.last (n + 2))
    (hc0' : 0 < c') (hcn' : c' < Fin.last (n + 2)) (hcc' : c < c') {m : ℕ}
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : x ∈ (faceIn c).obj _) (hx' : x ∈ (faceIn c').obj _) :
    (D.inMap c hc0 hcn).app _ ⟨x, hx⟩ = (D.inMap c' hc0' hcn').app _ ⟨x, hx'⟩ := by
  change (eComp SSet _ _ _).app _ ((D.map 0 c _).app _ (chainBefore (thickVertex c) x hx),
      (D.map c _ _).app _ (chainAfter (thickVertex c) x hx)) =
    (eComp SSet _ _ _).app _ ((D.map 0 c' _).app _ (chainBefore (thickVertex c') x hx'),
      (D.map c' _ _).app _ (chainAfter (thickVertex c') x hx'))
  have hA : (thickVertex.{v} c').as ∈ ((chainAfter (thickVertex c) x hx).obj 0).I :=
    ⟨hx', hcc'.le⟩
  have hB : (thickVertex.{v} c).as ∈ ((chainBefore (thickVertex c') x hx').obj 0).I :=
    ⟨hx, hcc'.le⟩
  have hle : (thickVertex.{v} c).as ≤ (thickVertex c').as := hcc'.le
  have e₁ : (D.map c (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0)).app _
      (chainAfter (thickVertex c) x hx) =
      (eComp SSet (D.obj c) (D.obj c') (D.obj (Fin.last (n + 2)))).app _
        ((D.map c c' (not_zero_last_of_pos _ hc0)).app _
          (chainBefore (thickVertex c') (chainAfter (thickVertex c) x hx) hA),
        (D.map c' (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0')).app _
          (chainAfter (thickVertex c') x hx')) := by
    rw [← chainAfter_chainAfter hle x hx hA hx']
    conv_lhs => rw [← eComp_chainBefore_chainAfter (thickVertex c')
      (chainAfter (thickVertex c) x hx) hA]
    exact D.map_comp_apply c c' (Fin.last (n + 2)) hcc'.le hcn'.le _ _ _ _ _
  have e₂ : (D.map 0 c' (not_zero_last_of_lt 0 hcn')).app _
      (chainBefore (thickVertex c') x hx') =
      (eComp SSet (D.obj 0) (D.obj c) (D.obj c')).app _
        ((D.map 0 c (not_zero_last_of_lt 0 hcn)).app _ (chainBefore (thickVertex c) x hx),
        (D.map c c' (not_zero_last_of_pos _ hc0)).app _
          (chainBefore (thickVertex c') (chainAfter (thickVertex c) x hx) hA)) := by
    rw [← chainBefore_chainBefore hle x hx' hB hx, ← chainAfter_chainBefore x hx' hB hx hA]
    conv_lhs => rw [← eComp_chainBefore_chainAfter (thickVertex c)
      (chainBefore (thickVertex c') x hx') hB]
    exact D.map_comp_apply 0 c c' hc0.le hcc'.le _ _ _ _ _
  rw [e₁, e₂]
  exact (eComp_assoc_apply _ _ _).symm

/-- The maps on the faces of the open box. -/
noncomputable def pieceMap : ∀ k : BoxFace i,
    (boxFace.{v} i k : SSet.{v}) ⟶ sHom (D.obj 0) (D.obj (Fin.last (n + 2)))
  | .inl b => D.faceMap b.1 b.2.1 b.2.2.1 b.2.2.2
  | .inr c => D.inMap c.1 c.2.1 c.2.2

/-- The maps on the faces of the open box agree where two faces meet. -/
lemma pieceMap_agree (k l : BoxFace i) (m : ℕ)
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hk : x ∈ (boxFace i k).obj _) (hl : x ∈ (boxFace i l).obj _) :
    (D.pieceMap k).app _ ⟨x, hk⟩ = (D.pieceMap l).app _ ⟨x, hl⟩ := by
  rcases k with ⟨b, hb, hb0, hbn⟩ | ⟨c, hc0, hcn⟩ <;>
    rcases l with ⟨b', hb', hb0', hbn'⟩ | ⟨c', hc0', hcn'⟩
  · exact D.faceMap_agree b b' hb hb0 hbn hb' hb0' hbn' m x hk hl
  · by_cases e : b = c'
    · subst e
      exact (not_mem_faceOut_of_mem_faceIn b x hk hl).elim
    · exact D.faceMap_through b c' hb hb0 hbn hc0' hcn' e m x hk hl
  · by_cases e : b' = c
    · subst e
      exact (not_mem_faceOut_of_mem_faceIn b' x hl hk).elim
    · exact (D.faceMap_through b' c hb' hb0' hbn' hc0 hcn e m x hl hk).symm
  · rcases lt_trichotomy c c' with h | rfl | h
    · exact D.inMap_agree c c' hc0 hcn hc0' hcn' h x hk hl
    · rfl
    · exact (D.inMap_agree c' c hc0' hcn' hc0 hcn h x hl hk).symm

/-- The map on the open box at `i`, glued from the maps on its faces: HTT's map
`Map_{ℭ[Λⁿᵢ]}(0, n) ⟶ Map_C(F 0, F n)`. -/
noncomputable def openBoxMap (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    (thickeningOpenBox.{v} i h0 hn : SSet.{v}) ⟶ sHom (D.obj 0) (D.obj (Fin.last (n + 2))) :=
  Subcomplex.homOfLE (thickeningOpenBox_eq_iSup i h0 hn).le ≫
    glue (boxFace i) D.pieceMap (agree_of_apply _ _ D.pieceMap_agree)

/-- The map on the open box restricts to the given map on each face. -/
lemma homOfLE_openBoxMap (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (k : BoxFace i) :
    Subcomplex.homOfLE (boxFace_le i h0 hn k) ≫ D.openBoxMap h0 hn = D.pieceMap k := by
  rw [openBoxMap, Subcomplex.homOfLE_comp_assoc]
  exact homOfLE_glue _ _ _ k

variable {D}

/-- An extension `g` of the map on the open box restricts to `faceMap b` on `{b ∉ S}`. -/
lemma faceOut_ι_comp_of_extension (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    {g : sHom (thick0.{v} (n + 2)) (thickLast (n + 2)) ⟶
      sHom (D.obj 0) (D.obj (Fin.last (n + 2)))}
    (hg : (thickeningOpenBox i h0 hn).ι ≫ g = D.openBoxMap h0 hn)
    (b : Fin (n + 3)) (hb : b ≠ i) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2)) :
    (faceOut b).ι ≫ g = D.faceMap b hb hb0 hbn := by
  have h := D.homOfLE_openBoxMap h0 hn (.inl ⟨b, hb, hb0, hbn⟩)
  rw [← hg, ← Category.assoc, Subcomplex.homOfLE_ι] at h
  exact h

/-- An extension `g` of the map on the open box restricts to `inMap c` on `{c ∈ S}`. -/
lemma faceIn_ι_comp_of_extension (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    {g : sHom (thick0.{v} (n + 2)) (thickLast (n + 2)) ⟶
      sHom (D.obj 0) (D.obj (Fin.last (n + 2)))}
    (hg : (thickeningOpenBox i h0 hn).ι ≫ g = D.openBoxMap h0 hn)
    (c : Fin (n + 3)) (hc0 : 0 < c) (hcn : c < Fin.last (n + 2)) :
    (faceIn c).ι ≫ g = D.inMap c hc0 hcn := by
  have h := D.homOfLE_openBoxMap h0 hn (.inr ⟨c, hc0, hcn⟩)
  rw [← hg, ← Category.assoc, Subcomplex.homOfLE_ι] at h
  exact h

/-- For an extension `g` of the map on the open box, `g` on a composite through an inner `c` is
the composite of the maps on `Map(0, c)` and `Map(c, n + 2)`: the law `map_comp` of the filler
on `(0, c, n + 2)`. -/
lemma eComp_comp_of_extension (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    {g : sHom (thick0.{v} (n + 2)) (thickLast (n + 2)) ⟶
      sHom (D.obj 0) (D.obj (Fin.last (n + 2)))}
    (hg : (thickeningOpenBox i h0 hn).ι ≫ g = D.openBoxMap h0 hn)
    (c : Fin (n + 3)) (hc0 : 0 < c) (hcn : c < Fin.last (n + 2)) :
    eComp SSet (thickVertex.{v} 0) (thickVertex c) (thickVertex (Fin.last (n + 2))) ≫ g =
      (D.map 0 c (not_zero_last_of_lt 0 hcn) ⊗ₘ
        D.map c (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0)) ≫
        eComp SSet (D.obj 0) (D.obj c) (D.obj (Fin.last (n + 2))) := by
  have h := faceIn_ι_comp_of_extension h0 hn hg c hc0 hcn
  ext ⟨d⟩ y
  induction d using SimplexCategory.rec with | _ m => ?_
  have h' := congrArg (fun φ => φ.app (Opposite.op ⦋m⦌) ⟨(eComp SSet (thickVertex.{v} 0)
    (thickVertex c) (thickVertex (Fin.last (n + 2)))).app _ y, mem_pathsThrough_eComp y⟩) h
  refine h'.trans ?_
  exact congrArg (fun w => (eComp SSet _ _ _).app _ ((D.map 0 c (not_zero_last_of_lt 0 hcn) ⊗ₘ
    D.map c (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0)).app _ w)) (splitAt_app_eComp y)

end BoxData

end Canon.Models.CoherentNerve
