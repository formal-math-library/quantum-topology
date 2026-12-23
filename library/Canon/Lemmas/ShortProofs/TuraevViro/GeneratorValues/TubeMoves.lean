/-
Erasures of edges and vertices under a tube.
-/
import Canon.Lemmas.CombinatorialMap.VertexErasureWalk
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.EdgeErasure
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeInsertion
import Canon.Lemmas.StringNet.EdgeAddErase
import Canon.Lemmas.StringNet.ExtendedEdgeErase

/-!
# Erasures under a tube

An edge erased away from two embedded discs is erased in the decomposition with the tube between
them, and so is a vertex of valency two off the first sides of the two discs.

## Main results

* `EraseCompatible.tube`, `EraseCompatible.coe_faceMap_tube`, `EraseCompatible.tubeColours_faceMap`:
  the edge, the 2-cells and their colours.
* `isVertexErasure_tube`, `coe_face_tube`, `tubeBase_face_tube`, `tubeColours_face_tube`: the
  vertex, the 2-cells, their first sides and their colours.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory CombinatorialMapB StringNet Equiv Function

section Rotation

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (h : f ≠ g)

include h in
/-- The rotation with the tube at the first side of the first disc. -/
theorem tubeRot_base_left : tubeRot M base f g (Sum.inl (base.1 f)) = Sum.inr false := by
  classical
  exact chordRot_inl_left M (base_ne M base h)

/-- The rotation with the tube at the first side of the second disc. -/
theorem tubeRot_base_right : tubeRot M base f g (Sum.inl (base.1 g)) = Sum.inr true := by
  classical
  exact chordRot_inl_right M

/-- The new edge leaves the first disc before the successor of its first side. -/
theorem tubeRot_inr_false : tubeRot M base f g (Sum.inr false) = Sum.inl (M.rot (base.1 f)) := by
  classical
  exact chordRot_inr_false M

include h in
/-- The new edge leaves the second disc before the successor of its first side. -/
theorem tubeRot_inr_true : tubeRot M base f g (Sum.inr true) = Sum.inl (M.rot (base.1 g)) := by
  classical
  exact chordRot_inr_true M (base_ne M base h)

/-- Off the first sides of the two discs the rotation is the old one. -/
theorem tubeRot_of_ne {a : D} (h₁ : a ≠ base.1 f) (h₂ : a ≠ base.1 g) :
    tubeRot M base f g (Sum.inl a) = Sum.inl (M.rot a) := by
  classical
  exact chordRot_inl_of_ne M h₁ h₂

/-- From a dart with the successor of an old one, the rotation with the tube follows the old one
until it meets a first side of one of the two discs. -/
theorem iterate_tubeRot {z : D ⊕ Bool} {a : D} (hz : tubeRot M base f g z = Sum.inl (M.rot a))
    {n : ℕ} (hn : ∀ m < n, M.rot^[m + 1] a ≠ base.1 f ∧ M.rot^[m + 1] a ≠ base.1 g) :
    ∀ m ≤ n, (⇑(tubeRot M base f g))^[m + 1] z = Sum.inl (M.rot^[m + 1] a)
  | 0, _ => hz
  | m + 1, hm => by
    rw [iterate_succ_apply', iterate_tubeRot hz hn m (Nat.le_of_succ_le hm),
      tubeRot_of_ne (hn m hm).1 (hn m hm).2, iterate_succ_apply' (f := M.rot) (n := m + 1)]

end Rotation

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {f g : F} {f' g' : F'}

omit [Finite D] [Finite D'] in
/-- The darts over the kept ones, with those of the tube. -/
theorem range_map_tube {a b : D} (h : Set.range ι = {a, b}ᶜ) :
    Set.range (Sum.map ι (id : Bool → Bool)) = {Sum.inl a, Sum.inl b}ᶜ := by
  ext (y | y)
  · have := Set.ext_iff.1 h y
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    simpa using this
  · simp

/-- **An edge away from the two discs is erased under the tube.** -/
theorem EraseCompatible.tube (hc : EraseCompatible M M' ι d o o' base.1 base'.1) (h : f ≠ g)
    (h' : f' ≠ g') (hf : ι (base'.1 f') = base.1 f) (hg : ι (base'.1 g') = base.1 g)
    (hdf : M.face d ≠ f ∧ M.face (M.flip d) ≠ f) (hdg : M.face d ≠ g ∧ M.face (M.flip d) ≠ g) :
    EraseCompatible (tubeMap M base h) (tubeMap M' base' h') (Sum.map ι id) (Sum.inl d)
      (tubeOrientation base o h) (tubeOrientation base' o' h') (tubeBase M base h).1
      (tubeBase M' base' h').1 := by
  classical
  have hoff : ∀ a ∈ ({d, M.flip d} : Set D), a ≠ base.1 f ∧ a ≠ base.1 g := by
    rintro a (rfl | rfl)
    exacts [⟨fun e => hdf.1 (by rw [e, base.2]), fun e => hdg.1 (by rw [e, base.2])⟩,
      ⟨fun e => hdf.2 (by rw [e, base.2]), fun e => hdg.2 (by rw [e, base.2])⟩]
  have hlift : ∀ (x : D') (z : D ⊕ Bool), tubeRot M base f g z = Sum.inl (M.rot (ι x)) →
      ∃ n : ℕ, Sum.map ι id (Sum.inl (M'.rot x) : D' ⊕ Bool) =
          (⇑(tubeRot M base f g))^[n + 1] z ∧
        ∀ m < n, (⇑(tubeRot M base f g))^[m + 1] z ∈
          ({Sum.inl d, Sum.inl (M.flip d)} : Set (D ⊕ Bool)) := by
    intro x z hz
    obtain ⟨n, hn, hlt⟩ := hc.1.rot_apply x
    have hit := iterate_tubeRot hz fun m hm => hoff _ (hlt m hm)
    refine ⟨n, ?_, fun m hm => ?_⟩
    · rw [hit n le_rfl, ← hn, Sum.map_inl]
    · rw [hit m hm.le]
      exact (hlt m hm).imp (congrArg Sum.inl) (congrArg Sum.inl)
  have hface : ∀ a : D, M.face a ≠ g → (tubeFace M h (Sum.inl a)).1 = M.face a := fun a ha => by
    rw [coe_tubeFace, Sum.elim_inl, if_neg ha]
  refine ⟨⟨fun e => hc.1.vert_ne e, fun e => ?_, hc.1.injective.sumMap injective_id,
    range_map_tube hc.1.range_eq, ?_, ?_⟩, ?_, ?_, ?_, (tubeBase M' base' h').2, fun a => ?_⟩
  · exact hc.1.face_ne ((hface d hdg.1).symm.trans
      ((congrArg Subtype.val e).trans (hface (M.flip d) hdg.2)))
  · rintro (x | x)
    exacts [congrArg Sum.inl (hc.1.flip_apply x), rfl]
  · rintro (x | b)
    · by_cases h1 : x = base'.1 f'
      · subst h1
        refine ⟨0, ?_, fun m hm => absurd hm m.not_lt_zero⟩
        change Sum.map ι id (tubeRot M' base' f' g' (Sum.inl _)) =
          tubeRot M base f g (Sum.inl (ι _))
        rw [tubeRot_base_left h', hf, tubeRot_base_left h]
        rfl
      by_cases h2 : x = base'.1 g'
      · subst h2
        refine ⟨0, ?_, fun m hm => absurd hm m.not_lt_zero⟩
        change Sum.map ι id (tubeRot M' base' f' g' (Sum.inl _)) =
          tubeRot M base f g (Sum.inl (ι _))
        rw [tubeRot_base_right, hg, tubeRot_base_right]
        rfl
      change ∃ n, Sum.map ι id (tubeRot M' base' f' g' (Sum.inl x)) = _ ∧ _
      rw [tubeRot_of_ne h1 h2]
      exact hlift x _ (tubeRot_of_ne (fun e => h1 (hc.1.injective (e.trans hf.symm)))
        fun e => h2 (hc.1.injective (e.trans hg.symm)))
    · cases b
      · change ∃ n, Sum.map ι id (tubeRot M' base' f' g' (Sum.inr false)) = _ ∧ _
        rw [tubeRot_inr_false]
        exact hlift _ _ (by rw [hf]; exact tubeRot_inr_false)
      · change ∃ n, Sum.map ι id (tubeRot M' base' f' g' (Sum.inr true)) = _ ∧ _
        rw [tubeRot_inr_true h']
        exact hlift _ _ (by rw [hg]; exact tubeRot_inr_true h)
  · rintro (x | x)
    exacts [hc.2.1 x, rfl]
  · exact congrArg Sum.inl ((congrArg base.1 (hface d hdg.1)).trans hc.2.2.1)
  · exact congrArg Sum.inl ((congrArg base.1 (hface (M.flip d) hdg.2)).trans hc.2.2.2.1)
  · rcases hc.2.2.2.2.2 a.1 with e | e
    · have hstep : M.face ((M.rot⁻¹ * M.flip) d) = M.face d := face_iterate M d 1
      refine Or.inl (((congrArg Sum.inl e).trans ?_))
      change _ = tubeStep M base f g (Sum.inl d)
      rw [tubeStep_inl M base h, if_neg, if_neg]
      exacts [fun e' => hdg.1 (by rw [← hstep, e', base.2]),
        fun e' => hdf.1 (by rw [← hstep, e', base.2])]
    · refine Or.inr (congrArg Sum.inl ((congrArg base.1 (hface _ fun eg => ?_)).trans e))
      rw [eg, ← hg] at e
      exact a.2 (((base'.2 a.1).symm.trans (congrArg M'.face (hc.1.injective e).symm)).trans
        (base'.2 g'))

/-- The 2-cells under the erasure of an edge away from the tube. -/
theorem EraseCompatible.coe_faceMap_tube (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    (h : f ≠ g) (h' : f' ≠ g') (hf : ι (base'.1 f') = base.1 f) (hg : ι (base'.1 g') = base.1 g)
    (hdf : M.face d ≠ f ∧ M.face (M.flip d) ≠ f) (hdg : M.face d ≠ g ∧ M.face (M.flip d) ≠ g)
    (a : {a : F // a ≠ g}) :
    ((EraseCompatible.tube hc h h' hf hg hdf hdg).1.faceMap a).1 = hc.1.faceMap a.1 := by
  classical
  set hT := EraseCompatible.tube hc h h' hf hg hdf hdg
  have hg' : hc.1.faceMap g = g' := by
    conv_lhs => rw [← base.2 g, ← hg]
    exact hc.faceMap_face_base' g'
  have hinl : ∀ x, M.face (ι x) ≠ g →
      (hT.1.faceMap ((tubeMap M base h).face (Sum.inl (ι x)))).1 = hc.1.faceMap (M.face (ι x)) := by
    intro x hx
    refine (congrArg Subtype.val (hT.1.faceMap_face (Sum.inl x))).trans ?_
    change (tubeFace M' h' (Sum.inl x)).1 = _
    rw [coe_tubeFace, Sum.elim_inl, hc.1.faceMap_face, if_neg]
    intro e
    rw [← hc.1.faceMap_face, ← hg', hc.1.faceMap_eq_iff] at e
    rcases e with e | ⟨-, e | e⟩
    exacts [hx e, hdg.1 e.symm, hdg.2 e.symm]
  have hface : ∀ z, M.face z ≠ g → ((tubeMap M base h).face (Sum.inl z)).1 = M.face z :=
    fun z hz => by
      change (tubeFace M h (Sum.inl z)).1 = _
      rw [coe_tubeFace, Sum.elim_inl, if_neg hz]
  obtain ⟨x, hx, e | ⟨ha, hxd⟩⟩ := hc.1.exists_faceMap_eq a.1
  · have hne : M.face (ι x) ≠ g := e ▸ a.2
    rw [show a = (tubeMap M base h).face (Sum.inl (ι x)) from
      Subtype.ext (e.symm.trans (hface _ hne).symm), hinl x hne, hface _ hne]
  · have hne : M.face (ι x) ≠ g := by rcases hxd with e | e <;> rw [← e]; exacts [hdg.1, hdg.2]
    have hsame : hT.1.faceMap a =
        hT.1.faceMap ((tubeMap M base h).face (Sum.inl (ι x))) := by
      refine (hT.1.faceMap_eq_iff _ _).2 (Or.inr ⟨?_, ?_⟩)
      · exact ha.imp (fun e => Subtype.ext (e.trans (hface d hdg.1).symm))
          fun e => Subtype.ext (e.trans (hface _ hdg.2).symm)
      · exact hxd.imp
          (fun e => Subtype.ext ((hface _ hne).trans (e.symm.trans (hface d hdg.1).symm)))
          fun e => Subtype.ext ((hface _ hne).trans (e.symm.trans (hface _ hdg.2).symm))
    rw [hsame, hinl x hne, hc.1.faceMap_face, hx]

/-- **A vertex of valency two off the first sides of the two discs is erased under the tube.** -/
theorem isVertexErasure_tube (he : M.IsVertexErasure M' ι d) (h : f ≠ g) (h' : f' ≠ g')
    (hf : ι (base'.1 f') = base.1 f) (hg : ι (base'.1 g') = base.1 g)
    (hdf : M.vert d ≠ M.vert (base.1 f)) (hdg : M.vert d ≠ M.vert (base.1 g)) :
    (tubeMap M base h).IsVertexErasure (tubeMap M' base' h') (Sum.map ι id) (Sum.inl d) := by
  classical
  have hv : M.vert (M.rot d) = M.vert d :=
    (M.vert_eq_iff _ _).2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))
  have hd : tubeRot M base f g (Sum.inl d) = Sum.inl (M.rot d) :=
    tubeRot_of_ne (fun e => hdf (congrArg M.vert e)) fun e => hdg (congrArg M.vert e)
  have hrd : tubeRot M base f g (Sum.inl (M.rot d)) = Sum.inl d := by
    rw [tubeRot_of_ne (fun e => hdf (hv.symm.trans (congrArg M.vert e)))
      fun e => hdg (hv.symm.trans (congrArg M.vert e)), he.rot_rot]
  refine ⟨?_, ?_, ?_, he.injective.sumMap injective_id, ?_, ?_, ?_, ?_⟩
  · change tubeRot M base f g (tubeRot M base f g (Sum.inl d)) = _
    rw [hd, hrd]
  · intro e
    exact he.rot_ne (Sum.inl_injective (hd.symm.trans e))
  · intro e
    exact he.rot_ne_flip (Sum.inl_injective (hd.symm.trans e))
  · change _ = ({Sum.inl d, tubeRot M base f g (Sum.inl d)} : Set (D ⊕ Bool))ᶜ
    rw [hd]
    exact range_map_tube he.range_eq
  · rintro (x | b)
    · change Sum.map ι id (tubeRot M' base' f' g' (Sum.inl x)) =
        tubeRot M base f g (Sum.inl (ι x))
      by_cases h1 : x = base'.1 f'
      · subst h1
        rw [tubeRot_base_left h', hf, tubeRot_base_left h]
        rfl
      by_cases h2 : x = base'.1 g'
      · subst h2
        rw [tubeRot_base_right, hg, tubeRot_base_right]
        rfl
      rw [tubeRot_of_ne h1 h2, tubeRot_of_ne (fun e => h1 (he.injective (e.trans hf.symm)))
        fun e => h2 (he.injective (e.trans hg.symm)), Sum.map_inl, he.rot_apply]
    · change Sum.map ι id (tubeRot M' base' f' g' (Sum.inr b)) =
        tubeRot M base f g (Sum.inr b)
      cases b
      · rw [tubeRot_inr_false, tubeRot_inr_false, Sum.map_inl, he.rot_apply, hf]
      · rw [tubeRot_inr_true h', tubeRot_inr_true h, Sum.map_inl, he.rot_apply, hg]
  · intro x e e'
    rcases x with x | x
    · refine congrArg Sum.inl (he.flip_apply x (fun q => e (congrArg Sum.inl q)) fun q => e' ?_)
      change _ = (tubeMap M base h).flip (tubeRot M base f g (Sum.inl d))
      rw [hd]
      exact congrArg Sum.inl q
    · rfl
  · intro x e
    change Sum.map ι id ((tubeMap M' base' h').flip x) =
      (tubeMap M base h).flip (tubeRot M base f g (Sum.inl d))
    rw [hd]
    rcases x with x | x
    · exact congrArg Sum.inl (he.flip_apply_flip x (Sum.inl_injective e))
    · exact absurd e Sum.inr_ne_inl

/-- A 2-cell other than `g'` comes from one other than `g`. -/
theorem face_base_ne (hι : Injective ι)
    (hbase : ∀ a, base.1 (M.face (ι (base'.1 a))) = ι (base'.1 a))
    (hg : ι (base'.1 g') = base.1 g) {a : F'} (ha : a ≠ g') : M.face (ι (base'.1 a)) ≠ g := by
  intro e
  have h1 : base'.1 a = base'.1 g' := hι ((hbase a).symm.trans ((congrArg base.1 e).trans hg.symm))
  exact ha ((base'.2 a).symm.trans ((congrArg M'.face h1).trans (base'.2 g')))

/-- The 2-cell of a first side under the erasure of a vertex off the tube. -/
theorem coe_face_tube (hι : Injective ι)
    (hbase : ∀ a, base.1 (M.face (ι (base'.1 a))) = ι (base'.1 a)) (h : f ≠ g) (h' : f' ≠ g')
    (hg : ι (base'.1 g') = base.1 g) (a : {a : F' // a ≠ g'}) :
    ((tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 a))).1 =
      M.face (ι (base'.1 a.1)) := by
  classical
  change (tubeFace M h (Sum.inl (ι (base'.1 a.1)))).1 = _
  rw [coe_tubeFace, Sum.elim_inl, if_neg (face_base_ne hι hbase hg a.2)]

/-- The first sides under the erasure of a vertex off the tube. -/
theorem tubeBase_face_tube (hι : Injective ι)
    (hbase : ∀ a, base.1 (M.face (ι (base'.1 a))) = ι (base'.1 a)) (h : f ≠ g) (h' : f' ≠ g')
    (hg : ι (base'.1 g') = base.1 g) (a : {a : F' // a ≠ g'}) :
    (tubeBase M base h).1
        ((tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 a))) =
      Sum.map ι id ((tubeBase M' base' h').1 a) :=
  congrArg Sum.inl ((congrArg base.1 (coe_face_tube hι hbase h h' hg a)).trans (hbase a.1))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The colours under the erasure of an edge away from the tube. -/
theorem EraseCompatible.tubeColours_faceMap (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    (h : f ≠ g) (h' : f' ≠ g') (hf : ι (base'.1 f') = base.1 f) (hg : ι (base'.1 g') = base.1 g)
    (hdf : M.face d ≠ f ∧ M.face (M.flip d) ≠ f) (hdg : M.face d ≠ g ∧ M.face (M.flip d) ≠ g)
    (Y' : F' → Option (Center C)) (a : {a : F // a ≠ g}) :
    tubeColours f' g' Y' ((EraseCompatible.tube hc h h' hf hg hdf hdg).1.faceMap a) =
      tubeColours f g (fun c => Y' (hc.1.faceMap c)) a := by
  have hf' : hc.1.faceMap f = f' := by
    conv_lhs => rw [← base.2 f, ← hf]
    exact hc.faceMap_face_base' f'
  have e := EraseCompatible.coe_faceMap_tube hc h h' hf hg hdf hdg a
  rcases eq_or_ne a.1 f with ha | ha
  · rw [tubeColours, tubeColours, if_pos ha, if_pos (e.trans ((congrArg _ ha).trans hf'))]
  · rw [tubeColours, tubeColours, if_neg ha, e, if_neg]
    intro q
    rcases (hc.1.faceMap_eq_iff _ _).1 (q.trans hf'.symm) with q | ⟨-, q | q⟩
    exacts [ha q, hdf.1 q.symm, hdf.2 q.symm]

/-- The colours under the erasure of a vertex off the tube. -/
theorem tubeColours_face_tube (hι : Injective ι)
    (hbase : ∀ a, base.1 (M.face (ι (base'.1 a))) = ι (base'.1 a)) (h : f ≠ g) (h' : f' ≠ g')
    (hf : ι (base'.1 f') = base.1 f) (hg : ι (base'.1 g') = base.1 g)
    {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
    (hY : ∀ a, Y (M.face (ι (base'.1 a))) = Y' a) (a : {a : F' // a ≠ g'}) :
    tubeColours f g Y ((tubeMap M base h).face (Sum.map ι id ((tubeBase M' base' h').1 a))) =
      tubeColours f' g' Y' a := by
  have e := coe_face_tube hι hbase h h' hg a
  rcases eq_or_ne a.1 f' with ha | ha
  · rw [tubeColours, tubeColours, if_pos ha, if_pos (e.trans (by rw [ha, hf, base.2]))]
  · rw [tubeColours, tubeColours, if_neg ha, e, if_neg (face_base_ne hι hbase hf ha), hY]

end ShortProofs.TuraevViroExtended

end
