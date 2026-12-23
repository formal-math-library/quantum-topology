/-
The tensor product of classes of framed tangles: two classes have exactly one tensor product,
and this operation is associative, has the class of the framed tangle without components as a
unit, and sends the classes of vertical strands to the class of vertical strands.
-/
import Canon.Lemmas.Tangle.Ribbon.Classes
import Canon.Lemmas.Tangle.FramedTensorUnit
import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.WordExamples

/-!
# The tensor product of classes of framed tangles

`TangleB.FramedHom.IsTensor f g h` says that a member of `g` placed to the right of a member of
`f` is a member of `h`.  This file shows that it is the graph of an operation,
`TangleB.FramedHom.tensor` (`TangleB.FramedHom.existsUnique_isTensor`,
`TangleB.FramedHom.isTensor_iff`): members of the two classes can be given the same height, and
tensor products of framed tangles that are isotopic with free ends are isotopic with free ends.  The operation satisfies the laws of the tensor product of a
strict monoidal category on the sign words: `tensor_strands`, `tensor_assoc`,
`strands_nil_tensor` and `tensor_strands_nil`.

The comparisons of classes go through `TangleB.FramedHom.mk_eq_mk_of_carrier`: framed tangles
in the same box with the same oriented image and the same framing have the same class.
-/

open Set Filter Topology

namespace TangleB

namespace FramedHom

/-! ### Classes from images -/

/-- Two framed tangles in the same box with the same oriented image and the same framing have
the same class; their numbers of components need not be given to agree. -/
theorem mk_eq_mk_of_carrier {v w : List Bool} {a c a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (h : T.HasEnds v w) (h' : T'.HasEnds v w)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hoc : T.orientedCarrier = T'.orientedCarrier) (hfr : T.framing = T'.framing) :
    mk T h = mk T' h' := by
  have ha : a = a' := by
    have e₁ := T.toTangleB.length_topWord_add_length_botWord
    have e₂ := T'.toTangleB.length_topWord_add_length_botWord
    rw [h.1, h.2] at e₁
    rw [h'.1, h'.2] at e₂
    omega
  subst ha
  have hcar : T.toTangleB.carrier = T'.toTangleB.carrier := by
    rw [← T.toTangleB.image_fst_orientedCarrier, ← T'.toTangleB.image_fst_orientedCarrier, hoc]
  obtain rfl : c = c' := TangleB.eq_of_carrier_eq hcar
  exact mk_eq_mk_of_freeEndIsotopic h h'
    (FramedTangleB.isReparam_of_orientedCarrier_eq_of_framing_eq hw hh hoc
      hfr).fixedEndIsotopic.isotopic.freeEndIsotopic

/-- The form of `mk_eq_mk_of_carrier` for classes between words that are equal, but not by
definition. -/
theorem mk_heq_mk_of_carrier {v w v' w' : List Bool} {a c a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (h : T.HasEnds v w) (h' : T'.HasEnds v' w') (ev : v = v')
    (ew : w = w') (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hoc : T.orientedCarrier = T'.orientedCarrier) (hfr : T.framing = T'.framing) :
    HEq (mk T h) (mk T' h') := by
  subst ev ew
  exact heq_of_eq (mk_eq_mk_of_carrier h h' hw hh hoc hfr)

/-! ### The tensor product of classes -/

variable {u v w z : List Bool}

/-- Two classes of framed tangles have a tensor product. -/
theorem exists_isTensor (f : FramedHom u v) (g : FramedHom w z) :
    ∃ h : FramedHom (u ++ w) (v ++ z), f.IsTensor g h := by
  obtain ⟨a₁, c₁, S, hS⟩ := exists_isClassOf f
  obtain ⟨a₂, c₂, T, hT⟩ := exists_isClassOf g
  obtain ⟨S', iS, -, hS1, -⟩ := S.exists_isotopic_height_eq_one
  obtain ⟨T', iT, -, hT1, -⟩ := T.exists_isotopic_height_eq_one
  have hS' := hS.of_freeEndIsotopic iS.freeEndIsotopic
  have hT' := hT.of_freeEndIsotopic iT.freeEndIsotopic
  have hU := FramedTangleB.isTensor_tensor S' T' (hS1.trans hT1.symm)
  have hends := hU.hasEnds hS'.1 hT'.1
  exact ⟨mk _ hends, _, _, _, _, _, _, S', T', _, hS', hT', isClassOf_mk _ hends, hU⟩

/-- A tensor product of two framed tangles has the class of the two framed tangles side by
side. -/
theorem mk_eq_mk_tensor {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hU : S.IsTensor T U) {x y : List Bool} (h : U.HasEnds x y)
    (h' : (S.tensor T hU.1.height_eq).HasEnds x y) :
    mk U h = mk (S.tensor T hU.1.height_eq) h' := by
  have hV := FramedTangleB.isTensor_tensor S T hU.1.height_eq
  obtain ⟨e₁, e₂, e₃⟩ := hU.1.unique hV.1
  exact mk_eq_mk_of_carrier h h' e₁ e₂ e₃ (hU.2.trans hV.2.symm)

/-- Two tensor products of the same two classes are equal. -/
theorem IsTensor.unique {f : FramedHom u v} {g : FramedHom w z} {x y : List Bool}
    {h h' : FramedHom x y} (H : f.IsTensor g h) (H' : f.IsTensor g h') : h = h' := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, ⟨hU, rfl⟩, hP⟩ := H
  obtain ⟨a₁', c₁', a₂', c₂', a', c', S', T', U', hS', hT', ⟨hU', rfl⟩, hP'⟩ := H'
  obtain ⟨rfl, rfl⟩ := hS.components hS'
  obtain ⟨rfl, rfl⟩ := hT.components hT'
  have hV := FramedTangleB.isTensor_tensor S T hP.1.height_eq
  have hV' := FramedTangleB.isTensor_tensor S' T' hP'.1.height_eq
  have hVends : (S.tensor T hP.1.height_eq).HasEnds x y :=
    ⟨by rw [hV.1.botWord_eq, ← hP.1.botWord_eq, hU.1],
      by rw [hV.1.topWord_eq, ← hP.1.topWord_eq, hU.2]⟩
  have hV'ends : (S'.tensor T' hP'.1.height_eq).HasEnds x y :=
    ⟨by rw [hV'.1.botWord_eq, ← hP'.1.botWord_eq, hU'.1],
      by rw [hV'.1.topWord_eq, ← hP'.1.topWord_eq, hU'.2]⟩
  rw [mk_eq_mk_tensor hP hU hVends, mk_eq_mk_tensor hP' hU' hV'ends]
  exact mk_eq_mk_of_freeEndIsotopic _ _
    (hV.freeEndIsotopic hV' (hS.freeEndIsotopic hS') (hT.freeEndIsotopic hT'))

/-- Two classes of framed tangles have exactly one tensor product. -/
theorem existsUnique_isTensor (f : FramedHom u v) (g : FramedHom w z) :
    ∃! h : FramedHom (u ++ w) (v ++ z), f.IsTensor g h :=
  (exists_isTensor f g).imp fun _ H => ⟨H, fun _ H' => H'.unique H⟩

/-- The tensor product of two classes of framed tangles: the class of a member of the second
placed to the right of a member of the first. -/
noncomputable def tensor (f : FramedHom u v) (g : FramedHom w z) : FramedHom (u ++ w) (v ++ z) :=
  Exists.choose (existsUnique_isTensor f g)

/-- The tensor product of two classes is a tensor product of the two. -/
theorem isTensor_tensor (f : FramedHom u v) (g : FramedHom w z) : f.IsTensor g (tensor f g) :=
  (Exists.choose_spec (existsUnique_isTensor f g)).1

/-- The tensor product of two classes is the one class that is a tensor product of the two. -/
theorem isTensor_iff (f : FramedHom u v) (g : FramedHom w z) (h : FramedHom (u ++ w) (v ++ z)) :
    f.IsTensor g h ↔ h = tensor f g :=
  ⟨fun H => H.unique (isTensor_tensor f g), fun e => e ▸ isTensor_tensor f g⟩

/-- The tensor product of the classes of two framed tangles is the class of a tensor product
of the two. -/
theorem tensor_mk {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hS : S.HasEnds u v) (hT : T.HasEnds w z) (hU : S.IsTensor T U)
    (h : U.HasEnds (u ++ w) (v ++ z)) : tensor (mk S hS) (mk T hT) = mk U h :=
  ((isTensor_iff _ _ _).1
    ⟨_, _, _, _, _, _, S, T, U, isClassOf_mk S hS, isClassOf_mk T hT, isClassOf_mk U h, hU⟩).symm

/-- The class `strands v` is the class of the framed tangle of the vertical strands on `v`. -/
theorem strands_eq_mk (v : List Bool) :
    strands v = mk (FramedTangleB.strands v) (FramedTangleB.strands_hasEnds v) :=
  rfl

/-! ### The unit laws -/

/-- A framed tangle that is isotopic with free ends to a framed tangle in the box of a third
one, with the oriented image and the framing of the third, has the class of the third. -/
theorem mk_heq_mk_of_freeEndIsotopic_of_carrier {x y x' y' : List Bool} {a c a' c' : ℕ}
    {P Q : FramedTangleB a' c'} {T : FramedTangleB a c} (hP : P.HasEnds x y)
    (hT : T.HasEnds x' y') (ex : x = x') (ey : y = y') (i : P.FreeEndIsotopic Q)
    (hw : Q.width = T.width) (hh : Q.height = T.height)
    (hoc : Q.orientedCarrier = T.orientedCarrier) (hfr : Q.framing = T.framing) :
    HEq (mk P hP) (mk T hT) := by
  have hQ : Q.HasEnds x y := ⟨i.botWord_eq.symm.trans hP.1, i.topWord_eq.symm.trans hP.2⟩
  rw [mk_eq_mk_of_freeEndIsotopic hP hQ i]
  exact mk_heq_mk_of_carrier hQ hT ex ey hw hh hoc hfr

/-- The class of the framed tangle without components is a left unit of the tensor product of
classes. -/
theorem strands_nil_tensor (f : FramedHom u v) : tensor (strands []) f = f := by
  obtain ⟨a, c, S, hS⟩ := exists_isClassOf f
  obtain ⟨T, iT, -, hT1, -⟩ := S.exists_isotopic_height_eq_one
  obtain ⟨hT, rfl⟩ := hS.of_freeEndIsotopic iT.freeEndIsotopic
  have hU := FramedTangleB.isTensor_tensor (FramedTangleB.strands []) T hT1.symm
  rw [strands_eq_mk, tensor_mk _ hT hU (hU.hasEnds (FramedTangleB.strands_hasEnds []) hT)]
  obtain ⟨δ, hδ, hδw, hm⟩ := T.toTangleB.exists_margin
  obtain ⟨φ, hφ, hφa, hφb⟩ := TangleB.IsIncrDiffeo.exists_glue TangleB.isIncrDiffeo_id
    (TangleB.isIncrDiffeo_add_const (-1)) (a := 0) (b := 1 + δ / 2) (by linarith)
    (show (0 : ℝ) < 1 + δ / 2 + -1 by linarith)
  have hUw : ((FramedTangleB.strands []).tensor T hT1.symm).width = 1 + T.width := by
    rw [hU.1.width_eq]
    exact congrArg (· + T.width) TangleB.strands_nil_width
  obtain ⟨Q, iQ, hw, hh, hoc, hfr⟩ := FramedTangleB.exists_isotopic_of_image_add (T := T)
    (P := (FramedTangleB.strands []).tensor T hT1.symm) (s := 1) hφ (hφa 0 le_rfl)
    (by rw [hUw, hφb _ (by linarith)]; ring) hU.1.height_right
    (by
      rw [hU.1.orientedCarrier_eq_union]
      show (TangleB.strands []).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((TangleB.strands []).width, 0, 0), q.2)) ''
          T.orientedCarrier = _
      rw [TangleB.orientedCarrier_strands_nil, empty_union, TangleB.strands_nil_width])
    (by
      rw [hU.2, FramedTangleB.framing_strands_nil, empty_union]
      show (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((TangleB.strands []).width, 0, 0), q.2)) ''
          T.framing = _
      rw [TangleB.strands_nil_width])
    (fun p hp => by
      filter_upwards [Ioi_mem_nhds (show 1 + δ / 2 < p.1 + 1 by linarith [(hm p hp).1])]
        with x hx
      rw [hφb x (le_of_lt hx)]
      ring)
  exact eq_of_heq
    (mk_heq_mk_of_freeEndIsotopic_of_carrier _ hT rfl rfl iQ.freeEndIsotopic hw hh hoc hfr)

/-- The class of the framed tangle without components is a right unit of the tensor product of
classes. -/
theorem tensor_strands_nil (f : FramedHom u v) : HEq (tensor f (strands [])) f := by
  obtain ⟨a, c, S, hS⟩ := exists_isClassOf f
  obtain ⟨T, iT, -, hT1, -⟩ := S.exists_isotopic_height_eq_one
  obtain ⟨hT, rfl⟩ := hS.of_freeEndIsotopic iT.freeEndIsotopic
  have hU := FramedTangleB.isTensor_tensor T (FramedTangleB.strands []) hT1
  rw [strands_eq_mk, tensor_mk hT _ hU (hU.hasEnds hT (FramedTangleB.strands_hasEnds []))]
  obtain ⟨δ, hδ, hδw, hm⟩ := T.toTangleB.exists_margin
  obtain ⟨φ, hφ, hφa, hφb⟩ := TangleB.IsIncrDiffeo.exists_glue TangleB.isIncrDiffeo_id
    (TangleB.isIncrDiffeo_add_const (-1)) (a := T.width - δ / 2) (b := T.width + 1 - δ / 4)
    (by linarith) (show T.width - δ / 2 < T.width + 1 - δ / 4 + -1 by linarith)
  have hUw : (T.tensor (FramedTangleB.strands []) hT1).width = T.width + 1 := by
    rw [hU.1.width_eq]
    exact congrArg (T.width + ·) TangleB.strands_nil_width
  have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((0 : ℝ), (0 : ℝ), (0 : ℝ)), q.2)) =
      id := by
    funext q
    show (q.1 + (0 : ℝ × ℝ × ℝ), q.2) = q
    rw [add_zero]
  obtain ⟨Q, iQ, hw, hh, hoc, hfr⟩ := FramedTangleB.exists_isotopic_of_image_add (T := T)
    (P := T.tensor (FramedTangleB.strands []) hT1) (s := 0) hφ (hφa 0 (by linarith))
    (by rw [hUw, hφb _ (by linarith)]; ring) hU.1.height_left
    (by
      rw [hU.1.orientedCarrier_eq_union]
      show T.orientedCarrier ∪ _ '' (TangleB.strands []).orientedCarrier = _
      rw [TangleB.orientedCarrier_strands_nil, image_empty, union_empty, e, image_id])
    (by rw [hU.2, FramedTangleB.framing_strands_nil, image_empty, union_empty, e, image_id])
    (fun p hp => by
      filter_upwards [Iio_mem_nhds (show p.1 + 0 < T.width - δ / 2 by
        linarith [(hm p hp).2])] with x hx
      rw [hφa x (le_of_lt hx)]
      ring)
  exact mk_heq_mk_of_freeEndIsotopic_of_carrier _ hT (List.append_nil u) (List.append_nil v)
    iQ.freeEndIsotopic hw hh hoc hfr

/-! ### The tensor product of strands, and associativity -/

/-- The tensor product of the classes of the vertical strands on two words is the class of the
vertical strands on the concatenated word. -/
theorem tensor_strands (u v : List Bool) : tensor (strands u) (strands v) = strands (u ++ v) := by
  rcases eq_or_ne u [] with rfl | hu
  · exact strands_nil_tensor (strands v)
  rcases eq_or_ne v [] with rfl | hv
  · have key : ∀ u' : List Bool, u' = u → HEq (strands u) (strands u') := by
      rintro _ rfl
      rfl
    exact eq_of_heq ((tensor_strands_nil (strands u)).trans (key _ (List.append_nil u)))
  · exact tensor_mk _ _ (FramedTangleB.isTensor_strands u v hu hv)
      (FramedTangleB.strands_hasEnds (u ++ v))

/-- The tensor product of classes of framed tangles is associative. -/
theorem tensor_assoc {x y : List Bool} (f : FramedHom u v) (g : FramedHom w z)
    (h : FramedHom x y) : HEq (tensor (tensor f g) h) (tensor f (tensor g h)) := by
  obtain ⟨a₁, c₁, S₁, hS₁⟩ := exists_isClassOf f
  obtain ⟨a₂, c₂, S₂, hS₂⟩ := exists_isClassOf g
  obtain ⟨a₃, c₃, S₃, hS₃⟩ := exists_isClassOf h
  obtain ⟨T₁, i₁, -, h₁, -⟩ := S₁.exists_isotopic_height_eq_one
  obtain ⟨T₂, i₂, -, h₂, -⟩ := S₂.exists_isotopic_height_eq_one
  obtain ⟨T₃, i₃, -, h₃, -⟩ := S₃.exists_isotopic_height_eq_one
  obtain ⟨e₁, rfl⟩ := hS₁.of_freeEndIsotopic i₁.freeEndIsotopic
  obtain ⟨e₂, rfl⟩ := hS₂.of_freeEndIsotopic i₂.freeEndIsotopic
  obtain ⟨e₃, rfl⟩ := hS₃.of_freeEndIsotopic i₃.freeEndIsotopic
  have h₁₂ := FramedTangleB.isTensor_tensor T₁ T₂ (h₁.trans h₂.symm)
  have h₂₃ := FramedTangleB.isTensor_tensor T₂ T₃ (h₂.trans h₃.symm)
  have hL := FramedTangleB.isTensor_tensor (T₁.tensor T₂ (h₁.trans h₂.symm)) T₃
    (h₁₂.1.height_left.trans (h₁.trans h₃.symm))
  have hR := FramedTangleB.isTensor_tensor T₁ (T₂.tensor T₃ (h₂.trans h₃.symm))
    (h₁.trans (h₂₃.1.height_left.trans h₂).symm)
  rw [tensor_mk e₁ e₂ h₁₂ (h₁₂.hasEnds e₁ e₂), tensor_mk e₂ e₃ h₂₃ (h₂₃.hasEnds e₂ e₃),
    tensor_mk _ e₃ hL (hL.hasEnds (h₁₂.hasEnds e₁ e₂) e₃),
    tensor_mk e₁ _ hR (hR.hasEnds e₁ (h₂₃.hasEnds e₂ e₃))]
  obtain ⟨hw, hh, hoc, hfr⟩ := h₁₂.assoc h₂₃ hL hR
  exact mk_heq_mk_of_carrier _ _ (List.append_assoc u w x) (List.append_assoc v z y) hw hh hoc
    hfr

end FramedHom

end TangleB
