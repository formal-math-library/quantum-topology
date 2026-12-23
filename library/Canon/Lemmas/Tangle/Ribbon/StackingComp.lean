/-
The composition of classes of framed tangles: two classes, the second starting at the word at
which the first ends, have exactly one composite, and this operation is associative, has the
classes of the vertical strands as units, and satisfies the interchange law with the tensor
product of classes.
-/
import Canon.Lemmas.Tangle.FramedJunction
import Canon.Lemmas.Tangle.FramedProductFreeIsotopy
import Canon.Lemmas.Tangle.FramedStacking
import Canon.Lemmas.Tangle.Ribbon.StackingTensor

/-!
# The composition of classes of framed tangles

`TangleB.FramedHom.IsComp f g h` says that a member of `g` put on top of a member of `f` is a
member of `h`.  This file shows that it is the graph of an operation, `TangleB.FramedHom.comp`
(`TangleB.FramedHom.existsUnique_isComp`, `TangleB.FramedHom.isComp_iff`): composites exist
because members of the two classes can be chosen with ends that fit, and products of framed
tangles that are isotopic with free ends are isotopic with free ends.  The operation satisfies the laws of the composition of a strict
monoidal category on the sign words: `strands_comp`, `comp_strands`, `comp_assoc` and, with the
tensor product of classes, `tensor_comp`.
-/

namespace TangleB

namespace FramedHom

variable {u v w z : List Bool}

/-! ### The composite of two classes -/

/-- Two composites of the same two classes are equal. -/
theorem IsComp.unique {f : FramedHom u v} {g : FramedHom v w} {h h' : FramedHom u w}
    (H : f.IsComp g h) (H' : f.IsComp g h') : h = h' := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S, T, U, hS, hT, ⟨hU, rfl⟩, hP⟩ := H
  obtain ⟨a₁', c₁', a₂', c₂', a', c', S', T', U', hS', hT', ⟨hU', rfl⟩, hP'⟩ := H'
  obtain ⟨rfl, rfl⟩ := hS.components hS'
  obtain ⟨rfl, rfl⟩ := hT.components hT'
  -- the two products are put in normal form at the faces of the factors
  obtain ⟨T₁, S₁, U₁, iT, iS, iU, hP₁, hvT, hvS, hbT, hbS⟩ := hP.exists_normal
  obtain ⟨T₁', S₁', U₁', iT', iS', iU', hP₁', hvT', hvS', hbT', hbS'⟩ := hP'.exists_normal
  have jT : T₁.FreeEndIsotopic T₁' := iT.symm.isotopic.freeEndIsotopic.trans
    ((hT.freeEndIsotopic hT').trans iT'.isotopic.freeEndIsotopic)
  have jS : S₁.FreeEndIsotopic S₁' := iS.symm.isotopic.freeEndIsotopic.trans
    ((hS.freeEndIsotopic hS').trans iS'.isotopic.freeEndIsotopic)
  obtain ⟨U'', i, hw, hh, hoc, hfr⟩ :=
    hP₁.exists_freeEndIsotopic hP₁' hvT hvT' hvS hvS' hbT hbT' hbS hbS' jT jS
  have hU₁ := iU.isotopic.freeEndIsotopic.hasEnds hU
  have hU₁' := iU'.isotopic.freeEndIsotopic.hasEnds hU'
  have hU'' := i.hasEnds hU₁
  rw [mk_eq_mk_of_freeEndIsotopic hU hU₁ iU.isotopic.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic hU' hU₁' iU'.isotopic.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic hU₁ hU'' i]
  exact mk_eq_mk_of_carrier hU'' hU₁' hw hh hoc hfr

/-- Two classes of framed tangles, the second starting at the word at which the first ends,
have exactly one composite. -/
theorem existsUnique_isComp (f : FramedHom u v) (g : FramedHom v w) :
    ∃! h : FramedHom u w, f.IsComp g h :=
  (exists_isComp f g).imp fun _ H => ⟨H, fun _ H' => H'.unique H⟩

/-- The composite of two classes of framed tangles: the class of a member of the second put on
top of a member of the first. -/
noncomputable def comp (f : FramedHom u v) (g : FramedHom v w) : FramedHom u w :=
  Exists.choose (existsUnique_isComp f g)

/-- The composite of two classes is a composite of the two. -/
theorem isComp_comp (f : FramedHom u v) (g : FramedHom v w) : f.IsComp g (comp f g) :=
  (Exists.choose_spec (existsUnique_isComp f g)).1

/-- The composite of two classes is the one class that is a composite of the two. -/
theorem isComp_iff (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w) :
    f.IsComp g h ↔ h = comp f g :=
  ⟨fun H => H.unique (isComp_comp f g), fun e => e ▸ isComp_comp f g⟩

/-- The composite of the classes of two framed tangles is the class of a product of the two,
the second on top of the first. -/
theorem comp_mk {a₁ c₁ a₂ c₂ a c : ℕ} {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂}
    {U : FramedTangleB a c} (hS : S.HasEnds u v) (hT : T.HasEnds v w) (hU : T.IsProduct S U)
    (h : U.HasEnds u w) : comp (mk S hS) (mk T hT) = mk U h :=
  ((isComp_iff _ _ _).1
    ⟨_, _, _, _, _, _, S, T, U, isClassOf_mk S hS, isClassOf_mk T hT, isClassOf_mk U h, hU⟩).symm

/-! ### The unit laws -/

/-- The class of the vertical strands on `u` is a left unit of the composition of classes. -/
theorem strands_comp (f : FramedHom u v) : comp (strands u) f = f := by
  obtain ⟨a, c, T, hT, rfl⟩ := exists_isClassOf f
  obtain ⟨S, P, iS, hP, iP⟩ := T.exists_isotopic_isProduct_strands
  obtain rfl : T.botWord = u := hT.1
  have hS := iS.freeEndIsotopic.hasEnds hT
  have hPe := hP.hasEnds (FramedTangleB.strands_hasEnds _) hS
  rw [mk_eq_mk_of_freeEndIsotopic hT hS iS.freeEndIsotopic, strands_eq_mk,
    comp_mk (FramedTangleB.strands_hasEnds _) hS hP hPe]
  exact mk_eq_mk_of_freeEndIsotopic hPe hS iP.freeEndIsotopic

/-- The class of the vertical strands on `v` is a right unit of the composition of classes. -/
theorem comp_strands (f : FramedHom u v) : comp f (strands v) = f := by
  obtain ⟨a, c, T, hT, rfl⟩ := exists_isClassOf f
  obtain ⟨S, P, iS, hP, iP⟩ := T.exists_isotopic_strands_isProduct
  obtain rfl : T.topWord = v := hT.2
  have hS := iS.freeEndIsotopic.hasEnds hT
  have hPe := hP.hasEnds hS (FramedTangleB.strands_hasEnds _)
  rw [mk_eq_mk_of_freeEndIsotopic hT hS iS.freeEndIsotopic, strands_eq_mk,
    comp_mk hS (FramedTangleB.strands_hasEnds _) hP hPe]
  exact mk_eq_mk_of_freeEndIsotopic hPe hS iP.freeEndIsotopic

/-! ### Associativity and interchange -/

/-- The composition of classes of framed tangles is associative. -/
theorem comp_assoc (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom w z) :
    comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨a₃, c₃, T₃, e₃, rfl⟩ := exists_isClassOf f
  obtain ⟨a₂, c₂, T₂, e₂, rfl⟩ := exists_isClassOf g
  obtain ⟨a₁, c₁, T₁, e₁, rfl⟩ := exists_isClassOf h
  obtain ⟨S₁, S₂, S₃, m, n, m', n', k, l, U₁₂, U₂₃, U, i₁, i₂, i₃, h₁₂, h₂₃, hL, hR⟩ :=
    FramedTangleB.exists_isotopic_isProduct_isProduct (e₁.1.trans e₂.2.symm)
      (e₂.1.trans e₃.2.symm)
  have d₁ := i₁.freeEndIsotopic.hasEnds e₁
  have d₂ := i₂.freeEndIsotopic.hasEnds e₂
  have d₃ := i₃.freeEndIsotopic.hasEnds e₃
  have d₁₂ := h₁₂.hasEnds d₂ d₁
  have d₂₃ := h₂₃.hasEnds d₃ d₂
  have dU := hL.hasEnds d₃ d₁₂
  rw [mk_eq_mk_of_freeEndIsotopic e₁ d₁ i₁.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic e₂ d₂ i₂.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic e₃ d₃ i₃.freeEndIsotopic, comp_mk d₃ d₂ h₂₃ d₂₃,
    comp_mk d₂ d₁ h₁₂ d₁₂, comp_mk d₂₃ d₁ hR dU, comp_mk d₃ d₁₂ hL dU]

/-- The interchange law: the tensor product of two composites of classes of framed tangles is
the composite of the tensor products. -/
theorem tensor_comp {x y : List Bool} (f : FramedHom u v) (f' : FramedHom v w)
    (g : FramedHom x y) (g' : FramedHom y z) :
    tensor (comp f f') (comp g g') = comp (tensor f g) (tensor f' g') := by
  obtain ⟨_, _, S, eS, rfl⟩ := exists_isClassOf f
  obtain ⟨_, _, S', eS', rfl⟩ := exists_isClassOf f'
  obtain ⟨_, _, T, eT, rfl⟩ := exists_isClassOf g
  obtain ⟨_, _, T', eT', rfl⟩ := exists_isClassOf g'
  -- members of height one that can be stacked
  obtain ⟨R', R, _, _, A, i', i, h', h, hA⟩ :=
    FramedTangleB.exists_isotopic_isProduct_height_eq_one (T₁ := S') (T₂ := S)
      (eS'.1.trans eS.2.symm)
  obtain ⟨Q', Q, _, _, B, j', j, k', k, hB⟩ :=
    FramedTangleB.exists_isotopic_isProduct_height_eq_one (T₁ := T') (T₂ := T)
      (eT'.1.trans eT.2.symm)
  have dR := i.freeEndIsotopic.hasEnds eS
  have dR' := i'.freeEndIsotopic.hasEnds eS'
  have dQ := j.freeEndIsotopic.hasEnds eT
  have dQ' := j'.freeEndIsotopic.hasEnds eT'
  have hC := FramedTangleB.isTensor_tensor R Q (h.trans k.symm)
  have hC' := FramedTangleB.isTensor_tensor R' Q' (h'.trans k'.symm)
  have hL := FramedTangleB.isTensor_tensor A B
    (by rw [hA.1.height_eq, hB.1.height_eq, h, h', k, k'])
  have dA := hA.hasEnds dR dR'
  have dB := hB.hasEnds dQ dQ'
  have dC := hC.hasEnds dR dQ
  have dC' := hC'.hasEnds dR' dQ'
  have dL := hL.hasEnds dA dB
  rw [mk_eq_mk_of_freeEndIsotopic eS dR i.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic eS' dR' i'.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic eT dQ j.freeEndIsotopic,
    mk_eq_mk_of_freeEndIsotopic eT' dQ' j'.freeEndIsotopic, comp_mk dR dR' hA dA,
    comp_mk dQ dQ' hB dB, tensor_mk dA dB hL dL, tensor_mk dR dQ hC dC,
    tensor_mk dR' dQ' hC' dC',
    comp_mk dC dC' ((FramedTangleB.IsProduct.interchange hC' hC hA hB).2 hL) dL]

end FramedHom

end TangleB
