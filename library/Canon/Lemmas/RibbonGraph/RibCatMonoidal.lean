/-
The tensor product of the category of coloured ribbon graphs between sequences: sequences are
concatenated, and diagrams are placed side by side and joined to rows by slides (Turaev, Quantum
invariants of knots and 3-manifolds, Chapter I).
-/
import Canon.Lemmas.Export.Skein.DeformedTensor
import Canon.Lemmas.Links3.RibbonGraph.SquareClasses
import Canon.RibbonGraph.RibCat
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The tensor product of the category of sequences

The juxtaposition of the rows of two sequences is joined to the row of the concatenated sequence by
a slide. Juxtaposition between these slides satisfies the laws of a monoidal category, with
identities as associator and unitors, already for diagrams up to motions of space. The tensor
product of the category of sequences, which places isotopy classes side by side, is its image, and
so it satisfies these laws too.

## Main definitions and results

* `RibbonGraphB.RibbonCat.IsLine`: a morphism is the slide of a placed sequence between two
  families of strips.
* `RibbonGraphB.RibCat.joinHom`, `RibbonGraphB.RibCat.joinInvHom`: the slides that join two rows
  to the row of the concatenated sequence, and back.
* `RibbonGraphB.RibCat.motionMonoidal`: the monoidal category of sequences and diagrams up to
  motions of space.
* `RibbonGraphB.RibCat.toClasses`: the functor that sends a diagram to its isotopy class.
* `RibbonGraphB.RibCat.monoidalCategory`: the tensor product `RibbonGraphB.RibCat` of the
  category of sequences satisfies the laws of a monoidal category.
-/

open CategoryTheory MonoidalCategory Set
open Published3 (RibbonIsotopyCat)
open Published3.Links.SquareClasses (mk_eq_mk_iff)

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace RibbonCat

variable {k : Type w} [CommRing k]

/-- The morphism `f` is the slide of the sequence `L` from the family of strips `c` to the
family of strips `c'`. -/
def IsLine (L : List (C × Bool)) (c c' : ℕ → Block) {X Y : Boundary C}
    (f : RibbonCat.Hom k X Y) : Prop :=
  ∃ (hc : Block.IsStrip fun j : Fin L.length => c j)
    (hc' : Block.IsStrip fun j : Fin L.length => c' j) (hX : X.IsPlaced L c)
    (hY : Y.IsPlaced L c'), f = lineHom k L hc hc' hX hY

variable {L L' L₁ L₂ L₃ : List (C × Bool)} {c c' c'' c₁ c₂ c₃ d₁ d₂ : ℕ → Block}
  {X Y Z X₁ Y₁ X₂ Y₂ X₃ : Boundary C}

/-- Two slides of a sequence between the same families of strips are equal. -/
theorem IsLine.eq {f g : RibbonCat.Hom k X Y} (hf : IsLine L c c' f) (hg : IsLine L c c' g) :
    f = g := by
  obtain ⟨_, _, _, _, rfl⟩ := hf
  obtain ⟨_, _, _, _, rfl⟩ := hg
  rfl

/-- The composite of two slides of a sequence is a slide. -/
theorem IsLine.stack {f : RibbonCat.Hom k X Y} {g : RibbonCat.Hom k Y Z}
    (hf : IsLine L c c' f) (hg : IsLine L c' c'' g) : IsLine L c c'' (stackHom k f g) := by
  obtain ⟨hc, hc', hX, hY, rfl⟩ := hf
  obtain ⟨_, hc'', _, hZ, rfl⟩ := hg
  exact ⟨hc, hc'', hX, hZ, stackHom_lineHom hc hc' hc'' hX hY hZ⟩

/-- The juxtaposition of the slides of two sequences is a slide of the concatenated
sequence. -/
theorem IsLine.tensor {f : RibbonCat.Hom k X₁ Y₁} {g : RibbonCat.Hom k X₂ Y₂}
    (hf : IsLine L₁ c₁ d₁ f) (hg : IsLine L₂ c₂ d₂ g) :
    IsLine (L₁ ++ L₂) (Block.join L₁.length c₁ c₂) (Block.join L₁.length d₁ d₂)
      (tensorHom k f g) := by
  obtain ⟨hc₁, hd₁, hX₁, hY₁, rfl⟩ := hf
  obtain ⟨hc₂, hd₂, hX₂, hY₂, rfl⟩ := hg
  exact ⟨_, _, _, _, tensorHom_lineHom hc₁ hd₁ hc₂ hd₂ hX₁ hY₁ hX₂ hY₂⟩

/-- The identity of a placed sequence is the slide from its family of strips to itself. -/
theorem isLine_idHom (hc : Block.IsStrip fun j : Fin L.length => c j) (hX : X.IsPlaced L c) :
    IsLine L c c (idHom k X) :=
  ⟨hc, hc, hX, hX, (lineHom_self hc hX).symm⟩

/-- A slide of a sequence is a slide of every equal sequence. -/
theorem IsLine.cast {f : RibbonCat.Hom k X Y} (h : L = L') (hf : IsLine L c c' f) :
    IsLine L' c c' f :=
  h ▸ hf

/-- A slide of a sequence to a family of strips is a slide to every family with the same strips
at the places of the sequence. -/
theorem IsLine.congr_right {f : RibbonCat.Hom k X Y} (hf : IsLine L c c' f)
    (h : ∀ j : Fin L.length, c' j = c'' j) : IsLine L c c'' f := by
  obtain ⟨hc, hc', hX, hY, rfl⟩ := hf
  have e : (fun j : Fin L.length => c' j) = fun j : Fin L.length => c'' j := funext h
  have hY' : Y.IsPlaced L c'' := hY.trans (iUnion_congr fun j => by rw [h j])
  refine ⟨hc, e ▸ hc', hX, hY', ?_⟩
  unfold lineHom
  apply slideHom_eq_of_figure
  exact iSup_congr fun j => by rw [h j]

/-- The associator of juxtaposition, at three placed sequences, is a slide of the concatenated
sequence. -/
theorem isLine_assocHom (hc₁ : Block.IsStrip fun j : Fin L₁.length => c₁ j)
    (hc₂ : Block.IsStrip fun j : Fin L₂.length => c₂ j)
    (hc₃ : Block.IsStrip fun j : Fin L₃.length => c₃ j) (hX₁ : X₁.IsPlaced L₁ c₁)
    (hX₂ : X₂.IsPlaced L₂ c₂) (hX₃ : X₃.IsPlaced L₃ c₃) :
    IsLine ((L₁ ++ L₂) ++ L₃) (Block.join (L₁ ++ L₂).length (Block.join L₁.length c₁ c₂) c₃)
      (Block.join L₁.length c₁ (Block.join L₂.length c₂ c₃)) (assocHom k X₁ X₂ X₃) := by
  have hQ : (X₁.tensor (X₂.tensor X₃)).IsPlaced ((L₁ ++ L₂) ++ L₃)
      (Block.join L₁.length c₁ (Block.join L₂.length c₂ c₃)) := by
    rw [List.append_assoc]
    exact hX₁.tensor (hX₂.tensor hX₃)
  exact ⟨Block.isStrip_join (Block.isStrip_join hc₁ hc₂ List.length_append) hc₃
      List.length_append,
    Block.isStrip_join hc₁ (Block.isStrip_join hc₂ hc₃ rfl)
      (by simp only [List.length_append, Nat.add_assoc]),
    (hX₁.tensor hX₂).tensor hX₃, hQ, assocHom_eq_lineHom hX₁ hX₂ hX₃ _ _ _ _⟩

/-- The left unitor of juxtaposition, at a placed sequence, is a slide of the sequence. -/
theorem isLine_leftUnitorHom (hc : Block.IsStrip fun j : Fin L.length => c j)
    (hX : X.IsPlaced L c) (c₀ : ℕ → Block) :
    IsLine L (Block.join 0 c₀ c) c (leftUnitorHom k X) := by
  have h₀ : Block.IsStrip fun j : Fin 0 => c₀ j := ⟨fun j => j.elim0, fun i => i.elim0⟩
  exact ⟨Block.isStrip_join h₀ hc (Nat.zero_add _).symm, hc,
    (Boundary.isPlaced_empty c₀).tensor hX, hX, leftUnitorHom_eq_lineHom hc hX c₀ _ _⟩

/-- The right unitor of juxtaposition, at a placed sequence, is a slide of the sequence. -/
theorem isLine_rightUnitorHom (hc : Block.IsStrip fun j : Fin L.length => c j)
    (hX : X.IsPlaced L c) (c₀ : ℕ → Block) :
    IsLine L (Block.join L.length c c₀) c (rightUnitorHom k X) := by
  have h₀ : Block.IsStrip fun j : Fin 0 => c₀ j := ⟨fun j => j.elim0, fun i => i.elim0⟩
  have hP : (X.tensor Boundary.empty).IsPlaced L (Block.join L.length c c₀) := by
    have h := hX.tensor (Boundary.isPlaced_empty c₀)
    rwa [List.append_nil] at h
  exact ⟨Block.isStrip_join hc h₀ rfl, hc, hP, hX, rightUnitorHom_eq_lineHom hc hX c₀ _ _⟩

end RibbonCat

namespace RibCat

open RibbonCat

variable (k : Type w) [CommRing k]

/-! ### The slides that join two rows to the row of the concatenated sequence -/

/-- The slide that joins two rows, placed side by side, to the row of the concatenated
sequence. -/
def joinHom (η η' : List (C × Bool)) :
    RibbonCat.Hom k ((row η).tensor (row η')) (row (η ++ η')) :=
  lineHom k (η ++ η')
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    (Block.isStrip_strip _) ((row_isPlaced η).tensor (row_isPlaced η')) (row_isPlaced _)

/-- The slide from the row of a concatenated sequence back to the rows of the two sequences,
placed side by side. -/
def joinInvHom (η η' : List (C × Bool)) :
    RibbonCat.Hom k (row (η ++ η')) ((row η).tensor (row η')) :=
  lineHom k (η ++ η') (Block.isStrip_strip _)
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    (row_isPlaced _) ((row_isPlaced η).tensor (row_isPlaced η'))

variable {k}

theorem isLine_joinHom (η η' : List (C × Bool)) :
    IsLine (η ++ η') (Block.join η.length (Block.strip η.length) (Block.strip η'.length))
      (Block.strip (η ++ η').length) (joinHom k η η') :=
  ⟨_, _, _, _, rfl⟩

theorem isLine_joinInvHom (η η' : List (C × Bool)) :
    IsLine (η ++ η') (Block.strip (η ++ η').length)
      (Block.join η.length (Block.strip η.length) (Block.strip η'.length)) (joinInvHom k η η') :=
  ⟨_, _, _, _, rfl⟩

/-- Joining two rows and separating them again is the identity. -/
theorem stackHom_joinHom_joinInvHom (η η' : List (C × Bool)) :
    stackHom k (joinHom k η η') (joinInvHom k η η') = idHom k _ := by
  rw [joinHom, joinInvHom, stackHom_lineHom, lineHom_self]

/-- Separating the row of a concatenated sequence and joining the two rows again is the
identity. -/
theorem stackHom_joinInvHom_joinHom (η η' : List (C × Bool)) :
    stackHom k (joinInvHom k η η') (joinHom k η η') = idHom k _ := by
  rw [joinHom, joinInvHom, stackHom_lineHom, lineHom_self]

/-- The slide that joins two rows is the morphism of every diagram of the joining ribbons. -/
theorem joinHom_eq {η η' : List (C × Bool)}
    {S : Diagram ((row η).tensor (row η')) (row (η ++ η'))} (hS : S.figure = joinFigure η η') :
    joinHom k η η' = S.toHom k :=
  lineHom_join_eq (row_isPlaced η) (row_isPlaced η') (row_isPlaced (η ++ η')) hS

/-- The identity of the row of a sequence is the slide from equal strips to equal strips. -/
theorem isLine_idHom_row (η : List (C × Bool)) :
    IsLine η (Block.strip η.length) (Block.strip η.length) (idHom k (row η)) :=
  isLine_idHom (Block.isStrip_strip _) (row_isPlaced η)

/-- The morphism between the rows of two equal sequences that the equality gives is a slide. -/
theorem isLine_eqToHom {η η' : List (C × Bool)} (h : η = η') :
    IsLine η (Block.strip η.length) (Block.strip η'.length)
      (eqToHom (congrArg (rowObj k) h) : rowObj k η ⟶ rowObj k η') := by
  subst h
  exact isLine_idHom_row η

/-- A morphism of the category of sequences that an equality of sequences gives is the
identity of its source, as an arrow. -/
theorem arrow_eqToHom {η η' : Seq k C} (h : η = η') : Arrow.mk (eqToHom h) = Arrow.mk (𝟙 η) := by
  subst h
  rfl

/-- A morphism of the category of sequences that an equality of sequences gives is the
identity of its target, as an arrow. -/
theorem arrow_eqToHom' {η η' : Seq k C} (h : η = η') :
    Arrow.mk (eqToHom h) = Arrow.mk (𝟙 η') := by
  subst h
  rfl

/-! ### The tensor product -/

/-- The slide that joins the rows of two sequences to the row of the concatenated sequence, as
an isomorphism of the category of ribbon diagrams. -/
def joinIso (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] (η η' : List (C × Bool)) :
    @Iso (RibbonCat k C) _ ((row η).tensor (row η')) (row (η ++ η')) :=
  ⟨joinHom k η η', joinInvHom k η η', stackHom_joinHom_joinInvHom η η',
    stackHom_joinInvHom_joinHom η η'⟩

/-- The slide of the empty sequence from the object without points to the row of the empty
sequence. -/
def unitHom (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : RibbonCat.Hom k (Boundary.empty : Boundary C) (row []) :=
  lineHom k [] (Block.isStrip_strip 0) (Block.isStrip_strip 0) (Boundary.isPlaced_empty _)
    (row_isPlaced [])

/-- The slide of the empty sequence from the row of the empty sequence to the object without
points. -/
def unitInvHom (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : RibbonCat.Hom k (row []) (Boundary.empty : Boundary C) :=
  lineHom k [] (Block.isStrip_strip 0) (Block.isStrip_strip 0) (row_isPlaced [])
    (Boundary.isPlaced_empty _)

theorem isLine_unitInvHom (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] :
    IsLine [] (Block.strip 0) (Block.strip 0) (unitInvHom k C) :=
  ⟨_, _, _, _, rfl⟩

/-- The object without points and the row of the empty sequence are isomorphic by the slide of
the empty sequence. -/
def unitIso (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] :
    @Iso (RibbonCat k C) _ (Boundary.empty : Boundary C) (row []) :=
  ⟨unitHom k C, unitInvHom k C, (stackHom_lineHom _ _ _ _ _ _).trans (lineHom_self _ _),
    (stackHom_lineHom _ _ _ _ _ _).trans (lineHom_self _ _)⟩

/-- The category of sequences and diagrams up to motions of space: the morphisms between two
sequences are those between their rows in the category of ribbon diagrams. -/
abbrev MotionSeq (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : Type u :=
  InducedCategory (RibbonCat k C) (rowObj k (C := C))

/-- A sequence as an object of the category of sequences and diagrams up to motions of space. -/
def MotionSeq.of (k : Type w) [CommRing k] (η : List (C × Bool)) : MotionSeq k C :=
  η

/-- Juxtaposition of morphisms between rows, between the slides that separate the row of the
concatenated source and join the rows of the targets. -/
def motionTensor {η θ η' θ' : List (C × Bool)} (a : RibbonCat.Hom k (row η) (row θ))
    (b : RibbonCat.Hom k (row η') (row θ')) : RibbonCat.Hom k (row (η ++ η')) (row (θ ++ θ')) :=
  stackHom k (joinInvHom k η η') (stackHom k (RibbonCat.tensorHom k a b) (joinHom k θ θ'))

/-- The tensor product of sequences and of diagrams up to motions of space. -/
@[instance_reducible]
def motionStruct (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : MonoidalCategoryStruct (MotionSeq k C) where
  tensorObj η η' := List.append η η'
  tensorUnit := []
  tensorHom f g := InducedCategory.homMk (motionTensor f.hom g.hom)
  whiskerLeft η _ _ g := InducedCategory.homMk (motionTensor (𝟙 (rowObj k η)) g.hom)
  whiskerRight f η := InducedCategory.homMk (motionTensor f.hom (𝟙 (rowObj k η)))
  associator η η' η'' := eqToIso (List.append_assoc η η' η'')
  leftUnitor η := eqToIso (List.nil_append η)
  rightUnitor η := eqToIso (List.append_nil η)

/-- The data that induce the laws of the tensor product up to motions of space from the
juxtaposition of ribbon diagrams: the slides that join rows, and the coherence of the tensor
product, the associator and the unitors with them. -/
def inducingData (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] :
    letI := RibbonCat.monoidalCategory k C
    letI := motionStruct k C
    Monoidal.InducingFunctorData (inducedFunctor (rowObj k (C := C))) :=
  letI := RibbonCat.monoidalCategory k C
  letI := motionStruct k C
  { μIso := fun η η' => joinIso k C η η'
    whiskerLeft_eq := fun _ _ _ _ => rfl
    whiskerRight_eq := fun _ _ => rfl
    tensorHom_eq := fun _ _ => rfl
    εIso := unitIso k C
    associator_eq := fun η η' η'' : List (C × Bool) => by
      have hL : (inducedFunctor (rowObj k (C := C))).map
          (α_ (MotionSeq.of k η) (MotionSeq.of k η') (MotionSeq.of k η'')).hom =
            eqToHom (congrArg (rowObj k) (List.append_assoc η η' η'')) :=
        eqToHom_map (inducedFunctor (rowObj k (C := C))) (List.append_assoc η η' η'')
      refine hL.trans ?_
      exact IsLine.eq (isLine_eqToHom (List.append_assoc η η' η''))
        (((isLine_joinInvHom (η ++ η') η'').stack
          ((isLine_joinInvHom η η').tensor (isLine_idHom_row η''))).stack
          ((isLine_assocHom (Block.isStrip_strip _) (Block.isStrip_strip _)
            (Block.isStrip_strip _) (row_isPlaced η) (row_isPlaced η') (row_isPlaced η'')).stack
            ((((isLine_idHom_row η).tensor (isLine_joinHom η' η'')).stack
              (isLine_joinHom η (η' ++ η''))).cast (List.append_assoc η η' η'').symm)))
    leftUnitor_eq := fun η : List (C × Bool) => by
      have hL : (inducedFunctor (rowObj k (C := C))).map (λ_ (MotionSeq.of k η)).hom =
          eqToHom (congrArg (rowObj k) (List.nil_append η)) :=
        eqToHom_map (inducedFunctor (rowObj k (C := C))) (List.nil_append η)
      refine hL.trans ?_
      exact IsLine.eq (isLine_eqToHom (List.nil_append η))
        (((isLine_joinInvHom [] η).stack
          ((isLine_unitInvHom k C).tensor (isLine_idHom_row η))).stack
          ((isLine_leftUnitorHom (Block.isStrip_strip _) (row_isPlaced η)
            (Block.strip 0)).cast (List.nil_append η).symm))
    rightUnitor_eq := fun η : List (C × Bool) => by
      have hL : (inducedFunctor (rowObj k (C := C))).map (ρ_ (MotionSeq.of k η)).hom =
          eqToHom (congrArg (rowObj k) (List.append_nil η)) :=
        eqToHom_map (inducedFunctor (rowObj k (C := C))) (List.append_nil η)
      refine hL.trans ?_
      exact IsLine.eq (isLine_eqToHom (List.append_nil η))
        (((isLine_joinInvHom η []).stack
          ((isLine_idHom_row η).tensor (isLine_unitInvHom k C))).stack
          ((isLine_rightUnitorHom (Block.isStrip_strip _) (row_isPlaced η)
            (Block.strip 0)).cast (List.append_nil η).symm)) }

/-- The monoidal category of sequences and diagrams up to motions of space. -/
@[instance_reducible]
def motionMonoidal (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] : MonoidalCategory (MotionSeq k C) :=
  letI := RibbonCat.monoidalCategory k C
  letI := motionStruct k C
  Monoidal.induced (inducedFunctor (rowObj k (C := C))) (inducingData k C)

/-! ### Isotopy classes -/

/-- The isotopy class of a class of diagrams up to motions of space. -/
def classMap (A B : Boundary C) : Quot (Diagram.Isomorphic (A := A) (B := B)) →
    (RibbonIsotopyCat.of A.toSurface ⟶ RibbonIsotopyCat.of B.toSurface) :=
  Quot.lift (fun F => RibbonIsotopyCat.mk F.toSurface) fun _ _ => ComplementaryLemmas.mk_eq_mk

/-- The linear combination of isotopy classes of a linear combination of diagrams. -/
def toClassesMap (k : Type w) [CommRing k] (A B : Boundary C) : RibbonCat.Hom k A B →ₗ[k]
    (Free.of k (RibbonIsotopyCat.of A.toSurface) ⟶ Free.of k (RibbonIsotopyCat.of B.toSurface)) :=
  Finsupp.lmapDomain k k (classMap A B)

/-- A diagram gives its isotopy class. -/
theorem toClassesMap_toHom {A B : Boundary C} (F : Diagram A B) :
    toClassesMap k A B (F.toHom k) = (Free.embedding k _).map (RibbonIsotopyCat.mk F.toSurface) :=
  Finsupp.mapDomain_single

/-- The isotopy classes of a composite are those of the composite of the isotopy classes. -/
theorem toClassesMap_stackHom {A B D : Boundary C} (f : RibbonCat.Hom k A B)
    (g : RibbonCat.Hom k B D) :
    toClassesMap k A D (stackHom k f g) = toClassesMap k A B f ≫ toClassesMap k B D g := by
  induction f using RibbonCat.hom_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply, Limits.zero_comp]
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, hf, hf']
  | smul x F =>
    induction g using RibbonCat.hom_induction with
    | zero => simp only [map_zero, Limits.comp_zero]
    | add g g' hg hg' => simp only [map_add, Preadditive.comp_add, hg, hg']
    | smul y G =>
      obtain ⟨H, hH⟩ := F.exists_isStack G
      simp only [map_smul, LinearMap.smul_apply, Linear.smul_comp, Linear.comp_smul]
      rw [stackHom_toHom k hH, toClassesMap_toHom, toClassesMap_toHom, toClassesMap_toHom,
        ← ComplementaryLemmas.mk_comp_mk hH, Functor.map_comp]
      rfl

/-- The functor that sends a diagram to its isotopy class. -/
def toClasses (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : RibbonCat k C ⥤ Free k (RibbonIsotopyCat openSquareOpens C) where
  obj A := Free.of k (.of (show Boundary C from A).toSurface)
  map {A B} f := toClassesMap k A B f
  map_id A := by
    obtain ⟨E, hE⟩ := Boundary.exists_isVertical (A := A)
    exact (congrArg (toClassesMap k A A) (idHom_eq k hE)).trans ((toClassesMap_toHom E).trans
      ((congrArg (Free.embedding k _).map (ComplementaryLemmas.mk_eq_id hE)).trans
        ((Free.embedding k _).map_id _)))
  map_comp {A B D} f g := by
    exact toClassesMap_stackHom f g

/-- Every linear combination of isotopy classes comes from one of diagrams. -/
theorem toClassesMap_surjective (A B : Boundary C) :
    Function.Surjective (toClassesMap k A B) :=
  Finsupp.mapDomain_surjective fun x =>
    (ComplementaryLemmas.exists_mk_toSurface_eq x).elim fun F hF => ⟨Quot.mk _ F, hF⟩

/-- Only one isotopy class shows two isotopy classes side by side. -/
theorem IsSideBySide.unique {η θ η' θ' : List (C × Bool)} {x : rowEnds η ⟶ rowEnds θ}
    {y : rowEnds η' ⟶ rowEnds θ'} {z z' : rowEnds (η ++ η') ⟶ rowEnds (θ ++ θ')}
    (h : IsSideBySide x y z) (h' : IsSideBySide x y z') : z = z' := by
  obtain ⟨F, G, J, S, S', rfl, rfl, hJ, hS, hS', h⟩ := h
  obtain ⟨F₁, G₁, J₁, S₁, S₁', hF, hG, hJ₁, hS₁, hS₁', h'⟩ := h'
  have eJ := mk_eq_mk_iff.2 (Export.isDeformableTo_of_isTensor (mk_eq_mk_iff.1 hF)
    (mk_eq_mk_iff.1 hG) hJ₁ hJ)
  have eS := mk_eq_mk_iff.2 (Diagram.isDeformableTo_of_figure_eq (hS₁.trans hS.symm))
  have eS' := mk_eq_mk_iff.2 (Diagram.isDeformableTo_of_figure_eq (hS₁'.trans hS'.symm))
  have := ComplementaryLemmas.isIso_mk_join (row_isPlaced η) (row_isPlaced η') (row_isPlaced (η ++ η')) hS
  rw [eJ, eS, eS', ← h] at h'
  exact ((cancel_epi _).1 h').symm

/-- The tensor product of two isotopy classes is the class that shows them side by side. -/
theorem IsSideBySide.sideBySide_eq {η θ η' θ' : List (C × Bool)} {x : rowEnds η ⟶ rowEnds θ}
    {y : rowEnds η' ⟶ rowEnds θ'} {z : rowEnds (η ++ η') ⟶ rowEnds (θ ++ θ')}
    (h : IsSideBySide x y z) : sideBySide k x y = (Free.embedding k _).map z :=
  congrArg (Free.embedding k _).map ((exists_isSideBySide x y).choose_spec.unique h)

/-- The tensor product of the classes of two diagrams is the class of their juxtaposition between
the slides. -/
theorem map_sideBySide {η θ η' θ' : List (C × Bool)} (F : Diagram (row η) (row θ))
    (G : Diagram (row η') (row θ')) :
    sideBySide k (RibbonIsotopyCat.mk F.toSurface) (RibbonIsotopyCat.mk G.toSurface) =
      toClassesMap k _ _ (motionTensor (F.toHom k) (G.toHom k)) := by
  obtain ⟨J, hJ⟩ := F.exists_isTensor G
  obtain ⟨S, hS⟩ := ComplementaryLemmas.exists_join (row_isPlaced η) (row_isPlaced η')
    (row_isPlaced (η ++ η'))
  obtain ⟨S', hS'⟩ := ComplementaryLemmas.exists_join (row_isPlaced θ) (row_isPlaced θ')
    (row_isPlaced (θ ++ θ'))
  obtain ⟨R, hR⟩ := exists_diagram_slide
    (A := fun j : Fin (η ++ η').length => Boundary.centre ((η ++ η').get j))
    (Block.isStrip_strip _)
    (Block.isStrip_join (Block.isStrip_strip _) (Block.isStrip_strip _) List.length_append)
    (row_isPlaced (η ++ η')) ((row_isPlaced η).tensor (row_isPlaced η'))
  have eR : joinInvHom k η η' = R.toHom k := by
    unfold joinInvHom lineHom
    exact slideHom_eq k _ _ _ _ hR
  have eR' : joinInvHom ℤ η η' = R.toHom ℤ := by
    unfold joinInvHom lineHom
    exact slideHom_eq ℤ _ _ _ _ hR
  have hSR : RibbonIsotopyCat.mk S.toSurface ≫ RibbonIsotopyCat.mk R.toSurface = 𝟙 _ :=
    ComplementaryLemmas.mk_comp_mk_eq_id (by
      rw [← joinHom_eq (k := ℤ) hS, ← eR', stackHom_joinHom_joinInvHom])
  rw [IsSideBySide.sideBySide_eq ⟨F, G, J, S, S', rfl, rfl, hJ, hS, hS', by
    rw [← Category.assoc, hSR, Category.id_comp]⟩, motionTensor, toClassesMap_stackHom,
    toClassesMap_stackHom, tensorHom_toHom k hJ, joinHom_eq hS', eR, toClassesMap_toHom,
    toClassesMap_toHom, toClassesMap_toHom, Functor.map_comp, Functor.map_comp]
  rfl

/-- The tensor product of two isotopy classes, each with the coefficient `1`. -/
theorem tensorHom_map {η θ η' θ' : List (C × Bool)} (x : rowEnds η ⟶ rowEnds θ)
    (y : rowEnds η' ⟶ rowEnds θ') :
    RibCat.tensorHom k ((Free.embedding k _).map x) ((Free.embedding k _).map y) =
      sideBySide k x y := by
  refine (LinearMap.congr_fun (Finsupp.linearCombination_single k (1 : k) x) _).trans ?_
  rw [one_smul]
  exact (Finsupp.linearCombination_single k (1 : k) y).trans (one_smul k _)

/-- The tensor product of the isotopy classes of two morphisms of diagrams is that of their
juxtaposition between the slides. -/
theorem tensorHom_toClassesMap {η θ η' θ' : List (C × Bool)} (a : RibbonCat.Hom k (row η) (row θ))
    (b : RibbonCat.Hom k (row η') (row θ')) :
    RibCat.tensorHom k (toClassesMap k _ _ a) (toClassesMap k _ _ b) =
      toClassesMap k _ _ (motionTensor a b) := by
  induction a using RibbonCat.hom_induction with
  | zero => simp only [motionTensor, map_zero, LinearMap.zero_apply]
  | add a a' ha ha' =>
    simp only [motionTensor, map_add, LinearMap.add_apply] at ha ha' ⊢
    rw [ha, ha']
  | smul x F =>
    induction b using RibbonCat.hom_induction with
    | zero => simp only [motionTensor, map_zero, LinearMap.zero_apply]
    | add b b' hb hb' =>
      simp only [motionTensor, map_add, LinearMap.add_apply] at hb hb' ⊢
      rw [hb, hb']
    | smul y G =>
      have h := map_sideBySide (k := k) F G
      simp only [motionTensor, map_smul, LinearMap.smul_apply] at h ⊢
      rw [← h, toClassesMap_toHom, toClassesMap_toHom]
      exact congrArg (fun t => y • x • t) (tensorHom_map _ _)

/-- The functor from the category of sequences and diagrams up to motions of space that sends a
diagram to its isotopy class. -/
def seqClasses (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : MotionSeq k C ⥤ Seq k C where
  obj η := η
  map f := InducedCategory.homMk (toClassesMap k _ _ f.hom)
  map_id η := InducedCategory.hom_ext ((toClasses k C).map_id (rowObj k η))
  map_comp f g := InducedCategory.hom_ext ((toClasses k C).map_comp f.hom g.hom)

/-- Every morphism of the category of sequences comes from one up to motions of space. -/
theorem seqClasses_surjective {η θ : MotionSeq k C}
    (f : (seqClasses k C).obj η ⟶ (seqClasses k C).obj θ) :
    ∃ a : η ⟶ θ, (seqClasses k C).map a = f := by
  obtain ⟨a, ha⟩ := toClassesMap_surjective _ _ f.hom
  exact ⟨InducedCategory.homMk a, InducedCategory.hom_ext ha⟩

/-- Sending diagrams to their isotopy classes respects the tensor products. -/
theorem seqClasses_tensorHom {η θ η' θ' : MotionSeq k C} (f : η ⟶ θ) (g : η' ⟶ θ') :
    (RibCat k C).tensorHom ((seqClasses k C).map f) ((seqClasses k C).map g) =
      (seqClasses k C).map ((motionStruct k C).tensorHom f g) :=
  InducedCategory.hom_ext (tensorHom_toClassesMap f.hom g.hom)

/-- **The tensor product of the category of sequences is a monoidal category**: the laws of a
monoidal category hold for the tensor product `RibbonGraphB.RibCat`, since they hold for diagrams up
to motions of space. -/
@[instance_reducible]
def monoidalCategory (k : Type w) [CommRing k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] : MonoidalCategory (Seq k C) :=
  letI := RibCat k C
  letI M := motionMonoidal k C
  letI Q := seqClasses k C
  have hα (X Y Z : List (C × Bool)) : Q.map (M.associator X Y Z).hom =
      ((RibCat k C).associator (Seq.of k X) (Seq.of k Y) (Seq.of k Z)).hom :=
    eqToHom_map Q (List.append_assoc X Y Z)
  have hl (X : List (C × Bool)) : Q.map (M.leftUnitor X).hom =
      ((RibCat k C).leftUnitor (Seq.of k X)).hom := eqToHom_map Q (List.nil_append X)
  have hr (X : List (C × Bool)) : Q.map (M.rightUnitor X).hom =
      ((RibCat k C).rightUnitor (Seq.of k X)).hom := eqToHom_map Q (List.append_nil X)
  have hwl (X : MotionSeq k C) {Y Z : MotionSeq k C} (g : Y ⟶ Z) :
      (RibCat k C).tensorHom (𝟙 (Q.obj X)) (Q.map g) = Q.map (M.whiskerLeft X g) :=
    (congrArg ((RibCat k C).tensorHom · _) (Q.map_id X).symm).trans (seqClasses_tensorHom (𝟙 X) g)
  have hwr {X Y : MotionSeq k C} (f : X ⟶ Y) (Z : MotionSeq k C) :
      (RibCat k C).tensorHom (Q.map f) (𝟙 (Q.obj Z)) = Q.map (M.whiskerRight f Z) :=
    (congrArg ((RibCat k C).tensorHom _) (Q.map_id Z).symm).trans (seqClasses_tensorHom f (𝟙 Z))
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun η θ =>
      (congrArg₂ (RibCat k C).tensorHom (Q.map_id _).symm (Q.map_id _).symm).trans
        ((seqClasses_tensorHom (𝟙 (MotionSeq.of k η)) (𝟙 (MotionSeq.of k θ))).trans
          ((congrArg Q.map (M.id_tensorHom_id (MotionSeq.of k η) (MotionSeq.of k θ))).trans
            (Q.map_id _))))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      obtain ⟨f₁, rfl⟩ := seqClasses_surjective f₁
      obtain ⟨f₂, rfl⟩ := seqClasses_surjective f₂
      obtain ⟨g₁, rfl⟩ := seqClasses_surjective g₁
      obtain ⟨g₂, rfl⟩ := seqClasses_surjective g₂
      exact (congrArg₂ (· ≫ ·) (seqClasses_tensorHom f₁ f₂) (seqClasses_tensorHom g₁ g₂)).trans
        ((Q.map_comp _ _).symm.trans
          ((congrArg Q.map (M.tensorHom_comp_tensorHom f₁ f₂ g₁ g₂)).trans
            ((seqClasses_tensorHom _ _).symm.trans
              (congrArg₂ (RibCat k C).tensorHom (Q.map_comp _ _) (Q.map_comp _ _))))))
    (associator_naturality := fun f₁ f₂ f₃ => by
      obtain ⟨f₁, rfl⟩ := seqClasses_surjective f₁
      obtain ⟨f₂, rfl⟩ := seqClasses_surjective f₂
      obtain ⟨f₃, rfl⟩ := seqClasses_surjective f₃
      exact (congrArg₂ (· ≫ ·) ((congrArg ((RibCat k C).tensorHom · _)
        (seqClasses_tensorHom f₁ f₂)).trans (seqClasses_tensorHom _ f₃)) (hα _ _ _).symm).trans
        ((Q.map_comp _ _).symm.trans ((congrArg Q.map (M.associator_naturality f₁ f₂ f₃)).trans
          ((Q.map_comp _ _).trans (congrArg₂ (· ≫ ·) (hα _ _ _)
            ((seqClasses_tensorHom f₁ _).symm.trans (congrArg ((RibCat k C).tensorHom _)
              (seqClasses_tensorHom f₂ f₃).symm)))))))
    (leftUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := seqClasses_surjective f
      exact (congrArg₂ (· ≫ ·) (hwl [] f) (hl _).symm).trans
        ((Q.map_comp _ _).symm.trans ((congrArg Q.map (M.leftUnitor_naturality f)).trans
          ((Q.map_comp _ _).trans (congrArg (· ≫ _) (hl _))))))
    (rightUnitor_naturality := fun f => by
      obtain ⟨f, rfl⟩ := seqClasses_surjective f
      exact (congrArg₂ (· ≫ ·) (hwr f []) (hr _).symm).trans
        ((Q.map_comp _ _).symm.trans ((congrArg Q.map (M.rightUnitor_naturality f)).trans
          ((Q.map_comp _ _).trans (congrArg (· ≫ _) (hr _))))))
    (pentagon := fun W X Y Z =>
      (congrArg₂ (· ≫ ·) ((congrArg ((RibCat k C).tensorHom · _) (hα W X Y).symm).trans (hwr _ Z))
        (congrArg₂ (· ≫ ·) (hα _ _ _).symm
          ((congrArg ((RibCat k C).tensorHom _) (hα X Y Z).symm).trans (hwl W _)))).trans
        ((congrArg (_ ≫ ·) (Q.map_comp _ _).symm).trans ((Q.map_comp _ _).symm.trans
          ((congrArg Q.map (M.pentagon W X Y Z)).trans
            ((Q.map_comp _ _).trans (congrArg₂ (· ≫ ·) (hα _ _ _) (hα _ _ _)))))))
    (triangle := fun X Y =>
      (congrArg₂ (· ≫ ·) (hα X [] Y).symm
        ((congrArg ((RibCat k C).tensorHom _) (hl Y).symm).trans (hwl X _))).trans
        ((Q.map_comp _ _).symm.trans ((congrArg Q.map (M.triangle X Y)).trans
          ((hwr _ Y).symm.trans (congrArg ((RibCat k C).tensorHom · _) (hr X))))))

end RibCat

end RibbonGraphB

end
