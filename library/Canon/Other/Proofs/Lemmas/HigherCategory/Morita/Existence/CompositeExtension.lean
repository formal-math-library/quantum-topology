import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeAlgebraLeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularLevel
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyLeftExtension

/-!
# Composite algebras are the left extensions of algebras on the cellular maps

When bar constructions along lines have tensor stable colimits every algebra on the cellular maps
into `k` has a left extension, which is a composite algebra with composite restrictions, and every
such algebra is one. So restriction of the stably composite levels to the cellular maps is a
trivial Kan fibration.

## Main results

* `Canon.rlp_levelToCellular`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex EnMonoidalQuasicategory

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n}

variable {k : MultiSimplex n}

/-- A left extended section over all maps into `k` which is an algebra on the cellular maps is an
algebra. -/
theorem NerveSection.IsLeftExtended.isAlgebra_total
    {t : NerveSection (nerveMap (Over.forget k).op) C.diagram}
    (ht : t.IsLeftExtended (cellularOver k).ι.op)
    (halg : NerveSection.IsCellularAlgebra (k := k)
      (t.pullback (nerveMap (cellularOver k).ι.op))) :
    t.PreservesCocartesian (MultiSimplex.inert n) := by
  let P : ObjectProperty (Over k) := ⊤
  have hP : cellularOver k ≤ P := le_top
  let t' : NerveSection (nerveMap (P.ι ⋙ Over.forget k).op) C.diagram :=
    t.pullback (nerveMap P.ι.op)
  have ht' : t'.IsLeftExtended (ObjectProperty.ιOfLE hP).op := by
    refine NerveSection.isLeftExtended_of_atObject t' fun d c h ↦ ?_
    have := C.isQuasicategory c
    let Φ := commaToTotal hP d.unop
    convert ht.isColimitCylinder_slice (d := op d.unop.obj) h Φ
      (fun l ↦ isWeakEquivalence_nerve_structuredArrow_of_isEquivalence _ l) using 1
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ, e⟩ ↦ ?_
      refine (ConcreteCategory.congr_hom
        (NatTrans.congr_app (C.diagram.map_comp _ h).symm m) _).trans ?_
      let x : ComposableArrows (Fin 2 × CostructuredArrow (ObjectProperty.ιOfLE hP).op d)
          m.unop.len :=
        Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor σ.down
      have key : ∀ (y y' : ComposableArrows (Over k)ᵒᵖ m.unop.len), y = y' →
          ∀ (a : op y.right.unop.left ⟶ c) (a' : op y'.right.unop.left ⟶ c),
          HEq a a' → (C.diagram.map a).app m (t.app y) = (C.diagram.map a').app m (t.app y') := by
        rintro y _ rfl a a' h
        rw [eq_of_heq h]
      refine key (x ⋙ NerveSection.commaProj _ d ⋙ P.ι.op)
        (x ⋙ (𝟭 (Fin 2)).prod Φ ⋙ NerveSection.commaSlice _ _ ⋙ Over.forget _)
        (congrArg (x ⋙ ·) ?_) _ _ ?_
      · rw [NerveSection.commaSlice_comp_forget]
        refine CategoryTheory.Functor.hext (fun p ↦ ?_) ?_
        · obtain ⟨i, X⟩ := p
          match i with
          | 0 => rfl
          | 1 => rfl
        · rintro ⟨i, X⟩ ⟨l, Y⟩ ⟨u', f⟩
          match i, l with
          | 0, 0 => rfl
          | 0, 1 => rfl
          | 1, 0 => exact absurd (leOfHom u' : (1 : Fin 2) ≤ 0) (by decide)
          | 1, 1 => rfl
      · show HEq ((P.ι ⋙ Over.forget k).op.map ((NerveSection.commaToConst _ d).app x.right) ≫ h)
          ((Over.forget k).op.map ((NerveSection.commaSlice _ _).obj
            (((𝟭 (Fin 2)).prod Φ).obj x.right)).hom ≫ h)
        generalize x.right = p
        obtain ⟨i, X⟩ := p
        match i with
        | 0 => rfl
        | 1 => rfl
    · exact congrArg _ (eq_of_heq (NerveSection.app_congr_heq t (ComposableArrows.ext₀ rfl)))
  exact fun e _ he ↦ ht'.isAlgebra hP (fun _ _ _ ↦ trivial) halg
    (e ⋙ (ObjectProperty.lift P (𝟭 (Over k)) fun _ ↦ trivial).op)
    (isStronglyCocartesian_ι_forget_op _ _ _) he

/-- A stably composite section is composite. -/
theorem NerveSection.IsStablyComposite.isCompositeAlgebra {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {s : NerveSection (nerveMap (Over.forget k).op) F} (hs : s.IsStablyComposite) :
    IsCompositeAlgebra s := by
  have e : s.pullback (nerveMap (Over.map (𝟙 k)).op) = s :=
    NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s
      (show (x ⋙ (Over.map (𝟙 k)).op : ComposableArrows _ _) = x by rw [Over.mapId_eq]; rfl)))
  exact e ▸ hs.2 (𝟙 k)

/-- An algebra on the cellular maps has a left extension to all maps. -/
theorem NerveSection.exists_leftExtension_cellular
    (hline : C.HasLineBarColimits)
    {t₀ : NerveSection (nerveMap (cellularForget k)) C.diagram}
    (halg : t₀.PreservesCocartesian (MultiSimplex.inert n)) :
    ∃ t : NerveSection (nerveMap (Over.forget k).op) C.diagram,
      t.IsLeftExtended (cellularOver k).ι.op ∧ ∀ {m} (x : (nerve (CellularOver k)ᵒᵖ).obj m),
        HEq (t.app ((nerveMap (cellularOver k).ι.op).app m x)) (t₀.app x) := by
  refine NerveSection.exists_leftExtension_of_colimits C.isQuasicategory
    (G := (Over.forget k).op) (cellularOver k).ι.op (fun x y h ↦ by
      obtain ⟨⟨x, _⟩⟩ := x
      obtain ⟨⟨y, _⟩⟩ := y
      obtain rfl : x = y := congrArg (fun z ↦ z.unop) h
      rfl) t₀ fun d _ ↦ ?_
  obtain ⟨K, z, hK₀, hK₁, -, hK⟩ := t₀.exists_commaCylinder halg (d := d)
    fun _ ↦ NerveSection.hasStableBar hline halg _
  exact ⟨z, SSet.Homotopy.ofCylinder K hK₀ hK₁, fun c h ↦ hK h.unop⟩

variable (hline : C.HasLineBarColimits)

include hline

/-- A left extended algebra on the cellular maps is stably composite. -/
theorem NerveSection.IsLeftExtended.isStablyComposite
    {t : NerveSection (nerveMap (Over.forget k).op) C.diagram}
    (ht : t.IsLeftExtended (cellularOver k).ι.op)
    (halg : NerveSection.IsCellularAlgebra (k := k)
      (t.pullback (nerveMap (cellularOver k).ι.op))) : t.IsStablyComposite :=
  ⟨ht.isAlgebra_total halg, fun _ h ↦ (ht.isCompositeAlgebra C.isQuasicategory).pullback
    hline.hasStableLineColimits (fun _ hs ξ hξ ↦
      hs.isTensorStable_activeCylinder ξ hξ) (ht.isAlgebra_total halg) h⟩

/-- Stably composite levels are the left extensions of the levels of cellular algebras. -/
theorem leftExtensionData_level (b : SimplexCategory) :
    NerveSection.LeftExtensionData (G := (Over.forget k).op) (cellularOver k).ι.op
      (IsStablyCompositeLevel (F := C.diagram) (k := k) (b := b))
      (NerveSection.AtVertices NerveSection.IsCellularAlgebra b
        (p := nerveMap (cellularForget k))) where
  restrict _ hs := hs.cellular
  leftExtended _ hs l :=
    (hs l).isCompositeAlgebra.isLeftExtended hline.hasStableLineColimits (hs l).1
  of_leftExtended _ hs₀ hs l := (hs l).isStablyComposite hline (hs₀ l)
  exists_extension _ hs₀ l := NerveSection.exists_leftExtension_cellular hline (hs₀ l)

/-- Restriction of stably composite levels to the cellular maps is a trivial Kan fibration. -/
theorem rlp_levelToCellular (b : SimplexCategoryᵒᵖ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((levelToCellular C.diagram k).app b) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨q⟩
  refine ⟨fun {f v} sq ↦ ?_⟩
  have : SSet.KanComplex (NerveSection.familySpace
      (nerveMap (cellularOver k).ι.op ▷ SSet.stdSimplex.obj b.unop ≫
        fst _ _ ≫ nerveMap (Over.forget k).op) C.diagram
      (NerveSection.AtVertices NerveSection.IsCellularAlgebra b.unop
        (p := nerveMap (cellularForget k)))) :=
    kanComplex_cellularLevels C.isQuasicategory k b
  have := (cellularOver k).fullyFaithfulι.op.full
  have := (cellularOver k).fullyFaithfulι.op.faithful
  obtain ⟨g, hg₁, hg₂⟩ := NerveSection.exists_lift_familyMap_leftExtended
    (G := (Over.forget k).op) (j := (cellularOver k).ι.op) (L := SSet.stdSimplex.obj b.unop)
    (leftExtensionData_level hline b.unop) (fun x y h ↦ by
      obtain ⟨⟨x, _⟩⟩ := x
      obtain ⟨⟨y, _⟩⟩ := y
      obtain rfl : x = y := congrArg (fun z ↦ z.unop) h
      rfl) C.isQuasicategory (q := ⦋q⦌) f v sq.w
  exact ⟨⟨{ l := g, fac_left := hg₁, fac_right := hg₂ }⟩⟩

end Canon
