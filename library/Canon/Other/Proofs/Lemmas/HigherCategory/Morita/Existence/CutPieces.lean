import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularCut
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceReflection

/-!
# Extending sections from the pieces of the cellular maps

A section of a monoidal quasicategory on the chains of cellular maps times parameters lying in one
piece of the cut at a vertex, or over a subcomplex of the parameters, extends to all chains. When it
carries to equivalences the inert arrows with constant parameter and the arrows of parameters of a
given class, so does the extension: units do, and in a monoidal quasicategory an edge is an
equivalence if its images in both pieces are.

## Main results

* `Canon.EnMonoidalQuasicategory.exists_extension_cutPieces`
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

open NerveReflection (IsReflection)
open NerveSection (arrowValue)
open MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} {Q : Type} [SmallCategory Q] (i : Fin n)
  (m : Fin ((k i).len + 1))

/-- The chains of cellular maps lying in one piece of the cut. -/
def cutPieces : (nerve (CellularOver k)ᵒᵖ).Subcomplex where
  obj l := {x | (∀ j, ValuesIn i (Set.Iic m) ((x : ComposableArrows _ l.unop.len).obj j).unop) ∨
    ∀ j, ValuesIn i (Set.Ici m) ((x : ComposableArrows _ l.unop.len).obj j).unop}
  map _ _ hx := hx.imp (fun h _ ↦ h _) fun h _ ↦ h _

/-- A cellular map in a piece is followed in a chain only by maps in it. -/
theorem mem_cutPieces_of_left {l : ℕ} {x : ComposableArrows (CellularOver k)ᵒᵖ l}
    (h : ValuesIn i (Set.Iic m) x.left.unop ∨ ValuesIn i (Set.Ici m) x.left.unop) :
    x ∈ (cutPieces i m).obj (op ⦋l⦌) :=
  h.imp (fun h j ↦ h.of_hom (x.map (homOfLE (Fin.zero_le j))).unop)
    fun h j ↦ h.of_hom (x.map (homOfLE (Fin.zero_le j))).unop

variable (Q) in
/-- The chains in a piece and those over a subcomplex of the parameters. -/
def cutDomain (K : (nerve Q).Subcomplex) : (nerve ((CellularOver k)ᵒᵖ × Q)).Subcomplex :=
  (cutPieces i m).preimage (nerveMap (CategoryTheory.Prod.fst _ _)) ⊔
    K.preimage (nerveMap (CategoryTheory.Prod.snd _ _))

/-- An arrow over an inert map with constant parameter, or over an identity with a parameter
arrow of the given class. -/
def IsInertOrVertical (V : MorphismProperty Q) {y z : (CellularOver k)ᵒᵖ × Q} (f : y ⟶ z) : Prop :=
  (IsInert f.1.unop.hom.left ∧ ∃ e, f.2 = eqToHom e) ∨ ((∃ e, f.1 = eqToHom e) ∧ V f.2)

variable {i m} {K : (nerve Q).Subcomplex}
  (hQ : ∀ {a b : Q} (e : a ≅ b), ∃ h : a = b, e.hom = eqToHom h)

/-- The chains in the domain do not see the omission of reflections. -/
theorem isDeletionInvariant_cutDomain
    (hQ : ∀ {a b : Q} (e : a ≅ b), ∃ h : a = b, e.hom = eqToHom h) :
    IsReflectiveCut.IsDeletionInvariant (cutBefore i m) (cutAfter i m) (cutDomain Q i m K) := by
  intro l x j P _ hP hj hη hδ
  let z : ComposableArrows ((CellularOver k)ᵒᵖ × Q) (l + 1) := x
  rcases hδ with hδ | hδ
  · refine Or.inl (mem_cutPieces_of_left (x := z ⋙ CategoryTheory.Prod.fst _ _) i m ?_)
    have e : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _
      (Fin.lt_def.2 (by simp))
    rcases hδ with h | h <;> [left; right] <;>
    · have := h 0
      exact (congrArg (fun a ↦ ValuesIn i _ (z.obj a).1.unop) e).mp this
  · have hstep : NerveChain.step (z ⋙ CategoryTheory.Prod.snd _ _) j =
        Arrow.mk (𝟙 ((z.obj j.castSucc).2)) := by
      obtain ⟨J, hJ, rfl⟩ : ∃ J : Set (Fin ((k i).len + 1)), J.OrdConnected ∧
          P = cutPart i J := by
        rcases hP with rfl | rfl | rfl
        exacts [⟨_, Set.ordConnected_Iic, rfl⟩, ⟨_, Set.ordConnected_Ici, rfl⟩,
          ⟨_, Set.ordConnected_Iic.inter Set.ordConnected_Ici, cutMid_eq i m⟩]
      obtain ⟨L, η, hη', -, hη₂⟩ := exists_cutPart_reflection_fst (y := z.obj j.castSucc) hJ hη.1
        (z.map (homOfLE (Fin.castSucc_le_succ j))).1
      have e := (isCut_cellular i m hQ).reflection_unique hη (hη' _)
      exact congrArg (fun a : Arrow ((CellularOver k)ᵒᵖ × Q) ↦ Arrow.mk a.hom.2) e
    refine Or.inr ?_
    have hK := K.map (SimplexCategory.σ j).op hδ
    have e : (nerve Q).σ j ((nerve Q).δ j.succ
        (show (nerve Q) _⦋l + 1⦌ from z ⋙ CategoryTheory.Prod.snd _ _)) =
          (nerveMap (CategoryTheory.Prod.snd _ _)).app _ x :=
      NerveChain.σ_δ_of_step _ j hstep
    exact (congrArg (· ∈ K.obj (op ⦋l + 1⦌)) e).mp hK

variable (C : EnMonoidalQuasicategory.{u} n)

/-- An edge in the value at a multi-simplex is an equivalence if its images in two pieces covering
its cells are. -/
theorem EnMonoidalQuasicategory.isEquivalenceEdge_of_cells (l : MultiSimplex n)
    {w : (C.diagram.obj (op l)) _⦋1⦌}
    (h : ∀ c : Cell l, SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((C.diagram.map (cellMap c).op).app _ w))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' w) := by
  have := C.isQuasicategory (op l)
  have : SSet.Quasicategory (∏ᶜ fun _ : Cell l ↦ C.underlying) :=
    @SSet.quasicategory_pi _ _ _ fun _ ↦ C.isQuasicategory _
  refine (C.segal l).isEquivalenceEdge_of_app _ (SSet.isEquivalenceEdge_pi _ fun c ↦ ?_)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (h c)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (Pi.lift_π (fun c : Cell l ↦ C.diagram.map (cellMap c).op) c) _) w).symm

include hQ in
/-- A section on the pieces and over a subcomplex of the parameters extends, keeping inert and
vertical arrows going to equivalences. -/
theorem EnMonoidalQuasicategory.exists_extension_cutPieces (V : MorphismProperty Q)
    (s : NerveSection ((cutDomain Q i m K).ι ≫ nerveMap (cutBase k Q)) C.diagram)
    (hs : ∀ {y z : (CellularOver k)ᵒᵖ × Q} (f : y ⟶ z), IsInertOrVertical V f →
      ∀ h : ComposableArrows.mk₁ f ∈ (cutDomain Q i m K).obj (op ⦋1⦌),
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨_, h⟩))) :
    ∃ t : NerveSection (nerveMap (cutBase k Q)) C.diagram,
      (∀ {l : SimplexCategoryᵒᵖ} (x : (cutDomain Q i m K : SSet).obj l),
        t.app x.1 = s.app x) ∧
      ∀ {y z : (CellularOver k)ᵒᵖ × Q} (f : y ⟶ z), IsInertOrVertical V f →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue f)) := by
  have hcut := isCut_cellular (Q := Q) i m hQ
  have hunit : IsReflectiveCut.HasUnitEquivalences (cutBefore i m) (cutAfter i m) s := by
    rintro ⟨e, he⟩ hu
    let z : ComposableArrows ((CellularOver k)ᵒᵖ × Q) 1 := e
    obtain ⟨J, hJ, hη, hP⟩ : ∃ J : Set (Fin ((k i).len + 1)), J.OrdConnected ∧
        IsReflection (cutPart i J) z.hom ∧
          IsReflectiveCut.IsPart (cutBefore (Q := Q) i m) (cutAfter i m) (cutPart i J) := by
      rcases hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      exacts [⟨_, Set.ordConnected_Iic, h, Or.inl rfl⟩,
        ⟨_, Set.ordConnected_Ici, h, Or.inr (Or.inl rfl)⟩,
        ⟨_, Set.ordConnected_Iic.inter Set.ordConnected_Ici, (cutMid_eq i m) ▸ h,
          Or.inr (Or.inr (cutMid_eq i m).symm)⟩]
    obtain ⟨L, η, hη', hi, hη₂⟩ := exists_cutPart_reflection_fst (y := z.left) hJ hη.1 z.hom.1
    have e' := hcut.reflection_unique hη (hη' _)
    have key : ∀ (w : ComposableArrows ((CellularOver k)ᵒᵖ × Q) 1)
        (hw : w ∈ (cutDomain Q i m K).obj (op ⦋1⦌)),
        IsInertOrVertical V w.hom →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨w, hw⟩)) := fun w hw hf ↦ by
      obtain ⟨a, b, f, rfl⟩ := w.mk₁_surjective
      exact hs f hf hw
    exact key z he ((congrArg (fun a : Arrow ((CellularOver k)ᵒᵖ × Q) ↦
      IsInertOrVertical V a.hom) e').mpr (Or.inl ⟨hi, rfl, rfl⟩))
  obtain ⟨t, ht, htu⟩ := hcut.exists_extension (isDeletionInvariant_cutDomain hQ)
    (fun x hx ↦ Or.inl (mem_cutPieces_of_left i m (hx 0 le_rfl))) C.isQuasicategory
    (C.hasSegalCorners_cellular i m hQ) s hunit
  refine ⟨t, ht, ?_⟩
  have hin : ∀ {y z : (CellularOver k)ᵒᵖ × Q} (f : y ⟶ z), IsInertOrVertical V f →
      (cutBefore i m y ∨ cutAfter i m y) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue f)) := fun {y z} f hf hy ↦ by
    have hmem : ComposableArrows.mk₁ f ∈ (cutDomain Q i m K).obj (op ⦋1⦌) :=
      Or.inl (mem_cutPieces_of_left (x := ComposableArrows.mk₁ f ⋙ CategoryTheory.Prod.fst _ _)
        i m hy)
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (ht ⟨_, hmem⟩).symm
      (hs f hf hmem)
  -- through the unit into a part holding the target
  have hvia : ∀ {y L z : (CellularOver k)ᵒᵖ × Q} {P : (CellularOver k)ᵒᵖ × Q → Prop}
      (η : y ⟶ L) (g : L ⟶ z), IsReflectiveCut.IsPart (cutBefore i m) (cutAfter i m) P → ¬P y →
      IsReflection P η → IsInertOrVertical V g →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (η ≫ g))) :=
    fun {y L z P} η g hP hy hη hg ↦ by
      refine (NerveSection.isEquivalenceEdge_comp_iff_of_left C.isQuasicategory t η g ?_).1
        (hin g hg ?_)
      · exact htu (ComposableArrows.mk₁ η) (IsReflectiveCut.isUnit_of_isReflection hP hy hη)
      · rcases hP with rfl | rfl | rfl
        exacts [Or.inl hη.1, Or.inr hη.1, Or.inl hη.1.1]
  intro y z f hf
  by_cases hy : cutBefore i m y ∨ cutAfter i m y
  · exact hin f hf hy
  rw [not_or] at hy
  obtain ⟨M, hM, ⟨fM⟩⟩ := hcut.exists_hom_mid hy.1 hy.2
  have hsrc : ∀ {J : Set (Fin ((k i).len + 1))}, J.OrdConnected → cutPart i J z →
      IsReflectiveCut.IsPart (cutBefore (Q := Q) i m) (cutAfter i m) (cutPart i J) →
      ¬cutPart i J y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue f)) := fun {J} hJ hz hP hy' ↦ by
    rcases hf with ⟨hf₁, e, hf₂⟩ | ⟨⟨e, hf₁⟩, -⟩
    · obtain ⟨L, η, hη, hi, huniv⟩ := exists_cutPart_reflection_fst (y := y) hJ hz f.1
      obtain ⟨a, ha⟩ := huniv z.1.unop hz f.1
      have hfg : (withParam η y.2 : y ⟶ (L, y.2)) ≫ ((a, f.2) : (L, y.2) ⟶ z) = f :=
        Prod.ext ha (Category.id_comp _)
      rw [← hfg]
      refine hvia _ _ hP hy' (hη _) (Or.inl ⟨?_, e, hf₂⟩)
      refine IsInert.of_comp hi ?_
      exact (congrArg (fun g : z.1.unop ⟶ y.1.unop ↦ IsInert g.hom.left)
        (congrArg Quiver.Hom.unop ha)).mpr hf₁
    · refine absurd ?_ hy'
      show ValuesIn i J y.1.unop
      rw [e]
      exact hz
  by_cases hzl : cutBefore i m z
  · exact hsrc Set.ordConnected_Iic hzl (Or.inl rfl) hy.1
  by_cases hzr : cutAfter i m z
  · exact hsrc Set.ordConnected_Ici hzr (Or.inr (Or.inl rfl)) hy.2
  -- both ends outside: test on the pieces of the target
  have hpiece : ∀ {J : Set (Fin ((k i).len + 1))}, J.OrdConnected → ¬cutPart i J y →
      ¬cutPart i J z →
      IsReflectiveCut.IsPart (cutBefore (Q := Q) i m) (cutAfter i m) (cutPart i J) →
      (∃ w : (CellularOver k)ᵒᵖ × Q, cutPart i J w ∧ Nonempty (y ⟶ w)) →
      (∃ w : (CellularOver k)ᵒᵖ × Q, cutPart i J w ∧ Nonempty (z ⟶ w)) →
      ∃ (L : (CellularOver k)ᵒᵖ) (η : z.1 ⟶ L),
        (∀ q : Q, IsReflection (cutPart i J) (withParam η q)) ∧
        IsInert η.unop.hom.left ∧
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          ((C.diagram.map ((cutBase k Q).map (withParam η z.2 : z ⟶ (L, z.2)))).app _
            (t.arrowValue f))) := by
    rintro J hJ hy' hz' hP ⟨wy, hwy, ⟨gy⟩⟩ ⟨wz, hwz, ⟨gz⟩⟩
    obtain ⟨L', η', hη', hi', huniv'⟩ := exists_cutPart_reflection_fst (y := z) hJ hwz gz.1
    refine ⟨L', η', hη', hi', (NerveSection.isEquivalenceEdge_comp_iff_of_right C.isQuasicategory t
      f (withParam η' z.2 : z ⟶ (L', z.2)) ?_).2 ?_⟩
    · exact htu (ComposableArrows.mk₁ _) (IsReflectiveCut.isUnit_of_isReflection hP hz' (hη' _))
    rcases hf with ⟨hf₁, e, hf₂⟩ | ⟨⟨e, hf₁⟩, hV⟩
    · obtain ⟨L, η, hη, hi, huniv⟩ := exists_cutPart_reflection_fst (y := y) hJ hwy gy.1
      obtain ⟨a, ha⟩ := huniv L'.unop (hη' z.2).1 (f.1 ≫ η')
      have hfg : (withParam η y.2 : y ⟶ (L, y.2)) ≫ ((a, f.2) : (L, y.2) ⟶ (L', z.2)) =
          f ≫ (withParam η' z.2 : z ⟶ (L', z.2)) :=
        Prod.ext ha ((Category.id_comp _).trans (Category.comp_id _).symm)
      rw [← hfg]
      refine hvia _ _ hP hy' (hη _) (Or.inl ⟨?_, e, hf₂⟩)
      refine IsInert.of_comp hi ?_
      exact (congrArg (fun g : L'.unop ⟶ y.1.unop ↦ IsInert g.hom.left)
        (congrArg Quiver.Hom.unop ha)).mpr (hi'.comp hf₁)
    · obtain ⟨d, a⟩ := y
      obtain ⟨d', b⟩ := z
      obtain ⟨f₁, f₂⟩ := f
      obtain rfl : d = d' := e
      obtain rfl : f₁ = 𝟙 d := hf₁
      have hfg : withParam η' a ≫ ((𝟙 L', f₂) : (L', a) ⟶ (L', b)) =
          ((𝟙 d, f₂) : (d, a) ⟶ (d, b)) ≫ withParam η' b :=
        Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      rw [← hfg]
      exact hvia _ _ hP hy' (hη' _) (Or.inr ⟨⟨rfl, rfl⟩, hV⟩)
  obtain ⟨N, hN, ⟨fN⟩⟩ := hcut.exists_hom_mid hzl hzr
  obtain ⟨Ll, ηl, hl, hil, hel⟩ := hpiece Set.ordConnected_Iic hy.1 hzl (Or.inl rfl)
    ⟨M, hM.1, ⟨fM⟩⟩ ⟨N, hN.1, ⟨fN⟩⟩
  obtain ⟨Lr, ηr, hr, hir, her⟩ := hpiece Set.ordConnected_Ici hy.2 hzr (Or.inr (Or.inl rfl))
    ⟨M, hM.2, ⟨fM⟩⟩ ⟨N, hN.2, ⟨fN⟩⟩
  refine C.isEquivalenceEdge_of_cells z.1.unop.obj.left fun c ↦ ?_
  have cover : ∀ {J : Set (Fin ((k i).len + 1))} {L : (CellularOver k)ᵒᵖ} (η : z.1 ⟶ L)
      (_ : IsReflection (cutPart i J) (withParam η z.2 : z ⟶ (L, z.2)))
      (hi : IsInert η.unop.hom.left),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((C.diagram.map ((cutBase k Q).map (withParam η z.2 : z ⟶ (L, z.2)))).app _
          (t.arrowValue f))) →
      ValuesIn i J (cellObject z.1.unop c) → SSet.IsEquivalenceEdge_o
        (SSet.Edge.mk' ((C.diagram.map (cellMap c).op).app _ (t.arrowValue f))) :=
    fun {J L} η hη hi he hc ↦ by
      obtain ⟨d, hd⟩ : c ∈ Set.range (cellImage (g := η.unop.hom.left) hi) :=
        (Set.ext_iff.1 (range_cellImage hη hi) c).2 hc
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
        (SSet.isEquivalenceEdge_mk'_app he (C.diagram.map (cellMap d).op))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (C.diagram.map_comp _ _).symm _) _).trans ?_
      refine congrArg (fun g ↦ (C.diagram.map g).app _ (t.arrowValue f)) ?_
      exact Quiver.Hom.unop_inj ((cellMap_cellImage hi d).trans (congrArg cellMap hd))
  rcases valuesIn_cellObject i m z.1.unop c with hc | hc
  exacts [cover ηl (hl _) hil hel hc, cover ηr (hr _) hir her hc]

end Canon
