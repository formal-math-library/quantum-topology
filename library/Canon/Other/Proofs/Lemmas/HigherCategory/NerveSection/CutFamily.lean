import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.CutExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PathFamily

/-!
# Families over a cut simplex

For a category `D` over the base, the families of sections over `D` times `Δ[b]` with a property
at every vertex form a simplicial space in `b`. A family over the two sides of a vertex extends to
the whole simplex, so the map to the pairs of families on the two sides is a trivial fibration.

## Main results

* `Canon.NerveSection.levelSpaces`
* `Canon.NerveSection.atVertices_invariant`
* `Canon.NerveSection.exists_lift_cut`
* `Canon.NerveSection.isHomotopyPullback_levelSpaces`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon.SimplicialSpace (frontIncl backIncl)

universe u

namespace Canon.NerveSection

variable {I D : Type} [SmallCategory I] [SmallCategory D] {p : nerve D ⟶ nerve I}
  {F : I ⥤ SSet.{u}} {R : NerveSection p F → Prop}

/-- Having a property at every vertex of a simplex. -/
abbrev AtVertices (R : NerveSection p F → Prop) (b : SimplexCategory)
    (s : NerveSection (fst (nerve D) (SSet.stdSimplex.{0}.obj b) ≫ p) F) : Prop :=
  ∀ i : (SSet.stdSimplex.{0}.obj b) _⦋0⦌, R (s.atParam i)

theorem AtVertices.pullback {b b' : SimplexCategory} (θ : b' ⟶ b)
    {s : NerveSection (fst (nerve D) (SSet.stdSimplex.{0}.obj b) ≫ p) F}
    (hs : AtVertices R b s) :
    AtVertices R b' (s.pullback (nerve D ◁ SSet.stdSimplex.map θ)) := fun i ↦ by
  have e : s.atParam ((SSet.stdSimplex.map θ).app _ i) =
      NerveSection.atParam (p := p) (s.pullback (nerve D ◁ SSet.stdSimplex.map θ)) i := by
    refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq s
      (Prod.ext rfl ?_)))
    exact (NatTrans.naturality_apply (SSet.stdSimplex.map θ)
      (SimplexCategory.const k.unop ⦋0⦌ 0).op i).symm
  exact e ▸ hs _

/-- A property which for sections of the diagram of invertible paths holds at the starts exactly
when it holds at the ends is, at every vertex, invariant along invertible families. -/
theorem atVertices_invariant
    (hR : ∀ s : NerveSection p (SSet.pathDiagram (𝟙 F)),
      R (s.push (SSet.pathDiagramStart (𝟙 F))) ↔ R (s.push (SSet.pathDiagramEnd (𝟙 F))))
    {b : SimplexCategory}
    (t : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫ fst (nerve D) (SSet.stdSimplex.{0}.obj b) ≫ p) F)
    (ht : ∀ e : ((nerve D ⊗ SSet.stdSimplex.obj b) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (nerve D ⊗ SSet.stdSimplex.obj b).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌) (hr : AtVertices R b (t.atParam r)) :
    AtVertices R b (t.atParam r') := fun i ↦ by
  let ι : nerve D ⟶ nerve D ⊗ SSet.stdSimplex.obj b := lift (𝟙 _) (SSet.const i)
  let w : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫ p) F := t.pullback (ι ▷ _)
  obtain ⟨s, hs₀, hs₁⟩ := exists_pathSection w fun e ⟨a, ha⟩ ↦
    ht ((ι ▷ _).app _ e) ⟨ι.app _ a, (congrArg (ι.app _) ha).trans
      (NatTrans.naturality_apply ι _ _)⟩
  have key : ∀ a, R (w.atParam a) ↔ R (s.push (SSet.pathDiagramEnd (𝟙 F))) := fun a ↦ by
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases a
    · exact (Iff.of_eq (congrArg R hs₀.symm)).trans (hR s)
    · exact Iff.of_eq (congrArg R hs₁.symm)
  exact (key r').2 ((key r).1 (hr i))

variable (p F R) in
/-- The simplicial space of families of sections over `D` times a simplex. -/
def levelSpaces : SimplicialObject SSet.{u} where
  obj b := familySpace (fst (nerve D) (SSet.stdSimplex.{0}.obj b.unop) ≫ p) F
    (AtVertices R b.unop)
  map {b b'} θ := familyMap (F := F)
    (p := fst (nerve D) (SSet.stdSimplex.{0}.obj b.unop) ≫ p)
    (nerve D ◁ SSet.stdSimplex.map θ.unop) (P := AtVertices R b.unop)
    (P' := AtVertices R b'.unop) fun _ hs ↦ hs.pullback θ.unop
  map_id b := by
    refine SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
    refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq t.1
      (Prod.ext (Prod.ext rfl ?_) rfl)))
    exact SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x.1.2))
  map_comp {_ _ _} θ θ' := by
    refine SSet.hom_ext fun q ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext ?_
    refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq t.1
      (Prod.ext (Prod.ext rfl ?_) rfl)))
    exact SSet.stdSimplex.objEquiv.injective
      (Category.assoc (SSet.stdSimplex.objEquiv x.1.2) θ'.unop θ.unop).symm

variable (m l : ℕ)

/-- The vertex at which the two sides meet. -/
abbrev cutPoint : Fin (m + l + 1) := ⟨m, by omega⟩

/-- The inclusion of the first side. -/
def frontCut : nerve D ⊗ (Δ[m] : SSet.{0}) ⟶ (cutPart D (cutPoint m l) : SSet) :=
  SSet.Subcomplex.lift (nerve D ◁ SSet.stdSimplex.map (frontIncl m l)) (by
    rintro k _ ⟨z, rfl⟩
    exact Or.inl fun i ↦ Fin.le_def.2 (Nat.lt_succ_iff.1
      ((SSet.stdSimplex.objEquiv z.2).toOrderHom i).isLt))

/-- The inclusion of the second side. -/
def backCut : nerve D ⊗ (Δ[l] : SSet.{0}) ⟶ (cutPart D (cutPoint m l) : SSet) :=
  SSet.Subcomplex.lift (nerve D ◁ SSet.stdSimplex.map (backIncl m l)) (by
    rintro k _ ⟨z, rfl⟩
    exact Or.inr fun i ↦ Fin.le_def.2 (Nat.le_add_right m _))

variable {m l}

/-- A vertex of the simplex as a map into the two sides. -/
def cutVertex (i : (Δ[m + l] : SSet.{0}) _⦋0⦌) :
    nerve D ⟶ (cutPart D (cutPoint m l) : SSet) :=
  SSet.Subcomplex.lift (lift (𝟙 _) (SSet.const i)) (by
    rintro k _ ⟨x, rfl⟩
    exact (le_total ((SSet.stdSimplex.objEquiv i).toOrderHom 0) (cutPoint m l)).imp
      (fun h _ ↦ h) fun h _ ↦ h)

/-- Having a property at every vertex of the two sides. -/
abbrev AtCutVertices (R : NerveSection p F → Prop)
    (s : NerveSection ((cutPart D (cutPoint m l)).ι ≫
      fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p) F) : Prop :=
  ∀ i, R (s.pullback (cutVertex i))

theorem atCutVertices_pullback
    {s : NerveSection (fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p) F}
    (hs : AtVertices R ⦋m + l⦌ s) :
    AtCutVertices R (s.pullback (cutPart D (cutPoint m l)).ι) :=
  fun i ↦ hs i

/-- Every simplex of the two sides comes from one of them. -/
theorem exists_cut_preimage {Q : SSet.{0}} {k : SimplexCategoryᵒᵖ}
    (x : ((cutPart D (cutPoint m l) : SSet) ⊗ Q).obj k) :
    (∃ y, (frontCut m l ▷ Q).app k y = x) ∨ ∃ y, (backCut m l ▷ Q).app k y = x := by
  obtain ⟨⟨⟨c, θ⟩, hθ⟩, w⟩ := x
  rcases hθ with hθ | hθ
  · refine Or.inl ⟨((c, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ ⟨((SSet.stdSimplex.objEquiv θ).toOrderHom i).val, Nat.lt_succ_iff.2 (hθ i)⟩,
        fun i j hij ↦ (SSet.stdSimplex.objEquiv θ).toOrderHom.monotone hij⟩)), w), ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ Fin.ext rfl)))
  · refine Or.inr ⟨((c, SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ ⟨((SSet.stdSimplex.objEquiv θ).toOrderHom i).val - m, by
          have := ((SSet.stdSimplex.objEquiv θ).toOrderHom i).isLt
          simp only [SimplexCategory.len_mk] at this ⊢
          omega⟩,
        fun i j hij ↦ Nat.sub_le_sub_right
          ((SSet.stdSimplex.objEquiv θ).toOrderHom.monotone hij) m⟩)), w), ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ Fin.ext (Nat.add_sub_cancel' (hθ i)))))

/-- A section with a family on the first and one on the second side agreeing at the meeting vertex
is one family on the two sides. -/
theorem exists_family_cut {q : SimplexCategory}
    (a : ((levelSpaces p F R).obj (op ⦋m⦌)).obj (op q))
    (b : ((levelSpaces p F R).obj (op ⦋l⦌)).obj (op q))
    (h : ((levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).app _ a =
      ((levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op).app _ b) :
    ∃ v : (familySpace ((cutPart D (cutPoint m l)).ι ≫ fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p) F
        (AtCutVertices R)).obj (op q),
      v.1.restrictBase (frontCut m l) = a.1 ∧ v.1.restrictBase (backCut m l) = b.1 := by
  let Q : SSet.{0} := SSet.stdSimplex.obj q
  let C : SSet.{0} := cutPart D (cutPoint m l)
  let Y : Bool → SSet.{0} := fun o ↦
    Bool.rec ((nerve D ⊗ (Δ[l] : SSet.{0})) ⊗ Q) ((nerve D ⊗ (Δ[m] : SSet.{0})) ⊗ Q) o
  let ψ : ∀ o, Y o ⟶ C ⊗ Q := fun o ↦ Bool.rec (backCut m l ▷ Q) (frontCut m l ▷ Q) o
  let π : C ⊗ Q ⟶ nerve I :=
    fst _ _ ≫ (cutPart D (cutPoint m l)).ι ≫ fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p
  let r : ∀ o, NerveSection (ψ o ≫ π) F := fun o ↦ Bool.rec b.1 a.1 o
  have mixed : ∀ {k} (y : ((nerve D ⊗ (Δ[m] : SSet.{0})) ⊗ Q).obj k)
      (y' : ((nerve D ⊗ (Δ[l] : SSet.{0})) ⊗ Q).obj k),
      (ψ true).app k y = (ψ false).app k y' → HEq (a.1.app y) (b.1.app y') := by
    intro k y y' e
    have hx : y.1.1 = y'.1.1 := congrArg (fun z : (C ⊗ Q).obj k ↦ z.1.1.1) e
    have hw : y.2 = y'.2 := congrArg (fun z : (C ⊗ Q).obj k ↦ z.2) e
    have hv : ∀ i, ((SSet.stdSimplex.objEquiv y.1.2).toOrderHom i).val =
        m + ((SSet.stdSimplex.objEquiv y'.1.2).toOrderHom i).val := fun i ↦
      congrArg (fun z : (C ⊗ Q).obj k ↦
        ((SSet.stdSimplex.objEquiv z.1.1.2).toOrderHom i).val) e
    let z : ((nerve D ⊗ (Δ[0] : SSet.{0})) ⊗ Q).obj k :=
      ((y.1.1, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const k.unop ⦋0⦌ 0)), y.2)
    have hh := heq_of_eq (congrArg (fun s : NerveSection
      (fst _ Q ≫ fst (nerve D) (Δ[0] : SSet.{0}) ≫ p) F ↦ s.app z) (congrArg Subtype.val h))
    refine (app_congr_heq a.1 ?_).trans (hh.trans (app_congr_heq b.1 ?_))
    · refine Prod.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))))) rfl
      have := hv i
      have := ((SSet.stdSimplex.objEquiv y.1.2).toOrderHom i).isLt
      show ((SSet.stdSimplex.objEquiv y.1.2).toOrderHom i).val = m
      simp only [SimplexCategory.len_mk] at this
      omega
    · refine Prod.ext (Prod.ext hx (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))))) hw
      have := hv i
      have := ((SSet.stdSimplex.objEquiv y.1.2).toOrderHom i).isLt
      show 0 = ((SSet.stdSimplex.objEquiv y'.1.2).toOrderHom i).val
      simp only [SimplexCategory.len_mk] at this
      omega
  have hcov : ∀ {k} (x : (C ⊗ Q).obj k), ∃ o y, (ψ o).app k y = x := fun {k} x ↦
    (exists_cut_preimage x).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  obtain ⟨s, hs⟩ := exists_of_cover (p := π) (F := F) ψ (Q := ⊤) (fun _ _ _ ↦ trivial)
    (fun {k} x _ ↦ hcov x)
    r fun o o' {k} y y' e ↦ match o, o', y, y', e with
      | true, true, y, y', e => app_congr_heq a.1 (Prod.ext
          (Prod.ext (congrArg (fun z : (C ⊗ Q).obj k ↦ z.1.1.1) e)
            (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
              (funext fun i ↦ Fin.ext (congrArg (fun z : (C ⊗ Q).obj k ↦
                ((SSet.stdSimplex.objEquiv z.1.1.2).toOrderHom i).val) e))))))
          (congrArg (fun z : (C ⊗ Q).obj k ↦ z.2) e))
      | false, false, y, y', e => app_congr_heq b.1 (Prod.ext
          (Prod.ext (congrArg (fun z : (C ⊗ Q).obj k ↦ z.1.1.1) e)
            (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
              (funext fun i ↦ Fin.ext (Nat.add_left_cancel (congrArg (fun z : (C ⊗ Q).obj k ↦
                ((SSet.stdSimplex.objEquiv z.1.1.2).toOrderHom i).val) e)))))))
          (congrArg (fun z : (C ⊗ Q).obj k ↦ z.2) e))
      | true, false, y, y', e => mixed y y' e
      | false, true, y, y', e => (mixed y' y e.symm).symm
  let v : NerveSection π F := s.pullback (SSet.Subcomplex.topIso _).inv
  have ha : v.restrictBase (frontCut m l) = a.1 :=
    NerveSection.ext (funext fun k ↦ funext fun y ↦ hs true y)
  have hb : v.restrictBase (backCut m l) = b.1 :=
    NerveSection.ext (funext fun k ↦ funext fun y ↦ hs false y)
  refine ⟨⟨v, fun r i ↦ ?_, fun e ⟨c, hc⟩ ↦ ?_⟩, ha, hb⟩
  · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
    by_cases hi : i.val ≤ m
    · let j : (Δ[m] : SSet.{0}) _⦋0⦌ :=
        SSet.stdSimplex.obj₀Equiv.symm ⟨i.val, Nat.lt_succ_iff.2 hi⟩
      have := a.2.1 r j
      rw [← ha] at this
      refine cast (congrArg R ?_) this
      exact NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq v
        (Prod.ext (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))))) rfl)))
    · let j : (Δ[l] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm
        ⟨i.val - m, by
          have : i.val < m + l + 1 := i.isLt
          show i.val - m < l + 1
          omega⟩
      have := b.2.1 r j
      rw [← hb] at this
      refine cast (congrArg R ?_) this
      exact NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq v
        (Prod.ext (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
            Fin.ext (Nat.add_sub_cancel' (not_le.1 hi).le))))))) rfl)))
  · have key : ∀ z z' : (C ⊗ Q) _⦋1⦌, z = z' →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app z)) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app z')) := by
      rintro z _ rfl hz
      exact hz
    obtain ⟨o, y₀, hy₀⟩ := hcov (k := op ⦋0⦌)
      ((c, Q.map (SimplexCategory.δ (n := 0) 0).op e.2) : (C ⊗ Q) _⦋0⦌)
    have hc₀ := congrArg (fun z : (C ⊗ Q) _⦋0⦌ ↦ z.1) hy₀
    let σ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    cases o
    · let y : ((nerve D ⊗ (Δ[l] : SSet.{0})) ⊗ Q) _⦋1⦌ :=
        ((nerve D ⊗ (Δ[l] : SSet.{0})).map σ y₀.1, e.2)
      refine key ((ψ false).app _ y) e (Prod.ext ?_ rfl) (SSet.isEquivalenceEdge_of_edge_eq
        (e := SSet.Edge.mk' _) (hs false y).symm (b.2.2 y ⟨y₀.1, rfl⟩))
      exact (NatTrans.naturality_apply (backCut m l) σ y₀.1).trans
        ((congrArg (C.map σ) hc₀).trans hc.symm)
    · let y : ((nerve D ⊗ (Δ[m] : SSet.{0})) ⊗ Q) _⦋1⦌ :=
        ((nerve D ⊗ (Δ[m] : SSet.{0})).map σ y₀.1, e.2)
      refine key ((ψ true).app _ y) e (Prod.ext ?_ rfl) (SSet.isEquivalenceEdge_of_edge_eq
        (e := SSet.Edge.mk' _) (hs true y).symm (a.2.2 y ⟨y₀.1, rfl⟩))
      exact (NatTrans.naturality_apply (frontCut m l) σ y₀.1).trans
        ((congrArg (C.map σ) hc₀).trans hc.symm)

variable (p F R m l) in
/-- The families on the two sides. -/
abbrev cutSpace : SSet.{u} :=
  familySpace ((cutPart D (cutPoint m l)).ι ≫ fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p) F
    (AtCutVertices R)

/-- The family on the first side. -/
def toFront : cutSpace p F R m l ⟶ (levelSpaces p F R).obj (op ⦋m⦌) :=
  familyMap (F := F)
    (p := (cutPart D (cutPoint m l)).ι ≫ fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p)
    (frontCut m l) (P := AtCutVertices R) (P' := AtVertices R ⦋m⦌) fun s hs i ↦ by
    have e : s.pullback (cutVertex ((SSet.stdSimplex.map (frontIncl m l)).app _ i)) =
        NerveSection.atParam (p := p) (s.pullback (frontCut m l)) i := by
      refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq s
        (Subtype.ext (Prod.ext rfl ?_))))
      exact (NatTrans.naturality_apply (SSet.stdSimplex.map (frontIncl m l))
        (SimplexCategory.const k.unop ⦋0⦌ 0).op i).symm
    exact e ▸ hs _

/-- The family on the second side. -/
def toBack : cutSpace p F R m l ⟶ (levelSpaces p F R).obj (op ⦋l⦌) :=
  familyMap (F := F)
    (p := (cutPart D (cutPoint m l)).ι ≫ fst (nerve D) (Δ[m + l] : SSet.{0}) ≫ p)
    (backCut m l) (P := AtCutVertices R) (P' := AtVertices R ⦋l⦌) fun s hs i ↦ by
    have e : s.pullback (cutVertex ((SSet.stdSimplex.map (backIncl m l)).app _ i)) =
        NerveSection.atParam (p := p) (s.pullback (backCut m l)) i := by
      refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (app_congr_heq s
        (Subtype.ext (Prod.ext rfl ?_))))
      exact (NatTrans.naturality_apply (SSet.stdSimplex.map (backIncl m l))
        (SimplexCategory.const k.unop ⦋0⦌ 0).op i).symm
    exact e ▸ hs _

/-- A family on the two sides is determined by those on each. -/
theorem cutSpace_ext {k : SimplexCategoryᵒᵖ} {v w : (cutSpace p F R m l).obj k}
    (h₁ : toFront.app k v = toFront.app k w) (h₂ : toBack.app k v = toBack.app k w) : v = w := by
  refine Subtype.ext (NerveSection.ext (funext fun j ↦ funext fun x ↦ ?_))
  rcases exists_cut_preimage x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact congrArg (fun s ↦ s.1.app y) h₁
  · exact congrArg (fun s ↦ s.1.app y) h₂

/-- A map into the space of families over a simplex on a boundary and compatible families on the
two sides of a vertex extend to the simplex. -/
theorem exists_lift_cut (hF : ∀ i, SSet.Quasicategory (F.obj i)) {q : SimplexCategory}
    {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex}
    (f : (Q : SSet.{u}) ⟶ (levelSpaces p F R).obj (op ⦋m + l⦌))
    (a : SSet.stdSimplex.obj q ⟶ (levelSpaces p F R).obj (op ⦋m⦌))
    (b : SSet.stdSimplex.obj q ⟶ (levelSpaces p F R).obj (op ⦋l⦌))
    (hfa : f ≫ (levelSpaces p F R).map (frontIncl m l).op = Q.ι ≫ a)
    (hfb : f ≫ (levelSpaces p F R).map (backIncl m l).op = Q.ι ≫ b)
    (hab : a ≫ (levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      b ≫ (levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op) :
    ∃ g : SSet.stdSimplex.obj q ⟶ (levelSpaces p F R).obj (op ⦋m + l⦌),
      Q.ι ≫ g = f ∧ g ≫ (levelSpaces p F R).map (frontIncl m l).op = a ∧
        g ≫ (levelSpaces p F R).map (backIncl m l).op = b := by
  let a₀ := SSet.yonedaEquiv a
  let b₀ := SSet.yonedaEquiv b
  obtain ⟨v, hva, hvb⟩ := exists_family_cut a₀ b₀
    ((SSet.yonedaEquiv_comp a _).symm.trans ((congrArg SSet.yonedaEquiv hab).trans
      (SSet.yonedaEquiv_comp b _)))
  let vt : SSet.stdSimplex.obj q ⟶ cutSpace p F R m l := SSet.yonedaEquiv.symm v
  have ha : vt ≫ toFront = a := SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Subtype.ext hva)))
  have hb : vt ≫ toBack = b := SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Subtype.ext hvb)))
  let r : (levelSpaces p F R).obj (op ⦋m + l⦌) ⟶ cutSpace p F R m l :=
    familyMap (cutPart D (cutPoint m l)).ι fun _ hs ↦ atCutVertices_pullback hs
  have hrf : r ≫ toFront = (levelSpaces p F R).map (frontIncl m l).op := rfl
  have hrb : r ≫ toBack = (levelSpaces p F R).map (backIncl m l).op := rfl
  have hw : f ≫ r = Q.ι ≫ vt := SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine cutSpace_ext ?_ ?_
    · have := hfa.trans (congrArg (Q.ι ≫ ·) ha.symm)
      rw [← hrf] at this
      exact ConcreteCategory.congr_hom (NatTrans.congr_app this k) x
    · have := hfb.trans (congrArg (Q.ι ≫ ·) hb.symm)
      rw [← hrb] at this
      exact ConcreteCategory.congr_hom (NatTrans.congr_app this k) x
  obtain ⟨g, hg, hg'⟩ := exists_lift_familyMap (φ := (cutPart D (cutPoint m l)).ι)
    (fun _ hs ↦ atCutVertices_pullback hs) f vt hw fun u w hu hw' hagree ↦ by
    let C := cutPart D (cutPoint m l)
    let K := lowerSubcomplex Q
    obtain ⟨s, -, -, hs⟩ := exists_section_unionProd u w hagree
    let φ : (C.unionProd K : SSet) ⟶ ((SSet.Subcomplex.range C.ι).unionProd K : SSet) :=
      SSet.Subcomplex.lift (C.unionProd K).ι (by
        rintro k _ ⟨z, rfl⟩
        exact z.2.imp_right fun h ↦ ⟨⟨⟨_, h.1⟩, rfl⟩, h.2⟩)
    obtain ⟨t, ht⟩ := exists_extension_cut (q := q.len) hF (cutPoint m l) K (s.pullback φ)
    obtain ⟨htu, htw⟩ := hs t fun {k} z ↦ by
      have hz : z.1 ∈ (C.unionProd K).obj k := z.2.imp_right fun h ↦ ⟨by
        obtain ⟨x, hx⟩ := h.1
        exact hx ▸ x.2, h.2⟩
      exact ht ⟨z.1, hz⟩
    refine ⟨t, ⟨fun r i ↦ ?_, fun e ⟨c, hc⟩ ↦ ?_⟩, htu, htw⟩
    · have := hw'.1 r i
      rw [← htw] at this
      exact this
    · have hc' : c ∈ C.obj _ := (le_total ((SSet.stdSimplex.objEquiv c.2).toOrderHom 0)
        (cutPoint m l)).imp (fun h i ↦ by rwa [Subsingleton.elim (α := Fin 1) i 0])
        fun h i ↦ by rwa [Subsingleton.elim (α := Fin 1) i 0]
      have he : e.1 ∈ C.obj _ := hc ▸ C.map _ hc'
      let e' : ((C : SSet) ⊗ SSet.stdSimplex.obj q) _⦋1⦌ := (⟨e.1, he⟩, e.2)
      exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (congrArg (fun s ↦ s.app e') htw).symm (hw'.2 e' ⟨⟨c, hc'⟩, Subtype.ext hc⟩)
  exact ⟨g, hg,
    (congrArg (g ≫ ·) hrf.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toFront) hg').trans ha)),
    (congrArg (g ≫ ·) hrb.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ toBack) hg').trans hb))⟩

/-- When restriction to the last vertex is a Kan fibration, the square cut at a vertex is a
homotopy pullback square. -/
theorem isHomotopyPullback_levelSpaces (hF : ∀ i, SSet.Quasicategory (F.obj i))
    [SSet.KanComplex ((levelSpaces p F R).obj (op ⦋0⦌))]
    [Fibration ((levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)] :
    IsHomotopyPullback
      (f := (levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (g := (levelSpaces p F R).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
      ((levelSpaces p F R).map (frontIncl m l).op) ((levelSpaces p F R).map (backIncl m l).op)
      (SimplicialSpace.map_frontIncl_last (levelSpaces p F R) m l) :=
  isHomotopyPullback_of_exists_lift _ fun _ f a b ↦ exists_lift_cut hF f a b

end Canon.NerveSection
