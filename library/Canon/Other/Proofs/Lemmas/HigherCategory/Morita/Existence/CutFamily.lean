import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CutPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularLevel

/-!
# Families of algebras on the cellular maps extend from the pieces

At an index `(k, [b])` a family of algebras on the pieces of the cut of the cellular maps into `k`,
which on a subcomplex of its parameters is one on all cellular maps, extends to a family of
algebras on the cellular maps.

## Main results

* `Canon.EnMonoidalQuasicategory.exists_extension_cutFamily`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

/-- The constant edge at a vertex. -/
abbrev constEdge {X : SSet.{0}} (a : X _⦋0⦌) : X _⦋1⦌ :=
  X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a

/-- An edge of a simplex with equal ends is constant. -/
theorem exists_eq_constEdge {b : ℕ} (z : (Δ[b] : SSet.{0}) _⦋1⦌) (h : z 0 = z 1) :
    ∃ l, z = constEdge l := by
  refine ⟨SSet.stdSimplex.obj₀Equiv.symm (z 0), SSet.stdSimplex.ext _ _ fun j ↦ ?_⟩
  fin_cases j
  · rfl
  · exact h.symm

/-- An edge of a nerve over an identity is constant. -/
theorem exists_eq_constEdge_nerve {D : Type} [SmallCategory D] (z : (nerve D) _⦋1⦌)
    (e : (z : ComposableArrows D 1).left = (z : ComposableArrows D 1).right)
    (h : (z : ComposableArrows D 1).hom = eqToHom e) :
    ∃ a, z = constEdge a := by
  refine ⟨ComposableArrows.mk₀ (z : ComposableArrows D 1).left,
    ComposableArrows.ext₁ rfl e.symm ?_⟩
  refine h.trans (Eq.trans ?_ (congrArg (fun g ↦ eqToHom rfl ≫ g ≫ eqToHom e)
    ((ComposableArrows.mk₀ (z : ComposableArrows D 1).left).map_id 0).symm))
  exact ((Category.id_comp _).trans (Category.id_comp _)).symm

variable {n : ℕ} {k : MultiSimplex n} {b : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

variable (k b) (i : Fin n) (m : Fin ((k i).len + 1))

/-- The chains lying in one piece of the cut, times the simplex. -/
abbrev cutPiecesLevel : (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})).Subcomplex :=
  (cutPieces i m).preimage (fst _ _)

variable {k b i m}

/-- At every vertex of the simplex the inert arrows in the pieces go to equivalences. -/
def IsPiecesAlgebraLevel
    (s : NerveSection ((cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) F) : Prop :=
  ∀ {y z : (CellularOver k)ᵒᵖ} (f : y ⟶ z), IsInert f.unop.hom.left →
    ∀ (l : (Δ[b] : SSet.{0}) _⦋0⦌)
      (h : ((ComposableArrows.mk₁ f, constEdge l) :
        (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) _⦋1⦌) ∈ (cutPiecesLevel k b i m).obj _),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨_, h⟩))

/-- An algebra on the cellular maps restricts to one on the pieces. -/
theorem IsPiecesAlgebraLevel.of_atVertices {s : NerveSection (cellularProjection k ⦋b⦌) F}
    (hs : NerveSection.AtVertices NerveSection.IsCellularAlgebra ⦋b⦌ s) :
    IsPiecesAlgebraLevel (s.pullback (cutPiecesLevel k b i m).ι) := fun f hf l _ ↦
  hs l (ComposableArrows.mk₁ f) (isStronglyCocartesian_ι_forget_op k (cellularOver k) _) hf

/-- The second coordinate of a chain of pairs, as a simplex. -/
def parametersSimplex (b q : ℕ) :
    nerve (ULift.{0} (Fin (b + 1) × Fin (q + 1))) ⟶ (Δ[q] : SSet.{0}) where
  app d := ↾fun z ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun j ↦ ((z : ComposableArrows _ d.unop.len).obj j).down.2,
      fun _ _ h ↦ (leOfHom ((z : ComposableArrows _ d.unop.len).map (homOfLE h))).2⟩)

variable (k b) in
/-- The chains of cellular maps times a simplex and parameters, as chains in one category. -/
def cutFamilyIso (q : ℕ) :
    (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0}) ≅
      nerve ((CellularOver k)ᵒᵖ × ULift.{0} (Fin (b + 1) × Fin (q + 1))) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ Functor.prod' x.1.1 (Monotone.functor
        (f := fun j ↦ (ULift.up ((SSet.stdSimplex.objEquiv x.1.2).toOrderHom j,
          (SSet.stdSimplex.objEquiv x.2).toOrderHom j) :
            ULift.{0} (Fin (b + 1) × Fin (q + 1))))
        fun _ _ h ↦ ⟨(SSet.stdSimplex.objEquiv x.1.2).toOrderHom.monotone h,
          (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h⟩)
      invFun := fun z ↦ ((z ⋙ CategoryTheory.Prod.fst _ _,
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
            ⟨fun j ↦ ((z : ComposableArrows _ d.unop.len).obj j).2.down.1,
              fun _ _ h ↦ (leOfHom ((z : ComposableArrows _ d.unop.len).map (homOfLE h)).2).1⟩)),
        (parametersSimplex b q).app d (z ⋙ CategoryTheory.Prod.snd _ _))
      left_inv := fun _ ↦ Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))
        (SSet.stdSimplex.ext _ _ fun _ ↦ rfl)
      right_inv := fun _ ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
        Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm (Subsingleton.elim _ _) })
    fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- An edge over an inert map with constant parameters. -/
def IsInertEdge {q : ℕ}
    (w : ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0})) _⦋1⦌) : Prop :=
  ∃ (y z : (CellularOver k)ᵒᵖ) (f : y ⟶ z) (_ : IsInert f.unop.hom.left) (l : _) (r : _),
    w = ((ComposableArrows.mk₁ f, constEdge l), constEdge r)

/-- An edge over a vertex of the maps times the simplex. -/
def IsVerticalEdge {q : ℕ}
    (w : ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0})) _⦋1⦌) : Prop :=
  ∃ a, w.1 = constEdge a

theorem cutFamilyIso_hom_inv {q : ℕ} {l : SimplexCategoryᵒᵖ}
    (x : ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0})).obj l) :
    (cutFamilyIso k b q).inv.app l ((cutFamilyIso k b q).hom.app l x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (cutFamilyIso k b q).hom_inv_id l) x

theorem cutFamilyIso_inv_hom {q : ℕ} {l : SimplexCategoryᵒᵖ}
    (x : (nerve ((CellularOver k)ᵒᵖ × ULift.{0} (Fin (b + 1) × Fin (q + 1)))).obj l) :
    (cutFamilyIso k b q).hom.app l ((cutFamilyIso k b q).inv.app l x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (cutFamilyIso k b q).inv_hom_id l) x

/-- The parameters over a subcomplex of the second simplex. -/
abbrev cutParameters {q : ℕ} (b : ℕ) (K : (Δ[q] : SSet.{0}).Subcomplex) :
    (nerve (ULift.{0} (Fin (b + 1) × Fin (q + 1)))).Subcomplex :=
  K.preimage (parametersSimplex b q)

theorem mem_cutDomain_iff {q : ℕ} {K : (Δ[q] : SSet.{0}).Subcomplex} {l : SimplexCategoryᵒᵖ}
    (x : ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (Δ[q] : SSet.{0})).obj l) :
    (cutFamilyIso k b q).hom.app l x ∈ (cutDomain _ i m (cutParameters b K)).obj l ↔
      x.1 ∈ (cutPiecesLevel k b i m).obj l ∨ x.2 ∈ K.obj l := by
  refine or_congr Iff.rfl (Iff.of_eq (congrArg (· ∈ K.obj l) ?_))
  exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl

/-- A section on all cellular maps over some parameters and one on the pieces over all glue. -/
theorem exists_cutSection {q : ℕ} {K : (Δ[q] : SSet.{0}).Subcomplex}
    (u : NerveSection (fst (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) (K : SSet.{0}) ≫
      cellularProjection k ⦋b⦌) F)
    (v : NerveSection (fst ((cutPiecesLevel k b i m : SSet.{0})) (Δ[q] : SSet.{0}) ≫
      (cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) F)
    (h : ∀ {l} (x : (cutPiecesLevel k b i m : SSet.{0}).obj l) (r : (K : SSet.{0}).obj l),
      u.app ((x.1, r) :
        ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (K : SSet.{0})).obj l) =
        v.app ((x, r.1) : ((cutPiecesLevel k b i m : SSet.{0}) ⊗ (Δ[q] : SSet.{0})).obj l)) :
    ∃ s : NerveSection ((cutDomain _ i m (cutParameters b K)).ι ≫
        nerveMap (cutBase k (ULift.{0} (Fin (b + 1) × Fin (q + 1))))) F,
      (∀ {l} (x : ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (K : SSet.{0})).obj l),
        s.app ⟨_, (mem_cutDomain_iff (i := i) (m := m) (x.1, x.2.1)).2 (Or.inr x.2.2)⟩ = u.app x) ∧
      ∀ {l} (x : ((cutPiecesLevel k b i m : SSet.{0}) ⊗ (Δ[q] : SSet.{0})).obj l),
        s.app ⟨_, (mem_cutDomain_iff (i := i) (m := m) (K := K) (x.1.1, x.2)).2
          (Or.inl x.1.2)⟩ = v.app x := by
  let X := nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})
  let A := cutPiecesLevel k b i m
  let Q := ULift.{0} (Fin (b + 1) × Fin (q + 1))
  let e := cutFamilyIso k b q
  let Y : Bool → SSet.{0} := fun o ↦ cond o (X ⊗ (K : SSet.{0})) ((A : SSet.{0}) ⊗ Δ[q])
  let ψ : ∀ o, Y o ⟶ X ⊗ (Δ[q] : SSet.{0}) := fun o ↦ match o with
    | true => X ◁ K.ι
    | false => A.ι ▷ (Δ[q] : SSet.{0})
  let φ : ∀ o, Y o ⟶ nerve ((CellularOver k)ᵒᵖ × Q) := fun o ↦ ψ o ≫ e.hom
  let tu : NerveSection (φ true ≫ nerveMap (cutBase k Q)) F :=
    { app := fun x ↦ u.app x, compat := fun g x ↦ u.compat g x }
  let tv : NerveSection (φ false ≫ nerveMap (cutBase k Q)) F :=
    { app := fun x ↦ v.app x, compat := fun g x ↦ v.compat g x }
  let ts : ∀ o, NerveSection (φ o ≫ nerveMap (cutBase k Q)) F := fun o ↦ match o with
    | true => tu
    | false => tv
  have hφ : ∀ o {l} (y : (Y o).obj l),
      (φ o).app l y ∈ (cutDomain Q i m (cutParameters b K)).obj l := by
    rintro (_ | _) l y
    exacts [(mem_cutDomain_iff _).2 (Or.inl y.1.2), (mem_cutDomain_iff _).2 (Or.inr y.2.2)]
  obtain ⟨s, hs⟩ := NerveSection.exists_of_cover (p := nerveMap (cutBase k Q)) (F := F) φ
    (Q := cutDomain Q i m (cutParameters b K)) hφ
    (fun {l} x hx ↦ by
      rcases (mem_cutDomain_iff (e.inv.app l x)).1 ((cutFamilyIso_inv_hom x).symm ▸ hx) with h₁ | h₂
      · exact ⟨false, (⟨_, h₁⟩, (e.inv.app l x).2), cutFamilyIso_inv_hom x⟩
      · exact ⟨true, ((e.inv.app l x).1, ⟨_, h₂⟩), cutFamilyIso_inv_hom x⟩)
    ts (fun o o' {l} y y' eq ↦ by
      have eq' : (ψ o).app l y = (ψ o').app l y' :=
        (cutFamilyIso_hom_inv ((ψ o).app l y)).symm.trans
          ((congrArg (e.inv.app l) eq).trans (cutFamilyIso_hom_inv ((ψ o').app l y')))
      rcases o <;> rcases o'
      case false.false =>
        exact NerveSection.app_congr_heq tv
          (Prod.ext (Subtype.ext (congrArg Prod.fst eq')) (congrArg Prod.snd eq' :))
      case true.true =>
        exact NerveSection.app_congr_heq tu
          (Prod.ext (congrArg Prod.fst eq' :) (Subtype.ext (congrArg Prod.snd eq')))
      case false.true =>
        refine HEq.trans (heq_of_eq ?_) (NerveSection.app_congr_heq tu
          (x := ((y.1.1, y'.2) : (X ⊗ (K : SSet.{0})).obj l)) ?_)
        · refine Eq.trans ?_ (h y.1 y'.2).symm
          exact eq_of_heq (NerveSection.app_congr_heq v (Prod.ext rfl (congrArg Prod.snd eq' :)))
        · exact Prod.ext (congrArg Prod.fst eq' :) rfl
      case true.false =>
        refine HEq.symm (HEq.trans (heq_of_eq ?_) (NerveSection.app_congr_heq tu
          (x := ((y'.1.1, y.2) : (X ⊗ (K : SSet.{0})).obj l)) ?_))
        · refine Eq.trans ?_ (h y'.1 y.2).symm
          exact eq_of_heq (NerveSection.app_congr_heq v
            (Prod.ext rfl (congrArg Prod.snd eq'.symm :)))
        · exact Prod.ext (congrArg Prod.fst eq'.symm :) rfl)
  exact ⟨s, fun {_} x ↦ hs true x, fun {_} x ↦ hs false x⟩

/-- An arrow over an inert map with constant parameter or a vertical one is such an edge. -/
theorem isInertEdge_or_isVerticalEdge {q : ℕ}
    {y z : (CellularOver k)ᵒᵖ × ULift.{0} (Fin (b + 1) × Fin (q + 1))} (f : y ⟶ z)
    (hf : IsInertOrVertical (fun a c _ ↦ a.down.1 = c.down.1) f) :
    IsInertEdge ((cutFamilyIso k b q).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ∨
      IsVerticalEdge ((cutFamilyIso k b q).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  let e := cutFamilyIso k b q
  let Q := ULift.{0} (Fin (b + 1) × Fin (q + 1))
  let w := e.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  have hw₁ : w.1.1 = ComposableArrows.mk₁ f.1 :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rcases hf with ⟨hf₁, e₂, -⟩ | ⟨⟨e₁, hf₁⟩, hV⟩
  · obtain ⟨l, hl⟩ := exists_eq_constEdge w.1.2 (congrArg (fun a : Q ↦ a.down.1) e₂)
    obtain ⟨r, hr⟩ := exists_eq_constEdge w.2 (congrArg (fun a : Q ↦ a.down.2) e₂)
    exact Or.inl ⟨_, _, f.1, hf₁, l, r, Prod.ext (Prod.ext hw₁ hl) hr⟩
  · obtain ⟨a, ha⟩ := exists_eq_constEdge_nerve w.1.1 e₁ hf₁
    obtain ⟨l, hl⟩ := exists_eq_constEdge w.1.2 hV
    exact Or.inr ⟨(a, l), Prod.ext ha hl⟩

variable (C : EnMonoidalQuasicategory.{u} n)

/-- Families glued on the pieces and over a subcomplex of parameters carry inert and vertical
arrows to equivalences. -/
theorem isEquivalenceEdge_cutSection {q : ℕ} {K : (Δ[q] : SSet.{0}).Subcomplex}
    {u : NerveSection (fst (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) (K : SSet.{0}) ≫
      cellularProjection k ⦋b⦌) C.diagram}
    {v : NerveSection (fst ((cutPiecesLevel k b i m : SSet.{0})) (Δ[q] : SSet.{0}) ≫
      (cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) C.diagram}
    (hu : NerveSection.IsFamily (NerveSection.AtVertices NerveSection.IsCellularAlgebra ⦋b⦌) u)
    (hv : NerveSection.IsFamily IsPiecesAlgebraLevel v)
    (s : NerveSection ((cutDomain _ i m (cutParameters b K)).ι ≫
      nerveMap (cutBase k (ULift.{0} (Fin (b + 1) × Fin (q + 1))))) C.diagram)
    (hsu : ∀ {l} (x : ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (K : SSet.{0})).obj l),
      s.app ⟨_, (mem_cutDomain_iff (i := i) (m := m) (x.1, x.2.1)).2 (Or.inr x.2.2)⟩ = u.app x)
    (hsv : ∀ {l} (x : ((cutPiecesLevel k b i m : SSet.{0}) ⊗ (Δ[q] : SSet.{0})).obj l),
      s.app ⟨_, (mem_cutDomain_iff (i := i) (m := m) (K := K) (x.1.1, x.2)).2
        (Or.inl x.1.2)⟩ = v.app x)
    {y z : (CellularOver k)ᵒᵖ × ULift.{0} (Fin (b + 1) × Fin (q + 1))} (f : y ⟶ z)
    (hf : IsInertOrVertical (fun a c _ ↦ a.down.1 = c.down.1) f)
    (hmem : ComposableArrows.mk₁ f ∈ (cutDomain _ i m (cutParameters b K)).obj (op ⦋1⦌)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨_, hmem⟩)) := by
  let X := nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})
  let A := cutPiecesLevel k b i m
  let e := cutFamilyIso k b q
  let w := e.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  have key₀ : ∀ (z : (nerve ((CellularOver k)ᵒᵖ × ULift.{0} (Fin (b + 1) × Fin (q + 1)))) _⦋1⦌)
      (_ : z = ComposableArrows.mk₁ f)
      (hz : z ∈ (cutDomain _ i m (cutParameters b K)).obj (op ⦋1⦌)),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨z, hz⟩)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) ⟨_, hmem⟩)) := by
    rintro z rfl hz h
    exact h
  rcases (mem_cutDomain_iff w).1 ((congrArg (· ∈ (cutDomain _ i m (cutParameters b K)).obj (op ⦋1⦌))
    (cutFamilyIso_inv_hom (l := op ⦋1⦌) (ComposableArrows.mk₁ f))).mpr hmem) with h₁ | h₂
  · refine key₀ _ (cutFamilyIso_inv_hom _) ((mem_cutDomain_iff w).2 (Or.inl h₁))
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (hsv (⟨w.1, h₁⟩, w.2)).symm ?_)
    rcases isInertEdge_or_isVerticalEdge f hf with ⟨y, z, g, hg, l, r, hw⟩ | ⟨a, ha⟩
    · have hl : w.1 = ((ComposableArrows.mk₁ g, constEdge l) : X _⦋1⦌) :=
        congrArg Prod.fst hw
      have := hv.1 r g hg l (hl ▸ h₁)
      have key : ∀ (x : (A : SSet.{0}) _⦋1⦌) (c : (Δ[q] : SSet.{0}) _⦋1⦌),
          x = ⟨w.1, h₁⟩ → c = w.2 →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app (m := op ⦋1⦌) (x, c))) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app (m := op ⦋1⦌) (⟨w.1, h₁⟩, w.2))) := by
        rintro x c rfl rfl hxc
        exact hxc
      exact key _ _ (Subtype.ext hl.symm) (congrArg Prod.snd hw).symm this
    · refine hv.2 ((⟨w.1, h₁⟩, w.2) : ((A : SSet.{0}) ⊗ Δ[q]) _⦋1⦌) ?_
      have h₀ := A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op h₁
      refine ⟨⟨_, h₀⟩, Subtype.ext ?_⟩
      show w.1 = constEdge (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op w.1)
      rw [ha]
      show _ = X.map _ (X.map _ (X.map _ a))
      rw [← X.map_comp_apply, ← X.map_comp_apply]
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map g.op a)
        (SimplexCategory.isTerminalZero.hom_ext _ _)
  · refine key₀ _ (cutFamilyIso_inv_hom _) ((mem_cutDomain_iff w).2 (Or.inr h₂))
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (hsu (w.1, ⟨w.2, h₂⟩)).symm ?_)
    rcases isInertEdge_or_isVerticalEdge f hf with ⟨y, z, g, hg, l, r, hw⟩ | ⟨a, ha⟩
    · have hr : w.2 = constEdge r := congrArg Prod.snd hw
      have h₀ : r ∈ K.obj (op ⦋0⦌) := by
        have := K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op h₂
        rw [hr] at this
        change (Δ[q] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
          ((Δ[q] : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op r) ∈ K.obj (op ⦋0⦌) at this
        rw [← (Δ[q] : SSet.{0}).map_comp_apply, ← op_comp,
          SimplexCategory.isTerminalZero.hom_ext
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _),
          op_id, (Δ[q] : SSet.{0}).map_id_apply] at this
        exact this
      have := hu.1 ⟨r, h₀⟩ l (ComposableArrows.mk₁ g)
        (isStronglyCocartesian_ι_forget_op k (cellularOver k) _) hg
      have key : ∀ (x : X _⦋1⦌) (c : (K : SSet.{0}) _⦋1⦌),
          x = w.1 → c = ⟨w.2, h₂⟩ →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (u.app (m := op ⦋1⦌) (x, c))) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (u.app (m := op ⦋1⦌) (w.1, ⟨w.2, h₂⟩))) := by
        rintro x c rfl rfl hxc
        exact hxc
      exact key _ _ (congrArg Prod.fst hw).symm (Subtype.ext hr.symm) this
    · exact hu.2 ((w.1, ⟨w.2, h₂⟩) : (X ⊗ (K : SSet.{0})) _⦋1⦌) ⟨a, ha⟩

/-- A family of algebras on the pieces which is one on all cellular maps over a subcomplex of the
parameters extends to a family of algebras on all cellular maps. -/
theorem EnMonoidalQuasicategory.exists_extension_cutFamily {q : ℕ}
    {K : (Δ[q] : SSet.{0}).Subcomplex}
    (u : NerveSection (fst (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) (K : SSet.{0}) ≫
      cellularProjection k ⦋b⦌) C.diagram)
    (v : NerveSection (fst ((cutPiecesLevel k b i m : SSet.{0})) (Δ[q] : SSet.{0}) ≫
      (cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) C.diagram)
    (hu : NerveSection.IsFamily (NerveSection.AtVertices NerveSection.IsCellularAlgebra ⦋b⦌) u)
    (hv : NerveSection.IsFamily IsPiecesAlgebraLevel v)
    (h : ∀ {l} (x : (cutPiecesLevel k b i m : SSet.{0}).obj l) (r : (K : SSet.{0}).obj l),
      u.app ((x.1, r) :
        ((nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ (K : SSet.{0})).obj l) =
        v.app ((x, r.1) : ((cutPiecesLevel k b i m : SSet.{0}) ⊗ (Δ[q] : SSet.{0})).obj l)) :
    ∃ t : NerveSection (fst (nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) (Δ[q] : SSet.{0}) ≫
        cellularProjection k ⦋b⦌) C.diagram,
      NerveSection.IsFamily (NerveSection.AtVertices NerveSection.IsCellularAlgebra ⦋b⦌) t ∧ t.along
          K.ι = u ∧
        t.restrictBase (cutPiecesLevel k b i m).ι = v := by
  let X := nerve (CellularOver k)ᵒᵖ ⊗ (Δ[b] : SSet.{0})
  let A := cutPiecesLevel k b i m
  let Q := ULift.{0} (Fin (b + 1) × Fin (q + 1))
  let e := cutFamilyIso k b q
  have hQ : ∀ {a c : Q} (f : a ≅ c), ∃ hac : a = c, f.hom = eqToHom hac := fun f ↦
    ⟨le_antisymm (leOfHom f.hom) (leOfHom f.inv), Subsingleton.elim _ _⟩
  obtain ⟨s, hsu, hsv⟩ := exists_cutSection u v h
  let V : MorphismProperty Q := fun a c _ ↦ a.down.1 = c.down.1
  obtain ⟨T, hT, hTe⟩ := C.exists_extension_cutPieces (k := k) (i := i) (m := m) hQ
    (K := cutParameters b K) V s fun f hf hm ↦
      isEquivalenceEdge_cutSection C hu hv s hsu hsv f hf hm
  let t : NerveSection (fst X (Δ[q] : SSet.{0}) ≫ cellularProjection k ⦋b⦌) C.diagram :=
    { app := fun x ↦ (T.pullback e.hom).app x, compat := fun g x ↦ (T.pullback e.hom).compat g x }
  have hedge : ∀ (w : (X ⊗ (Δ[q] : SSet.{0})) _⦋1⦌),
      IsInertOrVertical V (e.hom.app (op ⦋1⦌) w : ComposableArrows _ 1).hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) w)) := fun w hf ↦ by
    have key : ∀ (z : ComposableArrows ((CellularOver k)ᵒᵖ × Q) 1), IsInertOrVertical V z.hom →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌) z)) := fun z hz ↦ by
      obtain ⟨y, z, f, rfl⟩ := z.mk₁_surjective
      exact hTe f hz
    exact key _ hf
  refine ⟨t, ⟨fun r l z _ hz ↦ ?_, fun w ⟨a, ha⟩ ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨y, y', f, rfl⟩ := ComposableArrows.mk₁_surjective z
    exact hedge ((ComposableArrows.mk₁ f, constEdge l), constEdge r) (Or.inl ⟨hz, rfl, rfl⟩)
  · refine hedge w (Or.inr ⟨?_, ?_⟩)
    · have h₁ : w.1.1 = (nerve (CellularOver k)ᵒᵖ).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a.1 :=
        congrArg Prod.fst ha
      have key : ∀ z : ComposableArrows (CellularOver k)ᵒᵖ 1, z = constEdge a.1 →
          ∃ h, z.hom = eqToHom h := by
        rintro z rfl
        exact ⟨rfl, (a.1 : ComposableArrows (CellularOver k)ᵒᵖ 0).map_id _⟩
      exact key _ h₁
    · have h₂ : w.1.2 = constEdge a.2 := congrArg Prod.snd ha
      show w.1.2 0 = w.1.2 1
      rw [h₂]
      rfl
  · refine NerveSection.ext (funext fun l ↦ funext fun x ↦ eq_of_heq ?_)
    exact (heq_of_eq (hT ⟨_, (mem_cutDomain_iff (x.1, x.2.1)).2 (Or.inr x.2.2)⟩)).trans
      (heq_of_eq (hsu x))
  · refine NerveSection.ext (funext fun l ↦ funext fun x ↦ eq_of_heq ?_)
    exact (heq_of_eq (hT ⟨_, (mem_cutDomain_iff (x.1.1, x.2)).2 (Or.inl x.1.2)⟩)).trans
      (heq_of_eq (hsv x))

end Canon
