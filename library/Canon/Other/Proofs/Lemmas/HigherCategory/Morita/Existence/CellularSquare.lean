import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularPostcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CutFamily

/-!
# The cellular levels at a cut

Let a multi-simplex be cut at a vertex in one direction. Families of algebras on the cellular maps
into the two sides which agree on their meet form one family on the pieces of the cut, and in a
monoidal quasicategory it extends to the cellular maps into the whole, extending any given
extension over a subcomplex of the parameters.

## Main results

* `Canon.EnMonoidalQuasicategory.exists_lift_cellularSquare`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex
open NerveSection (familySpace familyMap AtVertices IsCellularAlgebra app_congr_heq)

variable {n : ℕ} {k k' kF kB k₀ : MultiSimplex n} {i : Fin n} {m : Fin ((k i).len + 1)}

/-- A map into `k` has a set as image in one direction and is onto in the others. -/
def MultiSimplex.IsSide (i : Fin n) (J : Set (Fin ((k i).len + 1))) (g : k' ⟶ k) : Prop :=
  Set.range (g i).toOrderHom = J ∧ ∀ j, j ≠ i → Function.Surjective (g j).toOrderHom

section

variable {g : k' ⟶ k} (hg : IsInert g) {J : Set (Fin ((k i).len + 1))}

/-- Cellular maps into a side have their values in it. -/
theorem valuesIn_cellularPostcomp (hs : IsSide i J g) (ψ : CellularOver k') :
    ValuesIn i J ((cellularPostcomp g hg).obj ψ) :=
  (range_cellularPostcomp hg hs.1 hs.2).subset ⟨ψ, rfl⟩

/-- A chain with values in a side comes from it. -/
theorem exists_chain_cellularPostcomp (hs : IsSide i J g) {l : ℕ}
    (x : ComposableArrows (CellularOver k)ᵒᵖ l) (h : ∀ j, ValuesIn i J (x.obj j).unop) :
    ∃ z : ComposableArrows (CellularOver k')ᵒᵖ l, z ⋙ (cellularPostcomp g hg).op = x :=
  NerveSection.exists_chain_eq _ x fun j ↦ by
    obtain ⟨ψ, hψ⟩ := (range_cellularPostcomp hg hs.1 hs.2).symm.subset (h j)
    exact ⟨op ψ, congrArg op hψ⟩

variable (b : ℕ)

/-- The cellular maps into a side, in the pieces. -/
def sideIncl (hs : IsSide i J g) (hJ : J = Set.Iic m ∨ J = Set.Ici m) :
    nerve (CellularOver k')ᵒᵖ ⊗ (Δ[b] : SSet.{0}) ⟶ (cutPiecesLevel k b i m : SSet.{0}) :=
  SSet.Subcomplex.lift (nerveMap (cellularPostcomp g hg).op ▷ (Δ[b] : SSet.{0})) (by
    rintro l _ ⟨x, rfl⟩
    rcases hJ with rfl | rfl
    exacts [Or.inl fun j ↦ valuesIn_cellularPostcomp hg hs _,
      Or.inr fun j ↦ valuesIn_cellularPostcomp hg hs _])

end

variable {gF : kF ⟶ k} {gB : kB ⟶ k} {hF : k₀ ⟶ kF} {hB : k₀ ⟶ kB} (hgF : IsInert gF)
  (hgB : IsInert gB) (hhF : IsInert hF) (hhB : IsInert hB) (hsF : IsSide i (Set.Iic m) gF)
  (hsB : IsSide i (Set.Ici m) gB) (hs₀ : IsSide i (Set.Iic m ∩ Set.Ici m) (hF ≫ gF))
  (hw : hF ≫ gF = hB ≫ gB) {b : ℕ}

/-- Every simplex of the pieces comes from one of the two sides. -/
theorem exists_sideIncl_preimage {Q : SSet.{0}} {l : SimplexCategoryᵒᵖ}
    (x : ((cutPiecesLevel k b i m : SSet.{0}) ⊗ Q).obj l) :
    (∃ y, (sideIncl hgF b hsF (Or.inl rfl) ▷ Q).app l y = x) ∨
      ∃ y, (sideIncl hgB b hsB (Or.inr rfl) ▷ Q).app l y = x := by
  obtain ⟨⟨⟨c, θ⟩, hc⟩, w⟩ := x
  rcases hc with hc | hc
  · obtain ⟨z, hz⟩ := exists_chain_cellularPostcomp hgF hsF c hc
    exact Or.inl ⟨((z, θ), w), Prod.ext (Subtype.ext (Prod.ext hz rfl)) rfl⟩
  · obtain ⟨z, hz⟩ := exists_chain_cellularPostcomp hgB hsB c hc
    exact Or.inr ⟨((z, θ), w), Prod.ext (Subtype.ext (Prod.ext hz rfl)) rfl⟩

include hw hs₀ in
/-- Families on the two sides agreeing on their meet are one section on the pieces. -/
theorem exists_section_pieces {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {q : SimplexCategory}
    (a : ((cellularLevels F kF).obj (op ⦋b⦌)).obj (op q))
    (a' : ((cellularLevels F kB).obj (op ⦋b⦌)).obj (op q))
    (h : (cellularRestrict F hF hhF (𝟙 ⦋b⦌)).app _ a =
      (cellularRestrict F hB hhB (𝟙 ⦋b⦌)).app _ a') :
    ∃ v : NerveSection (fst _ (SSet.stdSimplex.obj q) ≫
        (cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) F,
      v.restrictBase (sideIncl hgF b hsF (Or.inl rfl)) = a.1 ∧
        v.restrictBase (sideIncl hgB b hsB (Or.inr rfl)) = a'.1 := by
  let Q : SSet.{0} := SSet.stdSimplex.obj q
  let A : SSet.{0} := cutPiecesLevel k b i m
  let iF := sideIncl hgF b hsF (Or.inl rfl)
  let iB := sideIncl hgB b hsB (Or.inr rfl)
  let Y : Bool → SSet.{0} := fun o ↦ Bool.rec ((nerve (CellularOver kB)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q)
    ((nerve (CellularOver kF)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q) o
  let ψ : ∀ o, Y o ⟶ A ⊗ Q := fun o ↦ Bool.rec (iB ▷ Q) (iF ▷ Q) o
  let π : A ⊗ Q ⟶ nerve (MultiSimplex n)ᵒᵖ :=
    fst _ _ ≫ (cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌
  let r : ∀ o, NerveSection (ψ o ≫ π) F := fun o ↦ Bool.rec a'.1 a.1 o
  have mixed : ∀ {l} (y : ((nerve (CellularOver kF)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q).obj l)
      (y' : ((nerve (CellularOver kB)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q).obj l),
      (ψ true).app l y = (ψ false).app l y' → HEq (a.1.app y) (a'.1.app y') := by
    intro l y y' e
    have ex := congrArg (fun z : (A ⊗ Q).obj l ↦ z.1.1.1) e
    obtain ⟨z, hz⟩ := exists_chain_cellularPostcomp (hhF.comp hgF) hs₀
      (l := l.unop.len) ((y.1.1 : ComposableArrows _ _) ⋙ (cellularPostcomp gF hgF).op)
      fun j s ↦ ⟨valuesIn_cellularPostcomp hgF hsF _ s, by
        have := valuesIn_cellularPostcomp hgB hsB
          ((y'.1.1 : ComposableArrows _ l.unop.len).obj j).unop
        exact (congrArg (fun ψ ↦ ValuesIn i (Set.Ici m) ψ)
          (congrArg (fun x : ComposableArrows (CellularOver k)ᵒᵖ l.unop.len ↦ (x.obj j).unop)
            ex)).mpr this s⟩
    have h₁ : z ⋙ (cellularPostcomp hF hhF).op = y.1.1 :=
      chain_cellularPostcomp_injective hgF
        ((congrArg (fun G : CellularOver k₀ ⥤ CellularOver k ↦ z ⋙ G.op) (cellularPostcomp_comp hgF
            hhF)).trans hz)
    have h₂ : z ⋙ (cellularPostcomp hB hhB).op = y'.1.1 :=
      chain_cellularPostcomp_injective hgB ((congrArg (fun G : CellularOver k₀ ⥤ CellularOver k ↦ z
          ⋙ G.op)
        ((cellularPostcomp_comp hgB hhB).trans
          (cellularPostcomp_congr hw.symm _ (hhF.comp hgF)))).trans (hz.trans ex))
    let w : ((nerve (CellularOver k₀)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q).obj l := ((z, y.1.2), y.2)
    have hh := heq_of_eq (congrArg (fun s : NerveSection (fst _ Q ≫ cellularProjection k₀ ⦋b⦌) F ↦
      s.app w) (congrArg Subtype.val h))
    refine (app_congr_heq a.1 ?_).trans (hh.trans (app_congr_heq a'.1 ?_))
    · exact Prod.ext (Prod.ext h₁.symm (stdSimplex_map_id_app _).symm) rfl
    · exact Prod.ext (Prod.ext h₂
        ((stdSimplex_map_id_app _).trans (congrArg (fun z : (A ⊗ Q).obj l ↦ z.1.1.2) e)))
        (congrArg (fun z : (A ⊗ Q).obj l ↦ z.2) e)
  have hcov : ∀ {l} (x : (A ⊗ Q).obj l), ∃ o y, (ψ o).app l y = x := fun {l} x ↦
    (exists_sideIncl_preimage hgF hgB hsF hsB x).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  obtain ⟨s, hs⟩ := NerveSection.exists_of_cover (p := π) (F := F) ψ (Q := ⊤)
    (fun _ _ _ ↦ trivial) (fun {l} x _ ↦ hcov x) r fun o o' {l} y y' e ↦ match o, o', y, y', e with
      | true, true, y, y', e => app_congr_heq a.1 (Prod.ext (Prod.ext
          (chain_cellularPostcomp_injective hgF (congrArg (fun z : (A ⊗ Q).obj l ↦ z.1.1.1) e))
          (congrArg (fun z : (A ⊗ Q).obj l ↦ z.1.1.2) e))
          (congrArg (fun z : (A ⊗ Q).obj l ↦ z.2) e))
      | false, false, y, y', e => app_congr_heq a'.1 (Prod.ext (Prod.ext
          (chain_cellularPostcomp_injective hgB (congrArg (fun z : (A ⊗ Q).obj l ↦ z.1.1.1) e))
          (congrArg (fun z : (A ⊗ Q).obj l ↦ z.1.1.2) e))
          (congrArg (fun z : (A ⊗ Q).obj l ↦ z.2) e))
      | true, false, y, y', e => mixed y y' e
      | false, true, y, y', e => (mixed y' y e.symm).symm
  exact ⟨s.pullback (SSet.Subcomplex.topIso _).inv,
    NerveSection.ext (funext fun _ ↦ funext fun y ↦ hs true y),
    NerveSection.ext (funext fun _ ↦ funext fun y ↦ hs false y)⟩

/-- A section on the pieces whose restriction to a side is a family sends the edges at a vertex
from that side to equivalences. -/
theorem isEquivalenceEdge_sideIncl {g : k' ⟶ k} (hg : IsInert g)
    {J : Set (Fin ((k i).len + 1))} (hs : IsSide i J g) (hJ : J = Set.Iic m ∨ J = Set.Ici m)
    {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {q : SimplexCategory}
    (a : ((cellularLevels F k').obj (op ⦋b⦌)).obj (op q))
    (v : NerveSection (fst _ (SSet.stdSimplex.obj q) ≫
      (cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) F)
    (hva : v.restrictBase (sideIncl hg b hs hJ) = a.1)
    (e : ((cutPiecesLevel k b i m : SSet.{0}) ⊗ SSet.stdSimplex.obj q) _⦋1⦌)
    (c : (nerve (CellularOver k')ᵒᵖ ⊗ (Δ[b] : SSet.{0})) _⦋0⦌)
    (hc : e.1 = (cutPiecesLevel k b i m : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
      ((sideIncl hg b hs hJ).app _ c)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app (m := op ⦋1⦌) e)) := by
  obtain ⟨e₁, e₂⟩ := e
  let Z : SSet.{0} := nerve (CellularOver k')ᵒᵖ ⊗ (Δ[b] : SSet.{0})
  let σ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  obtain rfl : (sideIncl hg b hs hJ).app _ (Z.map σ c) = e₁ :=
    (NatTrans.naturality_apply (sideIncl hg b hs hJ) σ c).trans hc.symm
  let y : (Z ⊗ SSet.stdSimplex.obj q) _⦋1⦌ := (Z.map σ c, e₂)
  exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (congrArg (fun s ↦ s.app y) hva).symm (a.2.2 y ⟨c, rfl⟩)

include hw hs₀ in
/-- Families on the two sides agreeing on their meet are one family on the pieces. -/
theorem exists_family_pieces {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {q : SimplexCategory}
    (a : ((cellularLevels F kF).obj (op ⦋b⦌)).obj (op q))
    (a' : ((cellularLevels F kB).obj (op ⦋b⦌)).obj (op q))
    (h : (cellularRestrict F hF hhF (𝟙 ⦋b⦌)).app _ a =
      (cellularRestrict F hB hhB (𝟙 ⦋b⦌)).app _ a') :
    ∃ v : (familySpace ((cutPiecesLevel k b i m).ι ≫ cellularProjection k ⦋b⦌) F
        IsPiecesAlgebraLevel).obj (op q),
      v.1.restrictBase (sideIncl hgF b hsF (Or.inl rfl)) = a.1 ∧
        v.1.restrictBase (sideIncl hgB b hsB (Or.inr rfl)) = a'.1 := by
  let Q : SSet.{0} := SSet.stdSimplex.obj q
  let A : SSet.{0} := cutPiecesLevel k b i m
  let iF := sideIncl hgF b hsF (Or.inl rfl)
  let iB := sideIncl hgB b hsB (Or.inr rfl)
  obtain ⟨v, hva, hva'⟩ := exists_section_pieces hgF hgB hhF hhB hsF hsB hs₀ hw a a' h
  have key : ∀ z z' : (A ⊗ Q) _⦋1⦌, z = z' → SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app z)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (v.app z')) := by
    rintro z _ rfl hz
    exact hz
  have hinert : ∀ {k' : MultiSimplex n} {g : k' ⟶ k} (hg : IsInert g) {y y' : (CellularOver k)ᵒᵖ}
      {f : y ⟶ y'} (z : ComposableArrows (CellularOver k')ᵒᵖ 1),
      z ⋙ (cellularPostcomp g hg).op = ComposableArrows.mk₁ f → IsInert f.unop.hom.left →
      IsInert z.hom.unop.hom.left := by
    intro k' g hg y y' f z e hf
    exact (congrArg (fun x : ComposableArrows (CellularOver k)ᵒᵖ 1 ↦ IsInert x.hom.unop.hom.left)
      e).mpr hf
  refine ⟨⟨v, fun p {y₁ y₂} f hf l hmem ↦ ?_, fun e ⟨c, hc⟩ ↦ ?_⟩, hva, hva'⟩
  · rcases hmem with hmem' | hmem'
    · obtain ⟨z, hz⟩ := exists_chain_cellularPostcomp hgF hsF _ hmem'
      let y : ((nerve (CellularOver kF)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q) _⦋1⦌ :=
        ((z, constEdge l), constEdge p)
      exact key ((iF ▷ Q).app _ y) _ (Prod.ext (Subtype.ext (Prod.ext hz rfl)) rfl)
        (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
          (congrArg (fun s ↦ s.app y) hva).symm
          (a.2.1 p l z (isStronglyCocartesian_ι_forget_op _ _ _) (hinert hgF z hz hf)))
    · obtain ⟨z, hz⟩ := exists_chain_cellularPostcomp hgB hsB _ hmem'
      let y : ((nerve (CellularOver kB)ᵒᵖ ⊗ (Δ[b] : SSet.{0})) ⊗ Q) _⦋1⦌ :=
        ((z, constEdge l), constEdge p)
      exact key ((iB ▷ Q).app _ y) _ (Prod.ext (Subtype.ext (Prod.ext hz rfl)) rfl)
        (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
          (congrArg (fun s ↦ s.app y) hva').symm
          (a'.2.1 p l z (isStronglyCocartesian_ι_forget_op _ _ _) (hinert hgB z hz hf)))
  · rcases exists_sideIncl_preimage hgF hgB hsF hsB (l := op ⦋0⦌)
      ((c, Q.map (SimplexCategory.δ (n := 0) 0).op e.2) : (A ⊗ Q) _⦋0⦌) with ⟨y₀, hy₀⟩ | ⟨y₀, hy₀⟩
    · exact isEquivalenceEdge_sideIncl hgF hsF (Or.inl rfl) a v hva e y₀.1
        (hc.trans (congrArg (fun x : (A ⊗ Q) _⦋0⦌ ↦ A.map _ x.1) hy₀.symm))
    · exact isEquivalenceEdge_sideIncl hgB hsB (Or.inr rfl) a' v hva' e y₀.1
        (hc.trans (congrArg (fun x : (A ⊗ Q) _⦋0⦌ ↦ A.map _ x.1) hy₀.symm))

variable (C : EnMonoidalQuasicategory.{u} n)

include hgF hgB hsF hsB hs₀ hw in
/-- A map into the cellular levels on a subcomplex of a simplex and compatible maps into those of
the two sides extend to the simplex. -/
theorem EnMonoidalQuasicategory.exists_lift_cellularSquare {b q : SimplexCategory}
    {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex}
    (f : (Q : SSet.{u}) ⟶ (cellularLevels C.diagram k).obj (op b))
    (a : SSet.stdSimplex.obj q ⟶ (cellularLevels C.diagram kF).obj (op b))
    (a' : SSet.stdSimplex.obj q ⟶ (cellularLevels C.diagram kB).obj (op b))
    (hfa : f ≫ cellularRestrict C.diagram gF hgF (𝟙 b) = Q.ι ≫ a)
    (hfa' : f ≫ cellularRestrict C.diagram gB hgB (𝟙 b) = Q.ι ≫ a')
    (haa' : a ≫ cellularRestrict C.diagram hF hhF (𝟙 b) =
      a' ≫ cellularRestrict C.diagram hB hhB (𝟙 b)) :
    ∃ g : SSet.stdSimplex.obj q ⟶ (cellularLevels C.diagram k).obj (op b),
      Q.ι ≫ g = f ∧ g ≫ cellularRestrict C.diagram gF hgF (𝟙 b) = a ∧
        g ≫ cellularRestrict C.diagram gB hgB (𝟙 b) = a' := by
  obtain ⟨v, hva, hva'⟩ := exists_family_pieces (b := b.len) hgF hgB hhF hhB hsF hsB hs₀ hw
    (SSet.yonedaEquiv a) (SSet.yonedaEquiv a') ((SSet.yonedaEquiv_comp a _).symm.trans
      ((congrArg SSet.yonedaEquiv haa').trans (SSet.yonedaEquiv_comp a' _)))
  let A := cutPiecesLevel k b.len i m
  let P := familySpace (A.ι ≫ cellularProjection k ⦋b.len⦌) C.diagram IsPiecesAlgebraLevel
  let vt : SSet.stdSimplex.obj q ⟶ P := SSet.yonedaEquiv.symm v
  have hA : ∀ s, AtVertices IsCellularAlgebra ⦋b.len⦌ s →
      IsPiecesAlgebraLevel (k := k) (i := i) (m := m) (F := C.diagram) (s.pullback A.ι) :=
    fun s hs {_ _} f hf ↦ IsPiecesAlgebraLevel.of_atVertices hs f hf
  let R : (cellularLevels C.diagram k).obj (op b) ⟶ P := familyMap A.ι hA
  have side : ∀ {k' : MultiSimplex n} {g : k' ⟶ k} (hg : IsInert g) {J} (hs : IsSide i J g)
      (hJ : J = Set.Iic m ∨ J = Set.Ici m)
      (a : SSet.stdSimplex.obj q ⟶ (cellularLevels C.diagram k').obj (op b)),
      v.1.restrictBase (sideIncl hg b.len hs hJ) = (SSet.yonedaEquiv a).1 →
      ∀ {l} (x : (cellularLevels C.diagram k).obj (op b) |>.obj l)
        (θ : (SSet.stdSimplex.obj q).obj l),
        (cellularRestrict C.diagram g hg (𝟙 b)).app l x = a.app l θ →
        (R.app l x).1.restrictBase (sideIncl hg b.len hs hJ) =
          (vt.app l θ).1.restrictBase (sideIncl hg b.len hs hJ) := by
    intro k' g hg J hs hJ a ha l x θ e
    have ea : a.app l θ = ((cellularLevels C.diagram k').obj (op b)).map
        (SSet.stdSimplex.objEquiv θ).op (SSet.yonedaEquiv a) := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply a]
      rfl
    refine Eq.trans ?_ ((congrArg Subtype.val (e.trans ea)).trans
      (congrArg (fun s ↦ NerveSection.along s _) ha.symm))
    exact NerveSection.ext (funext fun _ ↦ funext fun y ↦ eq_of_heq (app_congr_heq x.1
      (Prod.ext (Prod.ext rfl (stdSimplex_map_id_app _).symm) rfl)))
  have hP : ∀ {l} {s t : P.obj l},
      s.1.restrictBase (sideIncl hgF b.len hsF (Or.inl rfl)) =
        t.1.restrictBase (sideIncl hgF b.len hsF (Or.inl rfl)) →
      s.1.restrictBase (sideIncl hgB b.len hsB (Or.inr rfl)) =
        t.1.restrictBase (sideIncl hgB b.len hsB (Or.inr rfl)) → s = t := by
    refine fun {l s t} h₁ h₂ ↦ Subtype.ext (NerveSection.ext (funext fun j ↦ funext fun x ↦ ?_))
    rcases exists_sideIncl_preimage hgF hgB hsF hsB x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg (fun s ↦ s.app y) h₁
    · exact congrArg (fun s ↦ s.app y) h₂
  have hfR : f ≫ R = Q.ι ≫ vt := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    hP (side hgF hsF (Or.inl rfl) a hva (f.app l x) x.1
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfa l) x))
      (side hgB hsB (Or.inr rfl) a' hva' (f.app l x) x.1
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfa' l) x))
  obtain ⟨g, hg, hgR⟩ := NerveSection.exists_lift_familyMap (φ := A.ι)
    hA f vt hfR
    fun u w hu hw' hagree ↦ C.exists_extension_cutFamily (q := q.len) u w hu hw' hagree
  refine ⟨g, hg, ?_, ?_⟩
  all_goals refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans (Subtype.ext ?_))
  all_goals
    have e : R.app _ (SSet.yonedaEquiv g) = v :=
      ((SSet.yonedaEquiv_comp g R).symm.trans (congrArg SSet.yonedaEquiv hgR)).trans
        (Equiv.apply_symm_apply _ _)
  · refine Eq.trans ?_ ((congrArg (fun s : P.obj (op q) ↦
      s.1.restrictBase (sideIncl hgF b.len hsF (Or.inl rfl))) e).trans hva)
    exact NerveSection.ext (funext fun _ ↦ funext fun y ↦ eq_of_heq (app_congr_heq
      (SSet.yonedaEquiv g).1 (Prod.ext (Prod.ext rfl (stdSimplex_map_id_app _)) rfl)))
  · refine Eq.trans ?_ ((congrArg (fun s : P.obj (op q) ↦
      s.1.restrictBase (sideIncl hgB b.len hsB (Or.inr rfl))) e).trans hva')
    exact NerveSection.ext (funext fun _ ↦ funext fun y ↦ eq_of_heq (app_congr_heq
      (SSet.yonedaEquiv g).1 (Prod.ext (Prod.ext rfl (stdSimplex_map_id_app _)) rfl)))

end Canon
