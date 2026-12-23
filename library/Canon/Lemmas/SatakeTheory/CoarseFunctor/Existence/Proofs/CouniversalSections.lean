import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.OfMarks

/-!
# Sections with couniversal values come from modules

Let `F` be left adjoint to `G` over `N(D)`.  An arrow of sections from `F V` to `W` whose values are
couniversal in their fibres gives an equivalence of `V` with `G W`.  So a section of colours comes
from a module of a second family if its values there have such an arrow to this module.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.5.

## Main results

* `SatakeTheory.SectionFamily.exists_edge_of_couniversal`: the equivalence of sections.
* `SatakeTheory.ColourEmbedding.mem_fibrewiseImage_of_adjoint`: sections of colours.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits LanglandsStatement

noncomputable section

namespace SatakeTheory

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SectionFamily

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} [π.IsFibered]
  {M N : SSet.QCat.{u}} {m : M.obj ⟶ nerve D} {n : N.obj ⟶ nerve D} {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m n) {L : SSet.{u}} {l : L ⟶ nerve D}
  {t : M.obj ⟶ L} (ht : t ≫ l = m) {g : L ⟶ N.obj} (hg : g ≫ n = l) {s : (nerve O) _⦋0⦌}

/-- **Arrows of sections with couniversal values** have invertible adjuncts. -/
theorem exists_edge_of_couniversal (hm : IsCoCartesianFibration m) (hn : InnerFibration n)
    (hl : InnerFibration l) (hF : t ≫ g = F.hom)
    (hft : ∀ x, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap t ht x))
    {V₀ : (fibre (proj (nerveMap π) m) s : SSet.{u}) _⦋0⦌}
    {V : (fibre (proj (nerveMap π) l) s : SSet.{u}) _⦋0⦌}
    {ν : Edge ((fibreMap (map t ht) (map_proj _ _) s).app _ V₀) V}
    (hν : InfinityCat.IsInvertibleEdge ν) {W : (fibre (proj (nerveMap π) n) s : SSet.{u}) _⦋0⦌}
    (θ : Edge ((fibreMap (map g hg) (map_proj _ _) s).app _ V) W)
    (h : ∀ x : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌,
      ∃ f : Edge ((InfinityCat.fibreMap g hg _).app _ ((fibreValue x).app _ V))
          ((fibreValue x).app _ W), f.edge = (θ.map (fibreValue x)).edge ∧
        ∀ z, Function.Bijective fun k : HomotopyCategory.mk
            (V := (truncation 2).obj (fibre l _ : SSet.{u})) z ⟶ HomotopyCategory.mk _ =>
          (mapHomotopyCategory ((truncation 2).map (InfinityCat.fibreMap g hg _))).map k ≫
            HomotopyCategory.homMk f.toTruncated) :
    ∃ e : Edge V₀ ((fibreMap (map G.hom hadj.2.1) (map_proj _ _) s).app _ W),
      InfinityCat.IsInvertibleEdge e := by
  have := innerFibration_proj (π := π) hm.1
  have := innerFibration_proj (π := π) hn
  have := innerFibration_proj (π := π) hl
  have := hm.1
  have hF' : map (t := nerveMap π) F.hom hadj.1 = map t ht ≫ map g hg := by
    rw [← map_comp]
    congr 1
    exact hF.symm
  have hs : fibreMap (map (t := nerveMap π) F.hom hadj.1) (map_proj _ _) s =
      fibreMap (map t ht) (map_proj _ _) s ≫ fibreMap (map g hg) (map_proj _ _) s := by
    rw [← InfinityCat.fibreMap_comp]
    congr 1
  let e₁ : Edge ((fibreMap (map F.hom hadj.1) (map_proj _ _) s).app _ V₀)
      ((fibreMap (map g hg) (map_proj _ _) s).app _ V) :=
    (ν.map (fibreMap (map g hg) (map_proj _ _) s)).ofEq
      (congrArg (fun f => f.app _ V₀) hs).symm rfl
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (fibre (proj (nerveMap π) n) s : SSet.{u}))
    (x := _) (y := W) (HomotopyCategory.homMk e₁.toTruncated ≫
      HomotopyCategory.homMk θ.toTruncated)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₁ θ e).2 he.symm
  obtain ⟨a, ha, -⟩ := exists_fibreAdjunction (t := nerveMap π) hadj s
  have hi := isIso_homEquiv_of_fibreValue hadj hm a ha e fun x => by
    obtain ⟨f, hf, hb⟩ := h x
    have hx : InfinityCat.fibreMap F.hom hadj.1 ((fibre (nerveMap π) s).ι.app _ x) =
        InfinityCat.fibreMap t ht _ ≫ InfinityCat.fibreMap g hg _ := by
      rw [← InfinityCat.fibreMap_comp]
      congr 1
      exact hF.symm
    let νx : Edge ((InfinityCat.fibreMap t ht _).app _ ((fibreValue x).app _ V₀))
        ((fibreValue x).app _ V) := (ν.map (fibreValue x)).ofEq
      (congrArg (fun f => f.app _ V₀) (fibreMap_map_fibreValue ht x)) rfl
    let ex : Edge ((InfinityCat.fibreMap F.hom hadj.1 _).app _ ((fibreValue x).app _ V₀))
        ((fibreValue x).app _ W) := (e.map (fibreValue x)).ofEq
      (congrArg (fun f => f.app _ V₀) (fibreMap_map_fibreValue hadj.1 x)) rfl
    have hνx : InfinityCat.IsInvertibleEdge νx := by
      obtain ⟨I⟩ := (hν.map (fibreValue x)).nonempty_invStruct
      exact CoreKan.isInvertibleEdge_of_invStruct (I.ofEq rfl)
    have : Quasicategory (fibre m ((fibre (nerveMap π) s).ι.app _ x) : SSet.{u}) :=
      quasicategory_fibre _ _
    have : Quasicategory (fibre n ((fibre (nerveMap π) s).ι.app _ x) : SSet.{u}) :=
      quasicategory_fibre _ _
    have : Quasicategory (fibre l ((fibre (nerveMap π) s).ι.app _ x) : SSet.{u}) :=
      quasicategory_fibre _ _
    refine exists_isIso_homEquiv_of_fibre hadj ex (bijective_map_comp_of_compStruct (hft _) hx hνx
      hb (e' := ex.ofEq (congrArg (fun f => f.app _ ((fibreValue x).app _ V₀)) hx) rfl) rfl
      ((c.map (fibreValue x)).ofEq ?_ hf.symm rfl))
    exact congrArg (fun f => f.app _ ν.edge) (fibreMap_map_fibreValue hg x)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := (fibre (proj (nerveMap π) m) s : SSet.{u}))
    (x := V₀) (y := (fibreMap (map G.hom hadj.2.1) (map_proj _ _) s).app _ W)
    (a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V₀) (HomotopyCategory.mk W)
      (HomotopyCategory.homMk e.toTruncated))
  exact ⟨b, (isInvertibleEdge_iff_isIso_class b).2 (hb ▸ hi)⟩

end SectionFamily

namespace ColourEmbedding

variable {E R K : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
  {r : R ⟶ nerve FactorisationOperad.{w}} {col : E ⟶ R} (Y : ColourEmbedding q r col)
  {s : (nerve PlainOperator.{w}) _⦋0⦌}

/-- **Sections that are the universal colours of a module** come from it. -/
theorem mem_fibrewiseImage_of_adjoint {j : K ⟶ fibre q s}
    {Θ : K ⟶ fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
      (pullback.snd q (nerveMap LabelledOperator.relabel))) s}
    (h : AreNaturallyEquivalent
      (j ≫ fibreMap (SectionFamily.lift Y.restrict Y.restrict_comp) (SectionFamily.lift_proj _ _) s)
      Θ) (d : K _⦋0⦌) {V : (fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
        (pullback.snd r (nerveMap LabelledOperator.colours))) s : SSet.{w}) _⦋0⦌}
    {e : Edge V
      ((fibreMap (SectionFamily.map Y.adjoint Y.isOver.2.1) (SectionFamily.map_proj _ _) s).app _
        (Θ.app _ d))} (he : InfinityCat.IsInvertibleEdge e) :
    V.1 ∈ fibrewiseImage (SectionFamily.proj _ _) Y.map := by
  have h₁ := h.comp_right
    (fibreMap (SectionFamily.map Y.adjoint Y.isOver.2.1) (SectionFamily.map_proj _ _) s)
  rw [Category.assoc, ← Y.fibreMap_map_eq] at h₁
  obtain ⟨e₁, he₁⟩ := h₁.exists_edge d
  exact ⟨s, V, j.app _ d, rfl,
    ⟨(nonempty_hoIso_of_edge e₁ he₁).some ≪≫ (nonempty_hoIso_of_edge e he).some.symm⟩⟩

end ColourEmbedding

end SatakeTheory

end
