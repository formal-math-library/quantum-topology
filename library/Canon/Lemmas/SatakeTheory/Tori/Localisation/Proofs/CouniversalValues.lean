import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.SatakeTheory.Tori.Localisation.FibreAdjuncts
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalCounit

/-!
# Universal arrows of sections with couniversal values

Let `F` be left adjoint to `G` over `N(D)`, where `F` is an equivalence over `N(D)` followed by a
map `g`, and let `Θ` be a fully faithful functor to the sections along a fibred category `π`.  If
every object of its source has a universal arrow from a section composed with `g` whose values are
couniversal in their fibres, then `Θ` followed by composition with `G` is fully faithful.

## Main results

* `SatakeTheory.SectionFamily.isFullyFaithful_comp_map_of_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

section Couniversal

variable {A B C : SSet.{u}} [Quasicategory A] [Quasicategory B] [Quasicategory C]

omit [Quasicategory B] [Quasicategory C] in
/-- A composite on morphisms of homotopy categories. -/
theorem mapHomotopyCategory_map_comp (f : A ⟶ B) (g : B ⟶ C)
    {x y : HomotopyCategory ((truncation 2).obj A)} (k : x ⟶ y) :
    (mapHomotopyCategory ((truncation 2).map g)).map
        ((mapHomotopyCategory ((truncation 2).map f)).map k) =
      (mapHomotopyCategory ((truncation 2).map (f ≫ g))).map k := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
  obtain ⟨k, rfl⟩ := TwoCells.exists_homMk_eq k
  exact ((congrArg _ (Truncated.mapHomotopyCategory_homMk _ _)).trans
    (Truncated.mapHomotopyCategory_homMk _ _)).trans (Truncated.mapHomotopyCategory_homMk _ _).symm

/-- A fully faithful functor carries universal arrows to universal arrows. -/
theorem isUniversalArrow_map {p : A ⟶ B} {b : B _⦋0⦌} {a : A _⦋0⦌} {e : Edge b (p.app _ a)}
    (he : IsUniversalArrow p e) {g : B ⟶ C} (hg : InfinityCat.IsFullyFaithful g) :
    IsUniversalArrow (p ≫ g) (d := a) (e.map g) :=
  IsUniversalArrow.comp_of_compStruct (e₁ := Edge.id (g.app _ b))
    (isUniversalArrow_id_of_isHomotopyEquivalence g (isFullyFaithful_iff.1 hg b)) he
    (Edge.CompStruct.idComp _)

/-- **Couniversal arrows for a composite** with a fully faithful functor are those for the second
functor, up to an invertible arrow. -/
theorem bijective_map_comp_of_compStruct {t : A ⟶ B} (ht : InfinityCat.IsFullyFaithful t)
    {g : B ⟶ C} {f : A ⟶ C} (hf : f = t ≫ g) {a : A _⦋0⦌} {b : B _⦋0⦌} {ν : Edge (t.app _ a) b}
    (hν : InfinityCat.IsInvertibleEdge ν) {c : C _⦋0⦌} {θ : Edge (g.app _ b) c}
    (h : ∀ z, Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj B) z ⟶
      HomotopyCategory.mk b => (mapHomotopyCategory ((truncation 2).map g)).map k ≫
        HomotopyCategory.homMk θ.toTruncated)
    {e : Edge (f.app _ a) c} {e' : Edge (g.app _ (t.app _ a)) c} (he : e.edge = e'.edge)
    (s : Edge.CompStruct (ν.map g) θ e') (z) :
    Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj A) z ⟶
      HomotopyCategory.mk a => (mapHomotopyCategory ((truncation 2).map f)).map k ≫
        HomotopyCategory.homMk e.toTruncated := by
  subst hf
  obtain rfl : e = e' := Edge.ext he
  have hi := (isInvertibleEdge_iff_isIso_class ν).1 hν
  refine (congrArg Function.Bijective (funext fun k => ?_)).mp ((h (t.app _ z)).comp
    (((isIso_iff_yoneda_map_bijective _).1 hi (HomotopyCategory.mk (t.app _ z))).comp
      (MappingClass.bijective_map_of_isHomotopyEquivalence t (isFullyFaithful_iff.1 ht z a))))
  have k₁ : (mapHomotopyCategory ((truncation 2).map g)).map
      (HomotopyCategory.homMk ν.toTruncated) ≫ HomotopyCategory.homMk θ.toTruncated =
        HomotopyCategory.homMk e.toTruncated :=
    (congrArg (· ≫ _) (Truncated.mapHomotopyCategory_homMk _ _)).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩)
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg₂ CategoryStruct.comp (mapHomotopyCategory_map_comp t g k) k₁))

/-- Couniversal arrows go along a fully faithful functor. -/
theorem bijective_map_comp_of_isFullyFaithful {g : B ⟶ C} (hg : InfinityCat.IsFullyFaithful g)
    {f : A ⟶ B} {p : A ⟶ C} (hp : p = f ≫ g) {v : A _⦋0⦌} {w : B _⦋0⦌} {θ : Edge (f.app _ v) w}
    {z : HomotopyCategory ((truncation 2).obj A)} (h : Function.Bijective
      fun k : z ⟶ HomotopyCategory.mk v => (mapHomotopyCategory ((truncation 2).map f)).map k ≫
        HomotopyCategory.homMk θ.toTruncated)
    {e : Edge (p.app _ v) (g.app _ w)} (he : e.edge = g.app _ θ.edge) : Function.Bijective
      fun k : z ⟶ HomotopyCategory.mk v => (mapHomotopyCategory ((truncation 2).map p)).map k ≫
        HomotopyCategory.homMk e.toTruncated := by
  subst hp
  obtain rfl : e = θ.map g := Edge.ext he
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
  refine (congrArg Function.Bijective (funext fun k => ?_)).mp
    ((MappingClass.bijective_map_of_isHomotopyEquivalence g
      (isFullyFaithful_iff.1 hg (f.app _ z) w)).comp h)
  exact (Functor.map_comp _ _ _).trans (congrArg₂ CategoryStruct.comp
    (mapHomotopyCategory_map_comp f g k) (Truncated.mapHomotopyCategory_homMk _ _))

omit [Quasicategory C] in
/-- Couniversal arrows for an equivalence followed by a functor are couniversal for the functor. -/
theorem bijective_map_of_isEquivalence_comp {f : A ⟶ B} (hf : IsEquivalence f) {g : B ⟶ C}
    {v : A _⦋0⦌} {w : C _⦋0⦌} {e : Edge (g.app _ (f.app _ v)) w}
    (h : ∀ z : HomotopyCategory ((truncation 2).obj A), Function.Bijective
      fun k : z ⟶ HomotopyCategory.mk v =>
        (mapHomotopyCategory ((truncation 2).map (f ≫ g))).map k ≫
          HomotopyCategory.homMk e.toTruncated) (z : HomotopyCategory ((truncation 2).obj B)) :
    Function.Bijective fun k : z ⟶ HomotopyCategory.mk (f.app _ v) =>
      (mapHomotopyCategory ((truncation 2).map g)).map k ≫
        HomotopyCategory.homMk e.toTruncated := by
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
  obtain ⟨z', i, hi⟩ := hf.exists_invertible_edge z
  have hi' := (SSet.isInvertibleEdge_iff_isIso_homMk i).1 hi
  let ι := asIso (HomotopyCategory.homMk i.toTruncated)
  let G := mapHomotopyCategory ((truncation 2).map g)
  have h₁ : Function.Bijective fun k : HomotopyCategory.mk (f.app _ z') ⟶ HomotopyCategory.mk _ =>
      G.map k ≫ HomotopyCategory.homMk e.toTruncated := by
    refine (Function.Bijective.of_comp_iff _ (MappingClass.bijective_map_of_isHomotopyEquivalence f
      (isFullyFaithful_iff.1 hf.isFullyFaithful_mapSpace z' v))).1
        ((congrArg Function.Bijective (funext fun k => ?_)).mp (h (HomotopyCategory.mk z')))
    exact congrArg (· ≫ _) (mapHomotopyCategory_map_comp f g k).symm
  refine (congrArg Function.Bijective (funext fun k => ?_)).mp
    ((G.mapIso ι).homFromEquiv.symm.bijective.comp (h₁.comp ι.homFromEquiv.bijective))
  have e₁ : G.map ι.hom ≫ G.map (ι.inv ≫ k) = G.map k := by
    rw [← G.map_comp, ι.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)

end Couniversal

namespace SectionFamily

/-- The value at a vertex of sections that are composed with a map. -/
theorem fibreMap_map_fibreValue {S T E E' : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {p' : E' ⟶ T}
    {s : S _⦋0⦌} {f : E ⟶ E'} (hf : f ≫ p' = p) (x : (fibre t s : SSet.{u}) _⦋0⦌) :
    fibreMap (map f hf) (map_proj f hf) s ≫ fibreValue x =
      fibreValue x ≫ InfinityCat.fibreMap f hf _ :=
  (cancel_mono (fibre p' _).ι).1 (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun X =>
    fibreEval_map X ((SSet.const x).app _ X) hf)

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} [π.IsFibered]
  {M N : SSet.QCat.{u}} {m : M.obj ⟶ nerve D} {n : N.obj ⟶ nerve D} {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m n) {L : SSet.{u}} {l : L ⟶ nerve D}
  {t : M.obj ⟶ L} (ht : t ≫ l = m) {g : L ⟶ N.obj} (hg : g ≫ n = l) {s : (nerve O) _⦋0⦌}
  {A U : SSet.{u}} [Quasicategory A] [Quasicategory U] {p : A ⟶ U}
  {Θ : U ⟶ fibre (proj (nerveMap π) n) s}

/-- **Fully faithful functors to sections from couniversal values.** -/
theorem isFullyFaithful_comp_map_of_fibre (hm : IsCoCartesianFibration m) (hn : InnerFibration n)
    (hl : InnerFibration l) (hF : t ≫ g = F.hom)
    (hft : ∀ x, InfinityCat.IsFullyFaithful (InfinityCat.fibreMap t ht x))
    (hΘ : InfinityCat.IsFullyFaithful Θ)
    (h : ∀ a : A _⦋0⦌, ∃ (V₀ : (fibre (proj (nerveMap π) m) s : SSet.{u}) _⦋0⦌)
      (V : (fibre (proj (nerveMap π) l) s : SSet.{u}) _⦋0⦌)
      (ν : Edge ((fibreMap (map t ht) (map_proj _ _) s).app _ V₀) V) (u₀ : U _⦋0⦌)
      (θ : Edge u₀ (p.app _ a)), InfinityCat.IsInvertibleEdge ν ∧ IsUniversalArrow p θ ∧
        (fibreMap (map g hg) (map_proj _ _) s).app _ V = Θ.app _ u₀ ∧
          ∀ x : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌,
            ∃ f : Edge ((InfinityCat.fibreMap g hg _).app _ ((fibreValue x).app _ V))
                ((fibreValue x).app _ (Θ.app _ (p.app _ a))),
              f.edge = ((θ.map Θ).map (fibreValue x)).edge ∧
                ∀ z, Function.Bijective fun k : HomotopyCategory.mk
                    (V := (truncation 2).obj (fibre l _ : SSet.{u})) z ⟶ HomotopyCategory.mk _ =>
                  (mapHomotopyCategory ((truncation 2).map (InfinityCat.fibreMap g hg _))).map k ≫
                    HomotopyCategory.homMk f.toTruncated) :
    InfinityCat.IsFullyFaithful ((p ≫ Θ) ≫ fibreMap (map G.hom hadj.2.1) (map_proj _ _) s) := by
  have := innerFibration_proj (π := π) hm.1
  have := innerFibration_proj (π := π) hn
  have := innerFibration_proj (π := π) hl
  have := hm.1
  have hF' : map (t := nerveMap π) F.hom hadj.1 = map t ht ≫ map g hg := by
    rw [← map_comp]
    congr 1
    exact hF.symm
  refine isFullyFaithful_comp_map hadj hm hn fun a => ?_
  obtain ⟨V₀, V, ν, u₀, θ, hν, hθ, hV, hval⟩ := h a
  have hs : fibreMap (map (t := nerveMap π) F.hom hadj.1) (map_proj _ _) s =
      fibreMap (map t ht) (map_proj _ _) s ≫ fibreMap (map g hg) (map_proj _ _) s := by
    rw [← InfinityCat.fibreMap_comp]
    congr 1
  let e₁ : Edge ((fibreMap (map F.hom hadj.1) (map_proj _ _) s).app _ V₀) (Θ.app _ u₀) :=
    (ν.map (fibreMap (map g hg) (map_proj _ _) s)).ofEq
      (congrArg (fun f => f.app _ V₀) hs).symm hV
  have h₁ : InfinityCat.IsInvertibleEdge e₁ := by
    obtain ⟨I⟩ := (hν.map (fibreMap (map g hg) (map_proj _ _) s)).nonempty_invStruct
    exact CoreKan.isInvertibleEdge_of_invStruct (I.ofEq rfl)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := (fibre (proj (nerveMap π) n) s : SSet.{u}))
    (x := _) (y := Θ.app _ (p.app _ a)) (HomotopyCategory.homMk e₁.toTruncated ≫
      HomotopyCategory.homMk (θ.map Θ).toTruncated)
  refine ⟨V₀, e, (isUniversalArrow_map hθ hΘ).comp_left h₁ he.symm, fun x => ?_⟩
  obtain ⟨f, hf, hb⟩ := hval x
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₁ (θ.map Θ) e).2 he.symm
  have hx : InfinityCat.fibreMap F.hom hadj.1 ((fibre (nerveMap π) s).ι.app _ x) =
      InfinityCat.fibreMap t ht _ ≫ InfinityCat.fibreMap g hg _ := by
    rw [← InfinityCat.fibreMap_comp]
    congr 1
    exact hF.symm
  let νx : Edge ((InfinityCat.fibreMap t ht _).app _ ((fibreValue x).app _ V₀))
      ((fibreValue x).app _ V) := (ν.map (fibreValue x)).ofEq
    (congrArg (fun f => f.app _ V₀) (fibreMap_map_fibreValue ht x)) rfl
  let ex : Edge ((InfinityCat.fibreMap F.hom hadj.1 _).app _ ((fibreValue x).app _ V₀))
      ((fibreValue x).app _ (Θ.app _ (p.app _ a))) := (e.map (fibreValue x)).ofEq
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
  refine exists_isIso_homEquiv_of_fibre hadj ex (bijective_map_comp_of_compStruct (hft _) hx hνx hb
    (e' := ex.ofEq (congrArg (fun f => f.app _ ((fibreValue x).app _ V₀)) hx) rfl) rfl
    ((c.map (fibreValue x)).ofEq ?_ hf.symm rfl))
  exact congrArg (fun f => f.app _ ν.edge) (fibreMap_map_fibreValue hg x)

end SectionFamily

end SatakeTheory
