import Canon.Lemmas.MainEquivalence.Families.UniversalReadings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.ConstantPullback
import Canon.Lemmas.SatakeTheory.HeckeAssembly.UniversalRestrict

/-!
# Universal arrows out of tuples of sections

Single sections are tuples in one position.  So an arrow from a tuple of sections over one space to
an inverse image is universal when it is a universal arrow to a single section followed by a
universal arrow of sections.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalOver_of_underlyingEquivalence`: the same for symmetric
  monoidal infinity-categories and functors that are equivalences on single objects.
* `SatakeTheory.MainEquivalence.isUniversalOver_of_sections`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Monoidal

variable {C D C' D' : SymmetricMonoidalInfinityCategory.{w}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {f' : C'.total ⟶ D'.total}
  (hf' : IsSymmetricMonoidalFunctor C' D' f') {s : C.total ⟶ C'.total} (hs : s ≫ C'.proj = C.proj)
  {t : D.total ⟶ D'.total} (ht : t ≫ D'.proj = D.proj) (w : s ≫ f' = f ≫ t)

include hf' w in
/-- **A universal arrow out of a tuple followed by the image of a universal arrow** along functors
that are equivalences on single objects is universal. -/
theorem isUniversalOver_of_underlyingEquivalence (hs' : IsEquivalence (underlyingMap s hs))
    (ht' : IsEquivalence (underlyingMap t ht)) {o : (underlying C.proj : SSet.{w}) ⟶ C'.total}
    (ho : (underlying C.proj).ι ≫ s = o) {o' : (underlying D.proj : SSet.{w}) ⟶ D'.total}
    (ho' : (underlying D.proj).ι ≫ t = o') {x : D'.total _⦋0⦌}
    {m : (underlying D.proj : SSet.{w}) _⦋0⦌} {n : (underlying C.proj : SSet.{w}) _⦋0⦌}
    {θ : Edge x (o'.app _ m)} (hθ : IsCoCartesianEdge D'.proj θ.edge)
    {d : Edge m ((underlyingFunctor hf).hom.app _ n)}
    (hd : (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
      (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated))
    {r : Edge x (o'.app _ ((underlyingFunctor hf).hom.app _ n))}
    (T : Edge.CompStruct θ (d.map o') r) {a : FinPtd.{w}} {φ : a ⟶ FinPtd.of.{w} 1}
    (hφ : D'.proj.app _ θ.edge = ComposableArrows.mk₁ φ)
    {x' : ((truncation 2).obj D'.total).HomotopyCategory}
    {y' : ((truncation 2).obj C'.total).HomotopyCategory} (hx' : x' = HomotopyCategory.mk x)
    (hy' : y' = HomotopyCategory.mk (o.app _ n))
    {r' : x' ⟶ (mapHomotopyCategory ((truncation 2).map f')).obj y'}
    (hr' : r' ≍ HomotopyCategory.homMk r.toTruncated) :
    IsUniversalOver (homotopyIndex D'.proj) (homotopyIndex C'.proj)
      (mapHomotopyCategory ((truncation 2).map f')) φ (𝟙 _) r' := by
  subst ho ho' hx' hy'
  let U := underlyingMap t ht
  let U' := underlyingMap s hs
  have sq : (underlyingFunctor hf).hom ≫ U = U' ≫ (underlyingFunctor hf').hom :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun v => Subtype.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app w d) v.1).symm
  have : (mapHomotopyCategory ((truncation 2).map U)).IsEquivalence :=
    isEquivalence_hoFunctor_map ht'
  have : (mapHomotopyCategory ((truncation 2).map U')).IsEquivalence :=
    isEquivalence_hoFunctor_map hs'
  have sq' : HoCat.functor (underlyingFunctor hf) ⋙ mapHomotopyCategory ((truncation 2).map U) =
      mapHomotopyCategory ((truncation 2).map U') ⋙ HoCat.functor (underlyingFunctor hf') :=
    (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun g =>
      mapHomotopyCategory ((truncation 2).map g)) sq).trans (mapHomotopyCategory_comp _ _))
  have h₂ : U.app (op ⦋0⦌) ((underlyingFunctor hf).hom.app _ n) =
      (underlyingFunctor hf').hom.app (op ⦋0⦌) (U'.app _ n) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋0⦌)) n
  let d₁ : Edge (U.app (op ⦋0⦌) m) ((underlyingFunctor hf').hom.app _ (U'.app _ n)) :=
    Edge.mk (d.map U).edge (d.map U).src_eq ((d.map U).tgt_eq.trans h₂)
  have hd₁ : (HoCat.functor (underlyingFunctor hf')).IsUniversalArrowTo
      (M := HomotopyCategory.mk (U.app (op ⦋0⦌) m)) (N := HomotopyCategory.mk (U'.app (op ⦋0⦌) n))
        (HomotopyCategory.homMk d₁.toTruncated) := by
    have h := (Functor.IsUniversalArrowTo.map_equivalence_iff (eqToIso sq')
      (M := HomotopyCategory.mk m) (N := HomotopyCategory.mk n)
        (HomotopyCategory.homMk d.toTruncated)).2 hd
    refine (congrArg _ ?_).mp h
    rw [eqToIso.hom, eqToHom_app]
    exact eq_of_heq ((comp_eqToHom_heq _ _).trans (homMk_heq rfl h₂ (d.map U) d₁ rfl))
  let r₁ : Edge x ((underlyingFunctor hf').hom.app (op ⦋0⦌) (U'.app _ n)).1 :=
    Edge.mk r.edge r.src_eq (r.tgt_eq.trans (congrArg Subtype.val h₂))
  have hr : HomotopyCategory.homMk θ.toTruncated ≫
      HomotopyCategory.homMk (d₁.map (underlying D'.proj).ι).toTruncated =
        HomotopyCategory.homMk r₁.toTruncated :=
    (TwoCells.nonempty_compStruct_iff θ _ r₁).1 ⟨Edge.CompStruct.mk T.simplex T.d₂ T.d₀ T.d₁⟩
  have hφ' : (homotopyIndex D'.proj).IsHomLift φ (edgeClass D' θ) :=
    isHomLift_homMk (projNerve D') θ φ hφ
  have key := isUniversalOver_of_underlying hf' (M := U.app (op ⦋0⦌) m) (N := U'.app (op ⦋0⦌) n)
    θ hθ hφ' d₁ hd₁ (𝟙 _) fun i => ⟨i, rfl⟩
  have e : r' = HomotopyCategory.homMk r₁.toTruncated :=
    eq_of_heq (hr'.trans (homMk_heq rfl (congrArg Subtype.val h₂) r r₁ rfl))
  rw [e, ← hr]
  exact key

end Monoidal

variable {B E Z Z' : SSet.{w}} {b : Z ⟶ B} {b' : Z' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]
  {q : Z ⟶ Z'} {hqb : q ≫ b' = b}

/-- **A universal arrow of tuples followed by a universal arrow of sections** is universal for the
pullback of tuples. -/
theorem isUniversalOver_of_sections (hb : leftFibrations b) (hb' : leftFibrations b')
    (hq : IsCoCartesianFamily p) {f : sectionsOn p b' ⟶ sectionsOn p b}
    (hfq : sectionsPullback p q hqb = f)
    (hf : IsSymmetricMonoidalFunctor ⟨_, _, hq.isSymmetricMonoidal_sections b'⟩
      ⟨_, _, hq.isSymmetricMonoidal_sections b⟩ f)
    {x : (constantFamily b p) _⦋0⦌}
    {m : (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    {n : (underlying (coCartesianSectionsProj p (b' ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    {θ : Edge x ((constantFamily.ofSections b p).app _ m)}
    (hθ : IsCoCartesianEdge (constantFamily.proj b p) θ.edge)
    {d : Edge m ((underlyingFunctor hf).hom.app _ n)}
    (hd : (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
      (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated))
    {r : Edge x ((constantFamily.ofSections b p).app _ ((underlyingFunctor hf).hom.app _ n))}
    (T : Edge.CompStruct θ (d.map (constantFamily.ofSections b p)) r)
    {a : FinPtd.{w}} {φ : a ⟶ FinPtd.of.{w} 1}
    (hφ : (constantFamily.proj b p).app _ θ.edge = ComposableArrows.mk₁ φ)
    {x' : ((truncation 2).obj (constantFamily b p)).HomotopyCategory}
    {y' : ((truncation 2).obj (constantFamily b' p)).HomotopyCategory}
    (hx' : x' = HomotopyCategory.mk x)
    (hy' : y' = HomotopyCategory.mk ((constantFamily.ofSections b' p).app _ n))
    {t : x' ⟶ (mapHomotopyCategory ((truncation 2).map
      (constantFamily.pullback b' p q hqb))).obj y'}
    (ht : t ≍ HomotopyCategory.homMk r.toTruncated) :
    IsUniversalOver (homotopyIndex (constantFamily.proj b p))
      (homotopyIndex (constantFamily.proj b' p))
      (mapHomotopyCategory ((truncation 2).map (constantFamily.pullback b' p q hqb))) φ (𝟙 _)
        t := by
  subst hfq hx'
  have hp := hq.1
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hq
  obtain ⟨e, he, -, hpull, hone⟩ := exists_constantTuples hp hpart
  exact isUniversalOver_of_underlyingEquivalence (C' := constantMonoidal hb' hp hpart)
    (D' := constantMonoidal hb hp hpart) hf
    ⟨rfl, fun _ => isCoCartesianEdge_constantPullback hb' hb hp hpart _ _⟩ (he b') (he b)
    (hpull b' b q hqb) (isEquivalence_underlyingMap_of_ofSections hb' hp hpart (he b') (hone b'))
    (isEquivalence_underlyingMap_of_ofSections hb hp hpart (he b) (hone b)) (hone b') (hone b) hθ hd
    T hφ rfl hy' ht

end SatakeTheory.MainEquivalence

end
