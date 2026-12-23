import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyLeftExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtensionExistence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftNerve

/-!
# Extending sections along vertical arrows

Let `j : D₀ ⥤ D` be full, faithful and injective on objects and let `W` be a class of arrows of `D`
with sources in the image. If for every other object `d` the arrows of `W` to `d` form a weakly
contractible category which is homotopy final among all arrows from the image to `d`, then the
sections which send `W` to equivalences are those left extended from `D₀`, and restriction of
families of them to `D₀` lifts against every inclusion into a simplex.

## Main definitions

* `Canon.NerveSection.IsVerticalData`
* `Canon.NerveSection.InvertsArrows`

## Main results

* `Canon.NerveSection.IsVerticalData.exists_extension`
* `Canon.NerveSection.IsVerticalData.exists_family_extension`
* `Canon.NerveSection.IsVerticalData.exists_lift_familyMap`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀] {G : D ⥤ I}
  {F : I ⥤ SSet.{u}} {j : D₀ ⥤ D} {W : MorphismProperty D}

/-- The arrows of `W` from the image of `j` to `d`. -/
abbrev vertical (j : D₀ ⥤ D) (W : MorphismProperty D) (d : D) :
    ObjectProperty (CostructuredArrow j d) :=
  fun x ↦ W x.hom

/-- The arrows of `W` start in the image of `j`; those to an object outside the image form a
weakly contractible category, final among all arrows from the image to it, whose arrows are in
`W`. -/
structure IsVerticalData (j : D₀ ⥤ D) (W : MorphismProperty D) : Prop where
  source : ∀ {x y : D} (f : x ⟶ y), W f → x ∈ Set.range j.obj
  contractible : ∀ d ∉ Set.range j.obj,
    IsWeakEquivalence (terminal.from (nerve (vertical j W d).FullSubcategory))
  final : ∀ d ∉ Set.range j.obj, ∀ x,
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (vertical j W d).ι)))
  inverted : ∀ d ∉ Set.range j.obj, ∀ {x y : (vertical j W d).FullSubcategory} (f : x ⟶ y),
    W (j.map f.hom.left)

/-- A section over a simplicial set over the nerve of `D` sends the edges over arrows of `W` to
equivalences. -/
def InvertsArrows (W : MorphismProperty D) {X : SSet.{0}} (φ : X ⟶ nerve D)
    (s : NerveSection (φ ≫ nerveMap G) F) : Prop :=
  ∀ e : X _⦋1⦌, W (φ.app (op ⦋1⦌) e : ComposableArrows D 1).hom →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))

/-- The leg at an arrow `x` to `d` of the cocone of a section at `d` is its value at `x`. -/
theorem leg_atObject (t : NerveSection (nerveMap G) F) {d : D} (x : CostructuredArrow j d) :
    (nerveCylinder.{u} _ ≫ atObject j d (t.pullback (nerveMap (commaProj j d)))).app (op ⦋1⦌)
      (⟨(nerve _).map (SimplexCategory.σ 0).op (ComposableArrows.mk₀ x)⟩,
        SSet.stdSimplex.objMk₁ 1) =
      t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ x.hom) := by
  have key : ∀ (w : ComposableArrows D 1), w = ComposableArrows.mk₁ x.hom →
      ∀ a : w.right ⟶ d, HEq a (𝟙 d) →
        (F.map (G.map a)).app (op ⦋1⦌) (t.app (m := op ⦋1⦌) w) =
          t.app (m := op ⦋1⦌) (ComposableArrows.mk₁ x.hom) := by
    rintro _ rfl a ha
    obtain rfl := eq_of_heq ha
    show (F.map (G.map (𝟙 d))).app (op ⦋1⦌) _ = _
    rw [G.map_id, F.map_id]
    rfl
  let w : ComposableArrows (Fin 2 × CostructuredArrow j d) 1 :=
    ((nerveCylinder.{u} (CostructuredArrow j d)).app (op ⦋1⦌)
      (⟨(nerve _).map (SimplexCategory.σ 0).op (ComposableArrows.mk₀ x)⟩,
        SSet.stdSimplex.objMk₁ 1)).down
  refine key (w ⋙ commaProj j d) ?_ ((commaToConst j d).app w.right) HEq.rfl
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

namespace IsVerticalData

variable (hV : IsVerticalData j W) (hF : ∀ i, SSet.Quasicategory (F.obj i))

include hV hF in
/-- A section sending the vertical arrows to equivalences is left extended. -/
theorem isLeftExtended [j.Full] [j.Faithful] {t : NerveSection (nerveMap G) F}
    (ht : InvertsArrows W (𝟙 (nerve D)) t) : t.IsLeftExtended j :=
  isLeftExtended_of_atObject t fun d c h ↦ by
    have := hF c
    by_cases hd : d ∈ Set.range j.obj
    · obtain ⟨d₀, rfl⟩ := hd
      exact isColimitCylinder_atObject_obj t d₀ h
    have hk : SSet.ι₁ ≫ nerveCylinder.{u} _ ≫
        atObject j d (t.pullback (nerveMap (commaProj j d))) ≫ F.map h =
          SSet.const ((F.map h).app _ (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))) := by
      rw [reassoc_of% ι₁_atObject t]
      exact SSet.const_comp _ _
    let ι := (vertical j W d).ι
    refine (SSet.IsColimitCylinder.precomp_iff hk (SSet.uliftFunctor.{u, 0}.map (nerveMap ι))
      fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final ι (hV.final d hd) H H').1
      (SSet.isColimitCylinder_of_equivalences
        (fun x ↦ isColimitCylinder_const (hV.contractible d hd) x) ?_ fun ⟨v⟩ ↦ ?_)
    · rw [SSet.ι₁_comp_assoc, hk, SSet.comp_const]
    · obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective v
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
        (SSet.isEquivalenceEdge_mk'_app (ht (ComposableArrows.mk₁ v.obj.hom) v.property) (F.map h))
      exact congrArg ((F.map h).app (op ⦋1⦌)) (leg_atObject t v.obj).symm

include hV hF in
/-- A section on the subcategory sending `W` to equivalences extends to one which is left
extended. -/
theorem exists_extension [j.Full] [j.Faithful] (hj : Function.Injective j.obj)
    (t₀ : NerveSection (nerveMap j ≫ nerveMap G) F) (h₀ : InvertsArrows W (nerveMap j) t₀) :
    ∃ t : NerveSection (nerveMap G) F, t.IsLeftExtended j ∧
      ∀ {m} (x : (nerve D₀).obj m), HEq (t.app ((nerveMap j).app m x)) (t₀.app x) := by
  refine exists_leftExtension_of_colimits hF j hj t₀ fun d hd ↦ ?_
  have := hF (G.obj d)
  let ι := (vertical j W d).ι
  have hK := hV.contractible d hd
  let f : SSet.uliftFunctor.{u, 0}.obj (nerve (vertical j W d).FullSubcategory) ⟶ F.obj (G.obj d) :=
    SSet.uliftFunctor.{u, 0}.map (nerveMap ι) ≫ leftDiagram j d t₀
  have hf : ∀ e, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (f.app (op ⦋1⦌) e)) := fun ⟨e⟩ ↦ by
    let w : ComposableArrows (vertical j W d).FullSubcategory 1 := e
    exact SSet.isEquivalenceEdge_mk'_app
      (h₀ (w ⋙ ι ⋙ CostructuredArrow.proj j d) (hV.inverted d hd w.hom)) _
  obtain ⟨z, k', h₀', h₁', hk'⟩ := SSet.exists_cylinder_of_equivalences
    (isWeakEquivalence_terminalFrom_uliftNerve hK) f hf
  obtain ⟨k, hk₀, hk₁, hk⟩ := SSet.exists_cylinder_extension_final ι (hV.final d hd)
    (leftDiagram j d t₀) h₀' h₁'
  refine ⟨z, SSet.Homotopy.ofCylinder k hk₀ hk₁, fun c h ↦ ?_⟩
  have := hF c
  exact hk (F.map h) (SSet.isColimitCylinder_of_equivalences
    (fun x ↦ isColimitCylinder_const hK x)
    (by rw [← Category.assoc, h₁', SSet.const_comp]) fun x ↦
      SSet.isEquivalenceEdge_mk'_app (hk' _) (F.map h))

include hV hF in
/-- A left extended section whose restriction sends `W` to equivalences does so itself. -/
theorem invertsArrows [j.Full] [j.Faithful] {t : NerveSection (nerveMap G) F}
    (ht : t.IsLeftExtended j) (h₀ : InvertsArrows W (nerveMap j) (t.pullback (nerveMap j))) :
    InvertsArrows W (𝟙 (nerve D)) t := by
  intro e he
  let w : ComposableArrows D 1 := e
  change W w.hom at he
  by_cases hw : w.right ∈ Set.range j.obj
  · obtain ⟨z, hz⟩ := exists_chain_eq j w fun i ↦ by
      fin_cases i
      · exact hV.source _ he
      · exact hw
    obtain rfl : e = (nerveMap j).app (op ⦋1⦌) z := hz.symm
    exact h₀ z he
  obtain ⟨d₀, d, f, rfl⟩ : ∃ (d₀ : D₀) (d' : D) (f : j.obj d₀ ⟶ d'),
      e = ComposableArrows.mk₁ f := by
    obtain ⟨x, y, f, hf⟩ := w.mk₁_surjective
    obtain ⟨d₀, rfl⟩ := hV.source _ (show W f by rw [hf] at he; exact he)
    exact ⟨d₀, y, f, hf⟩
  replace hw : d ∉ Set.range j.obj := hw
  have := hF (G.obj d)
  let ι := (vertical j W d).ι
  have hK := hV.contractible d hw
  let β : commaProj j d ⋙ G ⟶ (Functor.const _).obj (G.obj d) :=
    { app := fun x ↦ G.map ((commaToConst j d).app x) ≫ 𝟙 _
      naturality := fun x y g ↦ by
        simp only [Category.comp_id, Functor.const_obj_map, Functor.comp_map, ← G.map_comp]
        exact (congrArg G.map (((commaToConst j d).naturality g).trans (Category.comp_id _))).trans
          (Category.comp_id _).symm }
  have hβ : ∀ x : CostructuredArrow j d, HEq (β.app (1, x)) (𝟙 (G.obj d)) := fun x ↦
    heq_of_eq ((Category.comp_id _).trans (G.map_id d))
  obtain ⟨H, hH, hη⟩ := ht d (G.obj d) (𝟙 _) β hβ
  replace hH : H.h = nerveCylinder _ ≫ atObject j d (t.pullback (nerveMap (commaProj j d))) :=
    hH.trans (congrArg (nerveCylinder _ ≫ ·)
      ((pushforwardNerve_eq_atObject _ (𝟙 _) β hβ).trans (by rw [F.map_id, Category.comp_id])))
  have hcol : SSet.IsColimitCylinder H.h _ := ⟨_, H, rfl, hη⟩
  have hp := hcol.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap ι))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final ι (hV.final d hw) H H'
  rw [hH] at hp
  let v : (vertical j W d).FullSubcategory := ⟨CostructuredArrow.mk f, he⟩
  have hleg := hp.isEquivalenceEdge_leg (isWeakEquivalence_terminalFrom_uliftNerve hK)
    (fun x ↦ isColimitCylinder_const hK x) (fun ⟨a⟩ ↦ ?_) ⟨ComposableArrows.mk₀ v⟩
  · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (leg_atObject t (CostructuredArrow.mk f)) hleg
  · let a' : ComposableArrows (vertical j W d).FullSubcategory 1 := a
    rw [SSet.ι₀_comp_assoc]
    have h := h₀ (a' ⋙ ι ⋙ CostructuredArrow.proj j d) (hV.inverted d hw a'.hom)
    let b : ComposableArrows (Fin 2 × CostructuredArrow j d) 1 :=
      ((nerveCylinder.{u} _).app (op ⦋1⦌)
        ((SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app (op ⦋1⦌) ⟨a' ⋙ ι⟩)).down
    have hb : b ⋙ commaProj j d = a' ⋙ ι ⋙ CostructuredArrow.proj j d ⋙ j :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ g ↦ heq_of_eq (Category.id_comp _)
    have key : ∀ (p q : ComposableArrows D 1), p = q →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) q)) →
        ∀ g : G.obj p.right ⟶ G.obj d,
          SSet.IsEquivalenceEdge_o
            (SSet.Edge.mk' ((F.map g).app (op ⦋1⦌) (t.app (m := op ⦋1⦌) p))) := by
      rintro p _ rfl hp g
      exact SSet.isEquivalenceEdge_mk'_app hp _
    exact key _ _ hb h _

include hV in
/-- Every object outside the image receives a vertical arrow. -/
theorem exists_vertical (d : D) (hd : d ∉ Set.range j.obj) :
    ∃ (d₀ : D₀) (f : j.obj d₀ ⟶ d), W f := by
  obtain ⟨c, -⟩ := (hV.contractible d hd).bijective_mapπ₀.2
    (SSet.π₀.mk ((terminal.from (Δ[0] : SSet.{0})).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _))))
  obtain ⟨v, -⟩ := c.mk_surjective
  exact ⟨_, (nerveEquiv v).obj.hom, (nerveEquiv v).property⟩

end IsVerticalData

variable {B : SSet.{0}}

/-- A family which at every parameter sends `W` to equivalences and whose restriction to the
image is a family sends the edges at every object to equivalences. -/
theorem IsVerticalData.isFamily (hV : IsVerticalData j W)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) {t : NerveSection (fst (nerve D) B ≫ nerveMap G) F}
    (ht : ∀ b, InvertsArrows W (𝟙 (nerve D)) (t.atParam b))
    (ht' : IsFamily (InvertsArrows W (nerveMap j)) (t.restrictBase (nerveMap j))) :
    IsFamily (InvertsArrows W (𝟙 (nerve D))) t := by
  refine ⟨ht, fun ⟨x, b⟩ ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective a
  obtain rfl : x = _ := ha
  have hσ : ∀ (c : D) (w : (nerve D) _⦋0⦌), w = ComposableArrows.mk₀ c →
      (nerve D).σ 0 w =
        (nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ c) :=
    fun c w hw ↦ congr_arg₂ (fun g a ↦ (nerve D).map (Quiver.Hom.op g) a)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _) hw
  have hj₀ : ∀ d₀, (nerveMap j).app (op ⦋1⦌) ((nerve D₀).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ d₀)) =
        (nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ (j.obj d₀)) :=
    fun d₀ ↦ (NatTrans.naturality_apply (nerveMap j) _ _).trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  by_cases hd : d ∈ Set.range j.obj
  · obtain ⟨d₀, rfl⟩ := hd
    exact InvertsPair.congr (hj₀ d₀) rfl (ht'.2 (_, b) ⟨_, rfl⟩)
  obtain ⟨d₀, f, hf⟩ := hV.exists_vertical d hd
  have hf' : ∀ i, InvertsPair t (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) (B.σ 0 (B.δ i b)) :=
    fun i ↦ InvertsPair.congr rfl (congrArg (fun g ↦ B.map (Quiver.Hom.op g) (B.δ i b))
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) (ht (B.δ i b) (ComposableArrows.mk₁ f) hf)
  have hc : InvertsPair t ((nerve D).σ 0 ((nerve D).δ 1 (ComposableArrows.mk₁ f))) b :=
    InvertsPair.congr ((hj₀ d₀).trans
      (hσ _ ((nerve D).δ 1 (ComposableArrows.mk₁ f)) (ComposableArrows.ext₀ rfl)).symm) rfl
      (ht'.2 (_, b) ⟨_, rfl⟩)
  exact InvertsPair.congr (hσ d ((nerve D).δ 0 (ComposableArrows.mk₁ f))
    (ComposableArrows.ext₀ rfl)) rfl
    ((isEquivalenceEdge_diagonal_iff hF (hf' 1)).1
      (isEquivalenceEdge_diagonal_of_last hF hc (hf' 0)))

/-- A family over a subcomplex of parameters sending `W` to equivalences at each of them and one
on the subcategory over all of them, agreeing where both are defined, extend to a family. -/
theorem IsVerticalData.exists_family_extension (hV : IsVerticalData j W)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) [j.Full] [j.Faithful]
    (hj : Function.Injective j.obj) {B : SSet.{0}} {K : B.Subcomplex}
    (u : NerveSection (fst (nerve D) (K : SSet.{0}) ≫ nerveMap G) F)
    (v : NerveSection (fst (nerve D₀) B ≫ nerveMap j ≫ nerveMap G) F)
    (hu : ∀ a, InvertsArrows W (𝟙 (nerve D)) (u.atParam a))
    (hv : IsFamily (InvertsArrows W (nerveMap j)) v)
    (h : ∀ {k} (x : (nerve D₀).obj k) (b : (K : SSet.{0}).obj k),
      u.app (((nerveMap j).app k x, b) : (nerve D ⊗ _).obj k) =
        v.app ((x, b.1) : (nerve D₀ ⊗ B).obj k)) :
    ∃ t : NerveSection (fst (nerve D) B ≫ nerveMap G) F,
      IsFamily (InvertsArrows W (𝟙 (nerve D))) t ∧ t.along K.ι = u ∧
        t.restrictBase (nerveMap j) = v := by
  let sB : NerveSection (nerveMap j ▷ B ≫ fst (nerve D) B ≫ nerveMap G) F :=
    { app := fun {k} x ↦ v.app x
      compat := fun {k k'} g x ↦ v.compat g x }
  obtain ⟨t, htu, htv, ht⟩ := exists_leftExtension hF j hj K.ι u sB
    (fun {m} x ↦ heq_of_eq (h x.1 x.2)) (fun a ↦ hV.isLeftExtended hF (hu a))
    (fun b ↦ hV.exists_extension hF hj _ (hv.1 b))
  have htv' : t.restrictBase (nerveMap j) = v :=
    NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (htv x))
  refine ⟨t, hV.isFamily hF (fun b ↦ hV.invertsArrows hF (ht b) ?_) (htv'.symm ▸ hv),
    NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (htu x)), htv'⟩
  have := hv.1 b
  rw [← htv'] at this
  exact this

/-- Restriction of families sending `W` to equivalences to the subcategory lifts against every
inclusion of a subcomplex into a simplex. -/
theorem IsVerticalData.exists_lift_familyMap (hV : IsVerticalData j W)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) [j.Full] [j.Faithful]
    (hj : Function.Injective j.obj) {q : SimplexCategory}
    {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex}
    (hP : ∀ s : NerveSection (nerveMap G) F, InvertsArrows W (𝟙 (nerve D)) s →
      InvertsArrows W (nerveMap j) (s.pullback (nerveMap j)))
    (f : (Q : SSet.{u}) ⟶ familySpace (nerveMap G) F (InvertsArrows W (𝟙 (nerve D))))
    (v : SSet.stdSimplex.obj q ⟶
      familySpace (nerveMap j ≫ nerveMap G) F (InvertsArrows W (nerveMap j)))
    (w : f ≫ familyMap (nerveMap j) hP = Q.ι ≫ v) :
    ∃ g : SSet.stdSimplex.obj q ⟶ familySpace (nerveMap G) F (InvertsArrows W (𝟙 (nerve D))),
      Q.ι ≫ g = f ∧ g ≫ familyMap (nerveMap j) hP = v :=
  NerveSection.exists_lift_familyMap hP f v w fun u v hu hv h ↦
    hV.exists_family_extension hF hj u v hu.1 hv h

end Canon.NerveSection
