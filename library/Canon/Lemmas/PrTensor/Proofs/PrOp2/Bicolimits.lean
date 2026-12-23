/-
Bicolimits of small diagrams of locally presentable linear categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Existence
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Universal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Colimits.Bicolimit
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NerveDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ImageCocone
import Canon.Lemmas.Links3.Proofs.Category.PresentableLinear
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Bicolimits of small diagrams of locally presentable linear categories

The bicategory of locally presentable `k`-linear categories and cocontinuous linear functors, with
all natural transformations as 2-cells, has the bicolimits of the diagrams on the nerve of a small
category: those of the bicategory with the natural isomorphisms as 2-cells.

* `PrTensor.diag`: the diagram in the bicategory with the natural isomorphisms as 2-cells.
* `PrTensor.cocone`: the cocone on the diagram of 2-cells that a cocone there gives.
* `PrTensor.isBicolimit_cocone`: the cocone of a bicolimit is a bicolimit cocone.
-/

universe w

open CategoryTheory CategoryTheory.Limits Bicategory Simplicial SSet
open ComparisonTheorems.TCPresentation Published2.DuskinNerve
open FactorizationHomology.Bridge (ofPr toPr)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace PrTensor

variable {k : Type w} [CommRing k]

variable (k) in
/-- The invertible 2-cells of `Pr k` as 2-cells of the bicategory without the others. -/
def ofPith : Pseudofunctor (Pith (Pr.{w, w, w + 1} k))
    (Canon.PresentableLinearCategory.{w, w, w + 1} k) where
  obj C := ofPr C.as
  map F := (Published3.Links.PresentableLinear.homEquiv _ _).symm F.of
  map₂ η := (Published3.Links.PresentableLinear.hom₂Equiv _ _).symm η.iso
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := Canon.PresentableLinearCategory.hom₂_ext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := Canon.PresentableLinearCategory.hom₂_ext fun _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator _ _ H := Canon.PresentableLinearCategory.hom₂_ext fun X => by
    change 𝟙 _ = 𝟙 _ ≫ H.of.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor F := Canon.PresentableLinearCategory.hom₂_ext fun _ =>
    ((Category.id_comp _).trans ((Category.comp_id _).trans (F.of.functor.map_id _))).symm
  map₂_right_unitor _ := Canon.PresentableLinearCategory.hom₂_ext fun _ =>
    ((Category.id_comp _).trans (Category.id_comp _)).symm

variable {J : Type w} [SmallCategory J]
  (F : StrictlyUnitaryPseudofunctor (LocallyDiscrete (AsSmall.{w + 2} J)) (Pr.{w, w, w + 1} k))

/-- A 2-cell of a locally discrete bicategory goes to an equality. -/
theorem map₂_eq_eqToHom {C : Type*} [Category C] {B : Type*} [Bicategory B]
    (F : Pseudofunctor (LocallyDiscrete C) B) {x y : LocallyDiscrete C} {f g : x ⟶ y} (η : f ⟶ g)
    (h : F.map f = F.map g) : F.map₂ η = eqToHom h := by
  obtain rfl := LocallyDiscrete.eq_of_hom η
  obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
  exact F.map₂_id f

/-- The pseudofunctor on the small category, for one on the same category in a larger universe. -/
def lower : Pseudofunctor (LocallyDiscrete J) (Pr.{w, w, w + 1} k) :=
  LocallyDiscrete.mkPseudofunctor (fun j => F.obj ⟨AsSmall.up.obj j⟩)
    (fun f => F.map (AsSmall.up.map f).toLoc) (fun j => F.mapId ⟨AsSmall.up.obj j⟩)
    (fun f g => F.mapComp (AsSmall.up.map f).toLoc (AsSmall.up.map g).toLoc)
    (fun f g h => (F.map₂_associator (AsSmall.up.map f).toLoc (AsSmall.up.map g).toLoc
      (AsSmall.up.map h).toLoc).symm.trans (map₂_eq_eqToHom F.toPseudofunctor _ _))
    (fun f => (F.map₂_left_unitor (AsSmall.up.map f).toLoc).symm.trans
      (map₂_eq_eqToHom F.toPseudofunctor _ _))
    (fun f => (F.map₂_right_unitor (AsSmall.up.map f).toLoc).symm.trans
      (map₂_eq_eqToHom F.toPseudofunctor _ _))

variable (J) in
/-- The 2-cells of a locally discrete bicategory are invertible. -/
theorem isLocallyGroupoid_locallyDiscrete : IsLocallyGroupoid (LocallyDiscrete J) :=
  fun _ _ => ⟨fun _ => inferInstance⟩

/-- The pseudofunctor on the small category to the bicategory with the natural isomorphisms as
2-cells. -/
abbrev diag : Pseudofunctor (LocallyDiscrete J) (Canon.PresentableLinearCategory.{w, w, w + 1} k) :=
  haveI := isLocallyGroupoid_locallyDiscrete J
  (Pith.pseudofunctorToPith (lower F)).comp (ofPith k)

open FactorizationHomology.Bridge in
/-- The functors of a composite are compared by the comparison of the given pseudofunctor. -/
theorem pushComp_diag {i j l : J} (f : i ⟶ j) (g : j ⟶ l)
    (a : F.obj ⟨AsSmall.up.obj i⟩) :
    (pushComp (diag F) f g).hom.app a =
      (F.mapComp (AsSmall.up.map f).toLoc (AsSmall.up.map g).toLoc).hom.app a := by
  exact Category.comp_id _

section

variable {F} {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
  (σ : diag F ⟶ Canon.constPseudofunctor _ D)

/-- The 1-cells of the cocone of a transformation. -/
def coconeLeg (x : AsSmall.{w + 2} J) : F.obj ⟨x⟩ ⟶ toPr D :=
  Published3.Links.PresentableLinear.homEquiv _ _ (σ.app ⟨AsSmall.down.obj x⟩)

open FactorizationHomology.Bridge in
/-- The 2-cells of the cocone of a transformation. -/
def coconeCell {x y : AsSmall.{w + 2} J} (f : x ⟶ y) :
    F.map f.toLoc ≫ coconeLeg σ y ≅ coconeLeg σ x :=
  Pr.Hom.mkIso (natIso σ (AsSmall.down.map f))

open FactorizationHomology.Bridge in
/-- The 2-cells of the cocone of a transformation are compatible with composition. -/
theorem coconeCell_comp {x y z : AsSmall.{w + 2} J} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (e : f.toLoc ≫ g.toLoc = h.toLoc) :
    (F.mapComp' f.toLoc g.toLoc h.toLoc e).inv ▷ coconeLeg σ z ≫ (coconeCell σ h).hom =
      (α_ _ _ _).hom ≫ F.map f.toLoc ◁ (coconeCell σ g).hom ≫ (coconeCell σ f).hom := by
  obtain rfl : f ≫ g = h := congrArg (fun u => u.as) e
  refine NatTrans.ext (funext fun a => ?_)
  have h := (natIso_comp σ (AsSmall.down.map f) (AsSmall.down.map g) a).trans
    (congrArg (fun u => (coconeLeg σ z).functor.map u ≫ _)
      (pushComp_diag F (AsSmall.down.map f) (AsSmall.down.map g) a))
  have e' : F.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc e = F.mapComp f.toLoc g.toLoc :=
    F.mapComp'_eq_mapComp f.toLoc g.toLoc
  have h₂ : (F.mapComp' f.toLoc g.toLoc (f ≫ g).toLoc e).inv.app a ≫
      (F.mapComp f.toLoc g.toLoc).hom.app a = 𝟙 _ := by
    rw [e']
    exact congrArg (fun η => NatTrans.app η a) (F.mapComp f.toLoc g.toLoc).inv_hom_id
  have key : ∀ {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B] (T : A ⥤ B) {p q : A}
      {i : p ⟶ q} {j : q ⟶ p} {r t : B} {m : T.obj q ⟶ t} {n : T.obj p ⟶ r} {o : r ⟶ t},
      i ≫ j = 𝟙 _ → m = T.map j ≫ n ≫ o → T.map i ≫ m = 𝟙 _ ≫ n ≫ o := by
    intro A B _ _ T p q i j r t m n o hij hm
    rw [hm, ← T.map_comp_assoc, hij, T.map_id]
  exact key (coconeLeg σ z).functor h₂ h

/-- The cocone on a diagram of locally presentable categories that a transformation gives. -/
def cocone : (⟨nerveDiagram F⟩ : Diagrams (nerve (AsSmall.{w + 2} J)) (Pr.{w, w, w + 1} k)) ⟶
    Diagrams.const _ (toPr D) :=
  Diagrams.ofCells (fun x => coconeLeg σ (nerveEquiv x)) (fun e => coconeCell σ (nerve.homEquiv e))
    fun t => coconeCell_comp σ (congrArg Quiver.Hom.toLoc (nerve.homEquiv_comp t))

/-- Every arrow of the shape is the arrow of an edge. -/
theorem exists_edge {i j : J} (f : i ⟶ j) : ∃ e : Edge (X := nerve (AsSmall.{w + 2} J))
    (nerveEquiv.symm (AsSmall.up.obj i)) (nerveEquiv.symm (AsSmall.up.obj j)),
      AsSmall.down.map (nerve.homEquiv e) = f :=
  ⟨nerve.edgeMk (AsSmall.up.map f), congrArg AsSmall.down.map (nerve.homEquiv_edgeMk _)⟩

/-- The components of the 2-cells of the cocone composed with a functor. -/
theorem cell_comp_app {Z : Pr.{w, w, w + 1} k} (g : toPr D ⟶ Z)
    {x y : (nerve (AsSmall.{w + 2} J)) _⦋0⦌} (e : Edge x y) (a : F.obj ⟨nerveEquiv x⟩) :
    NatTrans.app (Diagrams.cell (cocone σ ≫ Diagrams.constMap _ g) e).hom a =
      g.functor.map (NatTrans.app (coconeCell σ (nerve.homEquiv e)).hom a) := by
  refine (congrArg (fun u => NatTrans.app u a)
    ((Diagrams.cell_comp_constMap (cocone σ) g e).trans
      (congrArg (fun u => _ ≫ Iso.hom u ▷ g) (Diagrams.cell_ofCells e)))).trans ?_
  exact Category.id_comp _

open FactorizationHomology.Bridge in
/-- Every modification between the composites of the cocone of a bicolimit with two functors is that
of a unique natural transformation. -/
theorem exists_fullyFaithful_post (hσ : Canon.IsBicolimit σ) {Z : Pr.{w, w, w + 1} k}
    {g g' : toPr D ⟶ Z} (m : cocone σ ≫ Diagrams.constMap _ g ⟶ cocone σ ≫ Diagrams.constMap _ g') :
    ∃! θ : g ⟶ g', (Diagrams.post (cocone σ) Z).map θ = m := by
  have h := existsUnique_natTrans_of_restrictions hσ
    (φ := (Published3.Links.PresentableLinear.homEquiv D (ofPr Z)).symm g)
    (ψ := (Published3.Links.PresentableLinear.homEquiv D (ofPr Z)).symm g')
    (fun i => m.app (nerveEquiv.symm ⟨i⟩)) fun {i j} f X => by
      obtain ⟨e, rfl⟩ := exists_edge f
      have h := congrArg (fun u => NatTrans.app u X) (Diagrams.comm m e)
      exact (congrArg (_ ≫ ·) (cell_comp_app σ g' e X).symm).trans
        (h.trans (congrArg (· ≫ _) (cell_comp_app σ g e X)))
  obtain ⟨θ, hθ, huniq⟩ := h
  refine ⟨θ, Diagrams.modification_ext fun x => ?_, fun θ' hθ' => huniq θ' fun i X => ?_⟩
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact NatTrans.ext (funext fun X => hθ (AsSmall.down.obj x) X)
  · exact congrArg (fun m => NatTrans.app (m.app (nerveEquiv.symm (AsSmall.up.obj i))) X) hθ'

section

variable {Z : Pr.{w, w, w + 1} k}
  (G : (⟨nerveDiagram F⟩ : Diagrams (nerve (AsSmall.{w + 2} J)) (Pr.{w, w, w + 1} k)) ⟶
    Diagrams.const _ Z)

/-- The 1-cell of a cocone at an object. -/
abbrev legAt (x : AsSmall.{w + 2} J) : F.obj ⟨x⟩ ⟶ Z :=
  Diagrams.leg G (nerveEquiv.symm x)

/-- The 2-cell of a cocone at an arrow. -/
def cellAt {x y : AsSmall.{w + 2} J} (f : x ⟶ y) : F.map f.toLoc ≫ legAt G y ≅ legAt G x :=
  Equiv.piCongrLeft (fun f : x ⟶ y => F.map f.toLoc ≫ legAt G y ≅ legAt G x)
    (nerve.homEquiv (x := nerveEquiv.symm x) (y := nerveEquiv.symm y))
    (fun e => Diagrams.cell G e) f

/-- The 2-cell at the arrow of an edge. -/
theorem cellAt_homEquiv {x y : AsSmall.{w + 2} J}
    (e : Edge (X := nerve (AsSmall.{w + 2} J)) (nerveEquiv.symm x) (nerveEquiv.symm y)) :
    cellAt G (nerve.homEquiv e) = Diagrams.cell G e :=
  Equiv.piCongrLeft_apply_apply (fun f : x ⟶ y => F.map f.toLoc ≫ legAt G y ≅ legAt G x) _ _ _

/-- The 2-cell at an identity is the comparison of the pseudofunctor. -/
theorem cellAt_id (x : AsSmall.{w + 2} J) (a : F.obj ⟨x⟩) :
    NatTrans.app (cellAt G (𝟙 x)).hom a =
      (legAt G x).functor.map (NatTrans.app (F.mapId ⟨x⟩).hom a) := by
  have key : ∀ (f : x ⟶ x) (h : F.map f.toLoc = 𝟙 _), f = nerve.homEquiv (.id (nerveEquiv.symm x)) →
      (cellAt G f).hom = eqToHom h ▷ legAt G x ≫ (λ_ _).hom := by
    rintro _ h rfl
    exact (congrArg Iso.hom (cellAt_homEquiv G _)).trans ((Diagrams.cell_id G _).trans
      (congrArg (· ≫ _) (eqToHom_whiskerRight h _).symm))
  rw [F.mapId_eq_eqToIso]
  exact (congrArg (fun u => NatTrans.app u a)
    (key _ (F.map_id _) (nerve.homEquiv_id (nerveEquiv.symm x)).symm)).trans (Category.comp_id _)

/-- The 2-cell at a composite. -/
theorem cellAt_comp {x y z : AsSmall.{w + 2} J} (f : x ⟶ y) (g : y ⟶ z) (a : F.obj ⟨x⟩) :
    NatTrans.app (cellAt G (f ≫ g)).hom a =
      (legAt G z).functor.map (NatTrans.app (F.mapComp f.toLoc g.toLoc).hom a) ≫
        NatTrans.app (cellAt G g).hom ((F.map f.toLoc).functor.obj a) ≫
          NatTrans.app (cellAt G f).hom a := by
  have key : ∀ (f' : x ⟶ y) (g' : y ⟶ z) (h' : x ⟶ z) (e : f'.toLoc ≫ g'.toLoc = h'.toLoc),
      f' = nerve.homEquiv (nerve.edgeMk f) → g' = nerve.homEquiv (nerve.edgeMk g) →
      h' = nerve.homEquiv (nerve.edgeMk (f ≫ g)) → NatTrans.app (cellAt G h').hom a =
        (legAt G z).functor.map (NatTrans.app (F.mapComp' f'.toLoc g'.toLoc h'.toLoc e).hom a) ≫
          NatTrans.app (cellAt G g').hom ((F.map f'.toLoc).functor.obj a) ≫
            NatTrans.app (cellAt G f').hom a := by
    rintro _ _ _ e rfl rfl rfl
    have h := (Iso.inv_comp_eq (whiskerRightIso (F.mapComp' _ _ _ e) (legAt G z))).1
      (Diagrams.cell_comp G ((nerve.nonempty_compStruct_iff f g _).2 rfl).some)
    have hc := congrArg Iso.hom (cellAt_homEquiv G (nerve.edgeMk f))
    have hc' := congrArg Iso.hom (cellAt_homEquiv G (nerve.edgeMk g))
    have hc'' := congrArg Iso.hom (cellAt_homEquiv G (nerve.edgeMk (f ≫ g)))
    refine (congrArg (fun u => NatTrans.app u a) (hc''.trans h)).trans ?_
    refine congrArg (_ ≫ ·) ((Category.id_comp _).trans (congrArg₂ (· ≫ ·) ?_ ?_))
    · exact (congrArg (fun u => NatTrans.app u _) hc').symm
    · exact (congrArg (fun u => NatTrans.app u a) hc).symm
  refine (key f g (f ≫ g) rfl (nerve.homEquiv_edgeMk f).symm (nerve.homEquiv_edgeMk g).symm
    (nerve.homEquiv_edgeMk _).symm).trans ?_
  exact congrArg (fun i => (legAt G z).functor.map (NatTrans.app (Iso.hom i) a) ≫ _)
    (F.mapComp'_eq_mapComp f.toLoc g.toLoc)

open FactorizationHomology.Bridge in
/-- The functor of an identity is compared by the comparison of the given pseudofunctor. -/
theorem pushId_diag (i : J) (a : F.obj ⟨AsSmall.up.obj i⟩) :
    (pushId (diag F) i).hom.app a = (F.mapId ⟨AsSmall.up.obj i⟩).hom.app a :=
  Category.comp_id _

open FactorizationHomology.Bridge in
/-- The natural isomorphism of a cocone at an arrow. -/
def isoAt {i j : J} (f : i ⟶ j) : push (diag F) f ⋙ (legAt G (AsSmall.up.obj j)).functor ≅
    (legAt G (AsSmall.up.obj i)).functor where
  hom := (cellAt G (AsSmall.up.map f)).hom
  inv := (cellAt G (AsSmall.up.map f)).inv
  hom_inv_id := (cellAt G (AsSmall.up.map f)).hom_inv_id
  inv_hom_id := (cellAt G (AsSmall.up.map f)).inv_hom_id

open FactorizationHomology.Bridge in
/-- The transformation of a cocone. -/
def ofCocone : diag F ⟶ Canon.constPseudofunctor _ (ofPr Z) :=
  mkCocone (fun i => (Published3.Links.PresentableLinear.homEquiv _ (ofPr Z)).symm
      (legAt G (AsSmall.up.obj i))) (isoAt G)
    (fun i a => (cellAt_id G (AsSmall.up.obj i) a).trans
      (congrArg (legAt G (AsSmall.up.obj i)).functor.map (pushId_diag i a).symm))
    fun f g a => (cellAt_comp G (AsSmall.up.map f) (AsSmall.up.map g) a).trans
      (congrArg (fun u => (legAt G _).functor.map u ≫ _) (pushComp_diag F f g a).symm)

open FactorizationHomology.Bridge in
/-- The natural isomorphisms of the transformation of a cocone. -/
theorem natIso_ofCocone {i j : J} (f : i ⟶ j) (a : F.obj ⟨AsSmall.up.obj i⟩) :
    (natIso (ofCocone G) f).hom.app a =
      NatTrans.app (cellAt G (AsSmall.up.map f)).hom a :=
  (natIso_app (ofCocone G) f a).trans (Category.comp_id _)

open FactorizationHomology.Bridge in
/-- Every cocone is the composite of the cocone of a bicolimit with a functor. -/
theorem exists_post_iso {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : diag F ⟶ Canon.constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    ∃ g : toPr D ⟶ Z, Nonempty (cocone σ ≫ Diagrams.constMap _ g ≅ G) := by
  obtain ⟨φ, e, he⟩ := exists_factor hσ (ofCocone G)
  let g : toPr D ⟶ Z := Published3.Links.PresentableLinear.homEquiv D (ofPr Z) φ
  obtain ⟨i, hi⟩ : ∃ i : ∀ x, Diagrams.leg (cocone σ ≫ Diagrams.constMap _ g) x ≅ Diagrams.leg G x,
      ∀ x : AsSmall.{w + 2} J, i (nerveEquiv.symm x) = Pr.Hom.mkIso (e (AsSmall.down.obj x)) :=
    ⟨Equiv.piCongrLeft _ nerveEquiv.symm fun x => Pr.Hom.mkIso (e (AsSmall.down.obj x)),
      Equiv.piCongrLeft_apply_apply _ _ _⟩
  refine ⟨g, ⟨Diagrams.isoMk i (Diagrams.cellMod (F := cocone σ ≫ Diagrams.constMap _ g) (G := G)
    (fun x => (i x).hom) fun {x y} f => ?_).naturality⟩⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  rw [hi, hi]
  refine NatTrans.ext (funext fun a => ?_)
  have h : (natIso (ofCocone G) (AsSmall.down.map (nerve.homEquiv f))).hom.app a =
      NatTrans.app (Diagrams.cell G f).hom a :=
    (natIso_ofCocone G _ a).trans
      (congrArg (fun i => NatTrans.app (Iso.hom i) a) (cellAt_homEquiv G f))
  exact (congrArg (_ ≫ ·) h.symm).trans ((he (AsSmall.down.map (nerve.homEquiv f)) a).trans
    (congrArg (· ≫ _) (cell_comp_app σ g f a).symm))

end

end

variable {F} in
/-- **The cocone of a bicolimit is a bicolimit cocone.** -/
theorem isBicolimit_cocone {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : diag F ⟶ Canon.constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    Diagrams.IsBicolimit (cocone σ) := fun Z =>
  { faithful := ⟨fun {_ _ _ θ'} h =>
      (exists_fullyFaithful_post σ hσ ((Diagrams.post (cocone σ) Z).map θ')).unique h rfl⟩
    full := ⟨fun m => (exists_fullyFaithful_post σ hσ m).exists⟩
    essSurj := ⟨fun G => exists_post_iso G hσ⟩ }

end PrTensor
