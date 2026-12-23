import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreOverContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.UnitTranslation

/-!
# Pointed models of diagrams over finite pointed sets

Since `⟨0⟩` is a zero object of finite pointed sets, an injectively fibrant diagram `A` whose level
at `⟨0⟩` is contractible retracts, by a levelwise weak equivalence, onto an injectively fibrant
diagram whose level there is a point: the fibre over an object of the maps to the level at `⟨0⟩`.
The fibre is injectively fibrant as a map to it extends together with the constant map on the part
coming from `⟨0⟩`.

## Main results

* `Canon.GammaSpace.exists_pointed_model`
-/

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

namespace GammaSpace

variable {n : ℕ}

/-- The index at `⟨0⟩` with the same multi-simplex. -/
abbrev zeroIndex (j : SegalGamma × (MultiSimplex n)ᵒᵖ) : SegalGamma × (MultiSimplex n)ᵒᵖ :=
  (SegalGamma.mk 0, j.2)

/-- The map of an index to that at `⟨0⟩`. -/
def toZeroIndex (j : SegalGamma × (MultiSimplex n)ᵒᵖ) : j ⟶ zeroIndex j :=
  Prod.mkHom ⟨fun _ ↦ none⟩ (𝟙 j.2)

/-- The map to an index from that at `⟨0⟩`. -/
def fromZeroIndex (j : SegalGamma × (MultiSimplex n)ᵒᵖ) : zeroIndex j ⟶ j :=
  Prod.mkHom ⟨fun i ↦ i.elim0⟩ (𝟙 j.2)

/-- The map of indices at `⟨0⟩` given by a map of indices. -/
abbrev zeroMap {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j') :
    zeroIndex j ⟶ zeroIndex j' :=
  Prod.mkHom (𝟙 _) a.2

theorem toZeroIndex_naturality {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j') :
    a ≫ toZeroIndex j' = toZeroIndex j ≫ zeroMap a :=
  Prod.ext (SegalGamma.Hom.ext (funext fun i ↦ by
    show (a.1.toFun i).bind (fun _ ↦ none) = none
    cases a.1.toFun i <;> rfl)) ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem fromZeroIndex_naturality {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j') :
    fromZeroIndex j ≫ a = zeroMap a ≫ fromZeroIndex j' :=
  Prod.ext (SegalGamma.Hom.ext (funext fun i : Fin 0 ↦ i.elim0))
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem fromZeroIndex_toZeroIndex (j : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    fromZeroIndex j ≫ toZeroIndex j = 𝟙 (zeroIndex j) :=
  Prod.ext (SegalGamma.Hom.ext (funext fun i : Fin 0 ↦ i.elim0)) (Category.id_comp _)

theorem toZeroIndex_zeroIndex (j : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    toZeroIndex (zeroIndex j) = 𝟙 (zeroIndex j) :=
  Prod.ext (SegalGamma.Hom.ext (funext fun i : Fin 0 ↦ i.elim0)) rfl

variable (A : GammaSpace.{0} n)

theorem map_map_apply {j j' j'' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j') (b : j' ⟶ j'')
    {l : SimplexCategoryᵒᵖ} (z : (A.obj j).obj l) :
    (A.map b).app l ((A.map a).app l z) = (A.map (a ≫ b)).app l z :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp a b) l) z).symm

/-- The restriction of an injectively fibrant diagram to its level at `⟨0⟩` is at every index a
Kan fibration. -/
theorem fibration_map_toZeroIndex {A : GammaSpace.{0} n} (hA : IsInjectivelyFibrant A)
    (j : SegalGamma × (MultiSimplex n)ᵒᵖ) : Fibration (A.map (toZeroIndex j)) := by
  have : Mono (mapSpace.corepMap (toZeroIndex j)) := by
    have : ∀ k, Mono ((mapSpace.corepMap (toZeroIndex j)).app k) := fun k ↦ by
      have : ∀ l, Mono (((mapSpace.corepMap (toZeroIndex j)).app k).app l) := fun l ↦
        (mono_iff_injective _).2 fun g g' h ↦ by
          have h' : fromZeroIndex j ≫ toZeroIndex j ≫ g = fromZeroIndex j ≫ toZeroIndex j ≫ g' :=
            congrArg (fromZeroIndex j ≫ ·) h
          rwa [← Category.assoc, ← Category.assoc, fromZeroIndex_toZeroIndex, Category.id_comp,
            Category.id_comp] at h'
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  have := mapSpace.fibration_precomp (mapSpace.corepMap (toZeroIndex j)) hA
  have e : A.map (toZeroIndex j) = (mapSpace.evalCorep j A).inv ≫
      mapSpace.precomp (mapSpace.corepMap (toZeroIndex j)) A ≫
        (mapSpace.evalCorep (zeroIndex j) A).hom := by
    rw [mapSpace.precomp_corepMap, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

variable {A} (x₀ : (A.level 0).Object)

/-- The object of the level at `⟨0⟩` at an index. -/
def pointAt (j : SegalGamma × (MultiSimplex n)ᵒᵖ) : (A.obj (zeroIndex j)) _⦋0⦌ :=
  MultiSimplicialSpace.degenerate x₀ j.2.unop

theorem map_zeroMap_pointAt {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j') :
    (A.map (zeroMap a)).app _ (pointAt x₀ j) = pointAt x₀ j' :=
  MultiSimplicialSpace.map_degenerate_self x₀ a.2.unop

/-- The constant simplex at the object. -/
def constAt (j : SegalGamma × (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    (A.obj (zeroIndex j)).obj l :=
  (A.obj (zeroIndex j)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (pointAt x₀ j)

theorem map_zeroMap_constAt {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j')
    (l : SimplexCategoryᵒᵖ) :
    (A.map (zeroMap a)).app l (constAt x₀ j l) = constAt x₀ j' l :=
  (NatTrans.naturality_apply (A.map (zeroMap a)) _ _).trans
    (congrArg ((A.obj (zeroIndex j')).map _) (map_zeroMap_pointAt x₀ a))

theorem map_constAt (j : SegalGamma × (MultiSimplex n)ᵒᵖ) {l l' : SimplexCategoryᵒᵖ}
    (g : l ⟶ l') : (A.obj (zeroIndex j)).map g (constAt x₀ j l) = constAt x₀ j l' :=
  ((A.obj (zeroIndex j)).map_comp_apply _ g _).symm.trans
    (congrArg (fun q ↦ (A.obj (zeroIndex j)).map q (pointAt x₀ j))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

/-- The part of a diagram over the object of the level at `⟨0⟩`. -/
def overPoint (j : SegalGamma × (MultiSimplex n)ᵒᵖ) : (A.obj j).Subcomplex where
  obj l := {z | (A.map (toZeroIndex j)).app l z = constAt x₀ j l}
  map {l l'} g z hz := by
    show (A.map (toZeroIndex j)).app l' ((A.obj j).map g z) = _
    rw [NatTrans.naturality_apply (A.map (toZeroIndex j)) g z,
      show (A.map (toZeroIndex j)).app l z = constAt x₀ j l from hz, map_constAt]

theorem map_mem_overPoint {j j' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : j ⟶ j')
    {l : SimplexCategoryᵒᵖ} (z : (A.obj j).obj l) (hz : z ∈ (overPoint x₀ j).obj l) :
    (A.map a).app l z ∈ (overPoint x₀ j').obj l := by
  show (A.map (toZeroIndex j')).app l ((A.map a).app l z) = _
  rw [map_map_apply, toZeroIndex_naturality, ← map_map_apply,
    show (A.map (toZeroIndex j)).app l z = constAt x₀ j l from hz, map_zeroMap_constAt]

/-- The pointed part of a diagram: the fibre over the object of the level at `⟨0⟩`. -/
def pointedPart : GammaSpace.{0} n :=
  subdiagram A (overPoint x₀) (map_mem_overPoint x₀)

/-- The inclusion of the pointed part. -/
def pointedPartι : pointedPart x₀ ⟶ A :=
  subdiagramι A (overPoint x₀) (map_mem_overPoint x₀)

/-- The pointed part has one simplex of each dimension at `⟨0⟩`. -/
theorem nonempty_unique_pointedPart (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (((pointedPart x₀).level 0).obj k |>.obj l)) := by
  let j : SegalGamma × (MultiSimplex n)ᵒᵖ := (SegalGamma.mk 0, k)
  have hid : ∀ z : (A.obj j).obj l, (A.map (toZeroIndex j)).app l z = z := fun z ↦ by
    rw [show toZeroIndex j = 𝟙 j from toZeroIndex_zeroIndex j]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id j) l) z
  exact ⟨{ default := ⟨constAt x₀ j l, hid _⟩
           uniq := fun z ↦ Subtype.ext ((hid z.1).symm.trans z.2) }⟩

/-- The pointed part of an injectively fibrant diagram is injectively fibrant. -/
theorem isInjectivelyFibrant_pointedPart (hA : IsInjectivelyFibrant A) :
    IsInjectivelyFibrant (pointedPart x₀) := by
  classical
  intro B C i hi hw u
  have hinj : ∀ j l, Function.Injective ((i.app j).app l) := fun j l ↦
    (mono_iff_injective _).1 inferInstance
  have hC : ∀ {j j' j''} (a : j ⟶ j') (b : j' ⟶ j'') {l : SimplexCategoryᵒᵖ}
      (z : (C.obj j).obj l), (C.map b).app l ((C.map a).app l z) = (C.map (a ≫ b)).app l z :=
    fun a b _ z ↦ map_map_apply C a b z
  have hretr : ∀ j l (c : (C.obj (zeroIndex j)).obj l),
      (C.map (toZeroIndex j)).app l ((C.map (fromZeroIndex j)).app l c) = c := fun j l c ↦ by
    rw [hC, fromZeroIndex_toZeroIndex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id _) l) c
  -- the image of `B` together with the part of `C` coming from `⟨0⟩`
  let S : ∀ j, (C.obj j).Subcomplex := fun j ↦
    SSet.Subcomplex.range (i.app j) ⊔ SSet.Subcomplex.range (C.map (fromZeroIndex j))
  have hS : ∀ {j j'} (a : j ⟶ j') {l : SimplexCategoryᵒᵖ} (z : (C.obj j).obj l),
      z ∈ (S j).obj l → (C.map a).app l z ∈ (S j').obj l := by
    rintro j j' a l z (⟨b, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl ⟨(B.map a).app l b,
        ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a) l) b⟩
    · refine Or.inr ⟨(C.map (zeroMap a)).app l c, ?_⟩
      rw [hC, hC, fromZeroIndex_naturality]
  let ι := subdiagramι C S hS
  -- on the part from `⟨0⟩` constant, on the image of `B` given
  let val : ∀ j l, (S j : SSet).obj l → (A.obj j).obj l := fun j l z ↦
    if h : z.1 ∈ (SSet.Subcomplex.range (C.map (fromZeroIndex j))).obj l then
      (A.map (fromZeroIndex j)).app l (constAt x₀ j l)
    else ((u.app j).app l (z.2.resolve_right h).choose).1
  have val_pos : ∀ {j l} (z : (S j : SSet).obj l),
      z.1 ∈ (SSet.Subcomplex.range (C.map (fromZeroIndex j))).obj l →
        val j l z = (A.map (fromZeroIndex j)).app l (constAt x₀ j l) := fun z h ↦ dif_pos h
  have val_of : ∀ {j l} (z : (S j : SSet).obj l) (b : (B.obj j).obj l),
      (i.app j).app l b = z.1 → val j l z = ((u.app j).app l b).1 := by
    intro j l z b hb
    by_cases h : z.1 ∈ (SSet.Subcomplex.range (C.map (fromZeroIndex j))).obj l
    · rw [val_pos z h]
      obtain ⟨c, hc⟩ := h
      -- the part of `B` coming from `⟨0⟩` maps to the constant
      let b₀ := (B.map (toZeroIndex j)).app l b
      have hb' : b = (B.map (fromZeroIndex j)).app l b₀ := by
        refine hinj j l (hb.trans (hc.symm.trans ?_))
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (i.naturality (fromZeroIndex j)) l) b₀).symm
        refine congrArg ((C.map (fromZeroIndex j)).app l) ?_
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (i.naturality (toZeroIndex j)) l) b).symm
        exact ((congrArg ((C.map (toZeroIndex j)).app l) (hb.trans hc.symm)).trans
          (hretr j l c)).symm
      have h₀ : ((u.app (zeroIndex j)).app l b₀).1 = constAt x₀ j l := by
        refine Eq.trans ?_ ((u.app (zeroIndex j)).app l b₀).2
        refine Eq.symm ?_
        rw [show toZeroIndex (zeroIndex j) = 𝟙 _ from toZeroIndex_zeroIndex j]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l) _
      rw [hb']
      refine Eq.trans ?_ (congrArg Subtype.val (ConcreteCategory.congr_hom
        (NatTrans.congr_app (u.naturality (fromZeroIndex j)) l) b₀)).symm
      exact (congrArg ((A.map (fromZeroIndex j)).app l) h₀).symm
    · refine (dif_neg h).trans (congrArg (fun b ↦ ((u.app j).app l b).1) (hinj j l ?_))
      exact (Exists.choose_spec (z.2.resolve_right h)).trans hb.symm
  let w : subdiagram C S hS ⟶ A :=
    { app := fun j ↦
        { app := fun l ↦ ↾val j l
          naturality := fun l l' g ↦ by
            ext z
            change val j l' ((S j : SSet).map g z) = (A.obj j).map g (val j l z)
            rcases z.2 with ⟨b, hb⟩ | ⟨c, hc⟩
            · rw [val_of z b hb, val_of ((S j : SSet).map g z) ((B.obj j).map g b)
                ((NatTrans.naturality_apply (i.app j) g b).trans
                  (congrArg ((C.obj j).map g) hb))]
              exact congrArg Subtype.val (NatTrans.naturality_apply (u.app j) g b)
            · rw [val_pos z ⟨c, hc⟩, val_pos ((S j : SSet).map g z)
                ⟨(C.obj (zeroIndex j)).map g c,
                  (NatTrans.naturality_apply (C.map (fromZeroIndex j)) g c).trans
                    (congrArg ((C.obj j).map g) hc)⟩,
                ← NatTrans.naturality_apply (A.map (fromZeroIndex j)) g, map_constAt] }
      naturality := fun j j' a ↦ by
        ext l z
        change val j' l (((subdiagram C S hS).map a).app l z) = (A.map a).app l (val j l z)
        rcases z.2 with ⟨b, hb⟩ | ⟨c, hc⟩
        · rw [val_of z b hb, val_of (((subdiagram C S hS).map a).app l z) ((B.map a).app l b)
            ((ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a) l) b).trans
              (congrArg ((C.map a).app l) hb))]
          exact congrArg Subtype.val
            (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality a) l) b)
        · rw [val_pos z ⟨c, hc⟩, val_pos (((subdiagram C S hS).map a).app l z)
            ⟨(C.map (zeroMap a)).app l c, by
              show _ = (C.map a).app l z.1
              rw [← hc, hC, hC, fromZeroIndex_naturality]⟩,
            map_map_apply, fromZeroIndex_naturality, ← map_map_apply, map_zeroMap_constAt] }
  have hι : IsLevelwiseWeakEquivalence ι := fun j ↦ by
    let T := SSet.Subcomplex.range (C.map (fromZeroIndex j))
    let R := SSet.Subcomplex.range (i.app j)
    have hR : IsWeakEquivalence R.ι :=
      (IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
        (SSet.Subcomplex.toRange (i.app j)))).1 ((SSet.Subcomplex.toRange_ι _).symm ▸ hw j)
    -- the part of `B` from `⟨0⟩` is the intersection
    have hmid : IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_right : R ⊓ T ≤ T)) := by
      let p : (T : SSet) ⟶ C.obj (zeroIndex j) := T.ι ≫ C.map (toZeroIndex j)
      have : IsIso p := ⟨⟨SSet.Subcomplex.toRange (C.map (fromZeroIndex j)),
        SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ (by
          rintro ⟨_, c, rfl⟩
          exact Subtype.ext (congrArg ((C.map (fromZeroIndex j)).app l) (hretr j l c))),
        SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun c ↦ hretr j l c⟩⟩
      let q' : B.obj (zeroIndex j) ⟶ (R ⊓ T : (C.obj j).Subcomplex).toSSet :=
        SSet.Subcomplex.lift (B.map (fromZeroIndex j) ≫ i.app j) (by
          rintro l _ ⟨b, rfl⟩
          exact ⟨⟨_, rfl⟩, (i.app (zeroIndex j)).app l b, (ConcreteCategory.congr_hom
            (NatTrans.congr_app (i.naturality (fromZeroIndex j)) l) b).symm⟩)
      have hq' : q' ≫ SSet.Subcomplex.homOfLE inf_le_right ≫ p = i.app (zeroIndex j) :=
        SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦
          (congrArg ((C.map (toZeroIndex j)).app l) (ConcreteCategory.congr_hom
            (NatTrans.congr_app (i.naturality (fromZeroIndex j)) l) b)).trans (hretr j l _)
      have : IsIso q' := by
        have : ∀ l, IsIso (q'.app l) := fun l ↦ (isIso_iff_bijective _).2
          ⟨fun b b' h ↦ by
            have := hinj j l (congrArg Subtype.val h)
            have hB : ∀ c, (B.map (toZeroIndex j)).app l ((B.map (fromZeroIndex j)).app l c) = c :=
              fun c ↦ by
                rw [map_map_apply, fromZeroIndex_toZeroIndex]
                exact ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_id _) l) c
            exact (hB b).symm.trans
              ((congrArg ((B.map (toZeroIndex j)).app l) this).trans (hB b')),
          fun z ↦ by
            obtain ⟨⟨b, hb⟩, c, hc⟩ := z.2
            refine ⟨(B.map (toZeroIndex j)).app l b, Subtype.ext ?_⟩
            refine (ConcreteCategory.congr_hom
              (NatTrans.congr_app (i.naturality (fromZeroIndex j)) l) _).trans ?_
            refine Eq.trans ?_ hc
            refine congrArg ((C.map (fromZeroIndex j)).app l) ?_
            refine (ConcreteCategory.congr_hom
              (NatTrans.congr_app (i.naturality (toZeroIndex j)) l) b).trans ?_
            exact (congrArg ((C.map (toZeroIndex j)).app l) (hb.trans hc.symm)).trans
              (hretr j l c)⟩
        exact NatIso.isIso_of_isIso_app _
      exact (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso p)).1
        ((IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso q')).1
          (hq'.symm ▸ hw (zeroIndex j)))
    have sq : SSet.Subcomplex.BicartSq (R ⊓ T) R T (R ⊔ T) := ⟨rfl, rfl⟩
    have h₁ := IsWeakEquivalence.of_isPushout sq.isPushout hmid
    exact (IsWeakEquivalence.comp_iff_right h₁).1 hR
  obtain ⟨v, hv⟩ := hA ι (mono_subdiagramι C S hS) hι w
  have hv' : ∀ j l (z : (S j : SSet).obj l), (v.app j).app l z.1 = val j l z := fun j l z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv j) l) z
  refine ⟨
    { app := fun j ↦ SSet.Subcomplex.lift (v.app j) (by
        rintro l _ ⟨c, rfl⟩
        show (A.map (toZeroIndex j)).app l ((v.app j).app l c) = constAt x₀ j l
        refine (ConcreteCategory.congr_hom
          (NatTrans.congr_app (v.naturality (toZeroIndex j)) l) c).symm.trans ?_
        have hm : (C.map (toZeroIndex j)).app l c ∈
            (SSet.Subcomplex.range (C.map (fromZeroIndex (zeroIndex j)))).obj l :=
          ⟨(C.map (toZeroIndex j)).app l c, by
            rw [show fromZeroIndex (zeroIndex j) = 𝟙 _ from Prod.ext
              (SegalGamma.Hom.ext (funext fun i : Fin 0 ↦ i.elim0)) rfl]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_id _) l) _⟩
        refine (hv' _ l ⟨_, Or.inr hm⟩).trans ((val_pos _ hm).trans ?_)
        rw [show fromZeroIndex (zeroIndex j) = 𝟙 _ from Prod.ext
          (SegalGamma.Hom.ext (funext fun i : Fin 0 ↦ i.elim0)) rfl]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l) _)
      naturality := fun j j' a ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun c ↦
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality a) l) c) },
    NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun b ↦
      Subtype.ext ?_)⟩
  exact (hv' j l ⟨(i.app j).app l b, Or.inl ⟨b, rfl⟩⟩).trans (val_of _ b rfl)

/-- Where the level at `⟨0⟩` is contractible, the pointed part is the whole up to weak
equivalence. -/
theorem isLevelwiseWeakEquivalence_pointedPartι (hA : IsInjectivelyFibrant A)
    (hc : ∀ k, IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((A.level 0).obj k))) :
    IsLevelwiseWeakEquivalence (pointedPartι x₀) := fun j ↦ by
  have : SSet.KanComplex (A.obj (zeroIndex j)) := hA.kanComplex_obj _
  have := fibration_map_toZeroIndex hA j
  refine isWeakEquivalence_of_isPullback_const (X := A.obj (zeroIndex j)) (x := pointAt x₀ j)
    (hc j.2)
    (p := A.map (toZeroIndex j)) (i := (overPoint x₀ j).ι) (IsPullback.of_isLimit' ⟨?_⟩ ?_)
  · exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2
  · refine Limits.PullbackCone.IsLimit.mk _
      (fun s ↦ SSet.Subcomplex.lift s.fst fun l ↦ by
        rintro _ ⟨x, rfl⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition l) x)
      (fun s ↦ SSet.Subcomplex.lift_ι _ _)
      (fun s ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun s m hm _ ↦ (cancel_mono (overPoint x₀ j).ι).1
        (hm.trans (SSet.Subcomplex.lift_ι _ _).symm))

/-- An injectively fibrant diagram whose level at `⟨0⟩` is contractible has an injectively
fibrant model whose level there is a point. -/
theorem exists_pointed_model (hA : IsInjectivelyFibrant A)
    (hc : ∀ k, IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((A.level 0).obj k))) :
    ∃ (P : GammaSpace.{0} n) (r : A ⟶ P), IsInjectivelyFibrant P ∧
      IsLevelwiseWeakEquivalence r ∧ ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l)) := by
  obtain ⟨g, -⟩ := mapSpace.exists_comp_eq_of_levelwise (hA.gammaLevel (SegalGamma.mk 0))
    (w := ({ app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
             naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } :
      A.level 0 ⟶ (Functor.const (MultiSimplex n)ᵒᵖ).obj (Δ[0] : SSet.{0})))
    (fun k ↦ hc k) (𝟙 _)
  let x₀ : (A.level 0).Object :=
    (g.app (op (MultiSimplex.zero n))).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hι := isLevelwiseWeakEquivalence_pointedPartι x₀ hA hc
  obtain ⟨r, hr⟩ := isInjectivelyFibrant_pointedPart x₀ hA (pointedPartι x₀)
    (mono_subdiagramι A _ _) hι (𝟙 _)
  exact ⟨_, r, isInjectivelyFibrant_pointedPart x₀ hA, fun j ↦
    (IsWeakEquivalence.comp_iff_right (hι j)).1 (by
      rw [← NatTrans.comp_app, hr]; exact IsWeakEquivalence.id _),
    nonempty_unique_pointedPart x₀⟩

end GammaSpace

end Canon
