import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ClassifyingEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# A completion keeps the homotopy category

A completion of a one-fold Segal space induces an equivalence of homotopy categories. The map of
the source to the classifying diagram of its homotopy category extends along the completion by
universality, and an extension is an inverse up to homotopy.

## Main results

* `MultiSimplicialSpace.IsCompletion.isEquivalence_homotopyCategoryMap`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

/-- If two composites of three functors in a row are equivalences, so is each of the first two. -/
theorem isEquivalence_of_comp_comp {A B C D : Type*} [Category A] [Category B] [Category C]
    [Category D] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) (h₁ : (F ⋙ G).IsEquivalence)
    (h₂ : (G ⋙ H).IsEquivalence) : F.IsEquivalence := by
  have : G.Faithful := Functor.Faithful.of_comp G H
  have : G.EssSurj := ⟨fun c ↦ ⟨F.obj ((F ⋙ G).objPreimage c), ⟨(F ⋙ G).objObjPreimageIso c⟩⟩⟩
  have hH : ∀ {c c' : C} (v v' : c ⟶ c'), H.map v = H.map v' → v = v' := fun {c c'} v v' e ↦ by
    let α := (F ⋙ G).objObjPreimageIso c
    let β := (F ⋙ G).objObjPreimageIso c'
    obtain ⟨p, hp⟩ := (F ⋙ G).map_surjective (α.hom ≫ v ≫ β.inv)
    obtain ⟨p', hp'⟩ := (F ⋙ G).map_surjective (α.hom ≫ v' ≫ β.inv)
    have key : (G ⋙ H).map (F.map p) = (G ⋙ H).map (F.map p') := by
      change H.map ((F ⋙ G).map p) = H.map ((F ⋙ G).map p')
      rw [hp, hp', H.map_comp, H.map_comp, H.map_comp, H.map_comp, e]
    have := congrArg G.map ((G ⋙ H).map_injective key)
    rw [← Functor.comp_map, ← Functor.comp_map, hp, hp', cancel_epi, cancel_mono] at this
    exact this
  have : G.Full := ⟨fun {b b'} u ↦ by
    obtain ⟨w, hw⟩ := (G ⋙ H).map_surjective (H.map u)
    exact ⟨w, hH _ _ hw⟩⟩
  have : G.IsEquivalence := {}
  exact Functor.isEquivalence_of_comp_right F G

namespace MultiSimplicialSpace

variable (k : MultiSimplex 1)

/-- A one-fold multi-index is the one on its only entry. -/
def fromDirection (b : MultiSimplex 1) : (directionFunctor (0 : Fin 1) k).obj (b 0) ⟶ b :=
  fun j ↦ eqToHom (by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl)

theorem fromDirection_naturality {b b' : MultiSimplex 1} (g : b ⟶ b') :
    (directionFunctor (0 : Fin 1) k).map (g 0) ≫ fromDirection k b' =
      fromDirection k b ≫ g :=
  funext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (Category.comp_id (g 0)).trans (Category.id_comp (g 0)).symm

/-- The only entry of a one-fold multi-index. -/
abbrev entry : MultiSimplex 1 ⥤ SimplexCategory := Pi.eval (fun _ : Fin 1 ↦ SimplexCategory) 0

variable {k} {X : MultiSimplicialSpace.{0} 1} {S : SimplicialSpace.{0}}

/-- A map of simplicial spaces out of a one-fold multi-simplicial space, as a map of
multi-simplicial spaces. -/
def toEntry (τ : X.direction 0 k ⟶ S) : X ⟶ entry.op ⋙ S where
  app b := X.map (fromDirection k b.unop).op ≫ τ.app (op (b.unop 0))
  naturality b b' g := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (X.map (fromDirection k b.unop).op ≫ ·)
      (τ.naturality (g.unop 0).op))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ τ.app _) ?_
    refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _))
    exact congrArg X.map (Quiver.Hom.unop_inj (fromDirection_naturality k g.unop).symm)

theorem whiskerLeft_toEntry (τ : X.direction 0 k ⟶ S) :
    Functor.whiskerLeft (directionFunctor (0 : Fin 1) k).op (toEntry τ) = τ := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  change X.map (fromDirection k _).op ≫ τ.app _ = τ.app a
  rw [show fromDirection k ((directionFunctor (0 : Fin 1) k).obj a.unop) = 𝟙 _ from
    funext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl]
  exact (congrArg (· ≫ τ.app a) (X.map_id _)).trans (Category.id_comp _)

/-- An equivalence of homotopy categories followed by a levelwise weak equivalence is one. -/
theorem isEquivalence_map_toEntry_comp {Z : MultiSimplicialSpace.{0} 1}
    {hX : (X.direction 0 k).IsSegalSpace} {hS : S.IsSegalSpace}
    (hZ : (Z.direction 0 k).IsSegalSpace) {τ : X.direction 0 k ⟶ S}
    (hτ : (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hS) τ).IsEquivalence)
    (u : entry.op ⋙ S ⟶ Z) (hu : IsLevelwiseWeakEquivalence u) :
    (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hZ)
      (show X.direction 0 k ⟶ Z.direction 0 k from
        Functor.whiskerLeft _ (toEntry τ ≫ u))).IsEquivalence := by
  let D := (directionFunctor (0 : Fin 1) k).op
  let u' : S ⟶ Z.direction 0 k := Functor.whiskerLeft D u
  have e : (show X.direction 0 k ⟶ Z.direction 0 k from
      Functor.whiskerLeft D (toEntry τ ≫ u)) = τ ≫ u' :=
    NatTrans.ext (funext fun a ↦
      congrArg (· ≫ u.app (D.obj a)) (NatTrans.congr_app (whiskerLeft_toEntry τ) a))
  have hu' := SimplicialSpace.isEquivalence_map_of_levelwise hS hZ u' fun c ↦ hu (D.obj c)
  have h : (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hZ) (τ ≫ u')).IsEquivalence := by
    rw [SimplicialSpace.HomotopyCategory.map_comp (hY := hS)]
    infer_instance
  exact e.symm ▸ h

/-- A complete Segal space is a complete one-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_entry (hS : S.IsCompleteSegalSpace) :
    MultiSimplicialSpace.IsCompleteNFoldSegalSpace (n := 1) (entry.op ⋙ S) where
  isKan b := hS.isKan _
  isSegal i k := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hS.toIsSegalSpace
  essentiallyConstant i k _ := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have : IsIso (toZeroAbove (0 : Fin 1) k (0 : Fin 1)) := by
      rw [show toZeroAbove (0 : Fin 1) k (0 : Fin 1) =
        eqToHom (show k 0 = zeroAbove (0 : Fin 1) k 0 from (if_neg (lt_irrefl _)).symm) from
        dif_neg (lt_irrefl _)]
      infer_instance
    exact @IsWeakEquivalence.of_isIso _ _ _
      (inferInstanceAs (IsIso (S.map (toZeroAbove (0 : Fin 1) k (0 : Fin 1)).op)))
  isComplete i k _ := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hS

/-- Maps in one component of the mapping space into an injectively fibrant one-fold Segal space
induce isomorphic functors of homotopy categories. -/
theorem nonempty_iso_homotopyCategoryMap {Z : MultiSimplicialSpace.{0} 1}
    (hZ : IsInjectivelyFibrant Z) {hX : (X.direction 0 k).IsSegalSpace}
    {hZ' : (Z.direction 0 k).IsSegalSpace} {u v : X ⟶ Z}
    (h : SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom v)) :
    Nonempty (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hZ')
        (show X.direction 0 k ⟶ Z.direction 0 k from Functor.whiskerLeft _ u) ≅
      SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hZ')
        (show X.direction 0 k ⟶ Z.direction 0 k from Functor.whiskerLeft _ v)) := by
  obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hZ h
  let D := (directionFunctor (0 : Fin 1) k).op
  let H' : X.direction 0 k ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Z.direction 0 k :=
    Functor.whiskerLeft D H
  have e₀ : cylinderZero _ ≫ H' = Functor.whiskerLeft D u :=
    NatTrans.ext (funext fun a ↦ h₀ (D.obj a))
  have e₁ : cylinderOne _ ≫ H' = Functor.whiskerLeft D v :=
    NatTrans.ext (funext fun a ↦ h₁ (D.obj a))
  obtain ⟨i⟩ := SimplicialSpace.nonempty_iso_map_of_homotopy hX hZ' H'
  rw [e₀, e₁] at i
  exact ⟨i⟩

/-- A map is an equivalence of homotopy categories if, up to homotopy, an equivalence factors
through it by a map whose further composite is one. -/
theorem isEquivalence_of_homotopy_factor {Y Z Z' : MultiSimplicialSpace.{0} 1} {f : X ⟶ Y}
    {g : Y ⟶ Z} {M : Z ⟶ Z'} {a : X ⟶ Z} {b : Y ⟶ Z'} (hZ : IsInjectivelyFibrant Z)
    (hZ' : IsInjectivelyFibrant Z') {hX : (X.direction 0 k).IsSegalSpace}
    {hY : (Y.direction 0 k).IsSegalSpace} {hZs : (Z.direction 0 k).IsSegalSpace}
    {hZs' : (Z'.direction 0 k).IsSegalSpace}
    (ha : SSet.π₀.mk (mapSpace.ofHom (f ≫ g)) = SSet.π₀.mk (mapSpace.ofHom a))
    (hb : SSet.π₀.mk (mapSpace.ofHom (g ≫ M)) = SSet.π₀.mk (mapSpace.ofHom b))
    (hEX : (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hZs)
      (show X.direction 0 k ⟶ Z.direction 0 k from Functor.whiskerLeft _ a)).IsEquivalence)
    (hEY : (SimplicialSpace.HomotopyCategory.map (hX := hY) (hY := hZs')
      (show Y.direction 0 k ⟶ Z'.direction 0 k from Functor.whiskerLeft _ b)).IsEquivalence) :
    (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hY)
      (show X.direction 0 k ⟶ Y.direction 0 k from Functor.whiskerLeft _ f)).IsEquivalence := by
  obtain ⟨i₁⟩ := nonempty_iso_homotopyCategoryMap (k := k) hZ (hX := hX) (hZ' := hZs) ha
  obtain ⟨i₂⟩ := nonempty_iso_homotopyCategoryMap (k := k) hZ' (hX := hY) (hZ' := hZs') hb
  let D := (directionFunctor (0 : Fin 1) k).op
  let fd : X.direction 0 k ⟶ Y.direction 0 k := Functor.whiskerLeft D f
  let gd : Y.direction 0 k ⟶ Z.direction 0 k := Functor.whiskerLeft D g
  let Md : Z.direction 0 k ⟶ Z'.direction 0 k := Functor.whiskerLeft D M
  have e₁ := SimplicialSpace.HomotopyCategory.map_comp (hX := hX) (hY := hY) (hZ := hZs) fd gd
  have e₂ := SimplicialSpace.HomotopyCategory.map_comp (hX := hY) (hY := hZs) (hZ := hZs') gd Md
  exact isEquivalence_of_comp_comp _ _ _
    (Functor.isEquivalence_of_iso (eqToIso e₁.symm ≪≫ i₁).symm)
    (Functor.isEquivalence_of_iso (eqToIso e₂.symm ≪≫ i₂).symm)

/-- A completion induces an equivalence of homotopy categories. -/
theorem IsCompletion.isEquivalence_homotopyCategoryMap {X Y : MultiSimplicialSpace.{0} 1}
    {f : X ⟶ Y} (hf : IsCompletion f) (k : MultiSimplex 1)
    {hX : (X.direction 0 k).IsSegalSpace} {hY : (Y.direction 0 k).IsSegalSpace} :
    (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hY)
      (show X.direction 0 k ⟶ Y.direction 0 k from Functor.whiskerLeft _ f)).IsEquivalence := by
  let D := (directionFunctor (0 : Fin 1) k).op
  let fd : X.direction 0 k ⟶ Y.direction 0 k := Functor.whiskerLeft D f
  let W (A : Cat.{0, 0}) : MultiSimplicialSpace.{0} 1 := entry.op ⋙ classifyingSpace A
  let R (A : Cat.{0, 0}) : MultiSimplicialSpace.{0} 1 := InjectiveReplacement.obj (W A)
  have hW : ∀ A, (W A).IsCompleteNFoldSegalSpace := fun A ↦
    isCompleteNFoldSegalSpace_entry (isCompleteSegalSpace_classifyingSpace A)
  have hRf : ∀ A, IsInjectivelyFibrant (R A) := fun A ↦
    InjectiveReplacement.isInjectivelyFibrant (hW A).isKan
  have hR : ∀ A, (R A).IsCompleteNFoldSegalSpace := fun A ↦
    (hW A).of_levelwise (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
      (hRf A).kanComplex_obj
  have hRs : ∀ A, ((R A).direction 0 k).IsSegalSpace := fun A ↦ (hR A).isSegal 0 k
  let AX : Cat.{0, 0} := Cat.of (SimplicialSpace.HomotopyCategory (X.direction 0 k) hX)
  let AY : Cat.{0, 0} := Cat.of (SimplicialSpace.HomotopyCategory (Y.direction 0 k) hY)
  let a : X ⟶ R AX :=
    toEntry (SimplicialSpace.toClassifyingSpace hX) ≫ InjectiveReplacement.unit (W AX)
  let b : Y ⟶ R AY :=
    toEntry (SimplicialSpace.toClassifyingSpace hY) ≫ InjectiveReplacement.unit (W AY)
  let N : W AX ⟶ W AY := Functor.whiskerLeft entry.op (SimplicialSpace.classifyingSpaceMap
    (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hY) fd).toCatHom)
  have hN : f ≫ toEntry (SimplicialSpace.toClassifyingSpace hY) =
      toEntry (SimplicialSpace.toClassifyingSpace hX) ≫ N := by
    refine NatTrans.ext (funext fun c ↦ ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (f.naturality (fromDirection k c.unop).op).symm).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (X.map (fromDirection k c.unop).op ≫ ·) (NatTrans.congr_app
      (SimplicialSpace.comp_toClassifyingSpace hX hY fd) (op (c.unop 0)))
  have hab : f ≫ b = a ≫ InjectiveReplacement.map N :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ InjectiveReplacement.unit (W AY)) hN).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (InjectiveReplacement.unit_map N).symm).trans
        (Category.assoc _ _ _).symm)))
  let dm {A B : MultiSimplicialSpace.{0} 1} (u : A ⟶ B) : A.direction 0 k ⟶ B.direction 0 k :=
    Functor.whiskerLeft D u
  have hEX :
      (SimplicialSpace.HomotopyCategory.map (hX := hX) (hY := hRs AX) (dm a)).IsEquivalence :=
    isEquivalence_map_toEntry_comp (hRs AX)
      (SimplicialSpace.isEquivalence_map_toClassifyingSpace hX) (InjectiveReplacement.unit (W AX))
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
  have hEY :
      (SimplicialSpace.HomotopyCategory.map (hX := hY) (hY := hRs AY) (dm b)).IsEquivalence :=
    isEquivalence_map_toEntry_comp (hRs AY)
      (SimplicialSpace.isEquivalence_map_toClassifyingSpace hY) (InjectiveReplacement.unit (W AY))
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
  obtain ⟨c, hc⟩ := (hf.universal _ (hR AX) (hRf AX)).bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom a))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  have post := congrArg (SSet.mapπ₀ (mapSpace.postcomp X (InjectiveReplacement.map N))) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at post
  have hg : SSet.π₀.mk (mapSpace.ofHom (g ≫ InjectiveReplacement.map N)) =
      SSet.π₀.mk (mapSpace.ofHom b) := by
    refine (hf.universal _ (hR AY) (hRf AY)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, hab,
      ← Category.assoc]
    refine Eq.trans ?_ (post.trans ?_) <;>
      exact congrArg SSet.π₀.mk (NatTrans.ext (funext fun j ↦ by
        first | exact (Category.assoc _ _ _).symm | exact Category.assoc _ _ _))
  exact isEquivalence_of_homotopy_factor (hRf AX) (hRf AY) hc hg hEX hEY

end MultiSimplicialSpace

end Canon
