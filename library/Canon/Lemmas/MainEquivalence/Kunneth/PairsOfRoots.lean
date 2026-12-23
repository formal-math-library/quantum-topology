import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.HeckeKernel.EndRoots
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# Pairs of roots of two lines

For a line on each of two prestacks, a square root of each gives a square root of their exterior
product. When this exterior product is the pullback of a third line, a pair of roots gives a root
of the third line at the image of the pair of points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toRootPairs`: a pair of roots as two roots at the pair of points.
* `SatakeTheory.MainEquivalence.reachesPoints_toRootPairs`: every two roots at one pair of points
  come from such a pair.
* `SatakeTheory.MainEquivalence.exteriorRoots`: the product of a pair of roots.
* `SatakeTheory.MainEquivalence.timesRoot`, `SatakeTheory.MainEquivalence.rootTimes`: products with a
  given family of roots of one of the lines.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
  LanglandsSpectral TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

section Transport

variable {R S : CommAlgCat.{u} k} (h : R = S) {N P : ModuleCat.{u} S}

/-- A pairing of modules, read over an equal algebra. -/
def pullPairing (b : N →ₗ[S] N →ₗ[S] P) :
    transportModule h N →ₗ[R] transportModule h N →ₗ[R] transportModule h P :=
  LinearMap.mk₂ R (fun (x : N) (y : N) => (b x y : P)) (fun x x' y => LinearMap.map_add₂ b x x' y)
    (fun r x y => LinearMap.map_smul₂ b ((eqToHom h).hom r) (show N from x) (show N from y))
    (fun x y y' => (b x).map_add y y')
    (fun r x y => (b x).map_smul ((eqToHom h).hom r) (show N from y))

/-- A pairing that spans still does over an equal algebra. -/
theorem pullPairing_surjective {b : N →ₗ[S] N →ₗ[S] P}
    (hb : Function.Surjective (TensorProduct.lift b)) :
    Function.Surjective (TensorProduct.lift (pullPairing h b)) := by
  subst h
  intro z
  obtain ⟨w, hw⟩ := hb z
  rw [← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y => exact ⟨(show transportModule (rfl : R = R) N from x) ⊗ₜ
      (show transportModule (rfl : R = R) N from y), rfl⟩
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨c, hc⟩ := hv
    exact ⟨a + c, (map_add _ _ _).trans
      ((congrArg₂ (· + ·) ha hc).trans (map_add _ _ _).symm)⟩

end Transport

variable {X Y : ClassicalPrestack k} (L : StackLine X) (M : StackLine Y)

/-- The first root of a pair. -/
abbrev prodRootFst (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) : SquareRootPoint L :=
  P.fst

/-- The second root of a pair. -/
abbrev prodRootSnd (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) : SquareRootPoint M :=
  P.snd

/-- The points of a pair of roots. -/
abbrev rootPoints (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) : (X.prod Y).obj where
  fst := (prodRootFst L M P).point
  snd := (prodRootSnd L M P).point
  iso := P.iso
  isHomLift := P.isHomLift

/-- The second root of a pair at the pair of points. -/
def pulledRoot (P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj) :
    SquareRootPoint (M.pullback (prodSnd X Y)) where
  point := rootPoints L M P
  root := transportModule ((prodSnd X Y).w_obj (rootPoints L M P)).symm (prodRootSnd L M P).root
  invertible := invertible_transportModule _ (prodRootSnd L M P).root
  square := pullPairing _ (prodRootSnd L M P).square
  square_surjective := pullPairing_surjective _ (prodRootSnd L M P).square_surjective

variable {L M}

/-- The map of points of a map of pairs. -/
abbrev rootPointsMap {P Q : ((squareRootGerbe L).prod (squareRootGerbe M)).obj} (m : P ⟶ Q) :
    rootPoints L M P ⟶ rootPoints L M Q :=
  ⟨m.fst.point, m.snd.point, m.w⟩

/-- The map of second roots. -/
abbrev prodMapSnd {P Q : ((squareRootGerbe L).prod (squareRootGerbe M)).obj} (m : P ⟶ Q) :
    prodRootSnd L M P ⟶ prodRootSnd L M Q :=
  m.snd

/-- A map of pairs on the second roots. -/
def pulledRootMap {P Q : ((squareRootGerbe L).prod (squareRootGerbe M)).obj} (m : P ⟶ Q) :
    pulledRoot L M P ⟶ pulledRoot L M Q where
  point := rootPointsMap m
  root := transportMap _ _ (prodMapSnd m).root
  root_smul := transportMap_smul (M := (prodRootSnd L M P).root) (N := (prodRootSnd L M Q).root)
    ((prodSnd X Y).w_obj (rootPoints L M P)).symm ((prodSnd X Y).w_obj (rootPoints L M Q)).symm
    (prodMapSnd m).root (Functor.congr_hom (prodSnd X Y).w (rootPointsMap m))
    (prodMapSnd m).root_smul
  span_range_root := span_transportModule_eq_top ((prodSnd X Y).w_obj (rootPoints L M Q)).symm
    (prodRootSnd L M Q).root (prodMapSnd m).span_range_root
  map_square := (prodMapSnd m).map_square

variable (L M)

/-- **A pair of roots of two lines**, as roots at the pair of their points. -/
def toRootPairs : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
    (rootPairs (L.pullback (prodFst X Y)) (M.pullback (prodSnd X Y))).toBasedCategory where
  obj P :=
    { fst :=
        { point := rootPoints L M P
          root := P.fst.root
          invertible := P.fst.invertible
          square := P.fst.square
          square_surjective := P.fst.square_surjective }
      snd := pulledRoot L M P
      iso := Iso.refl _
      isHomLift := IsHomLift.id rfl }
  map m :=
    { fst :=
        { point := rootPointsMap m
          root := m.fst.root
          root_smul := m.fst.root_smul
          span_range_root := m.fst.span_range_root
          map_square := m.fst.map_square }
      snd := pulledRootMap m
      w := (Category.comp_id (rootPointsMap m)).trans (Category.id_comp (rootPointsMap m)).symm }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable {L M}

open LanglandsStatement.rootPairs (fstRoot sndRoot pointIso homFst homSnd)

/-- It is faithful. -/
instance faithful_toRootPairs : (toRootPairs L M).toFunctor.Faithful where
  map_injective {P Q m m'} e := by
    have h₁ : homFst ((toRootPairs L M).map m) = homFst ((toRootPairs L M).map m') := congrArg _ e
    have h₂ : homSnd ((toRootPairs L M).map m) = homSnd ((toRootPairs L M).map m') := congrArg _ e
    have hp : rootPointsMap m = rootPointsMap m' := congrArg SquareRootPoint.Hom.point h₁
    have hr₁ := congrArg SquareRootPoint.Hom.root h₁
    have hr₂ := congrArg SquareRootPoint.Hom.root h₂
    exact FiberProductPoint.Hom.ext
      (SquareRootPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst hp) hr₁)
      (SquareRootPoint.Hom.ext (congrArg FiberProductPoint.Hom.snd hp) hr₂)

/-- The map of algebras of a morphism of pairs through the second component. -/
theorem map_snd_eq_conj {a b : (X.prod Y).obj} (n : a ⟶ b) : Y.p.map ((prodSnd X Y).map n) =
    eqToHom ((prodSnd X Y).w_obj a) ≫ (X.prod Y).p.map n ≫ eqToHom ((prodSnd X Y).w_obj b).symm :=
  Functor.congr_hom (prodSnd X Y).w n

/-- It is full. -/
instance full_toRootPairs : (toRootPairs L M).toFunctor.Full where
  map_surjective {P Q} ψ := by
    let n : rootPoints L M P ⟶ rootPoints L M Q := (homFst ψ).point
    let f : pulledRoot L M P ⟶ pulledRoot L M Q := homSnd ψ
    have hn : f.point = n :=
      (Category.id_comp _).symm.trans ((rootPairs.comp_pointIso ψ).symm.trans (Category.comp_id _))
    let r : (prodRootSnd L M P).root →+ (prodRootSnd L M Q).root := f.root
    obtain ⟨m₂, h₂, h₂'⟩ := exists_squareRootPoint_hom (P := prodRootSnd L M P)
      (Q := prodRootSnd L M Q) n.snd r
      (smul_of_transportMap_smul ((prodSnd X Y).w_obj (rootPoints L M P)).symm
        ((prodSnd X Y).w_obj (rootPoints L M Q)).symm f.root (map_snd_eq_conj n)
        fun s x => hn ▸ f.root_smul s x) fun x y => by
          have h := f.map_square x y
          rw [hn] at h
          exact h
    let m : P ⟶ Q := ⟨⟨n.fst, (homFst ψ).root, (homFst ψ).root_smul, (homFst ψ).span_range_root,
      (homFst ψ).map_square⟩, m₂, by
        refine n.w.trans ?_
        exact congrArg (fun z => P.iso.hom ≫ Y.p.map z) h₂.symm⟩
    have hm : rootPointsMap m = n := FiberProductPoint.Hom.ext rfl h₂
    refine ⟨m, FiberProductPoint.Hom.ext (SquareRootPoint.Hom.ext hm rfl)
      (SquareRootPoint.Hom.ext (hm.trans hn.symm) h₂')⟩

/-- **Every pair of roots at one pair of points comes from roots at its points.** -/
theorem reachesPoints_toRootPairs :
    LanglandsTheory.BunPicard.ReachesPoints (toRootPairs L M) := fun Q => by
  let b₁ : (X.prod Y).obj := (fstRoot Q).point
  let b₂ : (X.prod Y).obj := (sndRoot Q).point
  let i : b₁ ≅ b₂ := pointIso Q
  have hi : (X.prod Y).p.map i.hom = eqToHom (rootPairs.base_eq Q) := HeckeKernel.map_pointIso Q
  let ℓ : SquareRootPoint L := ⟨b₁.fst, (fstRoot Q).root, (fstRoot Q).invertible,
    (fstRoot Q).square, (fstRoot Q).square_surjective⟩
  let m : SquareRootPoint M := SquareRootPoint.image (prodSnd X Y) (.refl _) (sndRoot Q)
  have h₀ : (X.prod Y).p.IsHomLift (𝟙 (X.p.obj b₁.fst)) i.hom := Q.isHomLift
  let j : b₁.snd ≅ b₂.snd := (prodSnd X Y).mapIso i
  have h₁ : (base k).p.IsHomLift (𝟙 (X.p.obj b₁.fst)) (Y.toFinal.map j.hom) :=
    (Y.toFinal.isHomLift_iff _ _).2 (((prodSnd X Y).isHomLift_iff _ _).2 h₀)
  have h₂ : (base k).p.IsHomLift (𝟙 (X.p.obj b₁.fst)) b₁.iso.hom := b₁.isHomLift
  have h₃ := IsHomLift.comp_lift_id_right' (base k).p (𝟙 (X.p.obj b₁.fst)) b₁.iso.hom
    (X.p.obj b₁.fst) (Y.toFinal.map j.hom)
  let P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj :=
    { fst := ℓ
      snd := m
      iso := b₁.iso ≪≫ Y.toFinal.mapIso j
      isHomLift := h₃ }
  have hi' : X.p.map i.hom.fst = eqToHom (rootPairs.base_eq Q) := hi
  let χ₁ : rootPoints L M P ⟶ b₁ := ⟨𝟙 _, j.inv, by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (congrArg (· ≫ b₁.iso.hom) (X.toFinal.map_id _)).trans ((Category.id_comp _).trans ?_)
    refine (Category.comp_id _).symm.trans (congrArg (b₁.iso.hom ≫ ·) ?_)
    exact (Y.toFinal.map_id _).symm.trans
      ((congrArg (fun z => Y.toFinal.map z) j.hom_inv_id.symm).trans (Y.toFinal.map_comp _ _))⟩
  let χ₂ : rootPoints L M P ⟶ b₂ := ⟨i.hom.fst, 𝟙 _, by
    refine i.hom.w.trans ((Category.comp_id _).symm.trans ?_)
    exact congrArg (_ ≫ ·) (Y.toFinal.map_id _).symm⟩
  obtain ⟨α, hα, -⟩ := exists_squareRootPoint_hom (P := fstRoot ((toRootPairs L M).obj P))
    (Q := fstRoot Q) χ₁ (AddMonoidHom.id _) (fun r x => (congrArg
      (fun f : X.p.obj b₁.fst ⟶ (X.prod Y).p.obj b₁ => f.hom r • (show (fstRoot Q).root from x))
        (X.p.map_id b₁.fst)).symm) fun x y => L.map_id _ _
  have e : (X.prod Y).p.map χ₂ = eqToHom ((prodSnd X Y).w_obj (rootPoints L M P)).symm ≫
      eqToHom ((prodSnd X Y).w_obj b₂) := hi'.trans (eqToHom_trans _ _).symm
  obtain ⟨β, hβ, -⟩ := exists_squareRootPoint_hom (P := pulledRoot L M P)
    (Q := sndRoot Q) χ₂ (AddMonoidHom.id _) (fun r x => (congrArg (fun f : X.p.obj b₁.fst ⟶ _ =>
      f.hom r • (show (sndRoot Q).root from x)) e).symm) fun x y => M.map_id _ _
  have h : χ₁ ≫ i.hom = χ₂ := FiberProductPoint.Hom.ext (Category.id_comp _) j.inv_hom_id
  refine ⟨P, ⟨α, β, ?_⟩, IsHomLift.of_fac' _ _ _ rfl rfl ?_⟩
  · exact (congrArg (· ≫ i.hom) hα).trans (h.trans (hβ.symm.trans (Category.id_comp _).symm))
  · refine (congrArg (X.prod Y).p.map hα).trans ((X.p.map_id _).trans ?_)
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm

section Products

variable {W Z : ClassicalPrestack k} {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))

/-- **The product of a root of each of two lines**, as a root of a third line. -/
def exteriorRoots : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L₀).toBasedCategory :=
  (toRootPairs L M).comp (productTo F φ)

/-- The product of the roots of the first line with a given family of roots of the second. -/
def timesRoot (ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory) :
    ((squareRootGerbe L).prod Z).toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory :=
  (prodLift (prodFst (squareRootGerbe L) Z) ((prodSnd (squareRootGerbe L) Z).comp ρ)).comp
    (exteriorRoots φ)

/-- The product of a given family of roots of the first line with the roots of the second. -/
def rootTimes (ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory) :
    (Z.prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ (squareRootGerbe L₀).toBasedCategory :=
  (timesMap ρ (squareRootGerbe M)).comp (exteriorRoots φ)

end Products

end SatakeTheory.MainEquivalence

end
