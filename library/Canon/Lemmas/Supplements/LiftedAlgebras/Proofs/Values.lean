import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.Proofs.MapsToPowers
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Family

/-!
# The points of a lifted algebra

A lifted algebra is a composite algebra with a point of its value at the identity of its shape.

## Main results

* `Supplements.algFamily`: families of algebras as maps of three variables.
* `Supplements.IsMonoidalFibration.exists_lift_forgetAlg`: lifts of families of composite algebras
  are given by points of their values.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat
open MonoidalClosed (curry uncurry uncurry_curry curry_uncurry uncurry_natural_left
  uncurry_natural_right uncurry_injective)

noncomputable section

namespace Supplements

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
  {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop} {I : Fin n → SimplexCategory}

/-- The algebras of a family lie over the base. -/
theorem uncurry_predAlg_comp {K : SSet.{u}} (φ : K ⟶ (predAlg p P I : SSet.{u})) :
    uncurry (φ ≫ (predAlg p P I).ι) ≫ p = fst _ K ≫ NDelta.overProj.{u} I := by
  have e : (predAlg p P I).ι ≫ (ihom (NDelta.over.{u} I)).map p =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} I)) :=
    congrArg (SSet.Subcomplex.homOfLE inf_le_left ≫ ·) (fibre_ι_comp _ _)
  rw [← uncurry_natural_right, Category.assoc, e, SSet.comp_const, uncurry_const_eq_fst_comp,
    Equiv.symm_apply_apply]

/-- The members of a family of algebras have the property. -/
theorem lift_const_comp_uncurry_predAlg {K : SSet.{u}} (φ : K ⟶ (predAlg p P I : SSet.{u}))
    (x : K _⦋0⦌) : P I (lift (𝟙 _) (SSet.const x) ≫ uncurry (φ ≫ (predAlg p P I).ι)) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact (vertex_mem_fullSubcomplex_iff _).1 (φ.app _ x).2.2

/-- A family of maps over the base with the property is a map to the algebras. -/
theorem exists_hom_predAlg {K : SSet.{u}} (d : NDelta.over.{u} I ⊗ K ⟶ C)
    (hd : d ≫ p = fst _ K ≫ NDelta.overProj.{u} I)
    (hP : ∀ x : K _⦋0⦌, P I (lift (𝟙 _) (SSet.const x) ≫ d)) :
    ∃ φ : K ⟶ (predAlg p P I : SSet.{u}), uncurry (φ ≫ (predAlg p P I).ι) = d := by
  refine ⟨SSet.Subcomplex.lift (curry d) (le_inf (range_le_fibre _ _ _ ?_)
    (range_le_fullSubcomplex _ fun x => ?_)), ?_⟩
  · refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_curry, hd, uncurry_const_eq_fst_comp,
      Equiv.symm_apply_apply]
  · change P I _
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry]
    exact hP x
  · exact (congrArg uncurry (SSet.Subcomplex.lift_ι _ _)).trans (uncurry_curry _)

/-- Maps to a power are determined by their maps of two variables and their maps to the base. -/
theorem deltaPower_hom_ext {V O : SSet.{u}} {q : V ⟶ NFin.{u}} {k : SegalGamma}
    {M M' : O ⟶ (deltaPower q n k : SSet.{u})}
    (h₁ : M ≫ deltaPower.proj q n k = M' ≫ deltaPower.proj q n k)
    (h₂ : powerValues q k M = powerValues q k M') : M = M' := by
  refine (cancel_mono (deltaPower q n k).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simpa only [Category.assoc] using uncurry_injective h₂
  · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)

/-- The map of two variables of a map to a power lies over pointed finite sets. -/
theorem powerValues_comp_base {V O : SSet.{u}} {q : V ⟶ NFin.{u}} {k : SegalGamma}
    (M : O ⟶ (deltaPower q n k : SSet.{u})) :
    powerValues q k M ≫ q = _ ◁ (M ≫ deltaPower.proj q n k) ≫ gammaBase.{u} n k := by
  rw [← uncurry_natural_right, Category.assoc, Category.assoc, deltaPower_ι_fst_comp,
    ← Category.assoc (deltaPower q n k).ι]
  change uncurry (M ≫ deltaPower.proj q n k ≫ _) = _
  rw [← Category.assoc, uncurry_natural_left, uncurry_curry]

/-- The map of two variables of a map to a power sends the edges in the first variable to
coCartesian edges. -/
theorem isCoCartesianEdge_powerValues {V O : SSet.{u}} {q : V ⟶ NFin.{u}} {k : SegalGamma}
    (M : O ⟶ (deltaPower q n k : SSet.{u})) (e : (gammaUnder.{u}.obj (op k)) _⦋1⦌) (o : O _⦋0⦌) :
    IsCoCartesianEdge q ((powerValues q k M).app (op ⦋1⦌) (e, O.σ 0 o)) := by
  have h := isCoCartesianEdge_deltaPower q k e (M.app _ o)
  rw [← SSet.σ_naturality_apply] at h
  rw [powerValues, uncurry_natural_left]
  exact h

section Values

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {k : SegalGamma}
  {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})) → Prop}

/-- The map of three variables of a family of algebras of a power. -/
def algFamily {K : SSet.{u}} (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) ⊗ K ⟶ V :=
  (α_ _ _ _).hom ≫ powerValues q k (uncurry (φ ≫ (predAlg (deltaPower.proj q n k) Q I).ι))

/-- Restriction of the parameters of a family. -/
theorem algFamily_comp {K L : SSet.{u}} (i : K ⟶ L)
    (φ : L ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    algFamily (i ≫ φ) = _ ◁ i ≫ algFamily φ := by
  rw [algFamily, Category.assoc, uncurry_natural_left, powerValues_comp, algFamily]
  simp

/-- The members of a family. -/
theorem lift_const_comp_algFamily {K : SSet.{u}}
    (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) (x : K _⦋0⦌) :
    lift (𝟙 _) (SSet.const x) ≫ algFamily φ =
      powerValues q k (lift (𝟙 _) (SSet.const x) ≫
        uncurry (φ ≫ (predAlg (deltaPower.proj q n k) Q I).ι)) := by
  rw [powerValues_comp, algFamily, ← Category.assoc]
  congr 1

/-- The map of three variables of a family lies over pointed finite sets. -/
theorem algFamily_comp_base {K : SSet.{u}}
    (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    algFamily φ ≫ q = fst _ K ≫ deltaPowerBase k (NDelta.overProj.{u} I) := by
  rw [algFamily, Category.assoc, powerValues_comp_base, uncurry_predAlg_comp]
  ext m ⟨⟨a, b⟩, c⟩
  rfl

/-- The members of a family of algebras send the edges in the first variable to coCartesian
edges. -/
theorem isCoCartesianEdge_algFamily_base {K : SSet.{u}}
    (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u}))
    (e : (gammaUnder.{u}.obj (op k)) _⦋1⦌) (o : (NDelta.over.{u} I) _⦋0⦌) (x : K _⦋0⦌) :
    IsCoCartesianEdge q ((algFamily φ).app (op ⦋1⦌) ((e, (NDelta.over.{u} I).σ 0 o), K.σ 0 x)) :=
  isCoCartesianEdge_powerValues (uncurry (φ ≫ (predAlg (deltaPower.proj q n k) Q I).ι)) e (o, x)

/-- The value of an algebra at a vertex of its shape. -/
def pointAt (v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌) :
    (predAlg (deltaPower.proj q n k) Q I : SSet.{u}) ⟶ V :=
  lift (SSet.const v) (𝟙 _) ≫ algFamily (𝟙 _)

/-- The values of a family at a vertex of the shape. -/
theorem comp_pointAt (v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌) {K : SSet.{u}}
    (φ : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    φ ≫ pointAt v = lift (SSet.const v) (𝟙 _) ≫ algFamily φ := by
  have h := comp_lift_const_assoc v φ (algFamily (𝟙 _) : _ ⟶ V)
  rw [← algFamily_comp, Category.comp_id] at h
  exact h

/-- Families of algebras are determined by their maps of three variables. -/
theorem predAlg_hom_ext {K : SSet.{u}}
    {φ φ' : K ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})}
    (h : algFamily φ = algFamily φ') : φ = φ' := by
  refine (cancel_mono (predAlg (deltaPower.proj q n k) Q I).ι).1 (uncurry_injective
    (deltaPower_hom_ext ?_ ((Iso.cancel_iso_hom_left _ _ _).1 h)))
  rw [uncurry_predAlg_comp, uncurry_predAlg_comp]

end Values

namespace IsMonoidalFibration

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)
  (k : SegalGamma) (I : Fin n → SimplexCategory)

/-- The infinity-category of lifted algebras of a shape. -/
abbrev lifted : SSet.{u} := predAlg (deltaPower.proj (w ≫ q) n k) (h.IsLifted k) I

/-- The infinity-category of composite algebras of a shape. -/
abbrev _root_.Supplements.composite (q : V ⟶ NFin.{u}) (k : SegalGamma)
    (I : Fin n → SimplexCategory) : SSet.{u} :=
  predAlg (deltaPower.proj q n k) (DeltaAlg.IsComposite (deltaPower.proj q n k)) I

/-- The map that forgets the points of lifted algebras of a shape. -/
def forgetAlg : h.lifted k I ⟶ composite q k I :=
  SSet.Subcomplex.lift _ (range_mapAlg_le (h.push n k)
    (deltaPowerPush_proj rfl h.isCoCartesianEdge_app n k) (fun _ _ _ hP => hP.1) I)

/-- Forgetting points composes families with the fibration. -/
theorem algFamily_comp_forgetAlg {K : SSet.{u}} (φ : K ⟶ h.lifted k I) :
    algFamily (φ ≫ h.forgetAlg k I) = algFamily φ ≫ w := by
  have e : uncurry ((φ ≫ h.forgetAlg k I) ≫ (predAlg (deltaPower.proj q n k)
      (DeltaAlg.IsComposite (deltaPower.proj q n k)) I).ι) =
        uncurry (φ ≫ (predAlg (deltaPower.proj (w ≫ q) n k) (h.IsLifted k) I).ι) ≫ h.push n k := by
    rw [← uncurry_natural_right]
    rfl
  rw [algFamily, e, powerValues_comp_deltaPowerPush, algFamily, Category.assoc]

/-- The structure maps of the members of a family of lifted algebras keep the points. -/
theorem isCoCartesianEdge_algFamily {K : SSet.{u}} (φ : K ⟶ h.lifted k I)
    (e : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋1⦌) (x : K _⦋0⦌) :
    IsCoCartesianEdge w ((algFamily φ).app _ (e, K.σ 0 x)) := by
  have hx := (lift_const_comp_uncurry_predAlg φ x).2 e
  rw [← lift_const_comp_algFamily] at hx
  exact (congrArg (fun z => IsCoCartesianEdge w ((algFamily φ).app _ z))
    (lift_id_const_app_one x e)).mp hx

/-- A family of algebras with points over a family of composite algebras is one of lifted algebras
if the structure maps keep the points. -/
theorem exists_hom_lifted {L : SSet.{u}} (b : L ⟶ composite q k I)
    (F : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) ⊗ L ⟶ W) (hF : F ≫ w = algFamily b)
    (he : ∀ e (x : L _⦋0⦌), IsCoCartesianEdge w (F.app _ (e, L.σ 0 x))) :
    ∃ l : L ⟶ h.lifted k I, algFamily l = F ∧ l ≫ h.forgetAlg k I = b := by
  have hq : F ≫ w ≫ q = fst _ L ≫ deltaPowerBase k (NDelta.overProj.{u} I) := by
    rw [← Category.assoc, hF, algFamily_comp_base]
  have hval (x : L _⦋0⦌) (e : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋1⦌) :
      (lift (𝟙 _) (SSet.const x) ≫ F).app (op ⦋1⦌) e = F.app _ (e, L.σ 0 x) :=
    congrArg (F.app (op ⦋1⦌)) (lift_id_const_app_one x e)
  obtain ⟨d, hd, hdF⟩ := exists_lift_deltaPower (w ≫ q) k (NDelta.overProj.{u} I) F hq
    fun x => ⟨by rw [Category.assoc, hq, lift_fst_assoc, Category.id_comp], fun e o => by
      refine (congrArg (IsCoCartesianEdge (w ≫ q)) (hval x _)).mpr ((he _ x).comp_of_app ?_)
      have := isCoCartesianEdge_algFamily_base b e o x
      rw [← hF] at this
      exact this⟩
  have hx (x : L _⦋0⦌) : powerValues (w ≫ q) k (lift (𝟙 _) (SSet.const x) ≫ d) =
      lift (𝟙 _) (SSet.const x) ≫ F := by
    rw [powerValues_comp, ← hdF, ← Category.assoc (lift _ _)]
    congr 1
  have hP (x : L _⦋0⦌) : h.IsLifted k I (lift (𝟙 _) (SSet.const x) ≫ d) := by
    refine ⟨?_, fun e => ?_⟩
    · refine (congrArg (DeltaAlg.IsComposite (deltaPower.proj q n k) I)
        (deltaPower_hom_ext ?_ ?_)).mp (lift_const_comp_uncurry_predAlg b x)
      · rw [Category.assoc, uncurry_predAlg_comp, Category.assoc, deltaPowerPush_proj,
          Category.assoc, hd]
      · rw [← lift_const_comp_algFamily, powerValues_comp_deltaPowerPush, hx, Category.assoc, hF]
    · rw [hx, hval]
      exact he e x
  obtain ⟨l, hl⟩ := exists_hom_predAlg (P := h.IsLifted k) d hd hP
  have hlF : algFamily l = F := by
    rw [algFamily, hl]
    exact hdF
  exact ⟨l, hlF, predAlg_hom_ext (by rw [algFamily_comp_forgetAlg, hlF, hF])⟩

/-- **A lifted algebra is a composite algebra with a point** of its value at an initial vertex of
its shape, also in families. -/
theorem exists_lift_forgetAlg {v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌}
    (hv : IsStronglyInitial v) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (a : K ⟶ h.lifted k I)
    (b : L ⟶ composite q k I) (x : L ⟶ W) (hab : a ≫ h.forgetAlg k I = i ≫ b)
    (hx : x ≫ w = b ≫ pointAt v) (hax : a ≫ pointAt v = i ≫ x) :
    ∃ l : L ⟶ h.lifted k I, i ≫ l = a ∧ l ≫ h.forgetAlg k I = b ∧ l ≫ pointAt v = x := by
  obtain ⟨c, hc₀, hc₁, hc⟩ := hv.exists_contraction
  have := h.base.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  obtain ⟨F, hF, hiF, hvF, he⟩ := h.fibration.exists_family_extension_of_contraction hc₀ hc₁ hc i
    (algFamily b) (algFamily a) x
    (by rw [← algFamily_comp_forgetAlg, hab, algFamily_comp]) (by rw [hx, comp_pointAt])
    (by rw [← comp_pointAt, hax]) (h.isCoCartesianEdge_algFamily k I a)
  obtain ⟨l, hl, hlb⟩ := h.exists_hom_lifted k I b F hF he
  exact ⟨l, predAlg_hom_ext (by rw [algFamily_comp, hl, hiF]), hlb, by rw [comp_pointAt, hl, hvF]⟩

end IsMonoidalFibration

end Supplements

end
