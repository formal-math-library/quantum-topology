import Canon.Lemmas.StatementNotions.AmpleGenerator.Represented
import Canon.Lemmas.StatementNotions.AmpleGenerator.Weight
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# The sign character

The trivial double coverings of schemes over a field `k` form a stack: a map of them is a map of
schemes with a sign. Its moduli space is the point. Every line bundle on it is a power of the sign
character, on which the maps act by their signs. The square of the sign character is trivial, so it
comes from the moduli space. If `2 ≠ 0`, the sign character itself does not.

## Main results

* `StatementNotions.signCharacter`: the sign character.
* `StatementNotions.exists_iso_tensorPow_signCharacter`: it generates the group of line bundles.
* `StatementNotions.exists_isModuliSpace_signCharacter`: its square comes from the moduli space.
* `StatementNotions.isEmpty_ofScheme_iso_signCharacter`: it does not come from the moduli space.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

section Generator

variable {X : Scheme.{u}} {M N : X.Modules} {z : Γ(M, ⊤)} (hz : IsGenerator M z)

include hz

/-- An isomorphism takes a global generator to one. -/
theorem isGenerator_app_top (χ : M ≅ N) : IsGenerator N (χ.hom.app ⊤ z) := by
  obtain ⟨α, hα⟩ := hz.exists_iso_unit
  have h : α.inv.app ⊤ (1 : Γ(X, ⊤)) = z := by
    rw [← hα]
    exact congr(($(α.hom_inv_id)).app ⊤ z)
  exact h ▸ isGenerator_of_iso_unit (χ.symm ≪≫ α)

/-- On an integral scheme a linear involution takes a generator to itself or to its negative. -/
theorem eq_or_eq_neg_of_involutive [AlgebraicGeometry.IsIntegral X] (φ : Γ(M, ⊤) → Γ(M, ⊤))
    (hφ : ∀ (r : Γ(X, ⊤)) x, φ (r • x) = r • φ x) (h : φ (φ z) = z) : φ z = z ∨ φ z = -z := by
  obtain ⟨r, hr⟩ := (hz ⊤ le_rfl).2 (φ z)
  have hr : r • z = φ z := by simpa only [res_self] using hr
  have hrr : r * r = 1 := (hz ⊤ le_rfl).1 <| by
    simp only [res_self, mul_smul, one_smul]
    rw [hr, ← hφ, hr, h]
  obtain rfl | rfl := mul_self_eq_one_iff.1 hrr
  · exact Or.inl (by rw [← hr, one_smul])
  · exact Or.inr (by rw [← hr, neg_smul, one_smul])

/-- If a generator is its own negative, then `2 = 0`. -/
theorem two_eq_zero_of_neg_eq (h : -z = z) : (2 : Γ(X, ⊤)) = 0 :=
  (hz ⊤ le_rfl).1 <| by simp only [res_self, two_smul, zero_smul, neg_eq_iff_add_eq_zero.1 h]

end Generator

section TrivialCovering

variable (k : Type u) [Field k]

/-- The trivial double coverings of schemes over `k`: a map of them is a map of schemes with a
sign. -/
abbrev TrivialCovering := Over (Spec (CommRingCat.of k)) × SingleObj ℤˣ

/-- The base of a trivial double covering. -/
abbrev coveringBase : TrivialCovering k ⥤ Over (Spec (CommRingCat.of k)) :=
  CategoryTheory.Prod.fst _ _

/-- The sign of a map of trivial double coverings. -/
abbrev coveringSign : TrivialCovering k ⥤ SingleObj ℤˣ :=
  CategoryTheory.Prod.snd _ _

/-- The trivial double covering of the point. -/
abbrev pointCovering : TrivialCovering k := (Over.mk (𝟙 _), SingleObj.star _)

variable {k} {L : StackModule (coveringBase k)}

/-- The map to the trivial double covering of the point with sign `s`. -/
abbrev toPointCovering (y : TrivialCovering k) (s : ℤˣ) : y ⟶ pointCovering k :=
  (Over.homMk y.1.hom (Category.comp_id _), s)

/-- A map to the trivial double covering of the point is determined by its sign. -/
theorem eq_of_mapSign_eq {y : TrivialCovering k} {f g : y ⟶ pointCovering k}
    (h : mapSign (coveringSign k) f = mapSign (coveringSign k) g) : f = g :=
  Prod.ext (Over.mkIdTerminal.hom_ext _ _) h

/-- **A line bundle on the stack of trivial double coverings has weight zero or one.** -/
theorem hasWeight_zero_or_one (hL : L.IsLineBundle) :
    HasWeight L (coveringSign k) 0 ∨ HasWeight L (coveringSign k) 1 := by
  obtain ⟨U, hU, z, hz⟩ := (isInvertible_of_rank_one
    (hL.isLocallyFree (pointCovering k))).exists_isGenerator (default : Spec (CommRingCat.of k))
  obtain rfl : U = ⊤ := top_unique fun x _ =>
    Subsingleton.elim (α := Spec (CommRingCat.of k)) default x ▸ hU
  let σ : pointCovering k ⟶ pointCovering k := (𝟙 _, (-1 : ℤˣ))
  have key : ∀ n, restrictSection L σ z = (-1 : ℤˣ) ^ n • z → HasWeight L (coveringSign k) n := by
    intro n hn
    have hs : ∀ s : ℤˣ, restrictSection L (toPointCovering (pointCovering k) s) z = s ^ n • z := by
      intro s
      obtain rfl | rfl := Int.units_eq_one_or s
      · rw [one_pow, one_smul, eq_of_mapSign_eq (f := toPointCovering _ 1) (g := 𝟙 _) rfl,
          restrictSection_id hL]
      · rwa [eq_of_mapSign_eq (f := toPointCovering _ (-1)) (g := σ) rfl]
    refine ⟨fun y => restrictSection L (toPointCovering y 1) z, fun y => ?_, fun y y' f => ?_⟩
    · exact isGenerator_app_top (hz.pullback_top _) (asIso (L.map (toPointCovering y 1)))
    · have hc : f ≫ toPointCovering y' 1 =
          toPointCovering y 1 ≫ toPointCovering (pointCovering k) (mapSign (coveringSign k) f) :=
        eq_of_mapSign_eq ((one_mul (mapSign (coveringSign k) f)).trans (mul_one _).symm)
      rw [← restrictSection_comp f hL, hc, restrictSection_comp _ hL, hs]
      exact sectionMap_smul _ _ _ _
  have h1 : restrictSection L σ (restrictSection L σ z) = z := by
    rw [← restrictSection_comp σ hL, eq_of_mapSign_eq (f := σ ≫ σ) (g := 𝟙 _) rfl,
      restrictSection_id hL]
  have h2 : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsIntegral ((coveringBase k).obj (pointCovering k)).left := h2
  refine (eq_or_eq_neg_of_involutive hz (restrictSection L σ) (fun r x => ?_) h1).imp
    (fun h => key 0 ?_) fun h => key 1 ?_
  · have hr : ((coveringBase k).map σ).left.appTop r = r :=
      congr($(Scheme.Hom.id_appTop (X := Spec (CommRingCat.of k))) r)
    rw [restrictSection_smul, hr]
  · rw [h, pow_zero, one_smul]
  · rw [h, pow_one, Units.neg_smul, one_smul]

variable (k) in
/-- The sign character: the structure sheaf on which the maps act by their signs. -/
def signCharacter : StackModule (coveringBase k) :=
  signTwist (const (coveringBase k) (structureModule (Spec (CommRingCat.of k)))) (coveringSign k)

variable (k) in
/-- The sign character is a line bundle. -/
theorem isLineBundle_signCharacter : (signCharacter k).IsLineBundle :=
  isLineBundle_signTwist (isLineBundle_const _ (isLocallyFreeOfRank_one_structureModule _))

variable (k) in
/-- The sign character has weight one. -/
theorem hasWeight_signCharacter : HasWeight (signCharacter k) (coveringSign k) 1 :=
  hasWeight_const.signTwist

/-- **Every line bundle is a power of the sign character.** -/
theorem exists_iso_tensorPow_signCharacter (hL : L.IsLineBundle) :
    ∃ m, Nonempty (L ≅ (signCharacter k).tensorPow m) :=
  (hasWeight_zero_or_one hL).elim
    (fun h => ⟨0, h.nonempty_iso ((hasWeight_signCharacter k).tensorPow 0)⟩)
    fun h => ⟨1, h.nonempty_iso ((hasWeight_signCharacter k).tensorPow 1)⟩

variable (k) in
/-- The maps from the bases of all trivial double coverings to the point. -/
def pointCocone : Cocone ((⊤ : ObjectProperty (TrivialCovering k)).ι ⋙ coveringBase k) where
  pt := Over.mk (𝟙 _)
  ι :=
    { app := fun y => Over.homMk y.obj.1.hom (Category.comp_id _)
      naturality := fun _ _ _ => Over.mkIdTerminal.hom_ext _ _ }

variable (k) in
/-- **The point is the moduli space of the trivial double coverings.** -/
theorem isModuliSpace_pointCocone : IsModuliSpace (pointCocone k) where
  nonempty_isColimit := ⟨
    { desc := fun s => s.ι.app ⟨pointCovering k, trivial⟩
      fac := fun s y =>
        s.w (ObjectProperty.homMk (toPointCovering y.obj 1) : y ⟶ ⟨pointCovering k, trivial⟩)
      uniq := fun _ m h => ((Category.id_comp m).symm.trans
        (congrArg (· ≫ m) (Over.mkIdTerminal.hom_ext _ _))).trans (h ⟨pointCovering k, trivial⟩) }⟩
  exists_lift _ _ _ b _ := ⟨⟨(Over.mk b, SingleObj.star _), trivial⟩, Iso.refl _,
    Over.mkIdTerminal.hom_ext _ _⟩
  eq_iff K _ _ b x y _ _ := by
    let e : x.left.obj.1 ≅ y.left.obj.1 := asIso x.hom ≪≫ (asIso y.hom).symm
    have he : e.hom ≫ y.hom = x.hom := by simp [e]
    exact iff_of_true (Over.mkIdTerminal.hom_ext _ _) (isSEquivalent_of_iso
      (CostructuredArrow.isoMk (ObjectProperty.isoMk _ (Iso.prod e (Iso.refl _))) he))

variable (k) in
/-- **The square of the sign character comes from an ample line bundle on the moduli space.** -/
theorem exists_isModuliSpace_signCharacter :
    ∃ (M : Cocone ((⊤ : ObjectProperty (TrivialCovering k)).ι ⋙ coveringBase k)) (m : ℕ)
      (N : M.pt.left.Modules), IsModuliSpace M ∧ 0 < m ∧
        ((signCharacter k).tensorPow m).sections ≠ ⊥ ∧ IsAmple N ∧
        Nonempty (ofScheme M.ι.app M.w N ≅
          ((signCharacter k).tensorPow m).pullback (⊤ : ObjectProperty _).ι) := by
  have h := ((hasWeight_signCharacter k).tensorPow 2).zero_of_two
  have h0 : Nontrivial Γ(Spec (CommRingCat.of k), ⊤) := inferInstance
  have : Nontrivial Γ(((coveringBase k).obj (pointCovering k)).left, ⊤) := h0
  exact ⟨pointCocone k, 2, structureModule _, isModuliSpace_pointCocone k, two_pos,
    h.sections_ne_bot (pointCovering k),
    @isAmple_of_isAffine (Spec (CommRingCat.of k)) _ _ (isInvertible_unit _),
    hasWeight_ofScheme.nonempty_iso (h.pullback _)⟩

/-- **The sign character does not come from a module on the moduli space,** unless `2 = 0`. -/
theorem isEmpty_ofScheme_iso_signCharacter [NeZero (2 : k)]
    (M : Cocone ((⊤ : ObjectProperty (TrivialCovering k)).ι ⋙ coveringBase k))
    (N : M.pt.left.Modules) :
    IsEmpty (ofScheme M.ι.app M.w N ≅ (signCharacter k).pullback (⊤ : ObjectProperty _).ι) := by
  refine ⟨fun i => ?_⟩
  let t : (⊤ : ObjectProperty (TrivialCovering k)).FullSubcategory := ⟨pointCovering k, trivial⟩
  let σ : t ⟶ t := ObjectProperty.homMk (𝟙 _, (-1 : ℤˣ))
  have hσ : mapSign (coveringSign k) σ.hom = -1 := rfl
  obtain ⟨e, he, hf⟩ := hasWeight_signCharacter k
  have h1 : -e t.obj = e t.obj := by
    refine Eq.trans ?_ (restrictSection_eq_self_of_iso i (s := σ) rfl (e t.obj))
    refine Eq.trans ?_ (hf _ _ σ.hom).symm
    rw [hσ, pow_one, Units.neg_smul, one_smul]
  have h2 : (2 : Γ(Spec (CommRingCat.of k), ⊤)) = 0 := two_eq_zero_of_neg_eq (he t.obj) h1
  refine NeZero.ne (2 : k) ?_
  have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).hom h2
  rwa [map_ofNat, map_zero] at h3

end TrivialCovering

end StatementNotions

end
