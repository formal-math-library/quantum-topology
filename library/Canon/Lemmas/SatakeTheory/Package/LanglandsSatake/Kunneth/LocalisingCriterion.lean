import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.OpenRestrictionPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.SurjectiveLocalization

/-!
# Maps of modules that localise on the members of an affine cover

A map of D-modules which localise on the members of an affine cover is invertible once it is
bijective on the sections over the members. The extension from an open `D` localises on `Q` where
the module does on `D ⊓ Q`.

## Main results

* `LanglandsSatake.isIso_of_isLocalizingOn`
* `LanglandsSatake.isLocalizingOn_extendFromOpen`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient

namespace SatakePackage.LanglandsSatake

open SatakePackage

/-- An element equal to the image of a unit is a unit. -/
theorem isUnit_of_eq_map {A R : Type*} [Semiring A] [Semiring R] (φ : A →+* R) {a : A}
    (ha : IsUnit a) {r : R} (h : r = φ a) : IsUnit r :=
  h ▸ ha.map φ

section

variable {X : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {M N : SheafOfModules.{u} S} {U V : Opens X} (h : V ≤ U) {c : S.obj.obj (op U)}

/-- Where an element is inverted, a map bijective on the sections over an open is so over the
smaller one. -/
theorem bijective_app_of_isInvertedOn (φ : M ⟶ N) (hM : IsInvertedOn M h c)
    (hN : IsInvertedOn N h c) (hc : IsUnit (resRing S h c))
    (hφ : Function.Bijective (φ.val.app (op U))) :
    Function.Bijective (φ.val.app (op V)) := by
  have hsm : ∀ (n : ℕ) (m : M.val.obj (op U)), resHom M h (c ^ n • m) =
      resRing S h c ^ n • resHom M h m := fun n m =>
    (resHom_smul M h _ m).trans (congrArg (· • _) (map_pow (resRing S h) c n))
  have nat : ∀ m : M.val.obj (op U), φ.val.app (op V) (resHom M h m) =
      resHom N h (φ.val.app (op U) m) := fun m =>
    PresheafOfModules.naturality_apply φ.val (homOfLE h).op m
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨n, m, hm⟩ := hM.exists_lift s
    obtain ⟨p, hp⟩ := hN.exists_torsion (φ.val.app (op U) m) (by
      refine (nat m).symm.trans ((congrArg _ hm).trans ?_)
      exact ((φ.val.app (op V)).hom.map_smul _ s).trans ((congrArg _ hs).trans (smul_zero _)))
    have hm0 : c ^ p • m = 0 :=
      hφ.1 (((φ.val.app (op U)).hom.map_smul _ m).trans (hp.trans (map_zero _).symm))
    refine ((hc.pow p).mul (hc.pow n)).smul_left_cancel.1 ?_
    rw [smul_zero, mul_smul, ← hm, ← hsm, hm0, map_zero]
  · obtain ⟨n, y, hy⟩ := hN.exists_lift t
    obtain ⟨m, rfl⟩ := hφ.2 y
    obtain ⟨u, hu⟩ := hc.pow n
    refine ⟨(↑u⁻¹ : S.obj.obj (op V)) • resHom M h m, ?_⟩
    refine ((φ.val.app (op V)).hom.map_smul _ _).trans ?_
    exact (congrArg _ ((nat m).trans (hy.trans (congrArg (· • t) hu.symm)))).trans
      (inv_smul_smul u t)

/-- The extension from an open localises where the module does on the parts in the open. -/
theorem isInvertedOn_extendFromOpen {D : Opens X}
    (hM : IsInvertedOn M (inf_le_inf_left D h) (resRing S inf_le_right c)) :
    IsInvertedOn ((extendFromOpen D S).obj M) h c where
  exists_lift s := by
    obtain ⟨n, t, ht⟩ := hM.exists_lift s
    refine ⟨n, t, ht.trans (congrArg (· • (show M.val.obj (op (D ⊓ V)) from s)) ?_)⟩
    refine Eq.trans ?_ (map_pow (resRing S inf_le_right) (resRing S h c) n).symm
    exact congrArg (· ^ n) ((resRing_resRing S _ _ c).trans (resRing_resRing S _ _ c).symm)
  exists_torsion t ht := by
    obtain ⟨n, hn⟩ := hM.exists_torsion t ht
    exact ⟨n, (congrArg (· • (show M.val.obj (op (D ⊓ U)) from t))
      (map_pow (resRing S inf_le_right) c n)).trans hn⟩

end

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A function is invertible on its basic open. -/
theorem isUnit_resRing_functionRingHom {U : X.left.Opens} (f : Γ(X.left, U)) :
    IsUnit (resRing (differentialOperatorSheaf X) (X.left.basicOpen_le f)
      (functionRingHom X U f)) := by
  have h : IsUnit (restrictSections X (X.left.basicOpen_le f) f) :=
    RingedSpace.isUnit_res_basicOpen X.left.toRingedSpace f
  exact isUnit_of_eq_map (functionRingHom X _) h (resRing_functionRingHom _ f)

/-- A D-module localises on an open if its sections over the basic opens are those over the open
with the functions inverted. -/
theorem isLocalizingOn_of_isInvertedOn {U : X.left.Opens}
    (h : ∀ f, IsInvertedOn M (X.left.basicOpen_le f) (functionRingHom X U f)) :
    ((forgetAction X).obj M).IsLocalizingOn U where
  exists_lift f (s : M.val.obj (op (X.left.basicOpen f))) := by
    obtain ⟨n, t, ht⟩ := (h f).exists_lift s
    refine ⟨n, t, ht.trans (Eq.trans (congrArg (· • s) ?_) (smul_eq_functionRingHom_smul _ s).symm)⟩
    exact (congrArg (· ^ n) (resRing_functionRingHom _ f)).trans (map_pow _ _ _).symm
  exists_torsion f (t : M.val.obj (op U)) ht := by
    obtain ⟨n, hn⟩ := (h f).exists_torsion t ht
    exact ⟨n, (congrArg (· • t) (map_pow _ f n)).trans hn⟩

/-- **The criterion.** A map of modules localising on the members of an affine cover is invertible
if it is bijective on the sections over them. -/
theorem isIso_of_isLocalizingOn (φ : M ⟶ N)
    (h : ∀ x : X.left, ∃ Q : X.left.Opens, IsAffineOpen Q ∧ x ∈ Q ∧
      ((forgetAction X).obj M).IsLocalizingOn Q ∧ ((forgetAction X).obj N).IsLocalizingOn Q ∧
      Function.Bijective (φ.val.app (op Q))) : IsIso φ := by
  let P : X.left.Opens → Prop := fun U => ∃ (Q : X.left.Opens) (g : Γ(X.left, Q)),
    U = X.left.basicOpen g ∧ ((forgetAction X).obj M).IsLocalizingOn Q ∧
      ((forgetAction X).obj N).IsLocalizingOn Q ∧ Function.Bijective (φ.val.app (op Q))
  have hP : ∀ (W : X.left.Opens), ∀ x ∈ W, ∃ U, P U ∧ x ∈ U ∧ U ≤ W := fun W x hx => by
    obtain ⟨Q, hQ, hxQ, h₁, h₂, h₃⟩ := h x
    obtain ⟨g, hgW, hxg⟩ := hQ.exists_basicOpen_le ⟨x, hx⟩ hxQ
    exact ⟨_, ⟨Q, g, rfl, h₁, h₂, h₃⟩, hxg, hgW⟩
  have hφ : ∀ W : X.left.Opens, Function.Bijective (φ.val.app (op W)) := fun W =>
    bijective_app_of_basis φ P hP (V := W) (fun U ⟨_, g, hU, h₁, h₂, h₃⟩ _ => by
      subst hU
      exact bijective_app_of_isInvertedOn (X.left.basicOpen_le g) φ
        (isInvertedOn_functionRingHom h₁ rfl _) (isInvertedOn_functionRingHom h₂ rfl _)
        (isUnit_resRing_functionRingHom g) h₃) le_rfl
  have : IsIso ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map φ) := by
    have : ∀ W, IsIso (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map φ).app W) :=
      fun W => (ConcreteCategory.isIso_iff_bijective _).2 (hφ W.unop)
    exact NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso φ (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)

/-- The extension from an open localises where the module does on the trace of the open. -/
theorem isLocalizingOn_extendFromOpen {D Q : X.left.Opens}
    (hM : ((forgetAction X).obj M).IsLocalizingOn (D ⊓ Q)) :
    ((forgetAction X).obj ((extendFromOpen D (differentialOperatorSheaf X)).obj M)).IsLocalizingOn
      Q :=
  isLocalizingOn_of_isInvertedOn fun g => isInvertedOn_extendFromOpen _ (by
    rw [resRing_functionRingHom]
    refine isInvertedOn_functionRingHom hM (Eq.symm ?_) _
    exact (X.left.basicOpen_res g (homOfLE inf_le_right).op).trans (le_antisymm
      (inf_le_inf_right _ inf_le_left)
      (le_inf (inf_le_inf_left _ (X.left.basicOpen_le g)) inf_le_right)))

end SatakePackage.LanglandsSatake

end
