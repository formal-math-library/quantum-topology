/-
Ample line bundles on every moduli space, and their powers on the stack.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.External
import Canon.Lemmas.FurtherProofs.BundleProducts.RelatedMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.Powers
import Canon.Lemmas.StatementNotions.AmpleGenerator.AmplePullback

/-!
# Ample line bundles on a moduli space

The inverse images on a stack of line bundles on a scheme with a map from the stack commute with
tensor products and with maps of schemes.  Moduli spaces are unique, so an ample generator of the
line bundles on the stack has a positive power that comes from an ample line bundle on any given
moduli space.

## Main results

* `AlgebraicGeometry.StackModule.nonempty_ofScheme_tensorObj`: inverse images of tensor products.
* `AlgebraicGeometry.StackModule.nonempty_ofScheme_pullback`: inverse images along maps of schemes.
* `StatementNotions.IsAmpleGenerator.exists_isAmple`: the ample line bundle on a moduli space.
* `StatementNotions.nonempty_ofScheme_tensorObj_tensorPower`: tensor products with its powers.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry StatementNotions
open Scheme.Modules hiding pullback

namespace AlgebraicGeometry.StackModule

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))} {X : Over (Spec (CommRingCat.of k))}
  {q : ∀ y, π.obj y ⟶ X} (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)

/-- The inverse image on a stack of a tensor product of line bundles on a scheme. -/
theorem nonempty_ofScheme_tensorObj {N N' : X.left.Modules} (hN : N.IsInvertible)
    (hN' : N'.IsInvertible) :
    Nonempty (ofScheme q hq (tensorObj N N') ≅ (ofScheme q hq N).tensor (ofScheme q hq N')) := by
  obtain ⟨F, rfl, hF⟩ := exists_ofScheme_eq hq
  have h := isLineBundle_schemeModule hN
  have h' := isLineBundle_schemeModule hN'
  have hT := isLineBundle_schemeModule (hN.tensorObj hN')
  obtain ⟨i⟩ := (universalClass_eq_iff hT (h.tensor h')).1 (by
    rw [universalClass_schemeModule, universalClass_tensor h h', universalClass_schemeModule,
      universalClass_schemeModule]
    exact (Scheme.LineClass.mk_mul_mk hN hN').symm)
  rw [hF, hF, hF]
  have h₁ := h.pullbackAlong F rfl
  have h₁' := h'.pullbackAlong F rfl
  refine ((hT.pullbackAlong F rfl).class_eq_iff (h₁.tensor h₁')).1 (Eq.trans ?_
    ((class_pullbackAlong_tensor rfl h h').trans
      ((h₁.tensor h₁').class_eq_mul h₁ h₁' (Iso.refl _)).symm))
  exact ((hT.pullbackAlong F rfl).class_eq_iff ((h.tensor h').pullbackAlong F rfl)).2
    ⟨(pullbackFunctor F).mapIso i⟩

/-- The inverse image on a stack of the inverse image of a line bundle along a map of schemes. -/
theorem nonempty_ofScheme_pullback {X' : Over (Spec (CommRingCat.of k))} (g : X ⟶ X')
    {N : X'.left.Modules} (hN : N.IsInvertible)
    (hq' : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b ≫ g = q a ≫ g) :
    Nonempty (ofScheme q hq ((Scheme.Modules.pullback g.left).obj N) ≅
      ofScheme (fun y => q y ≫ g) hq' N) := by
  obtain ⟨F, rfl, hF⟩ : ∃ (F : Y ⥤ Over X) (_ : F ⋙ Over.forget X = π), ∀ y, (F.obj y).hom ≍ q y :=
    ⟨{ obj y := Over.mk (q y), map f := Over.homMk (π.map f) (hq f) }, rfl, fun _ => HEq.rfl⟩
  obtain rfl : (fun y => (F.obj y).hom) = q := funext fun y => eq_of_heq (hF y)
  have hg {a b : Over X} (f : a ⟶ b) : (Over.forget X).map f ≫ b.hom ≫ g = a.hom ≫ g := by simp
  have hgN := hN.pullback g.left
  obtain ⟨i⟩ : Nonempty (schemeModule X ((Scheme.Modules.pullback g.left).obj N) ≅
      ofScheme (fun y : Over X => y.hom ≫ g) hg N) := by
    refine (nonempty_iso_iff_of_isTerminal Over.mkIdTerminal).2 ⟨schemeModuleObjIso hgN ≪≫ ?_⟩
    have := hN.isQuasicoherent
    exact (Scheme.Modules.pullback g.left).mapIso (eqToIso N.orZero_eq.symm) ≪≫
      (pullbackCongr (by simp)).app N.orZero
  rw [← pullback_ofScheme @hg F @hq' N, ← pullback_ofScheme (fun f => Over.w f) F @hq _]
  exact ⟨(pullbackFunctor F).mapIso i⟩

end AlgebraicGeometry.StackModule

namespace StatementNotions

open StackModule

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))} {L : StackModule π}

/-- **An ample line bundle on the moduli space**: some positive power of an ample generator is, on
semistable objects, the inverse image of an ample line bundle on any given moduli space. -/
theorem IsAmpleGenerator.exists_isAmple {P : ObjectProperty Y} (hL : IsAmpleGenerator P L)
    {M : Cocone (P.ι ⋙ π)} (hM : IsModuliSpace M) :
    ∃ (d : ℕ) (A : M.pt.left.Modules), 0 < d ∧ IsAmple A ∧
      Nonempty (ofScheme M.ι.app M.w A ≅ (L.tensorPow d).pullback P.ι) := by
  obtain ⟨-, -, -, -, M', d, N, hM', hd, -, hN, ⟨j⟩⟩ := hL
  obtain ⟨c⟩ := hM.nonempty_isColimit
  obtain ⟨c'⟩ := hM'.nonempty_isColimit
  let e := c.coconePointUniqueUpToIso c'
  have he : (fun y => M.ι.app y ≫ e.hom) = M'.ι.app :=
    funext fun y => c.comp_coconePointUniqueUpToIso_hom c' y
  have hw {a b : P.FullSubcategory} (f : a ⟶ b) :
      (P.ι ⋙ π).map f ≫ M.ι.app b ≫ e.hom = M.ι.app a ≫ e.hom := by rw [M.w_assoc]
  obtain ⟨i⟩ := nonempty_ofScheme_pullback (fun f => M.w f) e.hom hN.1 @hw
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have key {q : ∀ y, (P.ι ⋙ π).obj y ⟶ M'.pt}
      (hq : ∀ {a b} (f : a ⟶ b), (P.ι ⋙ π).map f ≫ q b = q a) (h : q = M'.ι.app) :
      ofScheme q hq N = ofScheme M'.ι.app M'.w N := by
    subst h
    rfl
  exact ⟨d, (Scheme.Modules.pullback e.hom.left).obj N, hd, hN.pullback _,
    ⟨i ≪≫ eqToIso (key @hw he) ≪≫ j⟩⟩

/-- **Tensor products with powers** of line bundles on a scheme that come from powers of one line
bundle on the stack. -/
theorem nonempty_ofScheme_tensorObj_tensorPower (hL : L.IsLineBundle) {Z : Type*} [Category* Z]
    {F : Z ⥤ Y} {X : Over (Spec (CommRingCat.of k))} {q : ∀ z, (F ⋙ π).obj z ⟶ X}
    (hq : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q b = q a) {N A : X.left.Modules}
    (hN : N.IsInvertible) (hA : A.IsInvertible) {h d : ℕ}
    (i : ofScheme q hq N ≅ (L.tensorPow h).pullback F)
    (j : ofScheme q hq A ≅ (L.tensorPow d).pullback F) (n : ℕ) :
    Nonempty (ofScheme q hq (tensorObj N (tensorPower A n)) ≅
      (L.tensorPow (h + n * d)).pullback F) := by
  obtain ⟨e₁⟩ := nonempty_ofScheme_tensorObj hq hN (isInvertible_tensorPower hA n)
  obtain ⟨e₂⟩ := nonempty_ofScheme_tensorPower hq hA n
  obtain ⟨e₃⟩ := nonempty_tensorPow_iso_pullback (hL.tensorPow d) j n
  have h₁ := (hL.tensorPow h).pullback_coherent F
  have h₂ := ((hL.tensorPow d).tensorPow n).pullback_coherent F
  have e := e₁ ≪≫ tensorIsoOfIso i (e₂ ≪≫ e₃)
  refine ((isLineBundle_of_iso e (h₁.tensor h₂)).class_eq_iff
    ((hL.tensorPow (h + n * d)).pullback_coherent F)).1
      ((IsLineBundle.class_eq_mul _ h₁ h₂ e).trans ?_)
  rw [← map_pullback_class (hL.tensorPow h), ← map_pullback_class ((hL.tensorPow d).tensorPow n),
    ← map_pullback_class (hL.tensorPow _), ← map_mul, (hL.tensorPow d).class_tensorPow,
    hL.class_tensorPow, hL.class_tensorPow, hL.class_tensorPow, ← pow_mul, ← pow_add, mul_comm d]

end StatementNotions
