import Canon.Lemmas.Supergeometry.FunctionsSheaf.Topology
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# Flipped families

The pullback of a family of vector spaces along the flip of its parameter space has the same
sections, on which odd functions act with the opposite sign.  Tensor products and pullbacks of
flipped families are flipped.

## Main definitions

* `Supermanifold.ModuleSheaf.flipped`: the flipped family.
* `Supermanifold.ModuleSheaf.Operator.flip`: operators to flipped families are operators from
  flipped families.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S' S : Supermanifold.{u}} {f : Hom S' S} {A V V' W : ModuleSheaf S} {V'' : ModuleSheaf S'}

/-- The family `V`, on which odd functions act with the opposite sign. -/
def flipped (V : ModuleSheaf S) : ModuleSheaf S where
  sections := V.sections
  module U := Module.compHom _ (S.functions U).parity.toRingEquiv.toRingHom
  isScalarTower U := @IsScalarTower.mk _ _ _ _ (_) _ fun r a x =>
    (congrArg (fun b : S.functions U => b • (show V.sections U from x))
      (map_smul (S.functions U).parity r a)).trans
        (smul_assoc r ((S.functions U).parity a) (show V.sections U from x))
  continuous_smul U := by
    let := S.functionsTopology U
    exact (V.continuous_smul U).comp ((continuous_parity_functions U).prodMap continuous_id)
  parity := V.parity
  parity_parity := V.parity_parity
  parity_smul U _ x := V.parity_smul U _ x
  continuous_parity := V.continuous_parity
  restrict := V.restrict
  restrict_refl := V.restrict_refl
  restrict_restrict := V.restrict_restrict
  restrict_smul h a x := (V.restrict_smul h _ x).trans
    (congrArg (· • V.restrict h x) ((S.restrict h).map_parity a))
  restrict_parity := V.restrict_parity
  continuous_restrict := V.continuous_restrict
  glue := V.glue
  isInducing_restrict := V.isInducing_restrict

variable (V) in
theorem parity_smul_flipped {U : Opens S.space} (a : S.functions U) (x : V.sections U) :
    (S.functions U).parity a • (show V.flipped.sections U from x) = a • x :=
  congrArg (· • x) ((S.functions U).parity_parity a)

/-- Operators to flipped families are operators from flipped families. -/
def Operator.flip : Operator V W.flipped ≃ Operator V.flipped W where
  toFun L := ⟨L.app, L.continuous, L.natural, fun U a x => (L.map_smul U _ x).trans
    (W.parity_smul_flipped a (L.app U x)), L.map_parity⟩
  invFun L := ⟨L.app, L.continuous, L.natural, fun U a x =>
    (congrArg (L.app U) (V.parity_smul_flipped a x)).symm.trans (L.map_smul U _ x), L.map_parity⟩

/-- A bilinear map of flipped families. -/
def Bilinear.flipped (b : Bilinear V V' W) : Bilinear V.flipped V'.flipped W.flipped where
  app := b.app
  continuous := b.continuous
  natural := b.natural
  app_smul_left U _ := b.app_smul_left U _
  app_smul_right U a x y := by
    refine (b.app_smul_right U ((S.functions U).parity a) x y).trans ?_
    have h₀ : evenPart ((S.functions U).parity a) = (S.functions U).parity (evenPart a) := by
      simp [evenPart]
    have h₁ : oddComponent ((S.functions U).parity a) = (S.functions U).parity (oddComponent a) := by
      simp [oddComponent]
    rw [h₀, h₁]
    rfl
  app_parity := b.app_parity

/-- A bilinear map from flipped families. -/
def Bilinear.unflip (b : Bilinear V.flipped V'.flipped W) : Bilinear V V' W.flipped where
  app := b.app
  continuous := b.continuous
  natural := b.natural
  app_smul_left U a x y := (congrArg (b.app U · y) (V.parity_smul_flipped a x)).symm.trans
    (b.app_smul_left U _ x y)
  app_smul_right U a x y := by
    refine (congrArg (b.app U x) (V'.parity_smul_flipped a y)).symm.trans
      ((b.app_smul_right U ((S.functions U).parity a) x y).trans ?_)
    have h₀ : evenPart ((S.functions U).parity a) = (S.functions U).parity (evenPart a) := by
      simp [evenPart]
    have h₁ : oddComponent ((S.functions U).parity a) = (S.functions U).parity (oddComponent a) := by
      simp [oddComponent]
    rw [h₀, h₁]
    rfl
  app_parity := b.app_parity

theorem Bilinear.IsTensor.flipped {b : Bilinear V V' W} (h : b.IsTensor) : b.flipped.IsTensor :=
  fun W' c => (Operator.flip.existsUnique_congr fun _ => Iff.rfl).1 (h W'.flipped c.unflip)

theorem Bilinear.IsTensorOver.flipped {b : Bilinear V V' W} {r : Bilinear V A V}
    {l : Bilinear A V' V'} (h : b.IsTensorOver r l) :
    b.flipped.IsTensorOver r.flipped l.flipped :=
  ⟨h.1, fun W' c hc =>
    (Operator.flip.existsUnique_congr fun _ => Iff.rfl).1 (h.2 W'.flipped c.unflip hc)⟩

/-- A map of flipped families. -/
def Cohomomorphism.flipped (φ : Cohomomorphism f V V'') : Cohomomorphism f V.flipped V''.flipped where
  app := φ.app
  continuous := φ.continuous
  natural := φ.natural
  app_smul U a x := (φ.app_smul U _ x).trans (congrArg (· • φ.app U x) ((f.pullback U).map_parity a))
  app_parity := φ.app_parity

/-- A map from a flipped family. -/
def Cohomomorphism.unflip (φ : Cohomomorphism f V.flipped V'') : Cohomomorphism f V V''.flipped where
  app := φ.app
  continuous := φ.continuous
  natural := φ.natural
  app_smul U a x := (congrArg (φ.app U) (V.parity_smul_flipped a x)).symm.trans
    ((φ.app_smul U _ x).trans (congrArg (· • φ.app U x) ((f.pullback U).map_parity a)))
  app_parity := φ.app_parity

theorem Cohomomorphism.IsPullback.flipped {φ : Cohomomorphism f V V''} (h : φ.IsPullback) :
    φ.flipped.IsPullback := fun W' ψ =>
  (Operator.flip.existsUnique_congr fun _ => Iff.rfl).1 (h W'.flipped ψ.unflip)

theorem IsFreeOn.flipped {e : V.sections ⊤} (h : V.IsFreeOn e) : V.flipped.IsFreeOn e := fun U => by
  let := S.functionsTopology U
  exact (h U).comp (show IsHomeomorph (S.functions U).parity from isHomeomorph_iff_exists_inverse.2
    ⟨continuous_parity_functions U, _, (S.functions U).parity_parity, (S.functions U).parity_parity,
      continuous_parity_functions U⟩)

end Supermanifold.ModuleSheaf

end
