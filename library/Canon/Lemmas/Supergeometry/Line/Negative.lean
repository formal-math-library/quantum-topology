import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars

/-!
# Negatives of bilinear maps

The negative of a tensor product, and of a free generator, is again one.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}

/-- The negative of a bilinear map. -/
def Bilinear.neg (b : Bilinear V V' W) : Bilinear V V' W where
  app U := -b.app U
  continuous U := (b.continuous U).neg
  natural h x y := (congrArg Neg.neg (b.natural h x y)).trans (map_neg (W.restrict h) _).symm
  app_smul_left U a x y := (congrArg Neg.neg (b.app_smul_left U a x y)).trans (smul_neg _ _).symm
  app_smul_right U a x y := by
    simp only [LinearMap.neg_apply, b.app_smul_right, neg_add, smul_neg]
  app_parity U x y := (map_neg (W.parity U) _).trans (congrArg Neg.neg (b.app_parity U x y))

end Supermanifold.ModuleSheaf

namespace FurtherNotions.Scalars

open Supermanifold ModuleSheaf

variable {𝕜 : Type} [RCLike 𝕜] {S : Supermanifold.{u}} {V V' W : ModuleSheaf S} {s : Scalars 𝕜 V}
  {s' : Scalars 𝕜 V'} {t : Scalars 𝕜 W} {b : Bilinear V V' W} {v : V.sections ⊤}

theorem IsBilinear.neg (hb : s.IsBilinear s' t b) : s.IsBilinear s' t b.neg := fun U c x y =>
  ⟨(congrArg Neg.neg (hb U c x y).1).trans (map_neg (t.app U c) _).symm,
    (congrArg Neg.neg (hb U c x y).2).trans (map_neg (t.app U c) _).symm⟩

theorem IsTensor.neg (hb : s.IsTensor s' t b) : s.IsTensor s' t b.neg := by
  refine ⟨hb.1.neg, fun W' t' c hc => ?_⟩
  obtain ⟨L, ⟨hL, h⟩, hu⟩ := hb.2 W' t' c.neg hc.neg
  refine ⟨L, ⟨hL, fun U x y => ?_⟩, fun L' hL' => hu L' ⟨hL'.1, fun U x y => ?_⟩⟩
  · exact (map_neg (L.app U) _).trans ((congrArg Neg.neg (h U x y)).trans (neg_neg _))
  · exact neg_injective ((map_neg (L'.app U) _).symm.trans ((hL'.2 U x y).trans (neg_neg _).symm))

theorem IsFreeOn.neg (hv : s.IsFreeOn v) : s.IsFreeOn (-v) :=
  ⟨(map_neg (V.parity ⊤) v).trans (congrArg Neg.neg hv.1), fun W t w hw => by
    simpa only [map_neg, neg_eq_iff_eq_neg] using
      hv.2 W t (-w) ((map_neg (W.parity ⊤) w).trans (congrArg Neg.neg hw))⟩

end FurtherNotions.Scalars

end
