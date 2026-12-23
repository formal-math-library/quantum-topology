import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap

/-!
# Transport of cutting maps

An injective continuous map of a body carries a cutting map of it to one of the image.

## Main definitions

* `CuttingMap.transport`: the cutting map of the image.
-/

noncomputable section

open Set Metric Function

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ} {U F : Set X}
  {c : Fin m → Set X}

/-- The cutting map of the image under a map injective on the body, with renumbered curves. -/
def CuttingMap.transport (P : CuttingMap U F c) {f : X → Y} (hf : ContinuousOn f U)
    (hinj : InjOn f U) : CuttingMap (f '' U) (f '' F) (fun i => f '' c i) where
  toFun := f ∘ P.toFun
  disc := P.disc
  collar := P.collar
  subset := image_mono P.subset
  continuousOn_toFun := hf.comp P.continuousOn_toFun fun _ hx =>
    P.image_eq.le (mem_image_of_mem _ hx)
  image_eq := by rw [image_comp, P.image_eq]
  continuousOn_disc := P.continuousOn_disc
  mapsTo_disc := P.mapsTo_disc
  disc_injective := P.disc_injective
  apply_disc i z hz := congrArg f (P.apply_disc i z hz)
  eq_or_of_apply_eq {_ _} hx hy h := P.eq_or_of_apply_eq hx hy
    (hinj (P.image_eq.le (mem_image_of_mem _ hx)) (P.image_eq.le (mem_image_of_mem _ hy)) h)
  mem_iff {x} hx := by
    rw [comp_apply, hinj.mem_image_iff P.subset (P.image_eq.le (mem_image_of_mem _ hx))]
    exact P.mem_iff hx
  rim_eq p := by rw [image_comp, P.rim_eq]
  continuousOn_collar := P.continuousOn_collar
  mapsTo_collar p a ha := ⟨(P.mapsTo_collar p ha).1, mem_image_of_mem f (P.mapsTo_collar p ha).2⟩
  collar_injective := P.collar_injective
  collar_zero := P.collar_zero
  exists_isOpen p := by
    obtain ⟨W, hW, h⟩ := P.exists_isOpen p
    refine ⟨W, hW, h.trans (congrArg (W ∩ ·) ?_)⟩
    ext x
    exact and_congr_right fun hx =>
      (hinj.mem_image_iff P.subset (P.image_eq.le (mem_image_of_mem _ hx))).symm

end Canon
