import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.MainEquivalence.CurveClasses.DegreesAlong
import Canon.Lemmas.MainEquivalence.Groups.IsogenyLie
import Canon.Lemmas.MainEquivalence.Groups.ProductPositiveRoots
import Canon.MainEquivalence.LocalSystemType

/-!
# Types of local systems along maps of groups

Let a map of dual groups take a Borel subgroup and its torus to such subgroups.  A local system that
is induced along this map has the image of a type of the first one as a type.  This applies to
isogenies and to the two projections of a product.

## Main results

* `SatakeTheory.MainEquivalence.HasType.of_small`: types of lifts along an isogeny.
* `SatakeTheory.MainEquivalence.HasType.of_includeLeft`,
  `SatakeTheory.MainEquivalence.HasType.of_includeRight`: types of local systems of a product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral
  LanglandsStatement MonoidalCategory Opposite SchemeTorsor TensorProduct
open _root_.MainEquivalence (IsIsogeny IsProduct)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂]
  {J J₂ : Type u} [Finite J] [Finite J₂]
  {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}
  {C₂ : CellDatum k Hd₂ J₂ (Module.Dual ℤ Λ₂) (Module.Dual ℤ Λ₂ →+ ℤ)} {b₂ : C₂.P.Base}

/-- **Types along a map of groups** that takes a Borel subgroup and its torus to such subgroups. -/
theorem HasType.along {φ : Hd →ₐc[k] Hd₂} {f : Module.Dual ℤ Λ →+ Module.Dual ℤ Λ₂}
    {P : BorelTorus k Hd (Module.Dual ℤ Λ)} {P₂ : BorelTorus k Hd₂ (Module.Dual ℤ Λ₂)}
    (hH : IsReductive k Hd) (hC : IsCellDatumOf P C b) (hC₂ : IsCellDatumOf P₂ C₂ b₂)
    (hf : ∀ a, P₂.torus (φ a) = AddMonoidAlgebra.mapDomainBialgHom k f (P.torus a))
    (hr : f '' P.positiveRoots ⊆ P₂.positiveRoots) {a : Reduction φ X} {w : Λ₂}
    (h : HasType b₂ a.small w) {x : Λ} (hx : ∀ l, f l w = l x) : HasType b a.bundle x := by
  have := hH.1
  obtain ⟨T, i, hT⟩ := h
  obtain ⟨-, F, -⟩ := _root_.MainEquivalence.exists_rootVectors hH hC.hasBasedRootDatum
  let e := X ◁ (algSpec (.of k)).map i.map.op
  refine ⟨a.bundle.toBunPoint.torsor.pullback e, ⟨i.map, .ofPullback _ _⟩, ?_⟩
  have hd : (Module.Dual.eval ℤ Λ x).toAddMonoidHom =
      (Module.Dual.eval ℤ Λ₂ w).toAddMonoidHom.comp f := AddMonoidHom.ext fun l => (hx l).symm
  rw [hd]
  refine IsDegree.along (hC.torus_eq ▸ F) hC.mem_lpos_iff (fun a => ?_) (fun i hi => ?_)
    (hT.of_mapOver ((MapOver.ofPullback a.torsor e).lift i.torsor (𝟙 _) (Category.id_comp _)))
    (a.map.pullback e)
  · rw [hC.torus_eq, hC₂.torus_eq]
    exact hf a
  · exact hC₂.positiveRoots_eq.le (hr ⟨_, hC.positiveRoots_eq.ge ⟨i, hi, rfl⟩, rfl⟩)

section Isogeny

variable {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (hGd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd₂)] (hGd₂ : IsReductive k Hd₂)
  {φd : Hd →ₐc[k] Hd₂} {g : Λ₂ →+ Λ}
  (hd : IsIsogeny Pd₂ Pd φd g.toIntLinearMap.dualMap.toAddMonoidHom)
  (hC : IsCellDatumOf Pd.toBorelTorus C b) (hC₂ : IsCellDatumOf Pd₂.toBorelTorus C₂ b₂)

include hGd hGd₂ hd hC hC₂ in
/-- **The types of a lift along an isogeny** are types. -/
theorem HasType.of_small {a : Reduction φd X} {w : Λ₂} (h : HasType b₂ a.small w) :
    HasType b a.bundle (g w) :=
  h.along hGd hC hC₂ hd.torus_apply (hd.image_positiveRoots hGd₂ hGd).le fun _ => rfl

end Isogeny

section Product

variable {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hGd : IsReductive k Hd)
  {PPd : Pinning k (Hd ⊗[k] Hd) (Module.Dual ℤ (Λ × Λ))}
  (hPPd : IsProduct Pd Pd PPd (LinearMap.fst ℤ Λ Λ).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ Λ).dualMap.toAddMonoidHom) (hC : IsCellDatumOf Pd.toBorelTorus C b)
  {D : CellDatum k (Hd ⊗[k] Hd) J₂ (Module.Dual ℤ (Λ × Λ)) (Module.Dual ℤ (Λ × Λ) →+ ℤ)}
  {c : D.P.Base} (hD : IsCellDatumOf PPd.toBorelTorus D c) {x : Λ × Λ}

include hGd hPPd hC hD

/-- **The types of the first part** of a local system of a product. -/
theorem HasType.of_includeLeft {a : Reduction (FDComod.includeLeftBialgHom k Hd Hd) X}
    (h : HasType c a.small x) : HasType b a.bundle x.1 :=
  have := hGd.1
  h.along hGd hC hD (fun a => (hPPd.torus_tmul a 1).trans (by rw [map_one, map_one, mul_one]))
    (Set.image_subset_iff.2 fun _ => hPPd.mem_positiveRoots_left) fun _ => rfl

/-- **The types of the second part** of a local system of a product. -/
theorem HasType.of_includeRight {a : Reduction (FDComod.includeRightBialgHom k Hd Hd) X}
    (h : HasType c a.small x) : HasType b a.bundle x.2 :=
  have := hGd.1
  h.along hGd hC hD (fun a => (hPPd.torus_tmul 1 a).trans (by rw [map_one, map_one, one_mul]))
    (Set.image_subset_iff.2 fun _ => hPPd.mem_positiveRoots_right) fun _ => rfl

end Product

end SatakeTheory.MainEquivalence

end
