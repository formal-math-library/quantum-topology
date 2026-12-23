import Canon.Lemmas.ComplementaryLemmas.EtaleSubcover
import Canon.Lemmas.EtaleDuality.Noetherian.LocallyConstant
import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.WeightDuality.SectionInverseImage

/-!
# Noetherian sheaves on a quotient stack are constructible

Let `K` be a sheaf of modules over a finite ring on a quotient stack, compatible with inverse
images. If the restrictions of `K` to the small étale sites of the schemes over the stack are
noetherian, then `K` is constructible.

## Main results

* `WeightDuality.exists_isLocallyConstantOn`: generically, `K` is locally constant.
* `WeightDuality.constructibleSheaf_of_isNoetherianObject`: the theorem.
-/

open CategoryTheory Opposite AlgebraicGeometry Scheme WebsterWilliamson QuotientStack EtaleDuality
open LisseEtale

noncomputable section

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : LisseEtale S F} {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The structure morphism of an affine étale scheme, on points. -/
theorem comap_smallHom (c : p.spectrum.AffineEtale) (x : PrimeSpectrum (AffineEtale.ring c)) :
    x.comap (smallHom p c).algHom.toRingHom = c.hom x :=
  congr($(QuotientStack.specMap_algebraMap c) x)

/-- Two sections over étale schemes agree near the same points on both sites. -/
theorem vanishesAt_sub_iff {c d : p.spectrum.AffineEtale} (u : d ⟶ c)
    {s : K.obj.obj (op ((smallToLisse p).obj c))} {t : K.obj.obj (op ((smallToLisse p).obj d))}
    {x : PrimeSpectrum (AffineEtale.ring d)} :
    Weil.VanishesAt K (t - K.obj.map ((smallToLisse p).map u).op s) x ↔
      x ∈ vanishingLocus ((affineSection (smallSheaf p K) d).hom t -
        ((AffineEtale.sheafEquiv _ _).functor.obj (smallSheaf p K)).obj.map
          ((AffineEtale.Spec _).map u).op ((affineSection (smallSheaf p K) c).hom s)) := by
  refine vanishesAt_iff.trans (iff_of_eq (congrArg
    (x ∈ vanishingLocus (V := (AffineEtale.Spec _).obj d) ·) ?_))
  exact (map_sub (affineSection (smallSheaf p K) d).hom.hom _ _).trans
    (congrArg (_ - ·) (map_affineSection (G := smallSheaf p K) u s).symm)

/-- A sheaf whose restriction to the small étale site of a scheme is noetherian is locally constant
near the generic point of an irreducible closed subset of the scheme. -/
theorem exists_isLocallyConstantOn [Finite R] [IsNoetherianObject ((lisseToSmall p R).obj K)]
    {Z : Set (PrimeSpectrum p.ring)} (hZ : IsClosed Z) (hZ' : IsIrreducible Z) :
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn K (Z ∩ U) := by
  let := p.structureMap.toRingHom.toAlgebra
  have : Algebra.FiniteType F p.ring := p.finiteType
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F p.ring
  have : IsLocallyNoetherian p.spectrum := inferInstanceAs (IsLocallyNoetherian (Spec (.of p.ring)))
  obtain ⟨W, ⟨w, hw⟩, M, _, h₁, h₂⟩ :=
    exists_submodule (X := p.spectrum) (Z := Z) hZ hZ' ((lisseToSmall p R).obj K)
  obtain ⟨c, b, x, rfl⟩ := exists_affineEtale W w
  let e := affineSection (smallSheaf p K) c
  let V : Submodule R (K.obj.obj (op ((smallToLisse p).obj c))) :=
    (M.map (((lisseToSmall p R).obj K).obj.map b.op).hom).map e.inv.hom
  have hf := isEtale_ofSmall_hom c
  have hb (x : PrimeSpectrum (AffineEtale.ring c)) :
      W.hom (b.left x) = x.comap (smallHom p c).algHom.toRingHom :=
    congr($(MorphismProperty.Over.w b) x).trans (comap_smallHom c x).symm
  have he (s) : e.hom (e.inv s) = s := congr($(e.inv_hom_id) s)
  refine ⟨Set.range (PrimeSpectrum.comap (smallHom p c).algHom.toRingHom),
    (ComplementaryLemmas.isOpenMap_comap_of_etale hf).isOpen_range, ⟨_, hb x ▸ hw, x, rfl⟩, fun P hP ↦
      ⟨_, smallHom p c, hf, hP.2, V, ((Set.toFinite _).image _).image _, fun r g hg t T hT ↦ ?_⟩⟩
  obtain ⟨d, i, j, hij, hj⟩ := exists_smallToLisse (hg.comp hf)
  obtain ⟨u, hu⟩ := (ofSmall p).map_surjective (X := d) (Y := c)
    (Over.homMk (j ≫ g) ((Category.assoc _ _ _).trans hj))
  have h₀ {v : K.obj.obj (op ((smallToLisse p).obj c))} (hv : v ∈ V)
      (h : Weil.VanishesAt K (K.obj.map g.op v) T) : v = 0 := by
    obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := hv
    have h' := vanishesAt_iff.1 (Weil.vanishesAt_of_map hg h)
    have h'' := h₁ m hm _ ((hb _).symm ▸ hT.1) ((mem_vanishingLocus_map b).1 (he _ ▸ h'))
    rw [h'', map_zero]
    exact map_zero _
  suffices ∃ v ∈ V, Weil.VanishesAt K (t - K.obj.map g.op v) T by
    obtain ⟨v, hv, h⟩ := this
    refine ⟨⟨v, hv⟩, h, fun v' hv' ↦ Subtype.ext (sub_eq_zero.1 (h₀ (V.sub_mem v'.2 hv) ?_))⟩
    rw [map_sub, ← sub_sub_sub_cancel_left]
    exact (Weil.vanishing K T).sub_mem h hv'
  have hu' : (smallToLisse p).map u = j ≫ g := congrArg Over.Hom.left hu
  have hi : (T.comap i.algHom.toRingHom).comap j.algHom.toRingHom = T :=
    congrArg (fun v : r ⟶ r ↦ T.comap v.algHom.toRingHom) hij
  obtain ⟨v, hv, h⟩ : ∃ v ∈ V, Weil.VanishesAt K (K.obj.map j.op t - K.obj.map (j ≫ g).op v)
      (T.comap i.algHom.toRingHom) := by
    obtain ⟨m, hm, h⟩ := h₂ ((AffineEtale.Spec _).map u ≫ b)
      ((affineSection (smallSheaf p K) d).hom (K.obj.map j.op t)) (T.comap i.algHom.toRingHom) <| by
        refine (comap_smallHom d _).symm.trans ?_ ▸ hT.1
        rw [← hj]
        exact congrArg (PrimeSpectrum.comap (g ≫ smallHom p c).algHom.toRingHom) hi
    refine ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, ?_⟩
    rw [← hu']
    refine (vanishesAt_sub_iff u).2 ?_
    refine (congrArg (_ ∈ vanishingLocus ·) (congrArg (_ - ·) ?_)).mp h
    exact (Functor.map_comp_apply _ _ _ _).trans (congrArg _ (he _).symm)
  refine ⟨v, hv, ?_⟩
  have h' := Weil.vanishesAt_map i h
  rwa [map_sub, map_comp_section, map_comp_section, ← Category.assoc, hij, op_id, K.obj.map_id,
    Category.id_comp] at h'

/-- A sheaf of modules over a finite ring is constructible, if it is compatible with inverse images
and its restrictions to the small étale sites are noetherian. -/
theorem constructibleSheaf_of_isNoetherianObject [IsAlgClosure k F] [Finite R]
    (hK : IsCartesian S F R K)
    (h : ∀ p : LisseEtale S F, IsNoetherianObject ((lisseToSmall p R).obj K)) :
    Supplements.WebsterWilliamson.constructibleSheaf S F R K :=
  Supplements.WebsterWilliamson.constructibleSheaf_iff.2
    ⟨fun p _ hZ hZ' ↦ have := h p; exists_isLocallyConstantOn hZ hZ', fun f ↦ hK f⟩

end WeightDuality
