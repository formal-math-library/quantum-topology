import Canon.Lemmas.WeightDuality.SectionInverseImage

/-!
# Compatibility with an inverse image

Let `f : p ⟶ q` be a morphism of affine schemes over a quotient stack. A sheaf on the lisse-étale
site is compatible with the inverse image along `f` if and only if the map from the inverse image of
its restriction to the étale site of `q` to its restriction to the étale site of `p` is an
isomorphism.

## Main results

* `WebsterWilliamson.Weil.isInverseImage_iff_isIso`
* `WebsterWilliamson.Weil.exists_isInverseImage_iff_isIso_adjoint`: the same for every left
  adjoint of the direct image, with the values of the map.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack EtaleDuality LisseEtale WeightDuality

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p q : LisseEtale S F} {f : p ⟶ q} {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- A sheaf is compatible with the inverse image along `f : p ⟶ q` if and only if the natural map
from the inverse image of its restriction to the étale site of `q` to its restriction to the étale
site of `p` is an isomorphism. -/
theorem isInverseImage_iff_isIso : IsInverseImage K f ↔ IsIso ((lissePull f R).app K) := by
  refine ⟨isIso_smallPushHom_of_isInverseImage, fun H p₀ q₀ c d g hc hd w T ↦
    ⟨fun t ↦ ?_, fun s hs ↦ vanishesAt_of_isIso_lissePull H hc hd w.symm hs⟩⟩
  obtain ⟨e, i, i', hi, hi'⟩ := exists_smallToLisse hc
  have hT : (T.comap i.algHom.toRingHom).comap i'.algHom.toRingHom = T :=
    congrArg (fun v : p₀ ⟶ p₀ ↦ T.comap v.algHom.toRingHom) hi
  obtain ⟨c', a, d', s, b, ⟨y, hy⟩, h₁⟩ :=
    ((EtaleSheaf.isIso_homEquiv_symm_iff (smallPushHom f K)).1 H).1 e
      ((affineSection (smallSheaf p K) e).hom (K.obj.map i'.op t)) (T.comap i.algHom.toRingHom)
  obtain ⟨s, rfl⟩ : ∃ s₀, (affineSection (smallSheaf q K) d').hom s₀ = s :=
    ⟨_, congr($((affineSection (smallSheaf q K) d').inv_hom_id) s)⟩
  obtain ⟨h, hh, -, h₂⟩ := exists_map_smallPushHom (K := K) b
  have h₃ : K.obj.map h.op s = K.obj.map ((smallToLisse p).map a).op (K.obj.map i'.op t) :=
    (ConcreteCategory.bijective_of_isIso (affineSection (smallSheaf p K) c').hom).1
      ((h₂ s).symm.trans (h₁.trans (map_affineSection (G := smallSheaf p K) a _)))
  let a' : (smallToLisse p).obj c' ⟶ p₀ := (smallToLisse p).map a ≫ i'
  have ha : a' ≫ c = smallHom p c' :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi').trans (Over.w ((ofSmall p).map a)))
  obtain ⟨q₁, b', j, hb', hq, -⟩ := (isEtale_ofSmall_hom d').exists_isPullback d
  have hw : (a' ≫ g) ≫ d = h ≫ ((ofSmall q).obj d').hom := by
    rw [Category.assoc, ← w, ← Category.assoc, ha]
    exact hh.symm
  refine ⟨_, q₁, a', b', hq.lift _ _ hw, K.obj.map j.op s,
    .of_comp hc (ha ▸ isEtale_ofSmall_hom c'), hb', ⟨y, ?_⟩, (hq.lift_fst _ _ _).symm, ?_⟩
  · exact (congrArg (PrimeSpectrum.comap i'.algHom.toRingHom) hy).trans hT
  · refine (map_comp_section _ _ _).symm.trans (h₃.symm.trans ?_)
    exact (congrArg (fun v ↦ K.obj.map v.op s) (hq.lift_snd _ _ hw).symm).trans
      (map_comp_section _ _ _).symm

open Limits AlgebraicGeometry in
/-- Let `f : p ⟶ q` be a morphism of affine schemes over a quotient stack, and `L` a left adjoint of
the direct image of étale sheaves along `f`. For a sheaf `K` on the lisse-étale site there is a map
`u` from the restriction of `K` to `q` to the direct image of the restriction to `p`, which is given
by the restriction maps of `K`. The sheaf is compatible with the inverse image along `f` if and only
if the map from `L (K|q)` to `K|p` that corresponds to `u` is an isomorphism. -/
theorem exists_isInverseImage_iff_isIso_adjoint
    {L : EtaleSheaf R q.spectrum ⥤ EtaleSheaf R p.spectrum}
    (adj : L ⊣ EtaleSheaf.push R (schemeMap f)) :
    ∃ u : (lisseToSmall q R).obj K ⟶
        (EtaleSheaf.push R (schemeMap f)).obj ((lisseToSmall p R).obj K),
      (∀ {c : p.spectrum.AffineEtale} {d : q.spectrum.AffineEtale}
        (h : (smallToLisse p).obj c ⟶ (smallToLisse q).obj d),
          h ≫ smallHom q d = smallHom p c ≫ f →
            ∃ b : (Scheme.AffineEtale.Spec _).obj c ⟶
                (schemeMap f).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj d),
              b.left ≫ pullback.fst _ _ = schemeMap h ∧
                ∀ s : K.obj.obj (op ((smallToLisse q).obj d)),
                  ((lisseToSmall p R).obj K).obj.map b.op
                    (u.hom.app _ ((affineSection (smallSheaf q K) d).hom s)) =
                      (affineSection (smallSheaf p K) c).hom (K.obj.map h.op s)) ∧
      (IsInverseImage K f ↔ IsIso ((adj.homEquiv _ _).symm u)) := by
  refine ⟨smallPushHom f K, fun h hh ↦ exists_etaleBaseChange_map hh,
    isInverseImage_iff_isIso.trans ?_⟩
  let adj' := EtaleSheaf.pullPushAdj R (schemeMap f)
  let i := (adj.leftAdjointUniq adj').app ((lisseToSmall q R).obj K)
  have h : (adj.homEquiv _ _).symm (smallPushHom f K) =
      i.hom ≫ (adj'.homEquiv _ _).symm (smallPushHom f K) := by
    rw [adj.homEquiv_counit, adj'.homEquiv_counit, ← adj.leftAdjointUniq_hom_app_counit adj']
    exact (adj.leftAdjointUniq adj').hom.naturality_assoc _ _
  exact (isIso_comp_left_iff i.hom ((adj'.homEquiv _ _).symm (smallPushHom f K))).symm.trans
    (iff_of_eq (congrArg (fun v ↦ IsIso v) h.symm))

end WebsterWilliamson.Weil
