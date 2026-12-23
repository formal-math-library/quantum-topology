/-
The product with a relative cocycle of degree four, along an excision.
-/
import Canon.Lemmas.OpenCochains.Shift
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# The product with a relative cocycle, along a map injective on relative cohomology

Let `j : (W', D') → (W, D)` be a map of pairs over a base `B` that is injective on relative
cohomology, for example an excision.  If the products with the pull-back of a relative cocycle `η`
of degree `4` are isomorphisms, then so are the products with `η`.

## Main results

* `OpenCochains.isExactAt_quadHom_of_injective`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {B W W' : Type} [TopologicalSpace B] [TopologicalSpace W]
  [TopologicalSpace W'] {f : C(W, B)} {f' : C(W', B)} {D : Set W} {D' : Set W'}

variable (R) in
/-- The pull-back of relative cochains along a map of pairs. -/
private noncomputable def pullPair (j : C(W', W)) (hj : MapsTo j D' D) (n : ℕ) :
    relativeCochains R W R D n →ₗ[R] relativeCochains R W' R D' n :=
  ((singularCochainMap R R n j).comp (relativeCochains R W R D n).subtype).codRestrict _ fun x =>
    singularCochainMap_mem_relativeCochains_of_mapsTo R R n _ hj x.2

/-- A relative cochain with coboundary zero is a relative coboundary when its pull-back is one,
along a map of pairs injective on relative cohomology. -/
private theorem mem_relativeCoboundaries_of_pullPair {j : C(W', W)} {hj : MapsTo j D' D} {n : ℕ}
    (hinj : Function.Injective (relativeCohomology.map R R n j hj))
    {x : relativeCochains R W R D n} (hx : singularCoboundary R W R n x.1 = 0)
    (h : (pullPair R j hj n x).1 ∈ relativeCoboundaries R W' R D' n) :
    x.1 ∈ relativeCoboundaries R W R D n := by
  let χ : relativeCocycles R W R D n := ⟨x.1, x.2, hx⟩
  refine (relativeCohomology.mk_eq_zero_iff χ).1 (hinj ?_)
  rw [map_zero, relativeCohomology.map_mk]
  exact (relativeCohomology.mk_eq_zero_iff _).2 h

/-- The pull-back commutes with the products. -/
private theorem pullPair_cupApp {j : C(W', W)} (hj : MapsTo j D' D) (hf : ∀ x, f' x = f (j x))
    {q : ℕ} {η : relativeCocycles R W R D q} {η' : relativeCocycles R W' R D' q}
    (hη : η'.1 = singularCochainMap R R q j η.1) (p N : ℕ)
    (x : relativeCochains R B R (∅ : Set B) p) :
    pullPair R j hj N (cupApp f η p N x) = cupApp f' η' p N x := by
  refine Subtype.ext ?_
  change singularCochainMap R R N j
      (cochainCupAux (LinearMap.mul R R) p q N (singularCochainMap R R p f x.1) η.1) =
    cochainCupAux (LinearMap.mul R R) p q N (singularCochainMap R R p f' x.1) η'.1
  rw [hη, singularCochainMap_cochainCupAux, show f' = f.comp j from ContinuousMap.ext hf,
    singularCochainMap_comp, LinearMap.comp_apply]

/-- The pull-back commutes with the products with a cocycle of degree four. -/
private theorem pullPair_quadHom {j : C(W', W)} (hj : MapsTo j D' D) (hf : ∀ x, f' x = f (j x))
    {η : relativeCocycles R W R D 4} {η' : relativeCocycles R W' R D' 4}
    (hη : η'.1 = singularCochainMap R R 4 j η.1) (n : ℕ) (a : (baseThree R B).M n) :
    pullPair R j hj (n + 1) ((quadHom f η).app n a) = (quadHom f' η').app n a := by
  match n with
  | 0 => exact map_zero _
  | 1 => exact map_zero _
  | 2 => exact map_zero _
  | k + 3 => exact pullPair_cupApp hj hf hη k (k + 4) a

/-- **The products with a cocycle of degree four, along an excision.**  Let `j` be a map of pairs
over the base that is injective on relative cohomology.  When the cone of the product with the
pull-back of `η` is exact, so is the cone of the product with `η`. -/
theorem isExactAt_quadHom_of_injective (j : C(W', W)) (hj : MapsTo j D' D)
    (hf : ∀ x, f' x = f (j x))
    (hinj : ∀ n, Function.Injective (relativeCohomology.map R R n j hj))
    {η : relativeCocycles R W R D 4} {η' : relativeCocycles R W' R D' 4}
    (hη : η'.1 = singularCochainMap R R 4 j η.1)
    (he : ∀ n, (CochainSystem.cone (quadHom f' η')).IsExactAt univ n) (n : ℕ) :
    (CochainSystem.cone (quadHom f η)).IsExactAt univ n := by
  refine CochainSystem.isExactAt_cone (quadHom f η) univ (fun x hx => ?_)
    (fun _ _ _ _ => trivial) (fun m a b ha hb => ?_) (fun m c hc => ?_) n
  · have hx' := mem_pairVanish_univ_iff.1 hx
    have h0 := mem_pairVanish_univ_iff.1 (CochainSystem.isExactAt_zero_of_isExactAt_cone _ (he 0)
      (pullPair R j hj 0 x) (mem_pairVanish_univ_iff.2 (by
        change singularCoboundary R W' R 0 (singularCochainMap R R 0 j x.1) = 0
        rw [← singularCochainMap_singularCoboundary,
          show singularCoboundary R W R 0 x.1 = 0 from hx', map_zero])))
    exact mem_pairVanish_univ_iff.2 (mem_relativeCoboundaries_of_pullPair (hinj 0) hx'
      (mem_relativeCoboundaries_zero_iff.2 h0))
  · refine CochainSystem.injective_of_isExactAt_cone (quadHom f' η') (he (m + 1))
      (b := pullPair R j hj (m + 1) b) ha (mem_pairVanish_univ_iff.2 ?_)
    have h := congrArg (singularCochainMap R R (m + 2) j) (mem_pairVanish_univ_iff.1 hb)
    rw [map_zero] at h
    rw [← pullPair_quadHom hj hf hη]
    refine Eq.trans ?_ h
    change singularCochainMap R R (m + 2) j _ - singularCoboundary R W' R (m + 1)
      (singularCochainMap R R (m + 1) j b.1) = singularCochainMap R R (m + 2) j (_ - _)
    rw [map_sub, ← singularCochainMap_singularCoboundary]
    rfl
  · have hc' : singularCoboundary R W R (m + 1) c.1 = 0 := mem_pairVanish_univ_iff.1 hc
    obtain ⟨a, e, ha, he'⟩ := CochainSystem.surjective_of_isExactAt_cone (quadHom f' η')
      (he (m + 1)) (c := pullPair R j hj (m + 1) c) (mem_pairVanish_univ_iff.2 (by
        change singularCoboundary R W' R (m + 1) (singularCochainMap R R (m + 1) j c.1) = 0
        rw [← singularCochainMap_singularCoboundary, hc', map_zero]))
    have hd : singularCoboundary R W R (m + 1) ((quadHom f η).app m a).1 = 0 := by
      have h1 := (quadHom f η).d_app m a
      have h2 := (quadHom f η).app_mem univ (m + 1) _ ha
      rw [← h1] at h2
      exact mem_pairVanish_univ_iff.1 h2
    obtain ⟨y, hy, hyd⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_relativeCoboundaries_of_pullPair (x := c - (quadHom f η).app m a) (hinj (m + 1))
        (by
          change singularCoboundary R W R (m + 1) (c.1 - ((quadHom f η).app m a).1) = 0
          rw [map_sub, hc', hd, sub_zero])
        (mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, by
          rw [map_sub, pullPair_quadHom hj hf hη]
          exact (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 he')).symm⟩))
    refine ⟨a, ⟨y, hy⟩, ha, mem_pairVanish_univ_iff.2 ?_⟩
    exact sub_eq_zero.2 hyd.symm

end OpenCochains
