/-
Existence of the class of the diagonal, modulo two.
-/
import Canon.Lemmas.OpenCochains.Glue
import Canon.Lemmas.TopManifold.DiagonalThom.Isomorphism
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Existence of the class of the diagonal, modulo two

A Hausdorff second countable space `M` that is locally homeomorphic to `ℝ⁴` has a relative cocycle
of degree `4` modulo two of `M × M` and the points off the diagonal whose restriction to the fibre
over `x` is not a coboundary of the pair `(M, M \ {x})`, for every `x`.  Over a subset of the domain
of a chart it comes from the class of the zero section of `(W × ℂ) × ℂ`, by excision.  Since modulo
two there is only one non-zero class at every point, the local cocycles agree up to coboundaries
and glue.

## Main results

* `TopManifold.exists_diagonalCocycle`.
-/

open AlgebraicTopology OpenCochains Set Topology

namespace TopManifold

variable {M : Type} [TopologicalSpace M]

/-- The relative coboundaries of degree `4` of `M` and the points different from `x`. -/
private noncomputable abbrev pointCoboundaries (x : M) :
    Submodule (ZMod 2) (singularCochain M (ZMod 2) 4) :=
  relativeCoboundaries (ZMod 2) M (ZMod 2) ({x}ᶜ : Set M) 4

/-- The relative cocycles of degree `4` of `M` and the points different from `x`. -/
private noncomputable abbrev pointCocycles (x : M) :
    Submodule (ZMod 2) (singularCochain M (ZMod 2) 4) :=
  relativeCocycles (ZMod 2) M (ZMod 2) ({x}ᶜ : Set M) 4

/-- The restriction of a relative cochain to the fibre over `x`, modulo relative coboundaries. -/
private noncomputable def fibreClass (x : M) :
    relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) 4 →ₗ[ZMod 2]
      singularCochain M (ZMod 2) 4 ⧸ pointCoboundaries x :=
  (Submodule.mkQ _).comp ((singularCochainMap (ZMod 2) (ZMod 2) 4 (fibreAt x)).comp
    (relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) 4).subtype)

/-- A cochain vanishing over a set vanishes on the fibres over its points. -/
private theorem fibreAt_eq_zero {U : Set M} {x : M} (hx : x ∈ U) {n : ℕ}
    {y : relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) n}
    (hy : y ∈ pairVanish (ZMod 2) (firstProj M) (offDiagonal M) U n) :
    singularCochainMap (ZMod 2) (ZMod 2) n (fibreAt x) y.1 = 0 :=
  funext fun _ => mem_pairVanish_iff.1 hy _ fun _ => hx

/-- The points of `M` as tests, with values given by linear functionals. -/
private noncomputable def pointTests (lam : ∀ x : M, (singularCochain M (ZMod 2) 4 ⧸
      pointCoboundaries x) →ₗ[ZMod 2] ZMod 2) :
    CochainSystem.PointTests.{0, 0, 0, 0} (pair (ZMod 2) (firstProj M) (offDiagonal M)) 3 where
  Index := M
  point x := x
  Value := ZMod 2
  test x := (lam x).comp (fibreClass x)
  test_d x y := by
    have h : fibreClass x ((pair (ZMod 2) (firstProj M) (offDiagonal M)).d 3 y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (mem_relativeCoboundaries_succ_iff.2
        ⟨_, singularCochainMap_mem_relativeCochains_of_mapsTo (ZMod 2) (ZMod 2) 3 _
          (mapsTo_fibreAt x) y.2,
          (singularCochainMap_singularCoboundary (ZMod 2) (ZMod 2) 3 (fibreAt x) y.1).symm⟩)
    rw [LinearMap.comp_apply, h, map_zero]
  test_vanish x U hx y hy := by
    have h : fibreClass x y = 0 := (Submodule.Quotient.mk_eq_zero _).2 (by
      change singularCochainMap (ZMod 2) (ZMod 2) 4 (fibreAt x) y.1 ∈ _
      rw [fibreAt_eq_zero hx hy]
      exact Submodule.zero_mem _)
    rw [LinearMap.comp_apply, h, map_zero]

section Local

variable {U : Set M} {j : ↥U × (ℂ × ℂ) → M}
  (hj : IsOpenEmbedding fun p : ↥U × (ℂ × ℂ) => ((p.1, j p) : ↥U × M))
  (h0 : ∀ x, j (x, 0) = x)

include h0 in
private theorem mapsTo_fibreChart (x : ↥U) :
    MapsTo (fibreChart hj x) offQuad ({x.1}ᶜ : Set M) := by
  rw [preimage_fibreChart hj h0 x]
  exact mapsTo_preimage _ _

include hj h0 in
/-- A linear functional that tells whether a relative cocycle at a point is a coboundary. -/
private theorem exists_functional [T1Space M] (x : ↥U) :
    ∃ lam : (singularCochain M (ZMod 2) 4 ⧸ pointCoboundaries x.1) →ₗ[ZMod 2] ZMod 2,
      ∀ c ∈ pointCocycles x.1,
        lam (Submodule.Quotient.mk c) = 0 → c ∈ pointCoboundaries x.1 := by
  have hb := bijective_map_fibreChart hj h0 (ZMod 2) 4 x (mapsTo_fibreChart hj h0 x)
  obtain ⟨k, hk⟩ := hb.2 (quadClass (ZMod 2))
  obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ k
  have hk0 : k.1 ∉ pointCoboundaries x.1 := fun h => by
    rw [(relativeCohomology.mk_eq_zero_iff k).2 h, map_zero] at hk
    exact one_ne_zero (eq_zero_of_smul_quadClass (R := ZMod 2) (r := 1) (by rw [← hk, smul_zero]))
  obtain ⟨lam, hlam⟩ : ∃ lam : (singularCochain M (ZMod 2) 4 ⧸
      pointCoboundaries x.1) →ₗ[ZMod 2] ZMod 2,
      lam (Submodule.Quotient.mk k.1) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk0 ((Submodule.Quotient.mk_eq_zero _).1
      ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).1 h))
  refine ⟨lam, fun c hc h => ?_⟩
  rcases eq_zero_or_eq_quadClass (relativeCohomology.map (ZMod 2) (ZMod 2) 4 (fibreChart hj x)
    (mapsTo_fibreChart hj h0 x) (Submodule.Quotient.mk ⟨c, hc⟩)) with h1 | h1
  · exact (relativeCohomology.mk_eq_zero_iff ⟨c, hc⟩).1 (hb.1 (h1.trans (map_zero _).symm))
  · have h2 := (relativeCohomology.mk_eq_mk_iff _ _).1 (hb.1 (h1.trans hk.symm))
    exact absurd (((Submodule.Quotient.eq _).2 h2 : (Submodule.Quotient.mk c : _ ⧸ _) = _) ▸ h) hlam

/-- The restriction to the part over `W` of a relative cochain whose coboundary vanishes over
`W`. -/
private noncomputable def partCocycle (W : Set M) {n : ℕ}
    (a : relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) n)
    (ha : pairD (ZMod 2) (offDiagonal M) n a ∈
      pairVanish (ZMod 2) (firstProj M) (offDiagonal M) W (n + 1)) :
    relativeCocycles (ZMod 2) ↥(firstProj M ⁻¹' W) (ZMod 2) (Subtype.val ⁻¹' offDiagonal M) n :=
  ⟨(restrictOver (firstProj M) (offDiagonal M) W n a).1,
    (restrictOver (firstProj M) (offDiagonal M) W n a).2, by
      have h := ((pairRestriction (R := ZMod 2) (firstProj M) (offDiagonal M) W).mem_iff
        (n + 1) _).2 ha
      rw [show (pairRestriction (R := ZMod 2) (firstProj M) (offDiagonal M) W).res (n + 1)
        (pairD (ZMod 2) (offDiagonal M) n a) = _ from
        (pairRestriction (R := ZMod 2) (firstProj M) (offDiagonal M) W).res_d n a] at h
      exact mem_pairVanish_univ_iff.1 h⟩

variable {W : Set M} (hW : W ⊆ U)

include h0 in
private theorem mapsTo_diagonalChart : MapsTo (diagonalChart hj hW) (offDouble ↥W)
    (Subtype.val ⁻¹' offDiagonal M : Set ↥(firstProj M ⁻¹' W)) := by
  rw [preimage_diagonalChart hj h0 hW]
  exact mapsTo_preimage _ _

/-- The restriction to a fibre over `W` of a relative cochain whose coboundary vanishes over `W` is
a relative cocycle. -/
private theorem fibreAt_mem_relativeCocycles
    {a : relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) 4}
    (ha : pairD (ZMod 2) (offDiagonal M) 4 a ∈
      pairVanish (ZMod 2) (firstProj M) (offDiagonal M) W 5)
    {x : M} (hx : x ∈ W) :
    singularCochainMap (ZMod 2) (ZMod 2) 4 (fibreAt x) a.1 ∈ pointCocycles x :=
  ⟨singularCochainMap_mem_relativeCochains_of_mapsTo (ZMod 2) (ZMod 2) 4 _
    (mapsTo_fibreAt x) a.2, by
    change singularCoboundary (ZMod 2) M (ZMod 2) 4 _ = 0
    rw [← singularCochainMap_singularCoboundary]
    exact fibreAt_eq_zero hx ha⟩

include hj h0 hW in
/-- The properties that glue hold over the subsets of the domain of a chart. -/
private theorem good_of_subset [T2Space M] (lam : ∀ x : M, (singularCochain M (ZMod 2) 4 ⧸
      pointCoboundaries x) →ₗ[ZMod 2] ZMod 2)
    (hlam : ∀ x, ∀ c ∈ pointCocycles x,
      lam x (Submodule.Quotient.mk c) = 0 → c ∈ pointCoboundaries x) :
    (pointTests lam).Good (1 : ZMod 2) W := by
  have hm := mapsTo_diagonalChart hj h0 hW
  have hb := fun n => bijective_map_diagonalChart hj h0 hW (ZMod 2) n hm
  let r := pairRestriction (R := ZMod 2) (firstProj M) (offDiagonal M) W
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (doubleClass (ZMod 2) ↥W)
  -- the restriction to a fibre, through the neighbourhood of the diagonal
  have key : ∀ (a : relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) 4)
      (ha : pairD (ZMod 2) (offDiagonal M) 4 a ∈
        pairVanish (ZMod 2) (firstProj M) (offDiagonal M) W 5)
      (b : ↥W), relativeCohomology.map (ZMod 2) (ZMod 2) 4 (fibreChart hj ⟨b.1, hW b.2⟩)
          (mapsTo_fibreChart hj h0 ⟨b.1, hW b.2⟩)
          (Submodule.Quotient.mk ⟨_, fibreAt_mem_relativeCocycles ha b.2⟩) =
        relativeCohomology.map (ZMod 2) (ZMod 2) 4 (doubleFibre b) (mapsTo_doubleFibre b)
          (relativeCohomology.map (ZMod 2) (ZMod 2) 4 (diagonalChart hj hW) hm
            (Submodule.Quotient.mk (partCocycle W a ha))) := fun _ _ _ => rfl
  -- a relative cocycle over `W` is a coboundary when it is one on the neighbourhood
  have prim : ∀ {k : ℕ} (a : relativeCochains (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) (k + 1))
      (ha : pairD (ZMod 2) (offDiagonal M) (k + 1) a ∈
        pairVanish (ZMod 2) (firstProj M) (offDiagonal M) W (k + 2)),
      relativeCohomology.map (ZMod 2) (ZMod 2) (k + 1) (diagonalChart hj hW) hm
        (Submodule.Quotient.mk (partCocycle W a ha)) = 0 →
      ∃ y, a - pairD (ZMod 2) (offDiagonal M) k y ∈
        pairVanish (ZMod 2) (firstProj M) (offDiagonal M) W (k + 1) := fun {k} a ha h => by
    obtain ⟨y', hy', hyd⟩ := mem_relativeCoboundaries_succ_iff.1
      ((relativeCohomology.mk_eq_zero_iff _).1 ((hb (k + 1)).1 (h.trans (map_zero _).symm)))
    obtain ⟨y, hy⟩ := r.surjective k ⟨y', hy'⟩
    refine ⟨y, (r.mem_iff (k + 1) _).1 (mem_pairVanish_univ_iff.2 ?_)⟩
    rw [map_sub, show r.res (k + 1) (pairD (ZMod 2) (offDiagonal M) k y) = _ from r.res_d k y, hy]
    exact sub_eq_zero.2 hyd.symm
  let near := fun (k : ℕ) => relativeCocycleMap (ZMod 2) (ZMod 2) k (diagonalChart hj hW) hm
  refine ⟨fun m hle => ?_, fun a ha h => ?_, ?_⟩
  · match m, hle with
    | 0, _ =>
      intro a ha
      have h := mem_pairVanish_univ_iff.1 (CochainSystem.isExactAt_zero_of_isExactAt_cone
        (quadHom (doubleProj ↥W) η) (isExactAt_cone_double η hη 0)
        ⟨_, (near 0 (partCocycle W a ha)).2.1⟩
        (mem_pairVanish_univ_iff.2 (near 0 (partCocycle W a ha)).2.2))
      refine (r.mem_iff 0 _).1 (mem_pairVanish_univ_iff.2 (mem_relativeCoboundaries_zero_iff.1
        ((relativeCohomology.mk_eq_zero_iff (partCocycle W a ha)).1 ((hb 0).1 ?_))))
      rw [map_zero]
      exact (relativeCohomology.mk_eq_zero_iff _).2 (mem_relativeCoboundaries_zero_iff.2 h)
    | k + 1, hle =>
      intro a ha
      exact prim a ha ((relativeCohomology.mk_eq_zero_iff _).2
        (exists_primitive_double (by omega)
          ⟨_, (near (k + 1) (partCocycle W a ha)).2.1⟩ (near (k + 1) (partCocycle W a ha)).2.2))
  · refine prim a ha (eq_zero_of_forall_doubleFibre _ fun b => ?_)
    have hc := hlam b.1 _ (fibreAt_mem_relativeCocycles ha b.2) (h b.1 b.2)
    rw [← key a ha b, (relativeCohomology.mk_eq_zero_iff ⟨_, _⟩).2 hc, map_zero]
  · obtain ⟨c, hc⟩ := (hb 4).2 (doubleClass (ZMod 2) ↥W)
    obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨a, ha⟩ := r.surjective 4 ⟨χ.1, χ.2.1⟩
    have had : pairD (ZMod 2) (offDiagonal M) 4 a ∈
        pairVanish (ZMod 2) (firstProj M) (offDiagonal M) W 5 := by
      refine (r.mem_iff 5 _).1 (mem_pairVanish_univ_iff.2 ?_)
      rw [show r.res 5 (pairD (ZMod 2) (offDiagonal M) 4 a) = _ from r.res_d 4 a, ha]
      exact χ.2.2
    have hval := congrArg Subtype.val ha
    have hχ : partCocycle W a had = χ := Subtype.ext hval
    refine ⟨a, had, fun (x : M) (hx : x ∈ W) => ?_⟩
    have hF : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    refine hF _ fun h => ?_
    have h0' := hlam x _ (fibreAt_mem_relativeCocycles had hx) h
    have h1 := key a had ⟨x, hx⟩
    rw [(relativeCohomology.mk_eq_zero_iff ⟨_, _⟩).2 h0', map_zero, hχ, hc,
      map_doubleFibre_doubleClass] at h1
    exact one_ne_zero (eq_zero_of_smul_quadClass (R := ZMod 2) (r := 1) (by rw [← h1, smul_zero]))

end Local

variable (M) in
/-- **Existence of the class of the diagonal.**  There is a relative cocycle modulo two of `M × M`
and the points off the diagonal whose restriction to the fibre over `x` is not a coboundary of the
pair `(M, M \ {x})`, for every `x`. -/
theorem exists_diagonalCocycle [T2Space M] [SecondCountableTopology M]
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)), x ∈ e.source) :
    ∃ u : relativeCocycles (ZMod 2) (M × M) (ZMod 2) (offDiagonal M) 4,
      ∀ x, singularCochainMap (ZMod 2) (ZMod 2) 4 (fibreAt x) u.1 ∉
        relativeCoboundaries (ZMod 2) M (ZMod 2) ({x}ᶜ : Set M) 4 := by
  obtain ⟨U, hU, hcover, hchart⟩ := DiagonalThom.exists_diagonal_charts M h
  choose lam hlam using fun x : M => (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, U i)
    obtain ⟨j, hj, h0⟩ := hchart i
    exact exists_functional hj h0 ⟨x, hi⟩ :
    ∃ lam : (singularCochain M (ZMod 2) 4 ⧸ pointCoboundaries x) →ₗ[ZMod 2] ZMod 2,
      ∀ c ∈ pointCocycles x,
        lam (Submodule.Quotient.mk c) = 0 → c ∈ pointCoboundaries x)
  obtain ⟨-, -, a, ha, h1⟩ := CochainSystem.PointTests.good_univ (pointTests lam)
    (v := (1 : ZMod 2)) hU hcover fun i W _ hW => by
      obtain ⟨j, hj, h0⟩ := hchart i
      exact good_of_subset hj h0 hW lam hlam
  refine ⟨⟨a.1, a.2, mem_pairVanish_univ_iff.1 ha⟩, fun x hx => ?_⟩
  have h2 : (lam x) (fibreClass x a) = 1 := h1 x trivial
  rw [show fibreClass x a = 0 from (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero] at h2
  exact zero_ne_one h2

end TopManifold
