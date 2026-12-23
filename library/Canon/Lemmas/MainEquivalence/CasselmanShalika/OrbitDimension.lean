import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OppositeCells
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Grassmannian
import Canon.Lemmas.LanglandsSatake.Semisimple.UnitExtensions
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitBounds
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ResidueClosures
import Canon.Lemmas.MainEquivalence.CasselmanShalika.RootCoordinates
import Canon.Lemmas.MainEquivalence.CasselmanShalika.TopComponent
import Canon.Lemmas.MainEquivalence.Irregular.OrbitBundle
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Geometry

/-!
# The dimension of families in the orbits

A family of loops in `N`, given by a subvariety of the affine space of the Whittaker orbit of `1`,
whose values lie in the orbit of `t ^ μ` has dimension at most half of `⟨2ρ, μ⟩`.  If the character
vanishes on it and `μ ≠ 0`, then the dimension is smaller.

## Main results

* `SatakeTheory.MainEquivalence.two_mul_le_twoRho`: the bound.
* `SatakeTheory.MainEquivalence.eq_zero_of_two_mul_eq_twoRho`: the strict bound.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (hH : IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH F hev htor hpos hlpos in
/-- The intersection of a semi-infinite orbit and an orbit in the letters of a cell datum. -/
theorem orbitIntersection_eq (ν μ : X →+ ℤ) :
    D.orbitIntersection b ν μ = P.semiInfiniteOrbit ν ∩ P.arcOrbit μ := by
  have := hH.1
  ext z
  obtain ⟨g, rfl⟩ := loopQuotientPoint_ground_surjective z
  rw [D.mem_orbitIntersection_iff, BorelTorus.semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos
      (BorelTorus.radical_eq_radicalIdeal hH F hpos), BorelTorus.arcOrbit_eq_image_arcCell hev htor,
    Set.mem_inter_iff,
    WeightRep.mem_image_loopQuotientPoint_iff fun _ hg _ => D.mul_mem_semiOrbit b hg,
    WeightRep.mem_image_loopQuotientPoint_iff fun _ hg _ => D.mul_mem_arcCell hg]

include hH F hev htor hpos hlpos in
/-- The values of the universal point lie in the semi-infinite orbit of `1`. -/
theorem orbitLoop_mem_semiInfiniteOrbit {m : ι → ℤ}
    (f : MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k →ₐ[k] k) :
    loopQuotientPoint k H (CommAlgCat.of k k) (pointsMap k H (mapCoeffAlgHom f)
      (D.orbitLoop b m 0 k)) ∈ P.semiInfiniteOrbit 0 := by
  have := hH.1
  rw [BorelTorus.semiInfiniteOrbit_eq_image hev htor hlpos
    (BorelTorus.radical_eq_radicalIdeal hH F hpos), ofAdd_zero, map_one]
  exact ⟨_, CellDatum.monomials_le_loopUnipotent (fun _ hp => hp.1)
    (D.map_orbitLoop_mem_monomials b f), congrArg _ (mul_one _)⟩

variable [ConnectedSpace (PrimeSpectrum H)] {B : CommAlgCat.{u} k} [Algebra.FiniteType k B]
  [IsDomain B] {g : MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k →ₐ[k] B}
  (hg : ∀ f f' : B →ₐ[k] k, f.comp g = f'.comp g → f = f') {μ : X →+ ℤ} (hμ : P.IsDominant μ)
  {d : ℕ} (hd : ringKrullDim B = d)

section

include hH F hroot hev htor hlpos hg hμ hd

/-- **The dimension of a locally closed set with the values of a family** is at least that of the
family. -/
theorem le_topologicalKrullDim {S : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (hS : S ⊆ closure (P.arcOrbit μ)) (hSl : IsLocallyClosed S)
    (hgS : ∀ f : B →ₐ[k] k, loopQuotientPoint k H (CommAlgCat.of k k) (pointsMap k H
      (mapCoeffAlgHom (f.comp g)) (D.orbitLoop b b.height 0 k)) ∈ S) :
    (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥S := by
  have := hH.1
  have hm (i j l) (hl : D.P.root l = D.P.root i + D.P.root j) :
      b.height i + b.height j ≤ b.height l := (b.height_add hl).ge
  have hz (z : B ⟶ CommAlgCat.of k k) : (loopGroupPresheaf k H).map z (pointsMap k H
      (mapCoeffAlgHom g) (D.orbitLoop b b.height 0 k)) =
        pointsMap k H (mapCoeffAlgHom (z.hom.comp g)) (D.orbitLoop b b.height 0 k) := by
    rw [LaurentSeries.mapCoeffAlgHom_comp, ← pointsMap_pointsMap]
    rfl
  refine hd.symm.trans_le (LoopFamilies.ringKrullDim_le_of_isLocallyClosed P hH hμ hS hSl
    (pointsMap k H (mapCoeffAlgHom g) (D.orbitLoop b b.height 0 k)) (fun z => hz z ▸ hgS z.hom)
      fun s _ => Set.Subsingleton.finite fun z hzs z' hzs' => ?_)
  rw [Set.mem_ofPred_eq, hz] at hzs hzs'
  refine CommAlgCat.hom_ext (hg _ _ ((existsUnique_orbitLoop D F hroot hev htor b hlpos (S := k) hm
    (g := pointsMap k H (mapCoeffAlgHom (z'.hom.comp g)) (D.orbitLoop b b.height 0 k))
      fun ψ => ?_).unique (loopQuotientPoint_ground_eq_iff.1 (hzs.trans hzs'.symm)) ?_))
  · rw [pointsMap_pointsMap, ← LaurentSeries.mapCoeffAlgHom_comp]
    exact D.map_orbitLoop_mem_monomials b _
  · exact (inv_mul_cancel (pointsMap k H (mapCoeffAlgHom (z'.hom.comp g))
      (D.orbitLoop b b.height 0 k))).symm ▸ one_mem _

end

variable (h : ∀ f : B →ₐ[k] k, loopQuotientPoint k H (CommAlgCat.of k k) (pointsMap k H
    (mapCoeffAlgHom (f.comp g)) (D.orbitLoop b b.height 0 k)) ∈ P.arcOrbit μ)

include hH F hroot hev htor hpos hlpos hg hμ hd h

/-- **The bound.** -/
theorem two_mul_le_twoRho : 2 * (d : ℤ) ≤ μ P.twoRho := by
  have h0 := LanglandsSatake.twoRho_nonneg_of_isDominant P hμ
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg h0 two_pos.le)
  have key := (le_topologicalKrullDim hH D F hroot hev htor hlpos hg hμ hd
    Set.inter_subset_right ((P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hH 0).inter
      isClosed_closure.isLocallyClosed) fun f => ⟨?_, subset_closure (h f)⟩).trans
    (P.pointsDimension_semiInfinite_inter_le
      (fun ν => P.semiInfiniteOrbit_inter_closure_arcOrbit hH ν hμ) 0 (d := c)
        (by rw [zero_add]; omega))
  · have : d ≤ c := by exact_mod_cast key
    omega
  · exact orbitLoop_mem_semiInfiniteOrbit hH D F hev htor hpos hlpos _

/-- **The strict bound.** -/
theorem eq_zero_of_two_mul_eq_twoRho (hψ : g (D.orbitCharacter b b.height 0 k) = 0)
    (hdμ : 2 * (d : ℤ) = μ P.twoRho) : μ = 0 := by
  have := hH.1
  have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
  let C := Set.range fun f : B →ₐ[k] k => loopQuotientPoint k H (CommAlgCat.of k k)
    (pointsMap k H (mapCoeffAlgHom (f.comp g)) (D.orbitLoop b b.height 0 k))
  let Z := closure C ∩ D.orbitIntersection b 0 μ
  have hI := orbitIntersection_eq hH D F hev htor hpos hlpos 0 μ
  have hC : IsIrreducible C := by
    have := exists_algHom_of_finiteType (k := k) (B := B)
    have h0 := isIrreducible_range_map_of_isDomain (F := loopQuotient k H) (R := B)
      (fun r hr => eq_of_forall_algHom (k := k) fun φ => (hr φ).trans (map_zero φ).symm)
        (loopQuotientPoint k H B (pointsMap k H (mapCoeffAlgHom g) (D.orbitLoop b b.height 0 k)))
    convert h0 using 3 with f
    rw [LaurentSeries.mapCoeffAlgHom_comp, ← pointsMap_pointsMap]
    exact (loopQuotientPoint_map (CommAlgCat.ofHom f) _).symm
  have hCZ : C ⊆ Z := fun z hz => ⟨subset_closure hz, by
    obtain ⟨f, rfl⟩ := hz
    exact hI ▸ ⟨orbitLoop_mem_semiInfiniteOrbit hH D F hev htor hpos hlpos _, h f⟩⟩
  have hZ : IsIrreducible Z := by
    have e : closure Z = closure C :=
      (closure_minimal Set.inter_subset_left isClosed_closure).antisymm (closure_mono hCZ)
    exact isIrreducible_iff_closure.1 (e ▸ hC.closure)
  have hdZ := le_topologicalKrullDim hH D F hroot hev htor hlpos hg hμ hd (S := Z)
    (fun z hz => subset_closure (hI.le hz.2).2) (isClosed_closure.isLocallyClosed.inter
      (hI ▸ (P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hH 0).inter
        (LoopFamilies.isLocallyClosed_arcOrbit P hH hμ))) fun f => hCZ ⟨f, rfl⟩
  have hdI : topologicalKrullDim ↥(D.orbitIntersection b 0 μ) ≤ d :=
    (topologicalKrullDim_mono (hI.le.trans (Set.inter_subset_inter_right _ subset_closure))).trans
      (P.pointsDimension_semiInfinite_inter_le
        (fun ν => P.semiInfiniteOrbit_inter_closure_arcOrbit hH ν hμ) 0 (d := d)
          (by rw [zero_add]; omega))
  have hmax : Maximal (fun W => W ⊆ D.orbitIntersection b 0 μ ∧ IsIrreducible W) Z := by
    refine ⟨⟨Set.inter_subset_right, hZ⟩, fun W ⟨hWI, hW⟩ hZW => ?_⟩
    have : IrreducibleSpace W := Subtype.irreducibleSpace hW
    let Z' : Set W := Subtype.val ⁻¹' closure C
    by_contra hne
    have h1 := SatakeTheory.topologicalKrullDim_lt_of_isClosed (Z := Z') (n := d)
      (isClosed_closure.preimage continuous_subtype_val)
        (fun e => hne fun w hw => ⟨(e.symm.le (Set.mem_univ ⟨w, hw⟩) : _), hWI hw⟩)
          ((topologicalKrullDim_mono hWI).trans hdI)
    rw [(Topology.IsEmbedding.subtypeVal.homeomorphImage Z').isHomeomorph.topologicalKrullDim_eq]
      at h1
    have h2 : Z ⊆ Subtype.val '' Z' := fun z hz => ⟨⟨z, hZW hz⟩, hz.1, rfl⟩
    exact (hdZ.trans (topologicalKrullDim_mono h2)).not_gt h1
  obtain ⟨a, ha, hx, hx'⟩ := D.exists_isSimpleCoordinates b
  obtain ⟨n, hn, V, hgen⟩ := exists_weightRep D.torus
  obtain ⟨ν, hν⟩ := hH.exists_isNormalizedIntegral
  have : NeZero n := ⟨hn.ne'⟩
  refine (D.eq_of_constant_residue b hmax ha (fun n hn n' hn' hnZ hnZ' => ?_)
    (htor ▸ P.torus_surjective) V hgen hν (fun i _ => (map_zero _).ge)
      ((BorelTorus.isDominant_iff hev hpos).1 hμ)).symm
  have key {n : LoopGroup k H k} (hn : n ∈ D.loopUnipotent b)
      (hnZ : loopQuotientPoint k H (CommAlgCat.of k k) (n * D.tpow (ofAdd 0)) ∈ Z) :
      ∑ j ∈ b.support, (a j n).coeff (-1) = 0 := by
    rw [ofAdd_zero, map_one, mul_one] at hnZ
    refine sum_residue_eq_zero_of_mem_closure hH D F hroot hev htor b hlpos ha hx hx' hn
      (closure_mono ?_ hnZ.1)
    rintro _ ⟨f, rfl⟩
    exact ⟨f.comp g, by rw [AlgHom.comp_apply, hψ, map_zero], rfl⟩
  rw [key hn hnZ, key hn' hnZ']

end SatakeTheory.MainEquivalence
