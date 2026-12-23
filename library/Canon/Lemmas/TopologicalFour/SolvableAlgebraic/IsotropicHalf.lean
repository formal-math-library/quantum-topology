/-
Isotropic halves of the intersection form of an open oriented manifold.
-/
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen

/-!
# An isotropic half of the intersection form

In a space of dimension at most `2 m` with a nondegenerate symmetric form, `m` independent
mutually orthogonal isotropic vectors span their own orthogonal, so two vectors orthogonal to
all of them are orthogonal.  For the intersection form of an open oriented manifold of dimension
`2 k` the mutually orthogonal isotropic classes come from products `S × P` embedded onto disjoint
open sets, with `S` compact: the pull-back of a compactly supported cocycle of `P` has
self-intersection zero as soon as its square is the coboundary of a cochain with compact support.

## Main results

* `TopologicalFour.SolvableAlgebraic.eq_zero_of_orthogonal_isotropic`: the linear algebra.
* `TopologicalFour.SolvableAlgebraic.cupPairing_eq_zero_of_orthogonal`: the same for cocycles.
* `TopologicalFour.SolvableAlgebraic.cupPairing_tube_self_eq_zero`: cocycles of tubes have zero
  self-pairing.
-/

open Set AlgebraicTopology Topology

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- In a space of dimension at most `2 m` with a nondegenerate form, two vectors
orthogonal to `m` independent vectors of a totally isotropic family are orthogonal. -/
theorem eq_zero_of_orthogonal_isotropic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hnd : B.Nondegenerate) {m : ℕ} {u : Fin m → V} (hu : LinearIndependent K u)
    (hdim : Module.finrank K V ≤ 2 * m) (hiso : ∀ i j, B (u i) (u j) = 0) {x y : V}
    (hx : ∀ i, B (u i) x = 0) (hy : ∀ i, B (u i) y = 0) : B x y = 0 := by
  set L : Submodule K V := Submodule.span K (range u) with hL
  have hmem : ∀ {z : V}, (∀ i, B (u i) z = 0) → z ∈ B.orthogonal L := fun {z} hz => by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact hz i
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, LinearMap.add_apply] at ha hb ⊢
      rw [ha, hb, add_zero]
    | smul c a _ ha =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ha ⊢
      rw [ha, mul_zero]
  have hle : L ≤ B.orthogonal L :=
    Submodule.span_le.2 (range_subset_iff.2 fun j => hmem fun i => hiso i j)
  have hrank : Module.finrank K (B.orthogonal L) ≤ Module.finrank K L := by
    rw [LinearMap.BilinForm.finrank_orthogonal hnd L, hL, finrank_span_eq_card hu,
      Fintype.card_fin]
    omega
  have heq : L = B.orthogonal L := Submodule.eq_of_le_of_finrank_le hle hrank
  have hxL : x ∈ L := by
    rw [heq]
    exact hmem hx
  exact hmem hy x hxL

variable {M : Type} [TopologicalSpace M] [T2Space M] {n k : ℕ}
  {O : singularChain M n → M → Prop}

/-- Two compactly supported cocycles orthogonal to `m` independent, mutually orthogonal isotropic
classes pair to zero when the intersection form has rank at most `2 m`. -/
theorem cupPairing_eq_zero_of_orthogonal (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    (he : Even k) {m : ℕ} [FiniteDimensional ℚ (classesIn (univ : Set M) k)]
    (hdim : Module.finrank ℚ (classesIn (univ : Set M) k) ≤ 2 * m)
    {u : Fin m → compactSupportCocycles (univ : Set M) k}
    (hu : LinearIndependent ℚ fun i => supportedClass k (u i))
    (hiso : ∀ i j, Oriented.cupPairing O univ (u i).1 (u j).1 = 0)
    {φ ψ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCocycles (univ : Set M) k)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set M) k)
    (hφu : ∀ i, Oriented.cupPairing O univ (u i).1 φ = 0)
    (hψu : ∀ i, Oriented.cupPairing O univ (u i).1 ψ = 0) :
    Oriented.cupPairing O univ φ ψ = 0 := by
  rw [← Oriented.middlePairing_apply hO hk he ⟨φ, hφ⟩ ⟨ψ, hψ⟩]
  refine eq_zero_of_orthogonal_isotropic
    (Oriented.middlePairing_nondegenerate hO hn hk he) hu hdim (fun i j => ?_) (fun i => ?_)
    fun i => ?_
  · rw [Oriented.middlePairing_apply, hiso]
  · rw [Oriented.middlePairing_apply, hφu]
  · rw [Oriented.middlePairing_apply, hψu]

/-- A cocycle vanishing on an open set pairs to zero with the cocycles with compact support
there. -/
theorem cupPairing_eq_zero_of_isVanishingOn (hO : IsOrientation O) (hk : k + k = n)
    {φ ψ : singularCochain M ℚ k} {U : Set M} (hU : IsOpen U)
    (hφ : singularCoboundary ℚ M ℚ k φ = 0) (hψ : ψ ∈ compactSupportCocycles U k)
    (hφU : IsVanishingOn φ U) : Oriented.cupPairing O univ φ ψ = 0 := by
  have hφ' : φ ∈ cocyclesOn (univ : Set M) k := by rw [cocyclesOn_univ]; exact hφ
  rw [← Oriented.cupPairing_eq_of_subset hO hk hU isOpen_univ (subset_univ U) hφ' hψ]
  obtain ⟨K, z, hK, hKU, hψK, hz, hzK⟩ :=
    Oriented.exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO hU hψ.1
  rw [Oriented.cupPairing_eq hO hU hk (cocyclesOn_anti (subset_univ U) k hφ') hψ.2 hK hKU hψK hz
    hzK]
  exact (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) k n ψ hφU).linearCombination_eq_zero
    hz

section Tube

variable {S P : Type} [TopologicalSpace S] [TopologicalSpace P]

/-- **The cocycle of a tube.**  Let `ι : S × P → M` be an open embedding with `S` compact and `τ`
a compactly supported cocycle of `P` whose square is the coboundary of a cochain with compact
support.  A cocycle of `M` with compact support in the tube which pulls back to `τ`, up to a
coboundary, has self-pairing zero. -/
theorem cupPairing_tube_self_eq_zero [CompactSpace S] [T2Space S] [T2Space P]
    (hO : IsOrientation O) (hk : k + k = n) (he : Even k) (ι : C(S × P, M)) (hι : IsOpenEmbedding ι)
    {τ : singularCochain P ℚ k} (hτ : τ ∈ compactSupportCocycles (univ : Set P) k)
    (hττ : cochainCupAux (LinearMap.mul ℚ ℚ) k k n τ τ ∈
      compactSupportCoboundaries (univ : Set P) n)
    {u : singularCochain M ℚ k} (hu : u ∈ compactSupportCocycles (range ι) k)
    (hsub : singularCochainMap ℚ ℚ k ι u -
        singularCochainMap ℚ ℚ k ⟨Prod.snd, continuous_snd⟩ τ ∈
          singularCoboundariesB ℚ (S × P) ℚ k) :
    Oriented.cupPairing O univ u u = 0 := by
  set pr : C(S × P, P) := ⟨Prod.snd, continuous_snd⟩ with hpr
  have hsupp : ∀ {q : ℕ} {η : singularCochain P ℚ q},
      η ∈ compactSupportCochains (univ : Set P) q →
        singularCochainMap ℚ ℚ q pr η ∈ compactSupportCochains (univ : Set (S × P)) q := by
    rintro q η ⟨K, hK, -, hη⟩
    refine ⟨univ ×ˢ K, isCompact_univ.prod hK, subset_univ _, ?_⟩
    exact (IsVanishingOn.singularCochainMap ℚ pr hη).mono fun x hx hK' => hx ⟨mem_univ _, hK'⟩
  have hτ' : singularCochainMap ℚ ℚ k pr τ ∈ compactSupportCocycles (univ : Set (S × P)) k :=
    ⟨hsupp hτ.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
        (mem_compactSupportCocycles.1 hτ).2, map_zero]⟩
  set O' : singularChain (S × P) n → S × P → Prop := pullbackOrientation ι O
  have hO' : IsOrientation O' := hO.pullback hι.isLocalHomeomorph
  have hor : MapsOrientation ι O' O := mapsOrientation_pullbackOrientation_self hO hι.injective
  rw [← Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding hι hO' hO hor hk hu.2 hu]
  have hu' := singularCochainMap_mem_compactSupportCocycles_of_subset hι hu
  have hswap : ∀ {χ : singularCochain (S × P) ℚ k},
      χ ∈ compactSupportCocycles (univ : Set (S × P)) k →
      Oriented.cupPairing O' univ (singularCochainMap ℚ ℚ k ι u) χ =
        Oriented.cupPairing O' univ (singularCochainMap ℚ ℚ k pr τ) χ := fun {χ} hχ => by
    rw [← sub_eq_zero, ← Oriented.cupPairing_sub_left hO' isOpen_univ hk
      (by rw [cocyclesOn_univ]; exact hu'.2) (by rw [cocyclesOn_univ]; exact hτ'.2) hχ]
    exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO' isOpen_univ hk
      (by rw [coboundariesOn_univ]; exact hsub) hχ
  rw [hswap hu', Oriented.cupPairing_comm hO' hk he hτ' hu', hswap hτ']
  obtain ⟨K, z, hK, -, hτK, hz, hzK⟩ :=
    Oriented.exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO' isOpen_univ hτ'.1
  cases n with
  | zero =>
    rw [Oriented.cupPairing_eq hO' isOpen_univ hk (by rw [cocyclesOn_univ]; exact hτ'.2) hτ'.2 hK
      (subset_univ K) hτK hz hzK, ← singularCochainMap_cochainCupAux,
      mem_compactSupportCoboundaries_zero.1 hττ, map_zero, linearCombination_zero_cochain]
  | succ p =>
    obtain ⟨η, hη, hδ⟩ := mem_compactSupportCoboundaries_succ.1 hττ
    obtain ⟨L, hL, -, hηL⟩ := (hsupp hη)
    obtain ⟨z', hz', hzL⟩ := exists_isOrientedFundamentalChain_mem hO' (hK.union hL) isOpen_univ
      (subset_univ _)
    rw [Oriented.cupPairing_eq hO' isOpen_univ hk (by rw [cocyclesOn_univ]; exact hτ'.2) hτ'.2 hK
      (subset_univ K) hτK hz' (hzL.mono subset_union_left), ← singularCochainMap_cochainCupAux,
      ← hδ, singularCochainMap_singularCoboundary,
      show singularCoboundary ℚ (S × P) ℚ p = singularCoboundaryTo ℚ (S × P) ℚ (p + 1) from rfl,
      linearCombination_singularCoboundaryTo]
    exact hηL.linearCombination_eq_zero
      (singularChainsIn_mono (compl_subset_compl.2 subset_union_right) _ hzL.1)

end Tube

end TopologicalFour.SolvableAlgebraic
