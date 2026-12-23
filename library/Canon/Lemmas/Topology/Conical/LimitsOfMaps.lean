/-
Derivatives along cone-loci as limits of maps.
-/
import Canon.Lemmas.Topology.Conical.Calculus
import Mathlib.Topology.CompactOpen

/-!
# Derivatives along cone-loci as limits of maps

For a map `f` between basics the formula (1.1.1) of Ayala, Francis and Tanaka defines the derivative
`D f : T ℝⁱ × C(Y) → T ℝʲ × C(Z)` along the cone-locus as the limit of the difference quotients for
`t → 0⁺`. This file takes it as a limit of maps, in the compact-open topology. Such limits exist to
the order `k` exactly if `f` is `C^k` along the cone-locus in the sense of the library, whose limits
are taken in time and tangent jointly.

## Main definitions

* `Topology.HasConicalDerivatives k E F U g`: the limits exist to the order `k`.

## Main results

* `Topology.hasConicalDerivatives_iff`: the comparison with `Topology.ConicallyContDiffAlong`.
* `Topology.hasConicalDerivatives_succ_univ_iff`: for a map of the whole basic the limits are those
  of Mathlib's topology on `C(T ℝⁱ × C(Y), T ℝʲ × C(Z))`.

## See more

* D. Ayala, J. Francis, H. L. Tanaka, *Factorization homology of stratified spaces*, section 1.1
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace Topology

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The difference quotient in (1.1.1) at the time `t`, with the base point of its value. -/
def tangentQuotient {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E × OpenCone Y → F × OpenCone Z) (t : ℝ≥0)
    (x : (E × E) × OpenCone Y) : (F × F) × OpenCone Z :=
  (((g (x.1.1, OpenCone.apex)).1,
    (t : ℝ)⁻¹ • ((g (x.1.1 + (t : ℝ) • x.1.2, OpenCone.scale t x.2)).1 -
      (g (x.1.1, OpenCone.apex)).1)),
    OpenCone.scale t⁻¹ (g (x.1.1 + (t : ℝ) • x.1.2, OpenCone.scale t x.2)).2)

/-- The map `g`, defined on `U`, is conically `C^k` along the cone-locus by (1.1.1): it is
continuous, and for `k > 0` it takes the cone-locus into the cone-locus, and for `t → 0⁺` its
difference quotients converge on the tangents at `U`, in the compact-open topology, to a map `D g`
which is conically `C^(k-1)`. -/
def HasConicalDerivatives : ℕ → ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F], Set (E × OpenCone Y) →
      (E × OpenCone Y → F × OpenCone Z) → Prop
  | 0 => fun _ _ _ _ _ _ U g => ContinuousOn g U
  | k + 1 => fun E F _ _ _ _ U g =>
    ContinuousOn g U ∧ (∀ p, (p, OpenCone.apex) ∈ U → (g (p, OpenCone.apex)).2 = OpenCone.apex) ∧
    ∃ Dg : (E × E) × OpenCone Y → (F × F) × OpenCone Z,
      HasConicalDerivatives k (E × E) (F × F) {x | (x.1.1, OpenCone.apex) ∈ U} Dg ∧
      ∀ K ⊆ {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U}, IsCompact K →
        ∀ O, IsOpen O → MapsTo Dg K O → ∀ᶠ t in 𝓝[>] 0, MapsTo (tangentQuotient g t) K O

theorem HasConicalDerivatives.continuousOn {k : ℕ} {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z} (h : HasConicalDerivatives k E F U g) :
    ContinuousOn g U := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

/-- The quotient is taken at all small positive times and at all tangents near a given one. -/
theorem nhdsWithin_quotientDomain [CompactSpace Y] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (E × OpenCone Y)} (hU : IsOpen U) {x : (E × E) × OpenCone Y}
    (hx : (x.1.1, OpenCone.apex) ∈ U) :
    𝓝[quotientDomain U] ((0 : ℝ≥0), x) = 𝓝[>] 0 ×ˢ 𝓝 x := by
  rw [← nhdsWithin_univ x, ← nhdsWithin_prod_eq]
  refine nhdsWithin_eq_iff_eventuallyEq.2 ?_
  have hV : IsOpen {q : ℝ≥0 × ((E × E) × OpenCone Y) | (q.2.1.1, OpenCone.apex) ∈ U} :=
    hU.preimage (continuous_snd.fst.fst.prodMk continuous_const)
  filter_upwards [hV.mem_nhds hx, tendsto_coneRay x (hU.mem_nhds hx)] with q hq hq'
  exact propext ⟨fun h => ⟨h.1, trivial⟩, fun h => ⟨h.1, hq, hq'⟩⟩

/-- The quotients converge as maps exactly if they converge in time and tangent jointly. -/
theorem tendsto_tangentQuotient_iff [CompactSpace Y] [T2Space Y] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z}
    {Dg : (E × E) × OpenCone Y → (F × F) × OpenCone Z} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hD : ContinuousOn Dg {x | (x.1.1, OpenCone.apex) ∈ U}) :
    (∀ K ⊆ {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U}, IsCompact K →
        ∀ O, IsOpen O → MapsTo Dg K O → ∀ᶠ t in 𝓝[>] 0, MapsTo (tangentQuotient g t) K O) ↔
      ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
        (Dg x).1.1 = (g (x.1.1, OpenCone.apex)).1 ∧
        Tendsto (coneQuotient g) (𝓝[quotientDomain U] (0, x)) (𝓝 ((Dg x).1.2, (Dg x).2)) := by
  have hV : IsOpen {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U} :=
    hU.preimage (continuous_fst.fst.prodMk continuous_const)
  have hb : ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
      Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => (g (q.2.1.1, OpenCone.apex)).1)
        (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (g (x.1.1, OpenCone.apex)).1) := fun x hx =>
    ((hg.comp (continuous_fst.fst.prodMk continuous_const).continuousOn
      fun y hy => hy).fst.continuousAt (hV.mem_nhds hx)).tendsto.comp tendsto_snd
  refine ⟨fun h x hx => ?_, fun h K hKV hK O hO hKO => ?_⟩
  · have key : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => tangentQuotient g q.1 q.2)
        (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (Dg x)) := by
      refine (nhds_basis_opens _).tendsto_right_iff.2 fun O ⟨hxO, hO⟩ => ?_
      obtain ⟨K, hxK, hKO, hK⟩ := local_compact_nhds
        (inter_mem (hV.mem_nhds hx) (hD.continuousAt (hV.mem_nhds hx) (hO.mem_nhds hxO)))
      exact mem_of_superset (prod_mem_prod (h K (fun y hy => (hKO hy).1) hK O hO fun y hy =>
        (hKO hy).2) hxK) fun q hq => hq.1 hq.2
    rw [nhdsWithin_quotientDomain hU hx]
    exact ⟨tendsto_nhds_unique key.fst_nhds.fst_nhds (hb x hx),
      key.fst_nhds.snd_nhds.prodMk_nhds key.snd_nhds⟩
  · have key : {q : ℝ≥0 × ((E × E) × OpenCone Y) | tangentQuotient g q.1 q.2 ∈ O} ∈
        𝓝[>] 0 ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall fun x hx => by
      obtain ⟨hx₁, hx₂⟩ := h x (hKV hx)
      rw [nhdsWithin_quotientDomain hU (hKV hx)] at hx₂
      exact (((hx₁ ▸ hb x (hKV hx)).prodMk_nhds hx₂.fst_nhds).prodMk_nhds hx₂.snd_nhds)
        (hO.mem_nhds (hKO hx))
    obtain ⟨T, hT, W, hW, hTW⟩ := mem_prod_iff.1 key
    exact mem_of_superset hT fun t ht x hx => hTW (mk_mem_prod ht (subset_of_mem_nhdsSet hW hx))

/-- **The limits (1.1.1) exist as maps to the order `k`** exactly if the map is `C^k` along the
cone-locus in the sense of the library. -/
theorem hasConicalDerivatives_iff [CompactSpace Y] [T2Space Y] {k : ℕ} : ∀ {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z}, IsOpen U →
      (HasConicalDerivatives k E F U g ↔ ConicallyContDiffAlong k E F U g) := by
  induction k with
  | zero => exact fun _ => Iff.rfl
  | succ k ih =>
    intro E F _ _ _ _ _ U g hU
    have hV : IsOpen {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U} :=
      hU.preimage (continuous_fst.fst.prodMk continuous_const)
    exact and_congr_right fun hg => and_congr_right fun _ => exists_congr fun Dg =>
      (and_congr_left' (ih hV)).trans <| and_congr_right fun hD =>
        tendsto_tangentQuotient_iff hU hg hD.continuousOn

/-- The difference quotient of a map of the whole basic, as a map of tangents. -/
def tangentQuotientMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : C(E × OpenCone Y, F × OpenCone Z)) (t : ℝ≥0) :
    C((E × E) × OpenCone Y, (F × F) × OpenCone Z) :=
  ⟨tangentQuotient g t, by
    have h₀ : Continuous fun x : (E × E) × OpenCone Y => g (x.1.1, OpenCone.apex) := by fun_prop
    have h₁ : Continuous fun x : (E × E) × OpenCone Y =>
        g (x.1.1 + (t : ℝ) • x.1.2, OpenCone.scale t x.2) :=
      g.continuous.comp ((by fun_prop : Continuous fun x : (E × E) × OpenCone Y =>
        x.1.1 + (t : ℝ) • x.1.2).prodMk ((OpenCone.continuous_scale t).comp continuous_snd))
    exact (h₀.fst.prodMk ((h₁.fst.sub h₀.fst).const_smul _)).prodMk
      ((OpenCone.continuous_scale _).comp h₁.snd)⟩

/-- For a map of the whole basic the limit is that of Mathlib's topology on the maps of tangents. -/
theorem hasConicalDerivatives_succ_univ_iff {k : ℕ} {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : C(E × OpenCone Y, F × OpenCone Z)} :
    HasConicalDerivatives (k + 1) E F univ g ↔
      (∀ p, (g (p, OpenCone.apex)).2 = OpenCone.apex) ∧
      ∃ Dg : C((E × E) × OpenCone Y, (F × F) × OpenCone Z),
        HasConicalDerivatives k (E × E) (F × F) univ Dg ∧
        Tendsto (tangentQuotientMap g) (𝓝[>] 0) (𝓝 Dg) := by
  refine ⟨fun ⟨_, hl, Dg, hD, hlim⟩ => ⟨fun p => hl p trivial, ⟨Dg, ?_⟩, hD, ?_⟩,
    fun ⟨hl, Dg, hD, hlim⟩ => ⟨g.continuous.continuousOn, fun p _ => hl p, Dg, hD, ?_⟩⟩
  · exact continuousOn_univ.1 hD.continuousOn
  · exact ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK => hlim K (subset_univ K) hK
  · exact fun K _ hK => ContinuousMap.tendsto_nhds_compactOpen.1 hlim K hK

end Topology
