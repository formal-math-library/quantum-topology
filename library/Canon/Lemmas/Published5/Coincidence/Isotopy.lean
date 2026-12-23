/-
Homotopy and isotopy invariance of intersection numbers.
-/
import Canon.Lemmas.Published5.Coincidence.Homotopy
import Canon.Manifold.CompactIsotopy
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Homotopy and isotopy invariance of intersection numbers

Let `A`, `B` and `N` be oriented manifolds with `dim A + dim B = dim N`.  The two ends of a homotopy
of maps from `A` to `N` have the same intersection number with a map `g : B → N`, if they are
transverse to `g` and the pairs of the homotopy with `g` stay in a compact set.  For proper maps
this is the case when the homotopy comes from a compactly supported isotopy of `N`.

## Main results

* `Published5.intersectionNumber_eq_of_homotopy`: homotopy invariance.
* `Published5.intersectionNumber_eq_of_isotopies`: isotopy invariance for proper maps.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Metric Manifold

noncomputable section

namespace Published5

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N}
  {H : ℝ × A → N} {f f' : A → N} {g : B → N}

/-- **Homotopy invariance of intersection numbers**: if all pairs of a homotopy with `g` lie in one
compact set, its two ends, when transverse to `g`, have the same intersection number with `g`. -/
theorem intersectionNumber_eq_of_homotopy [IA.Boundaryless] [IB.Boundaryless] [T2Space A]
    [T2Space B] [T2Space N] (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) (hg : ContMDiff IB IN ∞ g)
    {K : Set (A × B)} (hK : IsCompact K)
    (hHK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = g b → (a, b) ∈ K)
    (h₀ : Transverse IA IB IN (fun a => H (0, a)) g)
    (h₁ : Transverse IA IB IN (fun a => H (1, a)) g) :
    intersectionNumber oA oB oN (fun a => H (0, a)) g =
      intersectionNumber oA oB oN (fun a => H (1, a)) g := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := A) IA
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) IB
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  let s : ℤ := (-1) ^ (finrank ℝ (EA × EB) * finrank ℝ (EA × EB) + finrank ℝ EB)
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hHt : ∀ t, ContMDiff IA IN ∞ fun a => H (t, a) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hsign : ∀ t, ∀ p : A × B, coincidenceSign (oA.prod oB) oN (fun p => H (t, p.1))
      (fun p => g p.2) p = s * intersectionSign oA oB oN (fun a => H (t, a)) g p.1 p.2 := fun t p =>
    coincidenceSign_prod ((hHt t).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hcount : ∀ t ∈ Icc (0 : ℝ) 1, ∑ᶠ p ∈ L, coincidenceSign (oA.prod oB) oN
      (fun p => H (t, p.1)) (fun p => g p.2) p =
        s * intersectionNumber oA oB oN (fun a => H (t, a)) g := by
    intro t ht
    rw [show intersectionNumber oA oB oN (fun a => H (t, a)) g = ∑ᶠ p ∈ (univ : Set (A × B)),
      intersectionSign oA oB oN (fun a => H (t, a)) g p.1 p.2 from (finsum_mem_univ _).symm,
      mul_finsum_mem]
    refine (finsum_mem_inter_support_eq' _ _ _ fun p hp => ?_).trans
      (finsum_mem_congr rfl fun p _ => hsign t p)
    have he := (intersectionSign_ne_zero_iff.1 hp).1
    exact ⟨fun _ => trivial, fun _ =>
      interior_subset (hKL (hHK t ht p.1 p.2 (congrArg Prod.snd he)))⟩
  have hreg : ∀ t, Transverse IA IB IN (fun a => H (t, a)) g → ∀ p ∈ L, H (t, p.1) = g p.2 →
      coincidenceSign (oA.prod oB) oN (fun p => H (t, p.1)) (fun p => g p.2) p ≠ 0 := by
    intro t ht p _ he
    rw [hsign]
    exact mul_ne_zero hs ((surjective_sumDeriv_iff_intersectionSign_ne_zero (f := fun a => H (t, a))
      oA oB oN hdim he).1 (ht p.1 p.2 he))
  have key := finsum_coincidenceSign_eq_of_homotopy (IX := IA.prod IB) (oX := oA.prod oB) (oN := oN)
    (F := fun z : ℝ × A × B => H (z.1, z.2.1)) (g := fun p => g p.2)
    (by rw [finrank_prod, hdim]) (hH.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)))
    (hg.comp contMDiff_snd) hL (fun t ht p _ he => hKL (hHK t ht p.1 p.2 he)) (hreg 0 h₀)
    (hreg 1 h₁)
  rw [hcount 0 (left_mem_Icc.2 zero_le_one), hcount 1 (right_mem_Icc.2 zero_le_one)] at key
  exact mul_left_cancel₀ hs key

/-- **Isotopy invariance of intersection numbers**: moving a proper map `f` by a compactly supported
isotopy until it is transverse to a proper map `g` gives an intersection number which does not
depend on the isotopy. -/
theorem intersectionNumber_eq_of_isotopies [IA.Boundaryless] [IB.Boundaryless] [T2Space A]
    [T2Space B] [T2Space N] (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    {ψ ψ' : ℝ → N ≃ₘ⟮IN, IN⟯ N} (hψ : IsCompactlySupportedIsotopy IN ψ)
    (hψ' : IsCompactlySupportedIsotopy IN ψ') (hf : ContMDiff IA IN ∞ f)
    (hg : ContMDiff IB IN ∞ g) (hfp : IsProperMap f) (hgp : IsProperMap g)
    (hc : IsCompact {p : A × B | ψ 1 (f p.1) = g p.2})
    (h₀ : Transverse IA IB IN (ψ 1 ∘ f) g) (h₁ : Transverse IA IB IN (ψ' 1 ∘ f) g) :
    intersectionNumber oA oB oN (ψ 1 ∘ f) g = intersectionNumber oA oB oN (ψ' 1 ∘ f) g := by
  obtain ⟨hψs, hψ0, S, hS, hψS⟩ := hψ
  obtain ⟨hψs', hψ0', S', hS', hψS'⟩ := hψ'
  let H : ℝ × A → N := fun z => ψ' z.1 (ψ (1 - z.1) (f z.2))
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H :=
    hψs'.comp (contMDiff_fst.prodMk (hψs.comp ((contMDiff_const.sub contMDiff_fst).prodMk
      (hf.comp contMDiff_snd))))
  have hH0 : (fun a => H (0, a)) = ψ 1 ∘ f := funext fun a => by
    simp only [H, hψ0', sub_zero]
    rfl
  have hH1 : (fun a => H (1, a)) = ψ' 1 ∘ f := funext fun a => by
    simp only [H, sub_self, hψ0]
    rfl
  rw [← hH0, ← hH1]
  refine intersectionNumber_eq_of_homotopy hdim hH hg (K := {p : A × B | ψ 1 (f p.1) = g p.2} ∪
    (f ⁻¹' (S ∪ S')) ×ˢ (g ⁻¹' (S ∪ S'))) (hc.union ((hfp.isCompact_preimage (hS.union hS')).prod
      (hgp.isCompact_preimage (hS.union hS')))) (fun t _ a b he => ?_) (hH0 ▸ h₀) (hH1 ▸ h₁)
  have hfix : ∀ x ∉ S ∪ S', ψ' t (ψ (1 - t) x) = x := fun x hx => by
    rw [hψS _ x fun h => hx (Or.inl h), hψS' _ x fun h => hx (Or.inr h)]
  by_cases ha : f a ∈ S ∪ S'
  · refine Or.inr ⟨ha, by_contra fun hb => hb ?_⟩
    have h := (hfix (g b) hb).trans he.symm
    rw [mem_preimage, (ψ (1 - t)).injective ((ψ' t).injective h)]
    exact ha
  · refine Or.inl ?_
    change ψ 1 (f a) = g b
    rw [hψS 1 _ fun h => ha (Or.inl h), ← he]
    exact (hfix _ ha).symm

end Published5
