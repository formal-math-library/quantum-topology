/-
The intersection number of two proper maps that meet in a compact set.
-/
import Canon.Lemmas.Published5.Coincidence.Generic
import Canon.Lemmas.Walker.Exchange.TwoFamilies

/-!
# Intersection numbers without transversality

Let `f : A → N` and `g : B → N` be proper smooth maps of oriented manifolds with
`dim A + dim B = dim N`, such that the pairs `(a, b)` with `f a = g b` form a compact set.  A
compactly supported isotopy of `N` moves `f` into a position in which the two maps are transverse,
and their intersection number then does not depend on the isotopy.  It does not change either in
homotopies of `f` and `g` whose pairs stay in a compact set.

## Main definition

* `ComparisonTheorems.Walker.compactIntersectionNumber`: this intersection number.

## Main results

* `ComparisonTheorems.Walker.compactIntersectionNumber_eq_of_isotopy`: it can be computed with any
  isotopy.
* `ComparisonTheorems.Walker.compactIntersectionNumber_eq_of_homotopies`: homotopy invariance.
-/

open scoped Manifold ContDiff Topology
open Module Function Set Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N}
  {f : A → N} {g : B → N} {ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N}

open scoped Classical in
/-- The intersection number of `f` and `g` after some compactly supported isotopy has moved `f` into
a position transverse to `g`. -/
def compactIntersectionNumber (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oN : Manifold.Orientation IN N) (f : A → N) (g : B → N) : ℤ :=
  if h : ∃ ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N,
    IsCompactlySupportedIsotopy IN ψ ∧ Transverse IA IB IN (ψ 1 ∘ f) g
  then intersectionNumber oA oB oN (h.choose 1 ∘ f) g else 0

omit [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- The pairs of a proper map `f`, moved by a compactly supported isotopy, with a proper map `g`
form a compact set if those of `f` and `g` do. -/
theorem isCompact_setOf_isotopy_eq [T2Space N] (hψ : IsCompactlySupportedIsotopy IN ψ)
    (hf : IsProperMap f) (hg : IsProperMap g) (hc : IsCompact {p : A × B | f p.1 = g p.2}) :
    IsCompact {p : A × B | ψ 1 (f p.1) = g p.2} := by
  obtain ⟨-, -, S, hS, hψS⟩ := hψ
  refine (hc.union ((hf.isCompact_preimage hS).prod (hg.isCompact_preimage hS))).of_isClosed_subset
    (isClosed_eq ((ψ 1).continuous.comp (hf.continuous.comp continuous_fst))
      (hg.continuous.comp continuous_snd)) fun p hp => ?_
  change ψ 1 (f p.1) = g p.2 at hp
  by_cases ha : f p.1 ∈ S
  · refine Or.inr ⟨ha, by_contra fun hb => hb ?_⟩
    rw [mem_preimage, (ψ 1).injective ((hψS 1 _ hb).trans hp.symm)]
    exact ha
  · exact Or.inl ((hψS 1 _ ha).symm.trans hp)

variable [IA.Boundaryless] [IB.Boundaryless] [IN.Boundaryless] [T2Space A] [T2Space B] [T2Space N]

/-- The intersection number can be computed with any compactly supported isotopy that makes the maps
transverse. -/
theorem compactIntersectionNumber_eq_of_isotopy
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hf : ContMDiff IA IN ∞ f) (hg : ContMDiff IB IN ∞ g) (hfp : IsProperMap f)
    (hgp : IsProperMap g) (hc : IsCompact {p : A × B | f p.1 = g p.2})
    (hψ : IsCompactlySupportedIsotopy IN ψ) (ht : Transverse IA IB IN (ψ 1 ∘ f) g) :
    compactIntersectionNumber oA oB oN f g = intersectionNumber oA oB oN (ψ 1 ∘ f) g := by
  have h : ∃ ψ : ℝ → N ≃ₘ⟮IN, IN⟯ N,
      IsCompactlySupportedIsotopy IN ψ ∧ Transverse IA IB IN (ψ 1 ∘ f) g := ⟨ψ, hψ, ht⟩
  rw [compactIntersectionNumber, dif_pos h]
  exact Published5.intersectionNumber_eq_of_isotopies hdim h.choose_spec.1 hψ hf hg hfp hgp
    (isCompact_setOf_isotopy_eq h.choose_spec.1 hfp hgp hc) h.choose_spec.2 ht

/-- For transverse maps it is the intersection number. -/
theorem compactIntersectionNumber_eq (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hf : ContMDiff IA IN ∞ f) (hg : ContMDiff IB IN ∞ g) (hfp : IsProperMap f)
    (hgp : IsProperMap g) (hc : IsCompact {p : A × B | f p.1 = g p.2})
    (ht : Transverse IA IB IN f g) :
    compactIntersectionNumber oA oB oN f g = intersectionNumber oA oB oN f g :=
  compactIntersectionNumber_eq_of_isotopy (ψ := fun _ => Diffeomorph.refl IN N ∞) hdim hf hg hfp hgp
    hc ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩ ht

/-- **Homotopy invariance**: if both maps move in proper homotopies, with all pairs in one compact
set, the two ends have the same intersection number. -/
theorem compactIntersectionNumber_eq_of_homotopies
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {F : ℝ × A → N} {G : ℝ × B → N}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ F) (hG : ContMDiff (𝓘(ℝ, ℝ).prod IB) IN ∞ G)
    (hFp : ∀ S : Set N, IsCompact S → IsCompact {p : ℝ × A | p.1 ∈ Icc (0 : ℝ) 1 ∧ F p ∈ S})
    (hGp : ∀ S : Set N, IsCompact S → IsCompact {p : ℝ × B | p.1 ∈ Icc (0 : ℝ) 1 ∧ G p ∈ S})
    {K : Set (A × B)} (hK : IsCompact K)
    (hFG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, F (t, a) = G (t, b) → (a, b) ∈ K) :
    compactIntersectionNumber oA oB oN (fun a => F (0, a)) (fun b => G (0, b)) =
      compactIntersectionNumber oA oB oN (fun a => F (1, a)) fun b => G (1, b) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) IN
  have hFt : ∀ t, ContMDiff IA IN ∞ fun a => F (t, a) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hGt : ∀ t, ContMDiff IB IN ∞ fun b => G (t, b) := fun t =>
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hFt' : ∀ t ∈ Icc (0 : ℝ) 1, IsProperMap fun a => F (t, a) := fun t ht =>
    isProperMap_iff_isCompact_preimage.2 ⟨(hFt t).continuous, fun S hS =>
      ((hFp S hS).image continuous_snd).of_isClosed_subset (hS.isClosed.preimage (hFt t).continuous)
        fun a ha => ⟨(t, a), ⟨ht, ha⟩, rfl⟩⟩
  have hGt' : ∀ t ∈ Icc (0 : ℝ) 1, IsProperMap fun b => G (t, b) := fun t ht =>
    isProperMap_iff_isCompact_preimage.2 ⟨(hGt t).continuous, fun S hS =>
      ((hGp S hS).image continuous_snd).of_isClosed_subset (hS.isClosed.preimage (hGt t).continuous)
        fun b hb => ⟨(t, b), ⟨ht, hb⟩, rfl⟩⟩
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact {p : A × B | F (t, p.1) = G (t, p.2)} := fun t ht =>
    hK.of_isClosed_subset (isClosed_eq ((hFt t).continuous.comp continuous_fst)
      ((hGt t).continuous.comp continuous_snd)) fun p hp => hFG t ht p.1 p.2 hp
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ψ, hψ, ht, -⟩ := Published5.exists_isotopy_transverse oA oB oN hdim (hFt 0) (hGt 0)
    (hFt' 0 h0) (hGt' 0 h0) (hc 0 h0)
  obtain ⟨ψ', hψ', ht', -⟩ := Published5.exists_isotopy_transverse oA oB oN hdim (hFt 1) (hGt 1)
    (hFt' 1 h1) (hGt' 1 h1) (hc 1 h1)
  rw [compactIntersectionNumber_eq_of_isotopy hdim (hFt 0) (hGt 0) (hFt' 0 h0) (hGt' 0 h0) (hc 0 h0)
    hψ ht, compactIntersectionNumber_eq_of_isotopy hdim (hFt 1) (hGt 1) (hFt' 1 h1) (hGt' 1 h1)
    (hc 1 h1) hψ' ht']
  obtain ⟨hψs, hψ0, S, hS, hψS⟩ := hψ
  obtain ⟨hψs', hψ0', S', hS', hψS'⟩ := hψ'
  let H : ℝ × A → N := fun z => ψ' z.1 (ψ (1 - z.1) (F z))
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H :=
    hψs'.comp (contMDiff_fst.prodMk (hψs.comp ((contMDiff_const.sub contMDiff_fst).prodMk hF)))
  have hH0 : (fun a => H (0, a)) = ψ 1 ∘ fun a => F (0, a) := funext fun a => by
    simp only [H, hψ0', sub_zero]
    rfl
  have hH1 : (fun a => H (1, a)) = ψ' 1 ∘ fun a => F (1, a) := funext fun a => by
    simp only [H, sub_self, hψ0]
    rfl
  rw [← hH0, ← hH1]
  refine intersectionNumber_eq_of_homotopies hdim hH hG
    (K := K ∪ (Prod.snd '' {p : ℝ × A | p.1 ∈ Icc (0 : ℝ) 1 ∧ F p ∈ S ∪ S'}) ×ˢ
      (Prod.snd '' {p : ℝ × B | p.1 ∈ Icc (0 : ℝ) 1 ∧ G p ∈ S ∪ S'}))
    (hK.union (((hFp _ (hS.union hS')).image continuous_snd).prod
      ((hGp _ (hS.union hS')).image continuous_snd))) (fun t hT a b he => ?_) (hH0 ▸ ht) (hH1 ▸ ht')
  have hfix : ∀ x ∉ S ∪ S', ψ' t (ψ (1 - t) x) = x := fun x hx => by
    rw [hψS _ x fun h => hx (Or.inl h), hψS' _ x fun h => hx (Or.inr h)]
  by_cases ha : F (t, a) ∈ S ∪ S'
  · refine Or.inr ⟨⟨(t, a), ⟨hT, ha⟩, rfl⟩, (t, b), ⟨hT, by_contra fun hb => hb ?_⟩, rfl⟩
    have h := (hfix (G (t, b)) hb).trans he.symm
    rw [(ψ (1 - t)).injective ((ψ' t).injective h)]
    exact ha
  · exact Or.inl (hFG t hT a b ((hfix _ ha).symm.trans he))

end ComparisonTheorems.Walker
