/-
The number of hits of maps near a given one, up to those near one exceptional hit.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Separation.Hausdorff

/-!
# Counting near a finite set

## Main results

* `exists_eventually_finsum_eq_add`: sums over sets which tend to a finite set, apart from their
  part near one exceptional point.
-/

open Set Filter Function
open scoped Topology

/-- **Counting near a finite set.**  Let the sets `Z a` carry the functions `f a`.  Near each point
`x` of the finite set `I` let late `Z a` have exactly one point, with value `v x`, and let all
other points of late `Z a` be near the further point `x₀`.  Then the sum of `f a` is that of `v` and
that of `f a` near `x₀`. -/
theorem exists_eventually_finsum_eq_add {T Λ : Type*} [TopologicalSpace T] [T2Space T]
    {l : Filter Λ} {Z : Λ → Set T} {f : Λ → T → ℤ} {I : Set T} (hI : I.Finite) {x₀ : T}
    (hx₀ : x₀ ∉ I) {v : T → ℤ} (hf : ∀ a, support (f a) ⊆ Z a)
    (hpers : ∀ x ∈ I, ∃ W ∈ 𝓝 x, ∀ O ∈ 𝓝 x, ∀ᶠ a in l, ∃ y ∈ O, y ∈ Z a ∧
      (∀ z ∈ W, z ∈ Z a → z = y) ∧ f a y = v x)
    (hcov : ∀ G : Set T, (∀ x ∈ insert x₀ I, G ∈ 𝓝 x) → ∀ᶠ a in l, Z a ⊆ G) :
    ∃ N₀ ∈ 𝓝 x₀, ∀ N ∈ 𝓝 x₀, N ⊆ N₀ → ∀ᶠ a in l, (Z a ∩ N).Finite →
      ∑ᶠ x, f a x = ∑ᶠ x ∈ I, v x + ∑ᶠ x ∈ N, f a x := by
  obtain ⟨V, hV, hVd⟩ := (hI.insert x₀).t2_separation
  choose! W hW hWp using hpers
  refine ⟨V x₀, (hV x₀).2.mem_nhds (hV x₀).1, fun N hN hNV => ?_⟩
  have hO : ∀ x, W x ∩ V x ∈ 𝓝 x ∨ x ∉ I := fun x => by
    by_cases hx : x ∈ I
    · exact Or.inl (inter_mem (hW x hx) ((hV x).2.mem_nhds (hV x).1))
    · exact Or.inr hx
  have hev := hI.eventually_all.2 fun x hx =>
    hWp x hx (W x ∩ V x) ((hO x).resolve_right fun h => h hx)
  have hc := hcov ((⋃ x ∈ I, W x ∩ V x) ∪ N) fun x hx => by
    rcases hx with rfl | hx
    · exact mem_of_superset hN subset_union_right
    · exact mem_of_superset ((hO x).resolve_right fun h => h hx)
        ((subset_biUnion_of_mem (u := fun x => W x ∩ V x) hx).trans subset_union_left)
  filter_upwards [hev, hc] with a ha hca hfin
  choose! ξ hξO hξZ hξu hξv using ha
  have hdis : ∀ x ∈ I, ∀ z ∈ V x, z ∉ N := fun x hx z hz hzN =>
    Set.disjoint_left.1 (hVd (mem_insert_of_mem _ hx) (mem_insert _ _)
      fun h => hx₀ (h ▸ hx)) hz (hNV hzN)
  have hinj : InjOn ξ I := fun x hx y hy hxy => by
    by_contra hne
    exact Set.disjoint_left.1 (hVd (mem_insert_of_mem _ hx) (mem_insert_of_mem _ hy) hne)
      (hξO x hx).2 (hxy ▸ (hξO y hy).2)
  have hsplit : support (f a) ⊆ ξ '' I ∪ Z a ∩ N := fun z hz => by
    have hzZ := hf a hz
    rcases hca hzZ with h | h
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 h
      exact Or.inl ⟨x, hx, (hξu x hx z hzx.1 hzZ).symm⟩
    · exact Or.inr ⟨hzZ, h⟩
  have hd : Disjoint (ξ '' I) (Z a ∩ N) := Set.disjoint_left.2 fun z hz hz' => by
    obtain ⟨x, hx, rfl⟩ := hz
    exact hdis x hx _ (hξO x hx).2 hz'.2
  have h1 : ∑ᶠ x, f a x = ∑ᶠ x ∈ ξ '' I ∪ Z a ∩ N, f a x := by
    rw [finsum_mem_inter_support_eq (f a) (ξ '' I ∪ Z a ∩ N) univ
      (by rw [univ_inter, inter_eq_right.2 hsplit]), finsum_mem_univ]
  have h2 : ∑ᶠ x ∈ Z a ∩ N, f a x = ∑ᶠ x ∈ N, f a x :=
    finsum_mem_inter_support_eq (f a) _ _ (Set.ext fun z =>
      ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hf a h.2, h.1⟩, h.2⟩⟩)
  rw [h1, finsum_mem_union hd (hI.image _) hfin, h2, finsum_mem_image hinj]
  exact congrArg (· + _) (finsum_mem_congr rfl hξv)
