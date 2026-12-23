/-
An increasing union along homeomorphisms that can fix any compact set.
-/
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# An increasing union along homeomorphisms

If each term of an increasing sequence of open sets is homeomorphic to the next by a homeomorphism
that fixes a prescribed compact set, then the union is homeomorphic to the first term.  The
homeomorphisms are made to fix growing exhaustions of all the earlier terms, so their composites
are eventually constant near each point.

## Main results

* `Canon.exists_homeomorph_of_iUnion_isOpen`: such a homeomorphism fixing a given compact set.
* `Canon.nonempty_homeomorph_of_iUnion_isOpen`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X]

/-- If each of an increasing sequence of open sets covering a space is homeomorphic to the next
relative to any compact set, the first is homeomorphic to the space relative to any compact
set. -/
theorem exists_homeomorph_of_iUnion_isOpen {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    (hmono : Monotone U) (hcov : ⋃ n, U n = univ)
    (hstep : ∀ n, ∀ K ⊆ U n, IsCompact K →
      ∃ e : U n ≃ₜ U (n + 1), ∀ x, x.1 ∈ K → (e x).1 = x.1)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U 0) :
    ∃ e : U 0 ≃ₜ X, ∀ x : U 0, (x : X) ∈ K → e x = x := by
  have : ∀ n, LocallyCompactSpace (U n) := fun n => (hU n).locallyCompactSpace
  let E : ∀ n, CompactExhaustion (U n) := fun n => default
  -- the set which the step from `n` must fix
  let fix : ∀ n, (U 0 ≃ₜ U n) → Set X := fun n H =>
    Subtype.val '' (H '' E 0 n) ∪ K ∪ ⋃ j ∈ Finset.range (n + 1), Subtype.val '' E j n
  have hfix : ∀ n H, IsCompact (fix n H) := fun n H =>
    ((((E 0).isCompact n).image H.continuous |>.image continuous_subtype_val).union hK).union
      ((Finset.range (n + 1)).finite_toSet.isCompact_biUnion fun j _ =>
        ((E j).isCompact n).image continuous_subtype_val)
  have hfixU : ∀ n H, fix n H ⊆ U n := fun n H =>
    union_subset (union_subset image_val_subset (hKU.trans (hmono n.zero_le))) (iUnion₂_subset fun j hj =>
      image_val_subset.trans (hmono (Finset.mem_range_succ_iff.1 hj)))
  choose step hstep using fun n (H : U 0 ≃ₜ U n) => hstep n _ (hfixU n H) (hfix n H)
  let G : ∀ n, U 0 ≃ₜ U n := Nat.rec (Homeomorph.refl _) fun n H => H.trans (step n H)
  -- what one step fixes stays
  have hstay : ∀ n x, ((G n x : U n) : X) ∈ fix n (G n) → (G (n + 1) x).1 = (G n x).1 :=
    fun n x hx => hstep n (G n) (G n x) hx
  have hconst : ∀ n m, n ≤ m → ∀ x ∈ E 0 n, (G m x).1 = (G n x).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hm ih =>
      exact fun x hx => (hstay m x (Or.inl (Or.inl (mem_image_of_mem _ (mem_image_of_mem _
        ((E 0).subset hm hx)))))).trans (ih x hx)
  choose N hN using fun x => (E 0).exists_mem_nhds x
  let F : U 0 → X := fun x => (G (N x) x).1
  have hF : ∀ n, EqOn F (fun x => (G n x).1) (E 0 n) := fun n x hx => by
    rcases le_total n (N x) with h | h
    · exact hconst _ _ h x hx
    · exact (hconst _ _ h x (mem_of_mem_nhds (hN x))).symm
  have hloc : ∀ x, F =ᶠ[𝓝 x] fun y => (G (N x) y).1 := fun x =>
    eventuallyEq_of_mem (hN x) (hF _)
  have hemb : ∀ n, IsOpenEmbedding fun x => (G n x).1 := fun n =>
    (hU n).isOpenEmbedding_subtypeVal.comp (G n).isOpenEmbedding
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun x =>
    (hemb (N x)).continuous.continuousAt.congr (hloc x).symm
  have hopen : IsOpenMap F := isOpenMap_iff_nhds_le.2 fun x => by
    rw [map_congr (hloc x)]
    exact (hemb (N x)).isOpenMap.nhds_le x
  have hinj : Function.Injective F := fun x y hxy => by
    rcases le_total (N x) (N y) with h | h
    · exact (hemb (N y)).injective (((hconst _ _ h x (mem_of_mem_nhds (hN x)))).trans hxy)
    · exact (hemb (N x)).injective
        (hxy.trans (hconst _ _ h y (mem_of_mem_nhds (hN y))).symm)
  have hsurj : Function.Surjective F := fun y => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    obtain ⟨n, hn⟩ := (E j).exists_mem ⟨y, hj⟩
    set m := max j n with hm
    obtain ⟨x, hx⟩ := (G m).surjective ⟨y, hmono (le_max_left j n) hj⟩
    have hlater : ∀ k, m ≤ k → (G k x).1 = y := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact congrArg Subtype.val hx
      | succ k hk ih =>
        refine (hstay k x (Or.inr ?_)).trans ih
        rw [ih]
        exact mem_biUnion (Finset.mem_range_succ_iff.2 (le_trans (le_max_left j n) hk))
          ⟨⟨y, hj⟩, (E j).subset (le_trans (le_max_right j n) hk) hn, rfl⟩
    refine ⟨x, ?_⟩
    rw [hF (max m (N x)) ((E 0).subset (le_max_right _ _) (mem_of_mem_nhds (hN x)))]
    exact hlater _ (le_max_left _ _)
  have hfixK : ∀ n (x : U 0), (x : X) ∈ K → (G n x).1 = x := fun n x hx => by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstay n x (Or.inl (Or.inr (ih.symm ▸ hx)))).trans ih
  exact ⟨(Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun x hx => hfixK _ x hx⟩

/-- If each of an increasing sequence of open sets covering a space is homeomorphic to the next
relative to any compact set, the first is homeomorphic to the space. -/
theorem nonempty_homeomorph_of_iUnion_isOpen {U : ℕ → Set X} (hU : ∀ n, IsOpen (U n))
    (hmono : Monotone U) (hcov : ⋃ n, U n = univ)
    (hstep : ∀ n, ∀ K ⊆ U n, IsCompact K →
      ∃ e : U n ≃ₜ U (n + 1), ∀ x, x.1 ∈ K → (e x).1 = x.1) :
    Nonempty (U 0 ≃ₜ X) :=
  (exists_homeomorph_of_iUnion_isOpen hU hmono hcov hstep isCompact_empty (empty_subset _)).elim
    fun e _ => ⟨e⟩

end Canon

end
