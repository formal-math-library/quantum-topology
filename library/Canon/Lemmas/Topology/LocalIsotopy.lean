/-
A local property of homeomorphisms is reached by isotopies with small supports.
-/
import Canon.Lemmas.Topology.SupportedIsotopy

/-!
# Isotopies to homeomorphisms with a local property

Let a property of maps at the points of a space be local, as being a local diffeomorphism is, and
let every homeomorphism with the property on a closed set get it on a compact set as well, by an
isotopy with compact support near the compact set.  Then every homeomorphism of a locally compact,
second countable space is isotopic to one which has the property everywhere.  The compact shells of
an exhaustion are treated in three steps, the shells of one step having disjoint neighbourhoods.

## Main definition

* `DecompositionSpace.HasSteps`: the property can be reached on compact sets.

## Main results

* `DecompositionSpace.exists_shells`: the shells.
* `DecompositionSpace.HasSteps.exists_isotopy_forall`: the isotopy.
-/

open Set Function Filter Topology

namespace DecompositionSpace

open Manifold3.SmoothUniqueness

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]

/-- A locally compact, second countable space is covered by compact shells with open neighbourhoods
that form a locally finite family and are disjoint when they are three steps apart. -/
theorem exists_shells [LocallyCompactSpace M] [SecondCountableTopology M] :
    ∃ R U : ℕ → Set M, (∀ n, IsCompact (R n)) ∧ (∀ n, IsOpen (U n)) ∧ (∀ n, R n ⊆ U n) ∧
      (∀ x, ∃ n, x ∈ R n) ∧ LocallyFinite U ∧ ∀ n m, n + 3 ≤ m → Disjoint (U n) (U m) := by
  set K := CompactExhaustion.choice M
  set L := K.shiftr
  refine ⟨fun n => L (n + 1) \ interior (L n), fun n => interior (L (n + 2)) \ L (n - 1),
    fun n => (L.isCompact _).diff isOpen_interior,
    fun n => isOpen_interior.sdiff (L.isCompact _).isClosed, fun n x hx =>
      ⟨L.subset_interior_succ _ hx.1, fun h => ?_⟩, fun x => ⟨K.find x,
      (K.mem_sdiff_shiftr_find x).1, fun h => (K.mem_sdiff_shiftr_find x).2 (interior_subset h)⟩,
    fun x => ?_, fun n m h => disjoint_left.2 fun x hx hx' =>
      hx'.2 (L.subset (show n + 2 ≤ m - 1 by omega) (interior_subset hx.1))⟩
  · rcases n with _ | n
    · exact h
    · exact hx.2 (L.subset_interior_succ _ h)
  · obtain ⟨k, hk⟩ := L.exists_mem x
    refine ⟨interior (L (k + 1)), isOpen_interior.mem_nhds (L.subset_interior_succ _ hk),
      (finite_Iic (k + 1)).subset fun n ⟨y, hyU, hy⟩ => ?_⟩
    by_contra h
    exact hyU.2 (L.subset (show k + 1 ≤ n - 1 by simp only [mem_Iic] at h; omega)
      (interior_subset hy))

/-- A homeomorphism with the property on a closed set can be given it on a compact set as well, by
an isotopy with compact support near the compact set, the end of which fixes the set `A`. -/
def HasSteps (reg : (M → N) → M → Prop) (A : Set M) : Prop :=
  ∀ (G : M ≃ₜ N) (P R U : Set M), A ⊆ P → IsClosed P → (∀ x ∈ P, reg G x) → IsCompact R →
    IsOpen U → R ⊆ U → ∃ (C : Set M) (Φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧
      EqOn (Φ.slice 1) id A ∧ ∀ x ∈ P ∪ R, reg ((Φ.slice 1).trans G) x

variable {reg : (M → N) → M → Prop} {A : Set M}

/-- One isotopy treats all the members of a locally finite family of compact sets with pairwise
disjoint open neighbourhoods. -/
theorem HasSteps.exists_isotopy_family (h : HasSteps reg A)
    (hreg : ∀ ⦃f g x⦄, f =ᶠ[𝓝 x] g → reg g x → reg f x) {κ : Type*} (G : M ≃ₜ N) {P : Set M}
    (hAP : A ⊆ P) (hP : IsClosed P) (hPr : ∀ x ∈ P, reg G x) {R U : κ → Set M}
    (hR : ∀ i, IsCompact (R i)) (hU : ∀ i, IsOpen (U i)) (hRU : ∀ i, R i ⊆ U i)
    (hfin : LocallyFinite U) (hd : Pairwise (Disjoint on U)) :
    ∃ Φ : SupportedIsotopy M univ, EqOn (Φ.slice 1) id A ∧
      ∀ x ∈ P ∪ ⋃ i, R i, reg ((Φ.slice 1).trans G) x := by
  choose C T hC hCU hTA hTr using fun i => h G P (R i) (U i) hAP hP hPr (hR i) (hU i) (hRU i)
  have hCcl : ∀ i, IsClosed (C i) := fun i => (hC i).isClosed
  obtain ⟨Φ, hΦ⟩ := exists_supportedIsotopy_iUnion hCcl (hfin.subset hCU)
    (fun i j hij => (hd hij).mono (hCU i) (hCU j)) T
  have hΦ' : ∀ x, (∀ i, x ∉ C i) → Φ.slice 1 x = x := fun x hx =>
    Φ.slice_of_notMem 1 fun h => let ⟨i, hi⟩ := mem_iUnion.1 h; hx i hi
  -- near a point off the other supports the glued map is the member
  have hnear : ∀ i x, (∀ j, j ≠ i → x ∉ C j) → reg (((T i).slice 1).trans G) x →
      reg ((Φ.slice 1).trans G) x := fun i x hx hx' => by
    refine hreg ?_ hx'
    filter_upwards [(hfin.subset hCU).iInter_compl_mem_nhds hCcl x] with y hy
    exact congrArg G (hΦ 1 i y fun j hj => mem_iInter₂.1 hy j (hx j hj))
  have hsep : ∀ {i x}, x ∈ U i → ∀ j, j ≠ i → x ∉ C j := fun hx j hj hxC =>
    disjoint_left.1 (hd hj) (hCU j hxC) hx
  refine ⟨supportedIsotopyMono Φ (subset_univ _), fun x hx => ?_, fun x hx => ?_⟩
  · change Φ.slice 1 x = x
    by_cases h : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := h
      rw [hΦ 1 i x (hsep (hCU i hi))]
      exact hTA i hx
    · exact hΦ' x fun i hi => h ⟨i, hi⟩
  · change reg ((Φ.slice 1).trans G) x
    rcases hx with hx | hx
    · by_cases h : ∃ i, x ∈ C i
      · obtain ⟨i, hi⟩ := h
        exact hnear i x (hsep (hCU i hi)) (hTr i x (.inl hx))
      · refine hreg ?_ (hPr x hx)
        filter_upwards [(hfin.subset hCU).iInter_compl_mem_nhds hCcl x] with y hy
        exact congrArg G (hΦ' y fun j => mem_iInter₂.1 hy j fun hj => h ⟨j, hj⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hnear i x (hsep (hRU i hi)) (hTr i x (.inr hi))

/-- **A local property is reached by an isotopy.**  If the steps exist, a homeomorphism with the
property on the closed set `A` is isotopic to one with the property everywhere that agrees with it
on `A`. -/
theorem HasSteps.exists_isotopy_forall [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : HasSteps reg A) (hreg : ∀ ⦃f g x⦄, f =ᶠ[𝓝 x] g → reg g x → reg f x) (F : M ≃ₜ N)
    (hA : IsClosed A) (hAr : ∀ x ∈ A, reg F x) :
    ∃ Φ : SupportedIsotopy M univ, EqOn (Φ.slice 1) id A ∧ ∀ x, reg ((Φ.slice 1).trans F) x := by
  obtain ⟨R, U, hR, hU, hRU, hcov, hfin, hdis⟩ := exists_shells (M := M)
  -- one class of shells at a time
  have key : ∀ c, c ≤ 3 → ∃ Φ : SupportedIsotopy M univ, EqOn (Φ.slice 1) id A ∧
      ∀ x ∈ A ∪ ⋃ n ∈ {n | n % 3 < c}, R n, reg ((Φ.slice 1).trans F) x := by
    intro c
    induction c with
    | zero =>
      refine fun _ => ⟨.refl, fun _ _ => rfl, ?_⟩
      simpa [show ((SupportedIsotopy.refl.slice 1).trans F : M → N) = F from rfl] using hAr
    | succ c ih =>
      intro hc
      obtain ⟨Φ, hΦA, hΦ⟩ := ih (by omega)
      have hQ : IsClosed (A ∪ ⋃ n ∈ {n | n % 3 < c}, R n) := by
        refine hA.union ?_
        rw [biUnion_eq_iUnion]
        exact ((hfin.subset hRU).comp_injective Subtype.val_injective).isClosed_iUnion
          fun n => (hR n).isClosed
      obtain ⟨Ψ, hΨA, hΨ⟩ := h.exists_isotopy_family hreg ((Φ.slice 1).trans F)
        subset_union_left hQ hΦ (R := fun j => R (3 * j + c)) (U := fun j => U (3 * j + c))
        (fun j => hR _) (fun j => hU _) (fun j => hRU _)
        (hfin.comp_injective (g := fun j => 3 * j + c) fun a b (hab : 3 * a + c = 3 * b + c) => by
          omega)
        fun a b hab => by
          rcases lt_or_gt_of_ne hab with h | h
          · exact hdis _ _ (by omega)
          · exact (hdis _ _ (by omega)).symm
      have hs : (Ψ.trans Φ).slice 1 = (Ψ.slice 1).trans (Φ.slice 1) :=
        Homeomorph.ext fun x => Ψ.trans_slice Φ 1 x
      refine ⟨Ψ.trans Φ, fun x hx => ?_, fun x hx => ?_⟩
      · rw [hs, Homeomorph.trans_apply, hΨA hx]
        exact hΦA hx
      · rw [hs]
        refine hΨ x ?_
        rcases hx with hx | hx
        · exact .inl (.inl hx)
        · obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
          rcases Nat.lt_succ_iff_lt_or_eq.1 (show n % 3 < c + 1 from hn) with hn' | hn'
          · exact .inl (.inr (mem_iUnion₂.2 ⟨n, hn', hxn⟩))
          · exact .inr (mem_iUnion.2 ⟨n / 3, by rwa [show 3 * (n / 3) + c = n by omega]⟩)
  obtain ⟨Φ, hΦA, hΦ⟩ := key 3 le_rfl
  refine ⟨Φ, hΦA, fun x => ?_⟩
  obtain ⟨n, hn⟩ := hcov x
  exact hΦ x (.inr (mem_iUnion₂.2 ⟨n, show n % 3 < 3 by omega, hn⟩))

end DecompositionSpace
