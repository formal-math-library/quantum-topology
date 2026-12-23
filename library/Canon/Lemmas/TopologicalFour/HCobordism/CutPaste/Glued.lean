/-
Gluing several manifolds to the disjoint ends of one manifold.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.CutPaste.EndGluing

/-!
# Gluing along several ends

Let `K` be a manifold with disjoint ends `d i` and let each manifold `A i` have an end `e i`, all
parametrised by the manifold `Z`.  A manifold `X` with maps `k` of `K` and `a i` of `A i` is
glued from them when these maps are open embeddings which cover `X` and identify exactly the
points `d i z` and `e i z`.  Such manifolds exist and are unique up to a diffeomorphism that
respects all the maps.

## Main results

* `TopologicalFour.CutPaste.IsGlued`: the relation.
* `TopologicalFour.CutPaste.IsGlued.t2Space`, `IsGlued.compactSpace`, `IsGlued.boundary_eq`.
* `TopologicalFour.CutPaste.IsGlued.exists_diffeomorph`, `exists_isGlued`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.CutPaste

universe u

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {Z : Type*}
  {K : Type u} [TopologicalSpace K] [ChartedSpace H K]
  {ι : Type*} {A : ι → Type u} [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace H (A i)]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X]

variable (I) in
/-- The manifold `X` is glued from `K` and the manifolds `A i` along the ends `d i` and `e i`. -/
structure IsGlued (d : ι → Z → K) (e : ∀ i, Z → A i) (k : K → X) (a : ∀ i, A i → X) : Prop where
  /-- The first manifold is an open submanifold. -/
  isEnd_k : IsEnd I I k
  /-- The other manifolds are open submanifolds. -/
  isEnd_a : ∀ i, IsEnd I I (a i)
  /-- The two images of a point of `Z` agree. -/
  compat : ∀ i z, k (d i z) = a i (e i z)
  /-- Only the ends of the other manifolds meet the first. -/
  meet : ∀ i p, a i p ∈ range k → p ∈ range (e i)
  /-- The other manifolds are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (a i)) (range (a j))
  /-- All the manifolds together cover. -/
  cover : range k ∪ ⋃ i, range (a i) = univ

namespace IsGlued

variable {d : ι → Z → K} {e : ∀ i, Z → A i} {k : K → X} {a : ∀ i, A i → X}
  (h : IsGlued I d e k a)
include h

/-- Which points are glued. -/
theorem eq_iff {s : K} {i : ι} {p : A i} : k s = a i p ↔ ∃ z, d i z = s ∧ e i z = p := by
  refine ⟨fun hsp => ?_, fun ⟨z, hs, hp⟩ => hs ▸ hp ▸ h.compat i z⟩
  obtain ⟨z, rfl⟩ := h.meet i p ⟨s, hsp⟩
  exact ⟨z, h.isEnd_k.injective ((h.compat i z).trans hsp.symm), rfl⟩

/-- Every point comes from one of the manifolds. -/
theorem cases (x : X) : (∃ s, k s = x) ∨ ∃ i p, a i p = x := by
  rcases (h.cover ▸ mem_univ x : x ∈ range k ∪ ⋃ i, range (a i)) with hx | hx
  · exact Or.inl hx
  · obtain ⟨i, p, hp⟩ := mem_iUnion.1 hx
    exact Or.inr ⟨i, p, hp⟩

/-- A closed subset of the first manifold that misses the ends is closed. -/
theorem isClosed_image_k {S : Set K} (hS : IsClosed S) (hd : ∀ i, Disjoint S (range (d i))) :
    IsClosed (k '' S) := by
  rw [← isOpen_compl_iff]
  convert (h.isEnd_k.isOpenEmbedding.isOpenMap _ hS.isOpen_compl).union
    (isOpen_iUnion fun i => (h.isEnd_a i).isLocalDiffeomorph.isOpen_range) using 1
  ext x
  constructor
  · intro hx
    rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · exact Or.inl (mem_image_of_mem k fun hs => hx (mem_image_of_mem k hs))
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self p⟩)
  · rintro (⟨s, hs, rfl⟩ | hx) ⟨s', hs', hss'⟩
    · exact hs (h.isEnd_k.injective hss' ▸ hs')
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, -⟩ := h.eq_iff.1 hss'
      exact disjoint_left.1 (hd i) hs' ⟨z, hz⟩

/-- The glued manifold is Hausdorff if the far parts of the ends are closed in `K` and their
near parts are closed in the manifolds `A i`. -/
theorem t2Space [T2Space K] [∀ i, T2Space (A i)] {C D : Set Z} (hCD : C ∪ D = univ)
    (hC : ∀ i, IsClosed (d i '' C)) (hD : ∀ i, IsClosed (e i '' D)) : T2Space X := by
  have hkk : ∀ s s' : K, k s ≠ k s' → ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧ k s ∈ u ∧ k s' ∈ v ∧
      Disjoint u v := fun s s' hne => by
    obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ := t2_separation (ne_of_apply_ne k hne)
    exact ⟨k '' u, k '' v, h.isEnd_k.isOpenEmbedding.isOpenMap u hu,
      h.isEnd_k.isOpenEmbedding.isOpenMap v hv, mem_image_of_mem k hsu, mem_image_of_mem k hsv,
      (disjoint_image_iff h.isEnd_k.injective).2 huv⟩
  have hka : ∀ (s : K) (i : ι) (p : A i), k s ≠ a i p → ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧
      k s ∈ u ∧ a i p ∈ v ∧ Disjoint u v := fun s i p hne => by
    by_cases hp : p ∈ range (e i)
    · obtain ⟨z, rfl⟩ := hp
      rw [← h.compat] at hne ⊢
      exact hkk _ _ hne
    by_cases hs : s ∈ range (d i)
    · obtain ⟨z, rfl⟩ := hs
      rw [h.compat] at hne ⊢
      obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ := t2_separation (ne_of_apply_ne (a i) hne)
      exact ⟨a i '' u, a i '' v, (h.isEnd_a i).isOpenEmbedding.isOpenMap u hu,
        (h.isEnd_a i).isOpenEmbedding.isOpenMap v hv, mem_image_of_mem _ hsu,
        mem_image_of_mem _ hsv, (disjoint_image_iff (h.isEnd_a i).injective).2 huv⟩
    refine ⟨k '' (d i '' C)ᶜ, a i '' (e i '' D)ᶜ,
      h.isEnd_k.isOpenEmbedding.isOpenMap _ (hC i).isOpen_compl,
      (h.isEnd_a i).isOpenEmbedding.isOpenMap _ (hD i).isOpen_compl,
      mem_image_of_mem k fun hm => hs (image_subset_range _ _ hm),
      mem_image_of_mem _ fun hm => hp (image_subset_range _ _ hm), disjoint_left.2 ?_⟩
    rintro _ ⟨s', hs', rfl⟩ ⟨p', hp', hsp⟩
    obtain ⟨z, rfl, rfl⟩ := h.eq_iff.1 hsp.symm
    rcases (hCD ▸ mem_univ z : z ∈ C ∪ D) with hz | hz
    · exact hs' (mem_image_of_mem _ hz)
    · exact hp' (mem_image_of_mem _ hz)
  refine ⟨fun x y hxy => ?_⟩
  rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩ <;> rcases h.cases y with ⟨s', rfl⟩ | ⟨j, q, rfl⟩
  · exact hkk s s' hxy
  · exact hka s j q hxy
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := hka s' i p hxy.symm
    exact ⟨v, u, hv, hu, hyv, hxu, huv.symm⟩
  · by_cases hij : i = j
    · subst hij
      obtain ⟨u, v, hu, hv, hsu, hsv, huv⟩ := t2_separation (ne_of_apply_ne (a i) hxy)
      exact ⟨a i '' u, a i '' v, (h.isEnd_a i).isOpenEmbedding.isOpenMap u hu,
        (h.isEnd_a i).isOpenEmbedding.isOpenMap v hv, mem_image_of_mem _ hsu,
        mem_image_of_mem _ hsv, (disjoint_image_iff (h.isEnd_a i).injective).2 huv⟩
    · exact ⟨range (a i), range (a j), (h.isEnd_a i).isLocalDiffeomorph.isOpen_range,
        (h.isEnd_a j).isLocalDiffeomorph.isOpen_range, mem_range_self p, mem_range_self q,
        h.pairwise_disjoint hij⟩

/-- The glued manifold is compact if the manifolds, their ends cut short, are compact. -/
theorem compactSpace [Finite ι] {C D : Set Z} (hCD : C ∪ D = univ)
    (hK : IsCompact ((⋃ i, range (d i))ᶜ ∪ ⋃ i, d i '' D))
    (hA : ∀ i, IsCompact ((range (e i))ᶜ ∪ e i '' C)) : CompactSpace X := by
  refine ⟨?_⟩
  convert (hK.image h.isEnd_k.isLocalDiffeomorph.contMDiff.continuous).union (isCompact_iUnion
    fun i => (hA i).image (h.isEnd_a i).isLocalDiffeomorph.contMDiff.continuous) using 1
  refine (eq_univ_of_forall fun x => ?_).symm
  have hend : ∀ i z, a i (e i z) ∈ k '' ((⋃ i, range (d i))ᶜ ∪ ⋃ i, d i '' D) ∪
      ⋃ i, a i '' ((range (e i))ᶜ ∪ e i '' C) := fun i z => by
    rcases (hCD ▸ mem_univ z : z ∈ C ∪ D) with hz | hz
    · exact Or.inr (mem_iUnion.2 ⟨i, e i z, Or.inr (mem_image_of_mem _ hz), rfl⟩)
    · exact Or.inl ⟨d i z, Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩), h.compat i z⟩
  rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
  · by_cases hs : s ∈ ⋃ i, range (d i)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hs
      rw [h.compat]
      exact hend i z
    · exact Or.inl ⟨s, Or.inl hs, rfl⟩
  · by_cases hp : p ∈ range (e i)
    · obtain ⟨z, rfl⟩ := hp
      exact hend i z
    · exact Or.inr (mem_iUnion.2 ⟨i, p, Or.inl hp, rfl⟩)

/-- The boundary of the glued manifold is made of the boundaries of the pieces. -/
theorem boundary_eq :
    I.boundary X = k '' I.boundary K ∪ ⋃ i, a i '' I.boundary (A i) := by
  ext x
  constructor
  · intro hx
    rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · exact Or.inl ⟨s, ((h.isEnd_k.isLocalDiffeomorph s).isBoundaryPoint_iff (by simp)).2 hx, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, p,
        (((h.isEnd_a i).isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).2 hx, rfl⟩)
  · rintro (⟨s, hs, rfl⟩ | hx)
    · exact ((h.isEnd_k.isLocalDiffeomorph s).isBoundaryPoint_iff (by simp)).1 hs
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact (((h.isEnd_a i).isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).1 hp

open Classical in
/-- The map out of a glued manifold given by compatible maps of the pieces. -/
theorem exists_desc {W : Type*} {k' : K → W} {a' : ∀ i, A i → W}
    (hc : ∀ i z, k' (d i z) = a' i (e i z)) :
    ∃ Φ : X → W, (∀ s, Φ (k s) = k' s) ∧ ∀ i p, Φ (a i p) = a' i p := by
  have hx : ∀ x : X, ∃ w, (∀ s, k s = x → k' s = w) ∧ ∀ i p, a i p = x → a' i p = w := by
    intro x
    rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · refine ⟨k' s, fun s' hs => by rw [h.isEnd_k.injective hs], fun i p hp => ?_⟩
      obtain ⟨z, rfl, rfl⟩ := h.eq_iff.1 hp.symm
      exact (hc i z).symm
    · refine ⟨a' i p, fun s hs => ?_, fun j q hq => ?_⟩
      · obtain ⟨z, rfl, rfl⟩ := h.eq_iff.1 hs
        exact hc i z
      · by_cases hij : i = j
        · subst hij
          rw [(h.isEnd_a i).injective hq]
        · exact absurd ⟨q, hq⟩ (disjoint_left.1 (h.pairwise_disjoint hij) (mem_range_self p))
  choose Φ hk ha using hx
  exact ⟨Φ, fun s => (hk _ s rfl).symm, fun i p => (ha _ i p rfl).symm⟩

/-- Two manifolds glued from the same data are diffeomorphic over the pieces. -/
theorem exists_diffeomorph {X' : Type u} [TopologicalSpace X'] [ChartedSpace H X']
    [IsManifold I ∞ X] [IsManifold I ∞ X'] {k' : K → X'} {a' : ∀ i, A i → X'}
    (h' : IsGlued I d e k' a') :
    ∃ Φ : X ≃ₘ^∞⟮I, I⟯ X', (∀ s, Φ (k s) = k' s) ∧ ∀ i p, Φ (a i p) = a' i p := by
  obtain ⟨F, hFk, hFa⟩ := h.exists_desc h'.compat
  obtain ⟨G, hGk, hGa⟩ := h'.exists_desc h.compat
  have hGF : ∀ x, G (F x) = x := fun x => by
    rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · rw [hFk, hGk]
    · rw [hFa, hGa]
  have hFG : ∀ x, F (G x) = x := fun x => by
    rcases h'.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · rw [hGk, hFk]
    · rw [hGa, hFa]
  have aux : ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y] {g : Y → X} {g' : Y → X'}
      (y : Y), IsEnd I I g → IsEnd I I g' → (∀ z, F (g z) = g' z) →
      ContMDiffAt I I ∞ F (g y) := fun {Y} _ _ {g g'} y hg hg' hFg => by
    have hy := hg.isLocalDiffeomorph y
    refine ((hg'.isLocalDiffeomorph.contMDiff _).comp (g y)
      hy.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hy.localInverse_open_source.mem_nhds hy.localInverse_mem_source] with x hx
    rw [Function.comp_apply, ← hFg, hy.localInverse_right_inv hx]
  have aux' : ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y] {g : Y → X} {g' : Y → X'}
      (y : Y), IsEnd I I g → IsEnd I I g' → (∀ z, G (g' z) = g z) →
      ContMDiffAt I I ∞ G (g' y) := fun {Y} _ _ {g g'} y hg hg' hGg => by
    have hy := hg'.isLocalDiffeomorph y
    refine ((hg.isLocalDiffeomorph.contMDiff _).comp (g' y)
      hy.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hy.localInverse_open_source.mem_nhds hy.localInverse_mem_source] with x hx
    rw [Function.comp_apply, ← hGg, hy.localInverse_right_inv hx]
  refine ⟨⟨⟨F, G, hGF, hFG⟩, fun x => ?_, fun x => ?_⟩, hFk, hFa⟩
  · rcases h.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · exact aux s h.isEnd_k h'.isEnd_k hFk
    · exact aux p (h.isEnd_a i) (h'.isEnd_a i) (hFa i)
  · rcases h'.cases x with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
    · exact aux' s h.isEnd_k h'.isEnd_k hGk
    · exact aux' p (h.isEnd_a i) (h'.isEnd_a i) (hGa i)

end IsGlued

/-- Manifolds with ends can be glued to the disjoint ends of a manifold. -/
theorem exists_isGlued {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
    [Nonempty Z] [IsManifold I ∞ K] :
    ∀ {n : ℕ} (A : Fin n → Type u) [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace H (A i)]
      [∀ i, IsManifold I ∞ (A i)] {d : Fin n → Z → K} {e : ∀ i, Z → A i},
      (∀ i, IsEnd J I (d i)) → (∀ i, IsEnd J I (e i)) →
      (Pairwise fun i j => Disjoint (range (d i)) (range (d j))) →
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace H X) (_ : IsManifold I ∞ X)
        (k : K → X) (a : ∀ i, A i → X), IsGlued I d e k a := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ d e _ _ _
    exact ⟨K, inferInstance, inferInstance, inferInstance, id, fun i => i.elim0, ⟨injective_id, fun x =>
      (Diffeomorph.refl I K ∞).isLocalDiffeomorph x⟩, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    intro A _ _ _ d e hd he hdis
    obtain ⟨X₀, _, _, _, k₀, a₀, h₀⟩ := ih (fun i => A i.castSucc)
      (d := fun i => d i.castSucc) (e := fun i => e i.castSucc) (fun i => hd _) (fun i => he _)
      fun i j hij => hdis fun h => hij (Fin.castSucc_injective _ h)
    have hkd : IsEnd J I (k₀ ∘ d (Fin.last n)) :=
      ⟨h₀.isEnd_k.injective.comp (hd _).injective, fun z =>
        ((hd _).isLocalDiffeomorph z).comp _ _ (h₀.isEnd_k.isLocalDiffeomorph _)⟩
    let D := endGluing hkd (he (Fin.last n))
    have hD := isSmooth_endGluing hkd (he (Fin.last n))
    have := Manifold.OpenGluing.isManifold hD
    have hinl : IsEnd I I D.inl :=
      ⟨D.inl_injective, fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD x⟩
    have hinr : IsEnd I I D.inr :=
      ⟨D.inr_injective, fun x => Manifold.OpenGluing.isLocalDiffeomorphAt_inr hD x⟩
    refine ⟨D.Space, inferInstance, inferInstance, inferInstance, D.inl ∘ k₀,
      Fin.lastCases D.inr fun i => D.inl ∘ a₀ i, ?_⟩
    refine ⟨⟨D.inl_injective.comp h₀.isEnd_k.injective, fun x =>
      (h₀.isEnd_k.isLocalDiffeomorph x).comp _ _ (hinl.isLocalDiffeomorph _)⟩, ?_, ?_, ?_, ?_,
      ?_⟩
    · refine Fin.lastCases ?_ fun i => ?_
      · simpa only [Fin.lastCases_last] using hinr
      · simp only [Fin.lastCases_castSucc]
        exact ⟨D.inl_injective.comp (h₀.isEnd_a i).injective, fun x =>
          ((h₀.isEnd_a i).isLocalDiffeomorph x).comp _ _ (hinl.isLocalDiffeomorph _)⟩
    · refine Fin.lastCases ?_ fun i => ?_
      · intro z
        simp only [Fin.lastCases_last, comp_apply]
        exact inl_endGluing_eq_inr hkd (he _) z
      · intro z
        simp only [Fin.lastCases_castSucc, comp_apply]
        exact congrArg D.inl (h₀.compat i z)
    · refine Fin.lastCases ?_ fun i => ?_
      · intro p
        simp only [Fin.lastCases_last]
        rintro ⟨s, hs⟩
        obtain ⟨hU, rfl⟩ := D.inl_eq_inr_iff.1 hs
        exact mem_range_self _
      · intro p
        simp only [Fin.lastCases_castSucc, comp_apply]
        rintro ⟨s, hs⟩
        exact h₀.meet i p ⟨s, D.inl_injective hs⟩
    · have hlast : ∀ i : Fin n, Disjoint (range (D.inl ∘ a₀ i)) (range D.inr) := fun i => by
        refine disjoint_left.2 ?_
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        obtain ⟨⟨z, hz⟩, -⟩ := D.inl_eq_inr_iff.1 hq.symm
        obtain ⟨z', hz', -⟩ := h₀.eq_iff.1 (show k₀ (d (Fin.last n) z) = a₀ i p from hz)
        exact disjoint_left.1 (hdis (Fin.castSucc_lt_last i).ne) ⟨z', hz'⟩ (mem_range_self z)
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using (hlast j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hlast i
        | cast j =>
          simp only [Fin.lastCases_castSucc, range_comp]
          exact (disjoint_image_iff D.inl_injective).2
            (h₀.pairwise_disjoint fun h => hij (congrArg Fin.castSucc h))
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨y | y, rfl⟩ := D.surjective_proj x
      · rcases h₀.cases y with ⟨s, rfl⟩ | ⟨i, p, rfl⟩
        · exact Or.inl ⟨s, rfl⟩
        · exact Or.inr (mem_iUnion.2 ⟨i.castSucc, by simp only [Fin.lastCases_castSucc]; exact ⟨p, rfl⟩⟩)
      · exact Or.inr (mem_iUnion.2 ⟨Fin.last n, by simp only [Fin.lastCases_last]; exact ⟨y, rfl⟩⟩)

end TopologicalFour.CutPaste

end
