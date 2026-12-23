/-
Excision along a bicollared side.
-/
import Canon.Lemmas.SingularHomology.PairExcision

/-!
# Excision along a bicollared side

Let the frontier `F` of a closed set `A` have a bicollar `u : S × ℝ → X` with the nonpositive
heights in `A`.  The complementary piece `C = closure Aᶜ` is a deformation retract of its union
`W` with the heights `> -1`, and `F` one of `W ∩ A`, so by excision of `Aᶜ` the inclusion
induces isomorphisms `H_k(A, F) ≅ H_k(X, C)`.

## Main results

* `AlgebraicTopology.closure_compl_eq_of_inter_eq_frontier`: the complementary piece.
* `AlgebraicTopology.quasiIso_inclusion_of_deformation`: a deformation retraction of a subset
  onto a smaller one.
* `AlgebraicTopology.relativeHomology.isIso_map_frontier_of_bicollar`: the isomorphism
  `H_k(A, F) ≅ H_k(X, C)`.
* `AlgebraicTopology.relativeHomology.isIso_map_of_bicollar`: the same for named sets.
-/

open CategoryTheory Set Topology
open scoped unitInterval

namespace AlgebraicTopology

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- A subset which deforms onto a smaller one, whose points stay fixed, has the same singular
homology. -/
theorem quasiIso_inclusion_of_deformation {B B' : Set X}
    (hm : MapsTo (ContinuousMap.id X) B B') (G : X × ℝ → X)
    (hG : ContinuousOn G (B' ×ˢ univ)) (h1 : ∀ x ∈ B', G (x, 1) = x)
    (h0 : ∀ x ∈ B', G (x, 0) ∈ B) (hmem : ∀ x ∈ B', ∀ s ∈ Icc (0 : ℝ) 1, G (x, s) ∈ B')
    (hfix : ∀ x ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, G (x, s) = x) :
    QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hm)) := by
  let incl : C(B, B') := restrictPair (ContinuousMap.id X) hm
  have hG0 : Continuous fun x : B' => G (x, 0) :=
    hG.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun x => ⟨x.2, trivial⟩
  let r : C(B', B) := ⟨fun x => ⟨G (x, 0), h0 x x.2⟩, hG0.subtype_mk _⟩
  have hHc : Continuous fun p : I × B' => G (p.2, (p.1 : ℝ)) :=
    hG.comp_continuous ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)) fun p => ⟨p.2.2, trivial⟩
  let H : ContinuousMap.Homotopy (incl.comp r) (ContinuousMap.id B') :=
    { toFun := fun p => ⟨G (p.2, (p.1 : ℝ)), hmem _ p.2.2 _ p.1.2⟩
      continuous_toFun := hHc.subtype_mk _
      map_zero_left := fun x => Subtype.ext rfl
      map_one_left := fun x => Subtype.ext (h1 x x.2) }
  have hr : r.comp incl = ContinuousMap.id B :=
    ContinuousMap.ext fun x => Subtype.ext (hfix x x.2 0 ⟨le_rfl, zero_le_one⟩)
  exact quasiIso_singularChainMap_of_homotopyEquiv R _
    { toFun := incl
      invFun := r
      left_inv := hr ▸ ContinuousMap.Homotopic.refl _
      right_inv := ⟨H⟩ } fun _ => rfl

/-- The closure of the complement of one of two pieces which cover, meeting in its frontier, is
the other piece if that is closed. -/
theorem closure_compl_eq_of_inter_eq_frontier {A B : Set X} (hu : A ∪ B = univ)
    (hi : A ∩ B = frontier A) (hB : IsClosed B) : closure Aᶜ = B := by
  refine (closure_minimal (fun x hx => ((hu.symm ▸ mem_univ x : x ∈ A ∪ B)).resolve_left hx)
    hB).antisymm fun x hx => ?_
  by_cases hA : x ∈ A
  · have h : x ∈ frontier A := hi ▸ ⟨hA, hx⟩
    rw [← frontier_compl] at h
    exact frontier_subset_closure h
  · exact subset_closure hA

variable {S : Type} [TopologicalSpace S] {A : Set X}

/-- **Excision along a bicollared side.**  If the frontier `F` of the closed set `A` is the middle
of a bicollar which meets `A` in the nonpositive heights, the inclusion induces isomorphisms
`H_k(A, F; R) ≅ H_k(X, closure Aᶜ; R)`. -/
theorem relativeHomology.isIso_map_frontier_of_bicollar (hA : IsClosed A) (u : S × ℝ → X)
    (hu : IsOpenEmbedding u) (hside : ∀ p t, u (p, t) ∈ A ↔ t ≤ 0)
    (hfr : frontier A = range fun p => u (p, 0))
    (h : frontier A ⊆ A) (hm : MapsTo (ContinuousMap.id X) (frontier A) (closure Aᶜ)) (k : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id X) h (subset_univ (closure Aᶜ))
      (mapsTo_univ _ A) hm k) := by
  classical
  set C := closure Aᶜ with hC
  -- clamping the negative heights
  let G : X × ℝ → X := fun q =>
    Function.extend u (fun z => u (z.1, max z.2 0 + q.2 * min z.2 0)) id q.1
  have hGu : ∀ p t s, G (u (p, t), s) = u (p, max t 0 + s * min t 0) := fun p t s =>
    hu.injective.extend_apply _ _ (p, t)
  have hneg : ∀ p t, u (p, t) ∈ C → 0 ≤ t := fun p t hC' => by
    by_contra! ht
    have hin : u (p, t) ∈ interior A := by
      refine interior_maximal (show u '' {z | z.2 < 0} ⊆ A from ?_)
        (hu.isOpenMap _ (isOpen_lt continuous_snd continuous_const)) ⟨(p, t), ht, rfl⟩
      rintro _ ⟨⟨q, s⟩, hs, rfl⟩
      exact (hside q s).2 (le_of_lt hs)
    rw [hC, closure_compl] at hC'
    exact hC' hin
  have hGC : ∀ x ∈ C, ∀ s, G (x, s) = x := by
    intro x hx s
    by_cases hr : ∃ z, u z = x
    · obtain ⟨⟨p, t⟩, rfl⟩ := hr
      rw [hGu, max_eq_left (hneg p t hx), min_eq_right (hneg p t hx), mul_zero, add_zero]
    · exact Function.extend_apply' _ _ _ hr
  set V := u '' {z | -1 < z.2} with hV
  have hVo : IsOpen V := hu.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  set W := Aᶜ ∪ V with hW
  have hWo : IsOpen W := hA.isOpen_compl.union hVo
  have hF : A ∩ C = frontier A := by
    rw [frontier_eq_closure_inter_closure, hA.closure_eq]
  have hCW : C ⊆ W := by
    intro x hx
    by_cases hxA : x ∈ A
    · have : x ∈ frontier A := hF ▸ ⟨hxA, hx⟩
      rw [hfr] at this
      obtain ⟨p, rfl⟩ := this
      exact Or.inr ⟨(p, 0), show (-1 : ℝ) < 0 by norm_num, rfl⟩
    · exact Or.inl hxA
  have hGc : ContinuousOn G (W ×ˢ univ) := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    rcases hq.1 with hq' | ⟨⟨p, t⟩, -, hpt⟩
    · refine continuous_fst.continuousAt.congr (Filter.eventuallyEq_of_mem
        ((hA.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hq', trivial⟩) fun y hy =>
          (hGC y.1 (subset_closure hy.1) y.2).symm)
    · have he : IsOpenEmbedding (Prod.map u id : (S × ℝ) × ℝ → X × ℝ) :=
        hu.prodMap IsOpenEmbedding.id
      have heq : G ∘ Prod.map u id =
          fun z : (S × ℝ) × ℝ => u (z.1.1, max z.1.2 0 + z.2 * min z.1.2 0) := funext fun z =>
        hGu z.1.1 z.1.2 z.2
      have hc : Continuous (G ∘ Prod.map u id) := heq ▸ hu.continuous.comp (by fun_prop)
      have hqe : q = Prod.map u id ((p, t), q.2) := Prod.ext hpt.symm rfl
      rw [hqe]
      exact he.continuousAt_iff.1 hc.continuousAt
  have hG1 : ∀ x, G (x, 1) = x := by
    intro x
    by_cases hr : ∃ z, u z = x
    · obtain ⟨⟨p, t⟩, rfl⟩ := hr
      rw [hGu, one_mul, max_add_min, add_zero]
    · exact Function.extend_apply' _ _ _ hr
  have hG0 : ∀ x ∈ W, G (x, 0) ∈ C := by
    rintro x (hx | ⟨⟨p, t⟩, -, rfl⟩)
    · rw [hGC x (subset_closure hx)]
      exact subset_closure hx
    · rw [hGu, zero_mul, add_zero]
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht]
        exact hm (hfr ▸ mem_range_self p)
      · rw [max_eq_left ht]
        rcases ht.eq_or_lt with rfl | ht'
        · exact hm (hfr ▸ mem_range_self p)
        · exact subset_closure fun hA' => ((hside p t).1 hA').not_gt ht'
  have hGW : ∀ x ∈ W, ∀ s ∈ Icc (0 : ℝ) 1, G (x, s) ∈ W := by
    rintro x (hx | ⟨⟨p, t⟩, ht, rfl⟩) s hs
    · exact Or.inl (by rw [hGC x (subset_closure hx)]; exact hx)
    · refine Or.inr ⟨(p, max t 0 + s * min t 0), ?_, (hGu p t s).symm⟩
      show (-1 : ℝ) < max t 0 + s * min t 0
      rcases le_total t 0 with h' | h'
      · rw [max_eq_right h', min_eq_left h']
        have : (-1 : ℝ) < t := ht
        nlinarith [hs.1, hs.2]
      · rw [max_eq_left h', min_eq_right h']
        linarith
  -- the two deformations
  have hmC : MapsTo (ContinuousMap.id X) C W := fun _ hx => hCW hx
  have hq₁ := quasiIso_inclusion_of_deformation R hmC G hGc (fun x _ => hG1 x) hG0 hGW
    fun x hx s _ => hGC x hx s
  have hsub : W ∩ A ⊆ A := inter_subset_right
  have hmF : MapsTo (ContinuousMap.id X) (frontier A) (W ∩ A) := fun x hx =>
    ⟨hCW (hm hx), h hx⟩
  have hWA : ∀ x ∈ W ∩ A, ∃ p t, -1 < t ∧ t ≤ 0 ∧ u (p, t) = x := by
    rintro x ⟨hx | ⟨⟨p, t⟩, ht, rfl⟩, hxA⟩
    · exact absurd hxA hx
    · exact ⟨p, t, ht, (hside p t).1 hxA, rfl⟩
  have hq₂ := quasiIso_inclusion_of_deformation R hmF G
    (hGc.mono (prod_mono inter_subset_left subset_rfl)) (fun x _ => hG1 x)
    (fun x hx => by
      obtain ⟨p, t, -, ht, rfl⟩ := hWA x hx
      rw [hGu, zero_mul, add_zero, max_eq_right ht, hfr]
      exact mem_range_self p)
    (fun x hx s hs => by
      refine ⟨hGW x hx.1 s hs, ?_⟩
      obtain ⟨p, t, -, ht, rfl⟩ := hWA x hx
      rw [hGu, hside, max_eq_right ht, min_eq_left ht, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hs.1 ht)
    fun x hx s _ => hGC x (hm hx) s
  -- the three isomorphisms
  have i₁ := relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id X) h hsub (mapsTo_id A)
    hmF (quasiIso_singularChainMap_restrictPair_id_self R _) hq₂ k
  have i₂ := relativeHomology.isIso_map_excision' R (X := X) (A := univ) (B := W) (Z := Aᶜ)
    (O := W) (A' := A) (B' := W ∩ A) (subset_univ W) hsub (by simp) (by simp [sdiff_eq])
    hWo (fun x hx => hCW hx.1) inter_subset_left (mapsTo_univ _ A)
    (fun _ hx => hx.1) k
  have i₃ := relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id X) (subset_univ C)
    (subset_univ W) (mapsTo_univ _ univ) hmC (quasiIso_singularChainMap_restrictPair_id_self R _)
    hq₁ k
  have e₁ := relativeHomology.map_id_comp_map_id R h (subset_univ C) (subset_univ W)
    (mapsTo_univ _ A) hm (mapsTo_univ _ univ) hmC (mapsTo_univ _ A)
    (fun _ hx => hmC (hm hx)) k
  have e₂ := relativeHomology.map_id_comp_map_id R h hsub (subset_univ W) (mapsTo_id A) hmF
    (mapsTo_univ _ A) (fun _ hx => hx.1) (mapsTo_univ _ A) (fun _ hx => hmC (hm hx)) k
  have hc : IsIso (relativeHomology.map R (ContinuousMap.id X) h (subset_univ C)
      (mapsTo_univ _ A) hm k ≫ relativeHomology.map R (ContinuousMap.id X) (subset_univ C)
      (subset_univ W) (mapsTo_univ _ univ) hmC k) := by
    rw [e₁.trans e₂.symm]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (relativeHomology.map R (ContinuousMap.id X) (subset_univ C)
    (subset_univ W) (mapsTo_univ _ univ) hmC k)

/-- Excision along a bicollared side, with the frontier and the other piece given by names. -/
theorem relativeHomology.isIso_map_of_bicollar {B T : Set X} (hA : IsClosed A)
    (hB : closure Aᶜ = B) (hT : T = frontier A) (u : S × ℝ → X) (hu : IsOpenEmbedding u)
    (hside : ∀ p t, u (p, t) ∈ A ↔ t ≤ 0) (hfr : T = range fun p => u (p, 0))
    (h : T ⊆ A) (hm : MapsTo (ContinuousMap.id X) T B) (k : ℕ) :
    IsIso
      (relativeHomology.map R (ContinuousMap.id X) h (subset_univ B) (mapsTo_univ _ A) hm k) := by
  subst hT hB
  exact relativeHomology.isIso_map_frontier_of_bicollar R hA u hu hside hfr h hm k

end AlgebraicTopology
