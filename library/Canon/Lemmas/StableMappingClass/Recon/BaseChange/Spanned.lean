/-
Classes near a closed subset of a product spanned by products with classes of the second factor.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.FibreGerms

/-!
# Spanned classes near a closed subset of a product

Let `S` be closed in `Q × X` and `e i` cocycles of degree two of `X`.  The classes of degree
`2 + m` near the part of `S` over a compact set `L` are spanned when each is, up to a null one, a
sum of products of the `e i` with classes of degree `m` near `L`.  Spanning passes through the
connecting map of Mayer–Vietoris, so, when the `e i` span the fibres, it holds on a set whose
points are told apart by their directions in `m + 1` coordinates: cut it by the sign of one
coordinate.

## Main definitions

* `StableMappingClass.Recon.productTarget`, `StableMappingClass.Recon.crossMap`: products with a
  fixed cocycle of the second factor, as a map of germs;
* `StableMappingClass.Recon.IsSpannedOver S e L m`.

## Main results

* `exists_spanned_union`: the connecting map;
* `isSpannedOver_of_directions`: sets of directions.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v w

noncomputable section

namespace StableMappingClass.Recon

variable {Q : Type v} [TopologicalSpace Q] {X : Type u} [TopologicalSpace X]

variable (Q X) in
/-- A product over its first factor, as a target of germs. -/
abbrev productTarget : GermTarget.{v, max v u} Q where
  carrier := Q × X
  proj := ContinuousMap.fst
  supp := univ
  isClosed_supp := isClosed_univ
  avg _ := LinearMap.id
  avg_avg _ _ := rfl
  avg_coboundary _ _ := rfl
  avg_vanishing h := h
  avg_vanishing_supp h := h

variable {ι : Type w} (e : ι → singularCocyclesB ℂ X ℂ 2)

/-- The product with the pull-back of a cocycle of the second factor. -/
def crossMap (i : ι) : GermMap (productTarget Q X) 2 (univ : Set Q) :=
  GermMap.cupPull (productTarget Q X) even_two (pullSndCochain 2 (e i).1)
    (isRelCocycleOn_univ_iff.2 (by
      rw [← singularCochainTransport_singularCoboundary,
        LinearMap.mem_ker.1 (e i).2, map_zero]
      exact isVanishingOn_zero _ _)) fun _ _ => rfl

variable [Fintype ι]

/-- The sum of the products of classes near a set with the cocycles `e i`. -/
def crossSum {m : ℕ} (v : ι → singularCochain Q ℂ m) : singularCochain (Q × X) ℂ (2 + m) :=
  ∑ i, (crossMap e i).toFun m (v i)

/-- The sum of products is additive. -/
theorem crossSum_add {m : ℕ} (v v' : ι → singularCochain Q ℂ m) :
    crossSum e (v + v') = crossSum e v + crossSum e v' := by
  simp [crossSum, Finset.sum_add_distrib]

/-- The sum of products is compatible with differences. -/
theorem crossSum_sub {m : ℕ} (v v' : ι → singularCochain Q ℂ m) :
    crossSum e (v - v') = crossSum e v - crossSum e v' := by
  simp [crossSum, Finset.sum_sub_distrib]

/-- The sum of products is local over the first factor. -/
theorem isVanishingOn_crossSum {m : ℕ} {v : ι → singularCochain Q ℂ m} {N : Set Q}
    (h : ∀ i, IsVanishingOn (v i) N) :
    IsVanishingOn (crossSum e v) ((Prod.fst : Q × X → Q) ⁻¹' N) := fun σ hσ => by
  rw [crossSum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => (crossMap e i).vanishing (subset_univ N) (h i) σ hσ

/-- The sum of products commutes with the coboundary. -/
theorem isVanishingOn_crossSum_coboundary {m : ℕ} (v : ι → singularCochain Q ℂ m)
    (W : Set (Q × X)) : IsVanishingOn (crossSum e (fun i => singularCoboundary ℂ Q ℂ m (v i)) -
      singularCoboundary ℂ (Q × X) ℂ (2 + m) (crossSum e v)) W := fun σ hσ => by
  rw [crossSum, crossSum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => (crossMap e i).coboundary m (v i) σ fun t => mem_univ _

/-- A sum of products of cocycles is a cocycle. -/
theorem isClosedNear_crossSum {m : ℕ} {v : ι → singularCochain Q ℂ m} {L : Set Q}
    (hv : ∀ i, IsClosedNear L (v i)) {A : Set (Q × X)} (hA : A ⊆ Prod.fst ⁻¹' L) :
    IsClosedNear A (crossSum e v) := by
  choose N hN hLN hc using hv
  refine ⟨Prod.fst ⁻¹' ⋂ i, N i, (isOpen_iInter_of_finite hN).preimage continuous_fst,
    hA.trans (preimage_mono (subset_iInter hLN)), isRelCocycleOn_univ_iff.2 ?_⟩
  have := (isVanishingOn_crossSum e (N := ⋂ i, N i) (m := m + 1)
    fun i => (hc i).2.mono (iInter_subset N i)).sub (isVanishingOn_crossSum_coboundary e v _)
  rwa [sub_sub_cancel] at this

/-- A sum of products of classes null near a set is null over it. -/
theorem isNullNear_crossSum {m : ℕ} {v : ι → singularCochain Q ℂ m} {L : Set Q}
    (hv : ∀ i, IsNullNear L (v i)) {A : Set (Q × X)} (hA : A ⊆ Prod.fst ⁻¹' L) :
    IsNullNear A (crossSum e v) := by
  refine isNullNear_sum _ fun i _ => ?_
  obtain ⟨N, hN, hLN, hk⟩ := hv i
  exact ⟨Prod.fst ⁻¹' N, hN.preimage continuous_fst, hA.trans (preimage_mono hLN),
    (crossMap e i).isNull_apply (subset_univ N) hk⟩

/-- The sum of products is compatible with multiples. -/
theorem crossSum_smul {m : ℕ} (r : ℂ) (v : ι → singularCochain Q ℂ m) :
    crossSum e (r • v) = r • crossSum e v := by
  simp [crossSum, Finset.smul_sum]

/-- The sum of products of zero is zero. -/
theorem crossSum_zero (m : ℕ) : crossSum e (0 : ι → singularCochain Q ℂ m) = 0 := by
  simp [crossSum]

/-- The sum of products pulls back along a map of the first factors. -/
theorem transport_crossSum {Q' : Type*} [TopologicalSpace Q'] (g : C(Q', Q)) {m : ℕ}
    (v : ι → singularCochain Q ℂ m) :
    singularCochainTransport ℂ (g.prodMap (ContinuousMap.id X)) (2 + m) (crossSum e v) =
      crossSum e (fun i => singularCochainTransport ℂ g m (v i)) := by
  rw [crossSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change singularCochainTransport ℂ _ (2 + m) (cochainCupAux (LinearMap.mul ℂ ℂ) 2 m (2 + m)
      (pullSndCochain 2 (e i).1)
      (singularCochainTransport ℂ (ContinuousMap.fst : C(Q × X, Q)) m (v i))) =
    cochainCupAux (LinearMap.mul ℂ ℂ) 2 m (2 + m) (pullSndCochain 2 (e i).1)
      (singularCochainTransport ℂ (ContinuousMap.fst : C(Q' × X, Q')) m
        (singularCochainTransport ℂ g m (v i)))
  rw [singularCochainTransport_cochainCupAux, singularCochainTransport_comp,
    singularCochainTransport_comp, singularCochainTransport_comp]
  rfl

/-- Near the part over `L` of `S` the classes of degree `2 + m` are sums of products. -/
def IsSpannedOver (S : Set (Q × X)) (L : Set Q) (m : ℕ) : Prop :=
  ∀ u : singularCochain (Q × X) ℂ (2 + m), IsClosedNear (S ∩ Prod.fst ⁻¹' L) u →
    ∃ v : ι → singularCochain Q ℂ m, (∀ i, IsClosedNear L (v i)) ∧
      IsNullNear (S ∩ Prod.fst ⁻¹' L) (u - crossSum e v)

variable [T2Space Q] [T2Space X] [CompactSpace X] {S : Set (Q × X)} {A B : Set Q} {m : ℕ}

/-- **The connecting map.**  A class null over `A` and over `B` is spanned over `A ∪ B` when the
classes of one degree less are over `A ∩ B`. -/
theorem exists_spanned_union (hS : IsClosed S) (hA : IsCompact A) (hB : IsCompact B)
    {u : singularCochain (Q × X) ℂ (2 + m + 1)}
    (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' (A ∪ B)) u)
    (h₁ : IsNullNear (S ∩ Prod.fst ⁻¹' A) u) (h₂ : IsNullNear (S ∩ Prod.fst ⁻¹' B) u)
    (h : IsSpannedOver e S (A ∩ B) m) :
    ∃ d : ι → singularCochain Q ℂ (m + 1), (∀ i, IsClosedNear (A ∪ B) (d i)) ∧
      IsNullNear (S ∩ Prod.fst ⁻¹' (A ∪ B)) (u - crossSum e (m := m + 1) d) := by
  classical
  obtain ⟨N, hN, hABN, hu⟩ := hu
  obtain ⟨N₁, hN₁, hAN₁, hk₁⟩ := h₁
  obtain ⟨N₂, hN₂, hBN₂, hk₂⟩ := h₂
  obtain ⟨β₁, -, hβ₁⟩ := hk₁.exists_primitive
  obtain ⟨β₂, -, hβ₂⟩ := hk₂.exists_primitive
  have hw : IsClosedNear (S ∩ Prod.fst ⁻¹' (A ∩ B)) (β₁ - β₂) := by
    refine ⟨N₁ ∩ N₂, hN₁.inter hN₂, fun y hy => ⟨hAN₁ ⟨hy.1, hy.2.1⟩, hBN₂ ⟨hy.1, hy.2.2⟩⟩,
      isRelCocycleOn_univ_iff.2 ?_⟩
    rw [map_sub]
    have := (hβ₂.mono (T := N₁ ∩ N₂) inter_subset_right).sub
      (hβ₁.mono (T := N₁ ∩ N₂) inter_subset_left)
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨v, hv, M, hM, hABM, hk⟩ := h _ hw
  choose G hG hABG hGc using hv
  -- neighbourhoods of `A` and `B` meeting where the `v i` are cocycles
  obtain ⟨U₁, U₂, hU₁, hU₂, hAU, hBU, -, -, hU⟩ := exists_shrink hA hB isOpen_univ
    (subset_univ A) isOpen_univ (subset_univ B) (isOpen_iInter_of_finite hG) (subset_iInter hABG)
  let c : ι → singularCochain Q ℂ m := fun i => restrictCochain (U₁ ∩ U₂) (v i)
  have hc : ∀ i, IsVanishingOn (c i - v i) (U₁ ∩ U₂) := fun i =>
    isVanishingOn_restrictCochain_sub (v i)
  have hd : ∀ i, ∃ d : singularCochain Q ℂ (m + 1),
      IsVanishingOn (singularCoboundary ℂ Q ℂ (m + 1) d) (U₁ ∪ U₂) ∧
        IsVanishingOn (d - singularCoboundary ℂ Q ℂ m (c i)) U₁ ∧ IsVanishingOn d U₂ := fun i => by
    obtain ⟨d, h0, h1, h2⟩ := exists_glue_of_eq hU₁ hU₂
      (c := singularCoboundary ℂ Q ℂ m (c i)) (c' := 0)
      (by rw [singularCoboundary_singularCoboundary]; exact isVanishingOn_zero _ _)
      (by rw [map_zero]; exact isVanishingOn_zero _ _) (by
        have := (IsVanishingOn.singularCoboundary ℂ (hc i)).add
          ((hGc i).2.mono (hU.trans (iInter_subset G i)))
        rw [map_sub, sub_add_cancel] at this
        rwa [sub_zero])
    exact ⟨d, h0, h1, by rwa [sub_zero] at h2⟩
  choose d hd hd₁ hd₂ using hd
  refine ⟨d, fun i => ⟨U₁ ∪ U₂, hU₁.union hU₂, union_subset_union hAU hBU,
    isRelCocycleOn_univ_iff.2 (hd i)⟩, ?_⟩
  -- shrink upstairs
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ := exists_shrink
    (isCompact_inter_preimage_fst hS hA) (isCompact_inter_preimage_fst hS hB)
    ((hN₁.inter hN).inter (hU₁.preimage continuous_fst))
    (fun y hy => ⟨⟨hAN₁ hy, hABN ⟨hy.1, Or.inl hy.2⟩⟩, hAU hy.2⟩)
    ((hN₂.inter hN).inter (hU₂.preimage continuous_fst))
    (fun y hy => ⟨⟨hBN₂ hy, hABN ⟨hy.1, Or.inr hy.2⟩⟩, hBU hy.2⟩) hM
    (fun y hy => hABM ⟨hy.1.1, hy.1.2, hy.2.2⟩)
  refine ⟨W₁ ∪ W₂, hW₁.union hW₂, ?_, KillsRelCycles.union_of_primitives isClosed_univ hW₁ hW₂
    ?_ (β := β₁ - crossSum e c) (isVanishingOn_sdiff_univ _ W₁) ?_
    (isVanishingOn_sdiff_univ β₂ W₂) ?_ ?_⟩
  · rintro y ⟨hy, h | h⟩
    exacts [Or.inl (hAW ⟨hy, h⟩), Or.inr (hBW ⟨hy, h⟩)]
  · refine isRelCocycleOn_univ_iff.2 ?_
    rw [map_sub]
    refine (hu.2.mono (union_subset ?_ ?_)).sub ?_
    · exact hW₁N.trans (inter_subset_left.trans inter_subset_right)
    · exact hW₂N.trans (inter_subset_left.trans inter_subset_right)
    · have := (isVanishingOn_crossSum e (N := U₁ ∪ U₂) (m := m + 1 + 1) hd).sub
        (isVanishingOn_crossSum_coboundary e d _)
      rw [sub_sub_cancel] at this
      refine this.mono (union_subset (fun y hy => Or.inl (hW₁N hy).2) fun y hy => Or.inr ?_)
      exact (hW₂N hy).2
  · have h₁ := hβ₁.mono (hW₁N.trans (inter_subset_left.trans inter_subset_left))
    have h₂ := (isVanishingOn_crossSum e (N := U₁) hd₁).mono fun y hy => (hW₁N hy).2
    have h₃ := isVanishingOn_crossSum_coboundary e c W₁
    have h₂' : IsVanishingOn (crossSum e d - crossSum e
        (fun i => singularCoboundary ℂ Q ℂ m (c i))) W₁ := by
      rw [← crossSum_sub]
      exact h₂
    have := (h₁.sub h₂').sub h₃
    rw [map_sub]
    convert this using 1
    abel
  · have h₂ := hβ₂.mono (hW₂N.trans (inter_subset_left.trans inter_subset_left))
    have := h₂.sub ((isVanishingOn_crossSum e (N := U₂) hd₂).mono fun y hy => (hW₂N hy).2)
    rwa [sub_right_comm]
  · have h₁ : IsVanishingOn (crossSum e c - crossSum e v) (W₁ ∩ W₂) := by
      rw [← crossSum_sub]
      exact (isVanishingOn_crossSum e hc).mono fun y hy => ⟨(hW₁N hy.1).2, (hW₂N hy.2).2⟩
    have := killsRelCycles_sub (hk.mono hW)
      (killsRelCycles_of_isVanishingOn (S := univ) h₁)
    convert this using 1
    abel

omit [T2Space X] [CompactSpace X] in
/-- Spanning over disjoint compact sets gives spanning over the union. -/
theorem IsSpannedOver.union_of_disjoint (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) (h₁ : IsSpannedOver e S A m) (h₂ : IsSpannedOver e S B m) :
    IsSpannedOver e S (A ∪ B) m := by
  intro u hu
  obtain ⟨U₁, U₂, hU₁, hU₂, hAU, hBU, hU⟩ := SeparatedNhds.of_isCompact_isCompact hA hB hAB
  obtain ⟨v₁, hv₁, hn₁⟩ := h₁ u (hu.mono fun y hy => ⟨hy.1, Or.inl hy.2⟩)
  obtain ⟨v₂, hv₂, hn₂⟩ := h₂ u (hu.mono fun y hy => ⟨hy.1, Or.inr hy.2⟩)
  choose G hG hAG hGc using hv₁
  choose G' hG' hBG hGc' using hv₂
  let V₁ : Set Q := U₁ ∩ ⋂ i, G i
  let V₂ : Set Q := U₂ ∩ ⋂ i, G' i
  have hV : V₁ ∩ V₂ = ∅ :=
    eq_empty_of_forall_notMem fun y hy => disjoint_left.1 hU hy.1.1 hy.2.1
  have hV₁ : IsOpen V₁ := hU₁.inter (isOpen_iInter_of_finite hG)
  have hV₂ : IsOpen V₂ := hU₂.inter (isOpen_iInter_of_finite hG')
  have hd : ∀ i, ∃ d : singularCochain Q ℂ m,
      IsVanishingOn (singularCoboundary ℂ Q ℂ m d) (V₁ ∪ V₂) ∧
        IsVanishingOn (d - v₁ i) V₁ ∧ IsVanishingOn (d - v₂ i) V₂ := fun i => by
    refine exists_glue_of_eq hV₁ hV₂ ((hGc i).2.mono ?_) ((hGc' i).2.mono ?_) ?_
    · exact inter_subset_right.trans (iInter_subset G i)
    · exact inter_subset_right.trans (iInter_subset G' i)
    · rw [hV]
      intro σ hσ
      obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (m + 1))) := inferInstance
      exact (hσ t).elim
  choose d hd hd₁ hd₂ using hd
  refine ⟨d, fun i => ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union
    (subset_inter hAU (subset_iInter hAG)) (subset_inter hBU (subset_iInter hBG)),
    isRelCocycleOn_univ_iff.2 (hd i)⟩, ?_⟩
  obtain ⟨N₁, hN₁, hAN₁, hk₁⟩ := hn₁
  obtain ⟨N₂, hN₂, hBN₂, hk₂⟩ := hn₂
  obtain ⟨N, hN, hABN, hu⟩ := hu
  refine ⟨N₁ ∩ N ∩ Prod.fst ⁻¹' V₁ ∪ N₂ ∩ N ∩ Prod.fst ⁻¹' V₂,
    ((hN₁.inter hN).inter (hV₁.preimage continuous_fst)).union
      ((hN₂.inter hN).inter (hV₂.preimage continuous_fst)), ?_, ?_⟩
  · rintro y ⟨hy, h | h⟩
    exacts [Or.inl ⟨⟨hAN₁ ⟨hy, h⟩, hABN ⟨hy, Or.inl h⟩⟩, hAU h, mem_iInter.2 fun i => hAG i h⟩,
      Or.inr ⟨⟨hBN₂ ⟨hy, h⟩, hABN ⟨hy, Or.inr h⟩⟩, hBU h, mem_iInter.2 fun i => hBG i h⟩]
  refine KillsRelCycles.union isClosed_univ ((hN₁.inter hN).inter (hV₁.preimage continuous_fst))
    ((hN₂.inter hN).inter (hV₂.preimage continuous_fst)) (isRelCocycleOn_univ_iff.2 ?_) ?_ ?_ ?_
  · rw [map_sub]
    refine (hu.2.mono ?_).sub ?_
    · exact union_subset (inter_subset_left.trans inter_subset_right)
        (inter_subset_left.trans inter_subset_right)
    · have := (isVanishingOn_crossSum e (N := V₁ ∪ V₂) (m := m + 1) hd).sub
        (isVanishingOn_crossSum_coboundary e d _)
      rw [sub_sub_cancel] at this
      exact this.mono (union_subset (fun y hy => Or.inl hy.2) fun y hy => Or.inr hy.2)
  · have h : IsVanishingOn (crossSum e d - crossSum e v₁)
        (N₁ ∩ N ∩ (Prod.fst : Q × X → Q) ⁻¹' V₁) := by
      rw [← crossSum_sub]
      exact (isVanishingOn_crossSum e hd₁).mono inter_subset_right
    have := killsRelCycles_sub (hk₁.mono (inter_subset_left.trans inter_subset_left))
      (killsRelCycles_of_isVanishingOn (S := univ) h)
    rwa [sub_sub_sub_cancel_right] at this
  · have h : IsVanishingOn (crossSum e d - crossSum e v₂)
        (N₂ ∩ N ∩ (Prod.fst : Q × X → Q) ⁻¹' V₂) := by
      rw [← crossSum_sub]
      exact (isVanishingOn_crossSum e hd₂).mono inter_subset_right
    have := killsRelCycles_sub (hk₂.mono (inter_subset_left.trans inter_subset_left))
      (killsRelCycles_of_isVanishingOn (S := univ) h)
    rwa [sub_sub_sub_cancel_right] at this
  · intro j _ T _
    have he : N₁ ∩ N ∩ Prod.fst ⁻¹' V₁ ∩ (N₂ ∩ N ∩ Prod.fst ⁻¹' V₂) = (∅ : Set (Q × X)) :=
      eq_empty_of_forall_notMem fun y hy => disjoint_left.1 hU hy.1.2.1 hy.2.2.1
    rw [he]
    exact killsRelCycles_empty T

omit [T2Space Q] [T2Space X] in
/-- Over a set with at most one point the classes of degree two are spanned. -/
theorem isSpannedOver_subsingleton {T : Set Q} (hspan : FibreSpan S T fun i => (e i).1)
    (hS : IsClosed S) {L : Set Q} (hL : L.Subsingleton) (hLT : L ⊆ T)
    (hQ : ∀ q ∈ L, IsLocallyContractibleAt q) : IsSpannedOver e S L 0 := by
  intro u hu
  obtain rfl | ⟨q, rfl⟩ := hL.eq_empty_or_singleton
  · exact ⟨0, fun i => isClosedNear_zero _,
      (isNullNear_empty _).mono fun y hy => hy.2.elim⟩
  have hfib : S ∩ Prod.fst ⁻¹' {q} = {q} ×ˢ {x | (q, x) ∈ S} := by
    ext ⟨q', x⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq]
    exact ⟨fun ⟨h, hq⟩ => ⟨hq, hq ▸ h⟩, fun ⟨hq, h⟩ => ⟨hq.symm ▸ h, hq⟩⟩
  rw [hfib] at hu ⊢
  obtain ⟨a, ha⟩ := hspan q (hLT rfl) _ hu.slice
  have hconst : ∀ i, IsClosedNear ({q} : Set Q) (fun _ => a i : singularCochain Q ℂ 0) :=
    fun i => ⟨univ, isOpen_univ, subset_univ _, isRelCocycleOn_univ_iff.2 fun σ _ => by
      rw [singularCoboundary_apply, Fin.sum_univ_two]
      simp⟩
  have hsum : crossSum e (fun i => (fun _ => a i : singularCochain Q ℂ 0)) =
      pullSndCochain (Q := Q) 2 (∑ i, a i • (e i).1) := by
    rw [crossSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    refine sub_eq_zero.1 (isVanishingOn_univ_iff.1 ?_)
    exact isVanishingOn_cup_sub_smul (pullSndCochain (Q := Q) 2 (e i).1)
      (b := singularCochainTransport ℂ (ContinuousMap.fst : C(Q × X, Q)) 0 fun _ => a i)
      (r := a i) fun σ _ => sub_self _
  refine ⟨fun i _ => a i, hconst, isNullNear_prod_singleton (hQ q rfl) (isCompact_fibre hS q)
    (hu.sub (isClosedNear_crossSum e hconst fun y hy => hy.1)) ?_⟩
  rw [hsum, map_sub, transport_sliceAt_pullSndCochain]
  exact ha

/-- **Sets of directions.**  Over a compact set whose points are told apart by their directions
in `n + 1` coordinates, the classes of degree `2 + n` are spanned. -/
theorem isSpannedOver_of_directions {T : Set Q} (hspan : FibreSpan S T fun i => (e i).1)
    (hfib : FibreBound S T 3) (hS : IsClosed S) {n : ℕ} {f : Q → Fin (n + 1) → ℝ} {L : Set Q}
    (hL : IsCompact L) (hLT : L ⊆ T) (hQ : ∀ q ∈ L, IsLocallyContractibleAt q)
    (hf : ContinuousOn f L) (hne : ∀ q ∈ L, f q ≠ 0)
    (hdir : ∀ q ∈ L, ∀ q' ∈ L, ∀ t : ℝ, 0 < t → f q' = t • f q → q' = q) :
    IsSpannedOver e S L n := by
  have hclosed : ∀ {k : ℕ} {g : Q → Fin (k + 1) → ℝ} {K : Set Q}, IsCompact K →
      ContinuousOn g K → ∀ C : Set ℝ, IsClosed C → IsCompact (K ∩ (fun q => g q 0) ⁻¹' C) :=
    fun hK hg C hC => hK.of_isClosed_subset
      (((continuous_apply 0).comp_continuousOn hg).preimage_isClosed_of_isClosed hK.isClosed hC)
      inter_subset_left
  have hsplit : ∀ {k : ℕ} (g : Q → Fin (k + 1) → ℝ) (K : Set Q),
      K ∩ (fun q => g q 0) ⁻¹' Ici 0 ∪ K ∩ (fun q => g q 0) ⁻¹' Iic 0 = K := fun g K => by
    rw [← inter_union_distrib_left, ← preimage_union, union_comm, Iic_union_Ici, preimage_univ,
      inter_univ]
  induction n generalizing L with
  | zero =>
    have hne' : ∀ q ∈ L, f q 0 ≠ 0 := fun q hq h =>
      hne q hq (funext fun j => by rw [Fin.fin_one_eq_zero j, h]; rfl)
    have hsub : ∀ C : Set ℝ, (∀ a ∈ C, ∀ b ∈ C, a ≠ 0 → b ≠ 0 → 0 < b / a) →
        (L ∩ (fun q => f q 0) ⁻¹' C).Subsingleton := fun C hC q hq q' hq' =>
      (hdir q hq.1 q' hq'.1 _ (hC _ hq.2 _ hq'.2 (hne' q hq.1) (hne' q' hq'.1))
        (funext fun j => by
          rw [Fin.fin_one_eq_zero j, Pi.smul_apply, smul_eq_mul,
            div_mul_cancel₀ _ (hne' q hq.1)])).symm
    rw [← hsplit f L]
    refine IsSpannedOver.union_of_disjoint e (hclosed hL hf _ isClosed_Ici)
      (hclosed hL hf _ isClosed_Iic) ?_ ?_ ?_
    · exact disjoint_left.2 fun q hq hq' => hne' q hq.1 (le_antisymm hq'.2 hq.2)
    · exact isSpannedOver_subsingleton e hspan hS
        (hsub _ fun a ha b hb ha' hb' => div_pos (lt_of_le_of_ne hb hb'.symm)
          (lt_of_le_of_ne ha ha'.symm))
        (inter_subset_left.trans hLT) fun q hq => hQ q hq.1
    · exact isSpannedOver_subsingleton e hspan hS
        (hsub _ fun a ha b hb ha' hb' => div_pos_of_neg_of_neg (lt_of_le_of_ne hb hb')
          (lt_of_le_of_ne ha ha'))
        (inter_subset_left.trans hLT) fun q hq => hQ q hq.1
  | succ n ih =>
    set A := L ∩ (fun q => f q 0) ⁻¹' Ici 0
    set B := L ∩ (fun q => f q 0) ⁻¹' Iic 0
    have hAB : A ∩ B = L ∩ (fun q => f q 0) ⁻¹' {0} := by
      rw [← inter_inter_distrib_left, ← preimage_inter, inter_comm (Ici _), Iic_inter_Ici,
        Icc_self]
    -- the middle
    have hmid : IsSpannedOver e S (A ∩ B) n := by
      rw [hAB]
      refine ih (f := fun q => Fin.tail (f q)) (hclosed hL hf _ isClosed_singleton)
        (inter_subset_left.trans hLT) (fun q hq => hQ q hq.1)
        ((continuous_pi fun j : Fin (n + 1) => continuous_apply (Fin.succ j)).comp_continuousOn
          (hf.mono inter_subset_left)) (fun q hq h => hne q hq.1 ?_)
        fun q hq q' hq' t ht h => hdir q hq.1 q' hq'.1 t ht ?_
      · rw [← Fin.cons_self_tail (f q), show f q 0 = 0 from hq.2, h]
        exact funext fun j => Fin.cases rfl (fun _ => rfl) j
      · rw [← Fin.cons_self_tail (f q'), ← Fin.cons_self_tail (f q), show f q 0 = 0 from hq.2,
          show f q' 0 = 0 from hq'.2, h]
        exact funext fun j => Fin.cases (by simp) (fun _ => by simp) j
    -- each half has coordinates
    have hhalf : ∀ C : Set ℝ, IsClosed C → (∀ a ∈ C, ∀ b ∈ C, |a| = |b| → a = b) →
        (∀ a ∈ C, ∀ t : ℝ, 0 < t → t * a ∈ C) →
        ∀ u : singularCochain (Q × X) ℂ (2 + n + 1),
          IsClosedNear (S ∩ Prod.fst ⁻¹' (L ∩ (fun q => f q 0) ⁻¹' C)) u →
            IsNullNear (S ∩ Prod.fst ⁻¹' (L ∩ (fun q => f q 0) ⁻¹' C)) u := by
      intro C hC habs hscale u hu
      have hr : ∀ q ∈ L, 0 < ∑ j, |f q j| := fun q hq => by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 (hne q hq)
        exact lt_of_lt_of_le (abs_pos.2 hj)
          (Finset.single_le_sum (fun i _ => abs_nonneg (f q i)) (Finset.mem_univ j))
      refine hspan.isNullNear (n := n) (g := fun q j => f q (Fin.succ j) / ∑ i, |f q i|) hfib
        (fun i => LinearMap.mem_ker.1 (e i).2) hS (hclosed hL hf C hC)
        (inter_subset_left.trans hLT) ?_ (fun q hq q' hq' h => ?_) (fun q hq => hQ q hq.1)
        (by omega) hu
      · refine continuousOn_pi.2 fun j => ContinuousOn.div ?_ ?_ fun q hq => (hr q hq.1).ne'
        · exact ((continuous_apply _).comp_continuousOn hf).mono inter_subset_left
        · exact (continuousOn_finsetSum _ fun i _ =>
            ((continuous_apply i).comp_continuousOn hf).abs).mono inter_subset_left
      · set r := ∑ i, |f q i| with hrdef
        set r' := ∑ i, |f q' i| with hr'def
        have hrq : 0 < r := hr q hq.1
        have hrq' : 0 < r' := hr q' hq'.1
        have ht : 0 < r' / r := div_pos hrq' hrq
        have htail : ∀ j : Fin (n + 1), f q' (Fin.succ j) = r' / r * f q (Fin.succ j) := fun j => by
          have h1 : f q (Fin.succ j) / r = f q' (Fin.succ j) / r' := congrFun h j
          rw [div_mul_eq_mul_div, mul_div_assoc, h1, mul_div_cancel₀ _ hrq'.ne']
        have hzero : f q' 0 = r' / r * f q 0 := by
          refine habs _ hq'.2 _ (hscale _ hq.2 _ ht) ?_
          have h1 : r' = |f q' 0| + r' / r * ∑ j : Fin (n + 1), |f q (Fin.succ j)| := by
            rw [Finset.mul_sum]
            exact (Fin.sum_univ_succ fun i => |f q' i|).trans (congrArg _
              (Finset.sum_congr rfl fun j _ => by rw [htail, abs_mul, abs_of_pos ht]))
          have h2 : r' = r' / r * |f q 0| + r' / r * ∑ j : Fin (n + 1), |f q (Fin.succ j)| := by
            rw [← mul_add, ← Fin.sum_univ_succ (fun i => |f q i|), ← hrdef,
              div_mul_cancel₀ _ hrq.ne']
          rw [abs_mul, abs_of_pos ht]
          linarith
        exact (hdir q hq.1 q' hq'.1 _ ht (funext fun j => Fin.cases hzero htail j)).symm
    intro u hu
    rw [← hsplit f L] at hu ⊢
    refine exists_spanned_union e hS (hclosed hL hf _ isClosed_Ici)
      (hclosed hL hf _ isClosed_Iic) hu
      (hhalf _ isClosed_Ici (fun a ha b hb h => by
        rwa [abs_of_nonneg ha, abs_of_nonneg hb] at h)
        (fun a ha t ht => mul_nonneg ht.le ha) u
        (hu.mono fun y hy => ⟨hy.1, Or.inl hy.2⟩))
      (hhalf _ isClosed_Iic (fun a ha b hb h => by
        rwa [abs_of_nonpos ha, abs_of_nonpos hb, neg_inj] at h)
        (fun a ha t ht => mul_nonpos_of_nonneg_of_nonpos ht.le ha) u
        (hu.mono fun y hy => ⟨hy.1, Or.inr hy.2⟩)) hmid

end StableMappingClass.Recon
