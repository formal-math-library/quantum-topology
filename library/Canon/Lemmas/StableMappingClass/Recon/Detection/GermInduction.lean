/-
Maps of germs bijective at points are bijective near compact sets.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Germ

/-!
# Bijective at points, bijective near compact sets

A map of germs which is bijective on the cocycles near each point of a set, the target having no
cohomology in degrees below the degree of the map, is bijective near each compact subset: this is
the five lemma for the Mayer–Vietoris sequences of neighbourhoods of compact sets, in elements,
and continuity, which here is compactness.

## Main results

* `StableMappingClass.Recon.GermTarget.isNullAt_of_forall_singleton`: the degrees below.
* `StableMappingClass.Recon.GermMap.isBijectiveAt_of_forall_singleton`: the bijectivity.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Filter
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] {T V : Set X}

namespace GermTarget

/-- Near `K` every cocycle of degree `m` of the target is null. -/
def IsNullAt (D : GermTarget.{u, v} X) (V K : Set X) (m : ℕ) : Prop :=
  ∀ N, IsOpen N → K ⊆ N → N ⊆ V → ∀ w : singularCochain D.carrier ℂ m, D.IsCocycle N w →
    ∃ N', IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧ D.IsNull N' w

end GermTarget

namespace GermMap

variable {D : GermTarget.{u, v} X} {s : ℕ} (Φ : GermMap D s V)

/-- Near `K` a cocycle with null image is null. -/
def IsInjectiveAt (K : Set X) (j : ℕ) : Prop :=
  ∀ N, IsOpen N → K ⊆ N → N ⊆ V → ∀ u : singularCochain X ℂ j, IsRelCocycleOn univ N u →
    D.IsNull N (Φ.toFun j u) → ∃ N', IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u

/-- Near `K` every cocycle of the target is, up to a null one, the image of a cocycle. -/
def IsSurjectiveAt (K : Set X) (j : ℕ) : Prop :=
  ∀ N, IsOpen N → K ⊆ N → N ⊆ V → ∀ w : singularCochain D.carrier ℂ (s + j), D.IsCocycle N w →
    ∃ (N' : Set X) (u : singularCochain X ℂ j), IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun j u)

end GermMap

/-- A property of compact sets holds for a compact set when it passes to smaller sets and to
unions, holds at the empty set, and every point has a neighbourhood below which it holds. -/
theorem compact_induction [T2Space X] {K : Set X} (hK : IsCompact K) (P : Set X → Prop)
    (hmono : ∀ A B, A ⊆ B → P B → P A) (hempty : P ∅)
    (hunion : ∀ A B, IsCompact A → IsCompact B → A ⊆ K → B ⊆ K → P A → P B → P (A ∪ B))
    (hpoint : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ P U) : P K := by
  suffices h : ∀ A, IsCompact A → A ⊆ closure K ∩ K → P A from
    h K hK fun x hx => ⟨subset_closure hx, hx⟩
  refine hK.induction_on (p := fun t => ∀ A, IsCompact A → A ⊆ closure t ∩ K → P A) ?_ ?_ ?_ ?_
  · intro A _ hA
    exact hmono A ∅ (fun x hx => by simpa using (hA hx).1) hempty
  · intro t t' htt h A hA hAt
    exact h A hA fun x hx => ⟨closure_mono htt (hAt hx).1, (hAt hx).2⟩
  · intro t t' h h' A hA hAt
    have hAe : A = A ∩ closure t ∪ A ∩ closure t' := by
      rw [← inter_union_distrib_left, ← closure_union]
      exact (inter_eq_left.2 fun x hx => (hAt hx).1).symm
    rw [hAe]
    exact hunion _ _ (hA.inter_right isClosed_closure) (hA.inter_right isClosed_closure)
      (fun x hx => (hAt hx.1).2) (fun x hx => (hAt hx.1).2)
      (h _ (hA.inter_right isClosed_closure) fun x hx => ⟨hx.2, (hAt hx.1).2⟩)
      (h' _ (hA.inter_right isClosed_closure) fun x hx => ⟨hx.2, (hAt hx.1).2⟩)
  · intro x hx
    obtain ⟨U, hU, hxU, hPU⟩ := hpoint x hx
    obtain ⟨O₁, O₂, hO₁, hO₂, hxO, hKO, hO⟩ := SeparatedNhds.of_isCompact_isCompact
      isCompact_singleton (hK.diff hU) (disjoint_singleton_left.2 fun h => h.2 hxU)
    refine ⟨O₁, mem_nhdsWithin_of_mem_nhds (hO₁.mem_nhds (hxO rfl)), fun A _ hA =>
      hmono A U (fun y hy => by_contra fun hyU => ?_) hPU⟩
    exact closure_minimal (fun z hz hz' => disjoint_left.1 hO hz hz') hO₂.isClosed_compl
      (hA hy).1 (hKO ⟨(hA hy).2, hyU⟩)

variable [T2Space X] {D : GermTarget.{u, v} X}

namespace GermTarget

/-- **The degrees below.**  If near each point of `T` every cocycle of degree at most `m` is null,
so is every one near each compact subset of `T`. -/
theorem isNullAt_of_forall_singleton : ∀ {m : ℕ},
    (∀ x ∈ T, ∀ i ≤ m, D.IsNullAt V {x} i) → ∀ K, IsCompact K → K ⊆ T → D.IsNullAt V K m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h K hK hKT N hN hKN hNV w hw
    refine compact_induction hK
      (fun A => ∃ N', IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧ D.IsNull N' w)
      (fun A B hAB ⟨N', h₁, h₂, h₃, h₄⟩ => ⟨N', h₁, hAB.trans h₂, h₃, h₄⟩)
      ⟨∅, isOpen_empty, Subset.rfl, empty_subset _, killsRelCycles_empty _⟩
      ?_ fun x hx => ?_
    · rintro A B hA hB hAK hBK ⟨N₁, hN₁, hAN₁, hN₁N, h₁⟩ ⟨N₂, hN₂, hBN₂, hN₂N, h₂⟩
      rcases m with _ | i
      · refine ⟨N₁ ∪ N₂, hN₁.union hN₂, union_subset_union hAN₁ hBN₂, union_subset hN₁N hN₂N,
          KillsRelCycles.union D.isClosed_supp (hN₁.preimage D.proj.continuous)
            (hN₂.preimage D.proj.continuous) ?_ h₁ h₂ fun j hj => absurd hj (by omega)⟩
        exact (hw.mono (union_subset hN₁N hN₂N)).2
      obtain ⟨β, hβa, hβS, hβ⟩ := h₁.exists_primitive hw.1
      obtain ⟨β', hβ'a, hβ'S, hβ'⟩ := h₂.exists_primitive hw.1
      obtain ⟨M, hM, hABM, -, hnull⟩ := ih i i.lt_succ_self
        (fun x hx i' hi' => h x hx i' (hi'.trans i.le_succ)) (A ∩ B) (hA.inter hB)
        (inter_subset_left.trans (hAK.trans hKT)) (N₁ ∩ N₂) (hN₁.inter hN₂)
        (inter_subset_inter hAN₁ hBN₂) (inter_subset_left.trans (hN₁N.trans hNV)) _
        (D.isCocycle_sub_primitive hβa hβS hβ hβ'a hβ'S hβ')
      obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
        exists_shrink hA hB hN₁ hAN₁ hN₂ hBN₂ hM hABM
      refine ⟨W₁ ∪ W₂, hW₁.union hW₂, union_subset_union hAW hBW,
        union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N), ?_⟩
      have hT : IsRelCocycleOn D.supp (D.proj ⁻¹' W₁ ∪ D.proj ⁻¹' W₂) w :=
        (hw.mono (union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N))).2
      have hk : KillsRelCycles D.supp (D.proj ⁻¹' W₁ ∩ D.proj ⁻¹' W₂) (β - β') :=
        KillsRelCycles.mono hnull fun y hy => hW hy
      exact KillsRelCycles.union_of_primitives D.isClosed_supp (hW₁.preimage D.proj.continuous)
        (hW₂.preimage D.proj.continuous) hT
        (hβS.mono (sdiff_subset_sdiff_left (preimage_mono hW₁N)))
        (hβ.mono (preimage_mono hW₁N))
        (hβ'S.mono (sdiff_subset_sdiff_left (preimage_mono hW₂N)))
        (hβ'.mono (preimage_mono hW₂N)) hk
    · obtain ⟨N', hN', hxN', hN'N, hnull⟩ := h x (hKT hx) m le_rfl N hN
        (singleton_subset_iff.2 (hKN hx)) hNV w hw
      exact ⟨N', hN', hxN' rfl, N', hN', Subset.rfl, hN'N, hnull⟩

end GermTarget

namespace GermMap

variable {s : ℕ} (Φ : GermMap D s V)

/-- The step for injectivity in positive degrees. -/
theorem isInjectiveAt_union {i : ℕ} {A B N : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hsA : Φ.IsSurjectiveAt A i) (hsB : Φ.IsSurjectiveAt B i) (hi : Φ.IsInjectiveAt (A ∩ B) i)
    (hNV : N ⊆ V) {u : singularCochain X ℂ (i + 1)}
    (hu : IsRelCocycleOn univ N u) (hΦu : D.IsNull N (Φ.toFun (i + 1) u))
    (h₁ : ∃ N', IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u)
    (h₂ : ∃ N', IsOpen N' ∧ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u) :
    ∃ N', IsOpen N' ∧ A ∪ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u := by
  obtain ⟨γ, hγa, hγS, hγ⟩ :=
    GermTarget.IsNull.exists_primitive (m := s + i) hΦu (Φ.avg_apply _ u)
  -- primitives with null images after subtracting `γ`
  have key : ∀ C : Set X, Φ.IsSurjectiveAt C i →
      (∃ N', IsOpen N' ∧ C ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u) →
      ∃ (N' : Set X) (β : singularCochain X ℂ i), IsOpen N' ∧ C ⊆ N' ∧ N' ⊆ N ∧
        IsVanishingOn (u - singularCoboundary ℂ X ℂ i β) N' ∧
        D.IsNull N' (Φ.toFun i β - γ) := by
    intro C hs ⟨N₁, hN₁, hCN₁, hN₁N, hk⟩
    obtain ⟨β, -, hβ⟩ := hk.exists_primitive
    have hc : D.IsCocycle N₁ (Φ.toFun i β - γ) := by
      refine ⟨by rw [map_sub, Φ.avg_apply, hγa],
        ((Φ.vanishing_supp i β).mono (sdiff_subset_sdiff_left
          (preimage_mono (hN₁N.trans hNV)))).sub
          (hγS.mono (sdiff_subset_sdiff_left (preimage_mono hN₁N))), ?_⟩
      have h := ((hγ.mono (preimage_mono hN₁N)).sub
        (Φ.vanishing (hN₁N.trans hNV) hβ)).sub
        ((Φ.coboundary i β).mono (preimage_mono (hN₁N.trans hNV)))
      rw [map_sub]
      rw [map_sub] at h
      convert h using 1
      abel
    obtain ⟨N', c, hN', hCN', hN'N, hcc, hnull⟩ := hs N₁ hN₁ hCN₁ (hN₁N.trans hNV) _ hc
    refine ⟨N', β - c, hN', hCN', hN'N.trans hN₁N, ?_, ?_⟩
    · rw [map_sub]
      have := (hβ.mono hN'N).add hcc.2
      rwa [sub_add] at this
    · rwa [map_sub, sub_right_comm]
  obtain ⟨N₁, β₁, hN₁, hAN₁, hN₁N, hβ₁, hn₁⟩ := key A hsA h₁
  obtain ⟨N₂, β₂, hN₂, hBN₂, hN₂N, hβ₂, hn₂⟩ := key B hsB h₂
  have hcoc : IsRelCocycleOn univ (N₁ ∩ N₂) (β₁ - β₂) := by
    refine isRelCocycleOn_univ_iff.2 ?_
    rw [map_sub]
    have := (hβ₂.mono (T := N₁ ∩ N₂) inter_subset_right).sub
      (hβ₁.mono (T := N₁ ∩ N₂) inter_subset_left)
    rwa [sub_sub_sub_cancel_left] at this
  have hnull : D.IsNull (N₁ ∩ N₂) (Φ.toFun i (β₁ - β₂)) := by
    rw [map_sub, ← sub_sub_sub_cancel_right _ _ γ]
    exact killsRelCycles_sub (hn₁.mono inter_subset_left) (hn₂.mono inter_subset_right)
  obtain ⟨M, hM, hABM, -, hkill⟩ := hi (N₁ ∩ N₂) (hN₁.inter hN₂)
    (inter_subset_inter hAN₁ hBN₂) (inter_subset_left.trans (hN₁N.trans hNV)) _ hcoc hnull
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
    exists_shrink hA hB hN₁ hAN₁ hN₂ hBN₂ hM hABM
  exact ⟨W₁ ∪ W₂, hW₁.union hW₂, union_subset_union hAW hBW,
    union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N),
    KillsRelCycles.union_of_primitives isClosed_univ hW₁ hW₂
      (hu.mono (union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N)))
      (isVanishingOn_sdiff_univ β₁ W₁) (hβ₁.mono hW₁N) (isVanishingOn_sdiff_univ β₂ W₂)
      (hβ₂.mono hW₂N) (hkill.mono hW)⟩

/-- The step for surjectivity: sources glued, the error is either null or the image of a
connecting cocycle. -/
theorem exists_glue_preimage {j : ℕ} {A B N N₁ N₂ : Set X} {u₁ u₂ : singularCochain X ℂ j}
    {w : singularCochain D.carrier ℂ (s + j)} (hA : IsCompact A) (hB : IsCompact B)
    (hi : Φ.IsInjectiveAt (A ∩ B) j) (hNV : N ⊆ V) (hw : D.IsCocycle N w)
    (hN₁ : IsOpen N₁) (hAN₁ : A ⊆ N₁) (hN₁N : N₁ ⊆ N) (hu₁ : IsRelCocycleOn univ N₁ u₁)
    (h₁ : D.IsNull N₁ (w - Φ.toFun j u₁))
    (hN₂ : IsOpen N₂) (hBN₂ : B ⊆ N₂) (hN₂N : N₂ ⊆ N) (hu₂ : IsRelCocycleOn univ N₂ u₂)
    (h₂ : D.IsNull N₂ (w - Φ.toFun j u₂)) :
    ∃ (W₁ W₂ : Set X) (u : singularCochain X ℂ j), IsOpen W₁ ∧ IsOpen W₂ ∧ A ⊆ W₁ ∧ B ⊆ W₂ ∧
      W₁ ∪ W₂ ⊆ N ∧ IsRelCocycleOn univ (W₁ ∪ W₂) u ∧
      D.IsCocycle (W₁ ∪ W₂) (w - Φ.toFun j u) ∧
      D.IsNull W₁ (w - Φ.toFun j u) ∧ D.IsNull W₂ (w - Φ.toFun j u) := by
  have hnull : D.IsNull (N₁ ∩ N₂) (Φ.toFun j (u₁ - u₂)) := by
    rw [map_sub, ← sub_sub_sub_cancel_left (c := w)]
    exact killsRelCycles_sub (h₂.mono inter_subset_right) (h₁.mono inter_subset_left)
  obtain ⟨M, hM, hABM, -, hkill⟩ := hi (N₁ ∩ N₂) (hN₁.inter hN₂)
    (inter_subset_inter hAN₁ hBN₂) (inter_subset_left.trans (hN₁N.trans hNV)) _
    (isRelCocycleOn_univ_iff.2 (by
      rw [map_sub]
      exact (hu₁.2.mono inter_subset_left).sub (hu₂.2.mono inter_subset_right))) hnull
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
    exists_shrink hA hB hN₁ hAN₁ hN₂ hBN₂ hM hABM
  obtain ⟨u, hu, hk₁, hk₂⟩ :=
    exists_glue hW₁ hW₂ (hu₁.mono hW₁N) (hu₂.mono hW₂N) (hkill.mono hW)
  have hsub : W₁ ∪ W₂ ⊆ N := union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N)
  have hΦu := Φ.isCocycle_apply (hsub.trans hNV) hu
  refine ⟨W₁, W₂, u, hW₁, hW₂, hAW, hBW, hsub, hu,
    ⟨by rw [map_sub, hw.1, Φ.avg_apply], (hw.mono hsub).2.1.sub hΦu.2.1,
      by rw [map_sub]; exact (hw.mono hsub).2.2.sub hΦu.2.2⟩, ?_, ?_⟩
  · have := killsRelCycles_sub (h₁.mono hW₁N)
      (Φ.isNull_apply (hW₁N.trans (hN₁N.trans hNV)) hk₁)
    rw [map_sub, sub_sub, add_sub_cancel] at this
    exact this
  · have := killsRelCycles_sub (h₂.mono hW₂N)
      (Φ.isNull_apply (hW₂N.trans (hN₂N.trans hNV)) hk₂)
    rw [map_sub, sub_sub, add_sub_cancel] at this
    exact this

/-- The step for surjectivity in positive degrees. -/
theorem isSurjectiveAt_union {i : ℕ} {A B N : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hi : Φ.IsInjectiveAt (A ∩ B) (i + 1)) (hs : Φ.IsSurjectiveAt (A ∩ B) i) (hNV : N ⊆ V)
    {w : singularCochain D.carrier ℂ (s + (i + 1))} (hw : D.IsCocycle N w)
    (h₁ : ∃ (N' : Set X) (u : singularCochain X ℂ (i + 1)), IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun (i + 1) u))
    (h₂ : ∃ (N' : Set X) (u : singularCochain X ℂ (i + 1)), IsOpen N' ∧ B ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun (i + 1) u)) :
    ∃ (N' : Set X) (u : singularCochain X ℂ (i + 1)), IsOpen N' ∧ A ∪ B ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun (i + 1) u) := by
  obtain ⟨N₁, u₁, hN₁, hAN₁, hN₁N, hu₁, h₁⟩ := h₁
  obtain ⟨N₂, u₂, hN₂, hBN₂, hN₂N, hu₂, h₂⟩ := h₂
  obtain ⟨W₁, W₂, u, hW₁, hW₂, hAW, hBW, hWN, hu, he, hn₁, hn₂⟩ :=
    Φ.exists_glue_preimage hA hB hi hNV hw hN₁ hAN₁ hN₁N hu₁ h₁ hN₂ hBN₂ hN₂N hu₂ h₂
  obtain ⟨β₁, hβ₁a, hβ₁S, hβ₁⟩ := hn₁.exists_primitive he.1
  obtain ⟨β₂, hβ₂a, hβ₂S, hβ₂⟩ := hn₂.exists_primitive he.1
  obtain ⟨M, c, hM, hABM, -, hcc, hnull⟩ := hs (W₁ ∩ W₂) (hW₁.inter hW₂)
    (inter_subset_inter hAW hBW)
    (inter_subset_left.trans ((subset_union_left.trans hWN).trans hNV)) _
    (D.isCocycle_sub_primitive hβ₁a hβ₁S hβ₁ hβ₂a hβ₂S hβ₂)
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO, hBO, hO₁W, hO₂W, hO⟩ :=
    exists_shrink hA hB hW₁ hAW hW₂ hBW hM hABM
  have hON : O₁ ∪ O₂ ⊆ W₁ ∪ W₂ := union_subset_union hO₁W hO₂W
  have hOV : O₁ ∪ O₂ ⊆ V := hON.trans (hWN.trans hNV)
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_glue_of_eq hO₁ hO₂
    (c := singularCoboundary ℂ X ℂ i c) (c' := 0)
    (by rw [singularCoboundary_singularCoboundary]; exact isVanishingOn_zero _ _)
    (by rw [map_zero]; exact isVanishingOn_zero _ _) (by rw [sub_zero]; exact hcc.2.mono hO)
  have hd' : IsRelCocycleOn univ (O₁ ∪ O₂) d := isRelCocycleOn_univ_iff.2 hd
  refine ⟨O₁ ∪ O₂, u + d, hO₁.union hO₂, union_subset_union hAO hBO, hON.trans hWN,
    ⟨(hu.mono hON).1.add hd'.1, by rw [map_add]; exact (hu.mono hON).2.add hd'.2⟩, ?_⟩
  rw [map_add, ← sub_sub]
  refine KillsRelCycles.union_of_primitives D.isClosed_supp (hO₁.preimage D.proj.continuous)
    (hO₂.preimage D.proj.continuous) (β := β₁ - Φ.toFun i c) (β' := β₂)
    ⟨(he.mono hON).2.1.sub (Φ.isCocycle_apply hOV hd').2.1,
      by rw [map_sub]; exact (he.mono hON).2.2.sub (Φ.isCocycle_apply hOV hd').2.2⟩
    ((hβ₁S.mono (sdiff_subset_sdiff_left (preimage_mono hO₁W))).sub
      ((Φ.vanishing_supp i c).mono (sdiff_subset_sdiff_left
        (preimage_mono (subset_union_left.trans hOV))))) ?_
    (hβ₂S.mono (sdiff_subset_sdiff_left (preimage_mono hO₂W))) ?_ ?_
  · have h := ((hβ₁.mono (preimage_mono hO₁W)).sub
      (Φ.vanishing (subset_union_left.trans hOV) hd₁)).sub
      ((Φ.coboundary i c).mono (preimage_mono (subset_union_left.trans hOV)))
    rw [map_sub] at h
    rw [map_sub]
    convert h using 1
    abel
  · have h := (hβ₂.mono (preimage_mono hO₂W)).sub
      (Φ.vanishing (subset_union_right.trans hOV) (sub_zero d ▸ hd₂))
    convert h using 1
    abel
  · rw [sub_right_comm]
    exact KillsRelCycles.mono hnull fun y hy => hO hy

/-- The step for surjectivity in degree zero. -/
theorem isSurjectiveAt_union_zero : ∀ {s : ℕ} (Φ : GermMap D s V) {A B N : Set X},
    IsCompact A → IsCompact B → Φ.IsInjectiveAt (A ∩ B) 0 →
    (∀ t, t < s → D.IsNullAt V (A ∩ B) t) → N ⊆ V →
    ∀ {w : singularCochain D.carrier ℂ (s + 0)}, D.IsCocycle N w →
    (∃ (N' : Set X) (u : singularCochain X ℂ 0), IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun 0 u)) →
    (∃ (N' : Set X) (u : singularCochain X ℂ 0), IsOpen N' ∧ B ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun 0 u)) →
    ∃ (N' : Set X) (u : singularCochain X ℂ 0), IsOpen N' ∧ A ∪ B ⊆ N' ∧ N' ⊆ N ∧
      IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun 0 u) := by
  intro s Φ A B N hA hB hi hlow hNV w hw ⟨N₁, u₁, hN₁, hAN₁, hN₁N, hu₁, h₁⟩
    ⟨N₂, u₂, hN₂, hBN₂, hN₂N, hu₂, h₂⟩
  obtain ⟨W₁, W₂, u, hW₁, hW₂, hAW, hBW, hWN, hu, he, hn₁, hn₂⟩ :=
    Φ.exists_glue_preimage hA hB hi hNV hw hN₁ hAN₁ hN₁N hu₁ h₁ hN₂ hBN₂ hN₂N hu₂ h₂
  rcases s with _ | t
  · exact ⟨W₁ ∪ W₂, u, hW₁.union hW₂, union_subset_union hAW hBW, hWN, hu,
      KillsRelCycles.union D.isClosed_supp (hW₁.preimage D.proj.continuous)
        (hW₂.preimage D.proj.continuous) he.2 hn₁ hn₂ fun j hj => absurd hj (by omega)⟩
  obtain ⟨β₁, hβ₁a, hβ₁S, hβ₁⟩ := GermTarget.IsNull.exists_primitive (m := t) hn₁ he.1
  obtain ⟨β₂, hβ₂a, hβ₂S, hβ₂⟩ := GermTarget.IsNull.exists_primitive (m := t) hn₂ he.1
  obtain ⟨M, hM, hABM, -, hnull⟩ := hlow t t.lt_succ_self (W₁ ∩ W₂) (hW₁.inter hW₂)
    (inter_subset_inter hAW hBW)
    (inter_subset_left.trans ((subset_union_left.trans hWN).trans hNV)) _
    (D.isCocycle_sub_primitive hβ₁a hβ₁S hβ₁ hβ₂a hβ₂S hβ₂)
  obtain ⟨O₁, O₂, hO₁, hO₂, hAO, hBO, hO₁W, hO₂W, hO⟩ :=
    exists_shrink hA hB hW₁ hAW hW₂ hBW hM hABM
  have hON : O₁ ∪ O₂ ⊆ W₁ ∪ W₂ := union_subset_union hO₁W hO₂W
  exact ⟨O₁ ∪ O₂, u, hO₁.union hO₂, union_subset_union hAO hBO, hON.trans hWN, hu.mono hON,
    KillsRelCycles.union_of_primitives (m := t) D.isClosed_supp
      (hO₁.preimage D.proj.continuous) (hO₂.preimage D.proj.continuous) (he.mono hON).2
      (hβ₁S.mono (sdiff_subset_sdiff_left (preimage_mono hO₁W)))
      (hβ₁.mono (preimage_mono hO₁W))
      (hβ₂S.mono (sdiff_subset_sdiff_left (preimage_mono hO₂W)))
      (hβ₂.mono (preimage_mono hO₂W)) (KillsRelCycles.mono hnull fun y hy => hO hy)⟩

/-- **Bijective at points, bijective near compact sets.** -/
theorem isBijectiveAt_of_forall_singleton (hlow : ∀ x ∈ T, ∀ i < s, D.IsNullAt V {x} i) :
    ∀ {j : ℕ}, (∀ x ∈ T, ∀ i ≤ j, Φ.IsInjectiveAt {x} i ∧ Φ.IsSurjectiveAt {x} i) →
      ∀ K, IsCompact K → K ⊆ T → Φ.IsInjectiveAt K j ∧ Φ.IsSurjectiveAt K j := by
  intro j
  induction j with
  | zero =>
    intro h
    have hinj : ∀ K, IsCompact K → K ⊆ T → Φ.IsInjectiveAt K 0 := by
      intro K hK hKT N hN hKN hNV u hu hnull
      refine compact_induction hK
        (fun A => ∃ N', IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u)
        (fun A B hAB ⟨N', h₁, h₂, h₃, h₄⟩ => ⟨N', h₁, hAB.trans h₂, h₃, h₄⟩)
        ⟨∅, isOpen_empty, Subset.rfl, empty_subset _, killsRelCycles_empty _⟩
        ?_ fun x hx => ?_
      · rintro A B - - - - ⟨N₁, hN₁, hAN₁, hN₁N, h₁⟩ ⟨N₂, hN₂, hBN₂, hN₂N, h₂⟩
        exact ⟨N₁ ∪ N₂, hN₁.union hN₂, union_subset_union hAN₁ hBN₂, union_subset hN₁N hN₂N,
          KillsRelCycles.union isClosed_univ hN₁ hN₂ (hu.mono (union_subset hN₁N hN₂N)) h₁ h₂
            fun j hj => absurd hj (by omega)⟩
      · obtain ⟨N', hN', hxN', hN'N, hk⟩ := (h x (hKT hx) 0 le_rfl).1 N hN
          (singleton_subset_iff.2 (hKN hx)) hNV u hu hnull
        exact ⟨N', hN', hxN' rfl, N', hN', Subset.rfl, hN'N, hk⟩
    refine fun K hK hKT => ⟨hinj K hK hKT, fun N hN hKN hNV w hw => ?_⟩
    refine compact_induction hK
      (fun A => ∃ (N' : Set X) (u : singularCochain X ℂ 0), IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧
        IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun 0 u))
      (fun A B hAB ⟨N', u, h₁, h₂, h₃⟩ => ⟨N', u, h₁, hAB.trans h₂, h₃⟩)
      ⟨∅, 0, isOpen_empty, Subset.rfl, empty_subset _,
        ⟨isVanishingOn_zero _ _, by rw [map_zero]; exact isVanishingOn_zero _ _⟩,
        killsRelCycles_empty _⟩ ?_ fun x hx => ?_
    · intro A B hA hB hAK hBK
      exact Φ.isSurjectiveAt_union_zero hA hB
        (hinj _ (hA.inter hB) (inter_subset_left.trans (hAK.trans hKT)))
        (fun t ht => GermTarget.isNullAt_of_forall_singleton
          (fun x hx i hi => hlow x hx i (lt_of_le_of_lt hi ht)) _ (hA.inter hB)
          (inter_subset_left.trans (hAK.trans hKT))) hNV hw
    · obtain ⟨N', u, hN', hxN', h'⟩ := (h x (hKT hx) 0 le_rfl).2 N hN
        (singleton_subset_iff.2 (hKN hx)) hNV w hw
      exact ⟨N', hN', hxN' rfl, N', u, hN', Subset.rfl, h'⟩
  | succ i ih =>
    intro h
    have hprev := ih fun x hx k hk => h x hx k (hk.trans i.le_succ)
    have hinj : ∀ K, IsCompact K → K ⊆ T → Φ.IsInjectiveAt K (i + 1) := by
      intro K hK hKT N hN hKN hNV u hu hnull
      refine compact_induction hK
        (fun A => ∃ N', IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u)
        (fun A B hAB ⟨N', h₁, h₂, h₃, h₄⟩ => ⟨N', h₁, hAB.trans h₂, h₃, h₄⟩)
        ⟨∅, isOpen_empty, Subset.rfl, empty_subset _, killsRelCycles_empty _⟩
        ?_ fun x hx => ?_
      · intro A B hA hB hAK hBK
        exact Φ.isInjectiveAt_union hA hB (hprev A hA (hAK.trans hKT)).2
          (hprev B hB (hBK.trans hKT)).2
          (hprev _ (hA.inter hB) (inter_subset_left.trans (hAK.trans hKT))).1 hNV hu hnull
      · obtain ⟨N', hN', hxN', hN'N, hk⟩ := (h x (hKT hx) (i + 1) le_rfl).1 N hN
          (singleton_subset_iff.2 (hKN hx)) hNV u hu hnull
        exact ⟨N', hN', hxN' rfl, N', hN', Subset.rfl, hN'N, hk⟩
    refine fun K hK hKT => ⟨hinj K hK hKT, fun N hN hKN hNV w hw => ?_⟩
    refine compact_induction hK
      (fun A => ∃ (N' : Set X) (u : singularCochain X ℂ (i + 1)), IsOpen N' ∧ A ⊆ N' ∧
        N' ⊆ N ∧ IsRelCocycleOn univ N' u ∧ D.IsNull N' (w - Φ.toFun (i + 1) u))
      (fun A B hAB ⟨N', u, h₁, h₂, h₃⟩ => ⟨N', u, h₁, hAB.trans h₂, h₃⟩)
      ⟨∅, 0, isOpen_empty, Subset.rfl, empty_subset _,
        ⟨isVanishingOn_zero _ _, by rw [map_zero]; exact isVanishingOn_zero _ _⟩,
        killsRelCycles_empty _⟩ ?_ fun x hx => ?_
    · intro A B hA hB hAK hBK
      have hABT : A ∩ B ⊆ T := inter_subset_left.trans (hAK.trans hKT)
      exact Φ.isSurjectiveAt_union hA hB (hinj _ (hA.inter hB) hABT)
        (hprev _ (hA.inter hB) hABT).2 hNV hw
    · obtain ⟨N', u, hN', hxN', h'⟩ := (h x (hKT hx) (i + 1) le_rfl).2 N hN
        (singleton_subset_iff.2 (hKN hx)) hNV w hw
      exact ⟨N', hN', hxN' rfl, N', u, hN', Subset.rfl, h'⟩

end GermMap

end StableMappingClass.Recon
