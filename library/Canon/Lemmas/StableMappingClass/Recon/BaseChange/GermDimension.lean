/-
Germs above the dimension of a compact set vanish.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Recon.Detection.PointGerm
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Germs above the dimension

A compact set has dimension less than `e + 1` when its points have small compact neighbourhoods
in it whose boundaries in it have dimension less than `e`.  Near a union of finitely many such
sets, in a space without local cohomology, every cocycle of degree above `e` is exact: this is
the Mayer–Vietoris argument along those boundaries.  A compact set with a map with finite fibres
into finitely many affine images of `ℝ^e` has dimension less than `e + 1`; so has one with such
a map into the image under an orbifold chart of finitely many linear images of `ℝ^e`, the
coordinates of the translates in increasing order being invariant.

## Main definitions

* `StableMappingClass.Recon.IsExactNear K m`: cocycles of degree `m` are exact near `K`.
* `StableMappingClass.Recon.HasDimLT K e`: the dimension of `K` is less than `e`.

## Main results

* `StableMappingClass.Recon.isExactNear_biUnion`.
* `StableMappingClass.Recon.hasDimLT_of_finite_fibres`.
* `StableMappingClass.Recon.hasDimLT_of_orbifoldChart`.
-/

open AlgebraicTopology Set Topology Filter Function
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X]

/-- A cocycle on some neighbourhood of `K` is exact on a smaller one. -/
def IsExactNear (K : Set X) (m : ℕ) : Prop :=
  ∀ N, IsOpen N → K ⊆ N → ∀ u : singularCochain X ℂ m, IsRelCocycleOn univ N u →
    ∃ N', IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u

/-- The dimension of `K` is less than `e`: points have small compact neighbourhoods in `K` with
boundaries of dimension less than `e - 1`. -/
def HasDimLT : Set X → ℕ → Prop
  | K, 0 => K = ∅
  | K, e + 1 => ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U →
      ∃ C, IsCompact C ∧ C ⊆ K ∩ U ∧ C ∈ 𝓝[K] x ∧ HasDimLT (C ∩ closure (K \ C)) e

/-- A closed part has no larger dimension. -/
theorem HasDimLT.mono [T2Space X] : ∀ {e : ℕ} {K L : Set X}, IsCompact L → L ⊆ K →
    HasDimLT K e → HasDimLT L e
  | 0, _, _, _, hLK, h => by
    change _ = ∅ at h ⊢
    exact subset_empty_iff.1 (h ▸ hLK)
  | e + 1, K, L, hL, hLK, h => fun x hx U hU hxU => by
    obtain ⟨C, hC, hCU, hCx, hdim⟩ := h x (hLK hx) U hU hxU
    refine ⟨C ∩ L, hC.inter_right hL.isClosed, fun y hy => ⟨hy.2, (hCU hy.1).2⟩,
      inter_mem (nhdsWithin_mono x hLK hCx) self_mem_nhdsWithin,
      hdim.mono ((hC.inter_right hL.isClosed).inter_right isClosed_closure) ?_⟩
    refine inter_subset_inter inter_subset_left (closure_mono fun y hy => ?_)
    exact ⟨hLK hy.1, fun h => hy.2 ⟨h, hy.1⟩⟩

/-- Near the empty set everything is exact. -/
theorem isExactNear_empty (m : ℕ) : IsExactNear (∅ : Set X) m := fun _ _ _ u _ =>
  ⟨∅, isOpen_empty, Subset.rfl, empty_subset _, killsRelCycles_empty u⟩

/-- **The union.**  A cocycle exact near two compact sets near whose intersection the cocycles of
the degree below are exact is exact near the union. -/
theorem killsRelCycles_union_of_isExactNear [T2Space X] {A B N : Set X} {m : ℕ}
    (hA : IsCompact A) (hB : IsCompact B) (hAB : IsExactNear (A ∩ B) m)
    {u : singularCochain X ℂ (m + 1)} (hu : IsRelCocycleOn univ N u)
    (h₁ : ∃ N', IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u)
    (h₂ : ∃ N', IsOpen N' ∧ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u) :
    ∃ N', IsOpen N' ∧ A ∪ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u := by
  obtain ⟨N₁, hN₁, hAN₁, hN₁N, hk₁⟩ := h₁
  obtain ⟨N₂, hN₂, hBN₂, hN₂N, hk₂⟩ := h₂
  obtain ⟨β₁, -, hβ₁⟩ := hk₁.exists_primitive
  obtain ⟨β₂, -, hβ₂⟩ := hk₂.exists_primitive
  have hc : IsRelCocycleOn univ (N₁ ∩ N₂) (β₁ - β₂) := by
    refine isRelCocycleOn_univ_iff.2 ?_
    rw [map_sub]
    have := (hβ₂.mono (T := N₁ ∩ N₂) inter_subset_right).sub
      (hβ₁.mono (T := N₁ ∩ N₂) inter_subset_left)
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨M, hM, hABM, -, hkill⟩ := hAB (N₁ ∩ N₂) (hN₁.inter hN₂)
    (inter_subset_inter hAN₁ hBN₂) _ hc
  obtain ⟨W₁, W₂, hW₁, hW₂, hAW, hBW, hW₁N, hW₂N, hW⟩ :=
    exists_shrink hA hB hN₁ hAN₁ hN₂ hBN₂ hM hABM
  exact ⟨W₁ ∪ W₂, hW₁.union hW₂, union_subset_union hAW hBW,
    union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N),
    KillsRelCycles.union_of_primitives isClosed_univ hW₁ hW₂
      (hu.mono (union_subset (hW₁N.trans hN₁N) (hW₂N.trans hN₂N)))
      (isVanishingOn_sdiff_univ β₁ W₁) (hβ₁.mono hW₁N) (isVanishingOn_sdiff_univ β₂ W₂)
      (hβ₂.mono hW₂N) (hkill.mono hW)⟩

/-- The boundary of a finite union lies in the boundaries of the parts. -/
theorem biUnion_inter_closure_sdiff_subset {ι : Type*} (t : Finset ι) (B : Set X)
    (C : ι → Set X) :
    (⋃ i ∈ t, C i) ∩ closure (B \ ⋃ i ∈ t, C i) ⊆ ⋃ i ∈ t, C i ∩ closure (B \ C i) := by
  rintro y ⟨hy, hy'⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨i, hi, hyi,
    closure_mono (sdiff_subset_sdiff_right (subset_biUnion_of_mem (u := C) hi)) hy'⟩

variable [T2Space X]

/-- Exactness near a compact set passes to a union with a set of dimension less than `e + 1`. -/
private theorem exists_exact_union {e m : ℕ} {A B N : Set X}
    (ih : ∀ (t : Finset (Set X)), (∀ F ∈ t, IsCompact F ∧ HasDimLT F e) →
      ∀ K, IsCompact K → K ⊆ B → K ⊆ ⋃ F ∈ t, F → IsExactNear K m)
    (hA : IsCompact A) (hB : IsCompact B) (hdim : HasDimLT B (e + 1))
    {u : singularCochain X ℂ (m + 1)} (hu : IsRelCocycleOn univ N u)
    (h₁ : ∃ N', IsOpen N' ∧ A ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u)
    (h₂ : ∃ N', IsOpen N' ∧ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u) :
    ∃ N', IsOpen N' ∧ A ∪ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u := by
  classical
  obtain ⟨N₁, hN₁, hAN₁, hN₁N, hk₁⟩ := h₁
  -- cover `A ∩ B` inside `B` by compact neighbourhoods with small boundaries
  choose C hC hCU hCx hCd using fun x : (A ∩ B : Set X) => hdim x x.2.2 N₁ hN₁ (hAN₁ x.2.1)
  choose W hW using fun x : (A ∩ B : Set X) => mem_nhdsWithin.1 (hCx x)
  obtain ⟨s, hs⟩ := (hA.inter hB).elim_finite_subcover W (fun x => (hW x).1)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hW ⟨x, hx⟩).2.1⟩
  set D : Set X := ⋃ x ∈ s, C x with hD
  have hDc : IsCompact D := s.finite_toSet.isCompact_biUnion fun x _ => hC x
  have hD' : IsCompact (closure (B \ D)) :=
    hB.of_isClosed_subset isClosed_closure (closure_minimal sdiff_subset hB.isClosed)
  have hint : (A ∪ D) ∩ closure (B \ D) ⊆ ⋃ F ∈ s.image fun x => C x ∩ closure (B \ C x), F := by
    rintro y ⟨hy | hy, hy'⟩
    · have hyB : y ∈ B := closure_minimal sdiff_subset hB.isClosed hy'
      obtain ⟨x, hx, hyW⟩ := mem_iUnion₂.1 (hs ⟨hy, hyB⟩)
      obtain ⟨z, hzW, hzB, hzD⟩ := mem_closure_iff.1 hy' _ (hW x).1 hyW
      exact absurd (mem_iUnion₂.2 ⟨x, hx, (hW x).2.2 ⟨hzW, hzB⟩⟩) hzD
    · rw [Finset.set_biUnion_finset_image]
      exact biUnion_inter_closure_sdiff_subset s B C ⟨hy, hy'⟩
  have hexact : IsExactNear ((A ∪ D) ∩ closure (B \ D)) m :=
    ih _ (fun F hF => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hF
      exact ⟨(hC x).inter_right isClosed_closure, hCd x⟩) _ ((hA.union hDc).inter hD')
      (inter_subset_right.trans (closure_minimal sdiff_subset hB.isClosed)) hint
  obtain ⟨N', hN', hsub, hN'N, hk⟩ := killsRelCycles_union_of_isExactNear (hA.union hDc) hD'
    hexact hu ⟨N₁, hN₁, union_subset hAN₁ (iUnion₂_subset fun x _ => (hCU x).trans
      inter_subset_right), hN₁N, hk₁⟩
    (h₂.imp fun N₂ ⟨h1, h2, h3⟩ => ⟨h1, (closure_minimal sdiff_subset hB.isClosed).trans h2, h3⟩)
  refine ⟨N', hN', union_subset (fun y hy => hsub (Or.inl (Or.inl hy))) fun y hy => ?_, hN'N, hk⟩
  by_cases hyD : y ∈ D
  · exact hsub (Or.inl (Or.inr hyD))
  · exact hsub (Or.inr (subset_closure ⟨hy, hyD⟩))

/-- **Germs above the dimension vanish**: near a compact part of a union of finitely many compact
sets of dimension less than `e`, every cocycle of degree at least `e` is exact. -/
theorem isExactNear_biUnion : ∀ (e : ℕ) (t : Finset (Set X)),
    (∀ F ∈ t, IsCompact F ∧ HasDimLT F e) → (∀ F ∈ t, ∀ x ∈ F, IsAcyclicAt x) →
    ∀ K, IsCompact K → K ⊆ ⋃ F ∈ t, F → ∀ m, e ≤ m → IsExactNear K m
  | 0, t, ht, _, K, _, hKt, m, _ => by
    have : K = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨F, hF, hxF⟩ := mem_iUnion₂.1 (hKt hx)
      have h : F = ∅ := (ht F hF).2
      exact notMem_empty x (h ▸ hxF)
    exact this ▸ isExactNear_empty m
  | e + 1, t, ht, hac, K, hK, hKt, m, hm => by
    classical
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    have ihe : ∀ B : Set X, (∀ x ∈ B, IsAcyclicAt x) → ∀ (s : Finset (Set X)),
        (∀ F ∈ s, IsCompact F ∧ HasDimLT F e) → ∀ L, IsCompact L → L ⊆ B →
        L ⊆ ⋃ F ∈ s, F → IsExactNear L i := by
      intro B hB s hs L hL hLB hLs
      refine isExactNear_biUnion e (s.image fun F => F ∩ L) (fun F' hF' => ?_) (fun F' hF' => ?_)
        L hL (fun y hy => ?_) i (by omega)
      · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hF'
        exact ⟨(hs F hF).1.inter_right hL.isClosed,
          (hs F hF).2.mono ((hs F hF).1.inter_right hL.isClosed) inter_subset_left⟩
      · obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 hF'
        exact fun x hx => hB x (hLB hx.2)
      · obtain ⟨F, hF, hyF⟩ := mem_iUnion₂.1 (hLs hy)
        exact mem_iUnion₂.2 ⟨F ∩ L, Finset.mem_image_of_mem _ hF, hyF, hy⟩
    intro N hN hKN u hu
    -- near one piece
    have hone : ∀ B, IsCompact B → HasDimLT B (e + 1) → (∀ x ∈ B, IsAcyclicAt x) → B ⊆ N →
        ∃ N', IsOpen N' ∧ B ⊆ N' ∧ N' ⊆ N ∧ KillsRelCycles univ N' u := by
      intro B hB hBd hBa hBN
      choose V hV using fun x : B => (hBa x x.2).exists_null N hN (hBN x.2) i u hu
      choose C hC hCU hCx hCd using fun x : B => hBd x x.2 (V x) (hV x).1 (hV x).2.1
      choose W hW using fun x : B => mem_nhdsWithin.1 (hCx x)
      obtain ⟨s, hs⟩ := hB.elim_finite_subcover W (fun x => (hW x).1)
        fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hW ⟨x, hx⟩).2.1⟩
      suffices h : ∀ r : Finset B, ∃ N', IsOpen N' ∧ (⋃ x ∈ r, C x) ⊆ N' ∧ N' ⊆ N ∧
          KillsRelCycles univ N' u by
        obtain ⟨N', h1, h2, h3, h4⟩ := h s
        refine ⟨N', h1, fun y hy => ?_, h3, h4⟩
        obtain ⟨x, hx, hyW⟩ := mem_iUnion₂.1 (hs hy)
        exact h2 (mem_iUnion₂.2 ⟨x, hx, (hW x).2.2 ⟨hyW, hy⟩⟩)
      intro r
      induction r using Finset.induction_on with
      | empty => exact ⟨∅, isOpen_empty, by simp, empty_subset _, killsRelCycles_empty u⟩
      | insert x r _ ih =>
        obtain ⟨N₁, hN₁, hrN₁, hN₁N, hk₁⟩ := ih
        rw [Finset.set_biUnion_insert, union_comm]
        set A : Set X := ⋃ y ∈ r, C y
        have hA : IsCompact A := r.finite_toSet.isCompact_biUnion fun y _ => hC y
        have hA' : IsCompact (closure (A \ C x)) :=
          hA.of_isClosed_subset isClosed_closure (closure_minimal sdiff_subset hA.isClosed)
        have hint : closure (A \ C x) ∩ C x ⊆ C x ∩ closure (B \ C x) := fun y hy =>
          ⟨hy.2, closure_mono (sdiff_subset_sdiff_left
            (iUnion₂_subset fun z _ => (hCU z).trans inter_subset_left)) hy.1⟩
        obtain ⟨N', h1, h2, h3, h4⟩ := killsRelCycles_union_of_isExactNear hA' (hC x)
          (ihe B hBa {C x ∩ closure (B \ C x)}
            (fun F hF => by
              rw [Finset.mem_singleton.1 hF]
              exact ⟨(hC x).inter_right isClosed_closure, hCd x⟩) _ (hA'.inter (hC x))
            (fun y hy => ((hCU x) hy.2).1) (by simpa using hint)) hu
          ⟨N₁, hN₁, (closure_minimal sdiff_subset hA.isClosed).trans hrN₁, hN₁N, hk₁⟩
          ⟨V x, (hV x).1, (hCU x).trans inter_subset_right, (hV x).2.2.1, (hV x).2.2.2⟩
        refine ⟨N', h1, union_subset (fun y hy => ?_) fun y hy => h2 (Or.inr hy), h3, h4⟩
        by_cases hyx : y ∈ C x
        · exact h2 (Or.inr hyx)
        · exact h2 (Or.inl (subset_closure ⟨hy, hyx⟩))
    -- the union
    suffices h : ∀ r : Finset (Set X), r ⊆ t → ∃ N', IsOpen N' ∧ (⋃ F ∈ r, F ∩ K) ⊆ N' ∧
        N' ⊆ N ∧ KillsRelCycles univ N' u by
      obtain ⟨N', h1, h2, h3, h4⟩ := h t Subset.rfl
      refine ⟨N', h1, fun y hy => ?_, h3, h4⟩
      obtain ⟨F, hF, hyF⟩ := mem_iUnion₂.1 (hKt hy)
      exact h2 (mem_iUnion₂.2 ⟨F, hF, hyF, hy⟩)
    intro r hr
    induction r using Finset.induction_on with
    | empty => exact ⟨∅, isOpen_empty, by simp, empty_subset _, killsRelCycles_empty u⟩
    | insert F r _ ih =>
      have hF := ht F (hr (Finset.mem_insert_self F r))
      have hFK : IsCompact (F ∩ K) := hF.1.inter_right hK.isClosed
      have hrt : r ⊆ t := fun G hG => hr (Finset.mem_insert_of_mem hG)
      rw [Finset.set_biUnion_insert, union_comm]
      exact exists_exact_union (A := ⋃ G ∈ r, G ∩ K)
        (fun s hs L hL hLB hLs => ihe (F ∩ K)
          (fun x hx => hac F (hr (Finset.mem_insert_self F r)) x hx.1) s hs L hL hLB hLs)
        (r.finite_toSet.isCompact_biUnion fun G hG => (ht G (hrt hG)).1.inter_right hK.isClosed)
        hFK (hF.2.mono hFK inter_subset_left) hu (ih hrt)
        (hone _ hFK (hF.2.mono hFK inter_subset_left)
          (fun x hx => hac F (hr (Finset.mem_insert_self F r)) x hx.1)
          (inter_subset_right.trans hKN))

/-- The linear forms of `ℝ^(e+1)` have their levels among affine images of `ℝ^e`. -/
private theorem exists_level_map {e : ℕ} (ℓ : (Fin (e + 1) → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :
    ∃ (w₀ : Fin (e + 1) → ℝ) (P : (Fin e → ℝ) →ₗ[ℝ] (Fin (e + 1) → ℝ)),
      ℓ ≠ 0 → ∀ w, ℓ w = a → ∃ v, w = w₀ + P v := by
  rcases eq_or_ne ℓ 0 with h | h
  · exact ⟨0, 0, fun hne => absurd h hne⟩
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra! hall
    exact h (LinearMap.ext hall)
  have hsurj : Surjective ℓ := fun b => ⟨(b / ℓ u) • u, by simp [hu]⟩
  have hrank : Module.finrank ℝ (LinearMap.ker ℓ) = Module.finrank ℝ (Fin e → ℝ) := by
    have := ℓ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun]
      at this
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨w₀, hw₀⟩ := hsurj a
  let E := (LinearEquiv.ofFinrankEq _ _ hrank).symm
  refine ⟨w₀, (LinearMap.ker ℓ).subtype ∘ₗ E.toLinearMap, fun _ w hw =>
    ⟨E.symm ⟨w - w₀, LinearMap.mem_ker.2 (by rw [map_sub, hw, hw₀, sub_self])⟩, ?_⟩⟩
  simp

/-- The boxes: small compact neighbourhoods whose boundaries lie on finitely many levels of the
coordinates, none containing one of the affine pieces on which the coordinate is constant. -/
private theorem exists_box {N e : ℕ} {ι : Type} [Finite ι] {K : Set X} {f : X → Fin N → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hfin : ∀ v, (K ∩ f ⁻¹' {v}).Finite)
    (p : ι → Fin N → ℝ) (L : ι → (Fin e → ℝ) →ₗ[ℝ] Fin N → ℝ) {x : X} (hx : x ∈ K) {U : Set X}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (C : Set X) (lev : Fin N → Bool → ℝ), IsCompact C ∧ C ⊆ K ∩ U ∧ C ∈ 𝓝[K] x ∧
      (∀ y ∈ C ∩ closure (K \ C), ∃ j b, f y j = lev j b) ∧
      ∀ i j b, (LinearMap.proj j).comp (L i) = 0 → p i j ≠ lev j b := by
  classical
  set c := f x
  obtain ⟨V, O, hV, hO, hxV, hFO, hVO⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x))
    ((hK.diff hU).union (((hfin c).subset sdiff_subset).isCompact (s := (K ∩ f ⁻¹' {c}) \ {x})))
    (disjoint_singleton_left.2 fun h => h.elim (fun h => h.2 hxU) fun h => h.2 rfl)
  have hclV : closure V ⊆ Oᶜ :=
    closure_minimal (fun y hy hyO => disjoint_left.1 hVO hy hyO) hO.isClosed_compl
  set B := K ∩ (closure V \ V) with hB
  have hBc : IsCompact B := hK.inter_right (isClosed_closure.sdiff hV)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hBc.image_of_continuousOn (hf.mono inter_subset_left)).isClosed.isOpen_compl c (by
      rintro ⟨y, ⟨hyK, hyV, hyV'⟩, hy⟩
      exact hclV hyV (hFO (Or.inr ⟨⟨hyK, hy⟩, fun h => hyV' (hxV h)⟩)))
  obtain ⟨r, hr, hbad⟩ := (Ioo_infinite hε).exists_notMem_finset
    ((finite_range fun q : ι × Fin N => |p q.1 q.2 - c q.2|).toFinset)
  refine ⟨K ∩ closure V ∩ f ⁻¹' Metric.closedBall c r,
    fun j b => c j + if b then r else -r, ?_, ?_, ?_, fun y hy => ?_, fun i j b _ heq => ?_⟩
  · exact hK.of_isClosed_subset ((hf.mono inter_subset_left).preimage_isClosed_of_isClosed
      (hK.isClosed.inter isClosed_closure) Metric.isClosed_closedBall)
      (inter_subset_left.trans inter_subset_left)
  · rintro y ⟨⟨hyK, hyV⟩, -⟩
    exact ⟨hyK, by_contra fun hyU => hclV hyV (hFO (Or.inl ⟨hyK, hyU⟩))⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (hxV rfl)),
      hf x hx (Metric.closedBall_mem_nhds c hr.1)] with y h1 h2 h3
    exact ⟨⟨h1, subset_closure h2⟩, h3⟩
  · obtain ⟨⟨⟨hyK, hyV⟩, hyr⟩, hy'⟩ := hy
    have hyV' : y ∈ V := by_contra fun h => hball
      (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hyr).trans_lt hr.2)) ⟨y, ⟨hyK, hyV, h⟩, rfl⟩
    have hdist : ¬dist (f y) c < r := fun hlt => by
      obtain ⟨W, hW, hyW, hsub⟩ := mem_nhdsWithin.1 (inter_mem
        (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV'))
        (hf y hyK (Metric.isOpen_ball.mem_nhds hlt)))
      obtain ⟨z, hzW, hzK, hzC⟩ := mem_closure_iff.1 hy' W hW hyW
      obtain ⟨hzV, hzr⟩ := hsub ⟨hzW, hzK⟩
      exact hzC ⟨⟨hzK, subset_closure hzV⟩, Metric.ball_subset_closedBall hzr⟩
    obtain ⟨j, hj⟩ : ∃ j, r ≤ dist (f y j) (c j) := by
      by_contra! hall
      exact hdist ((dist_pi_lt_iff hr.1).2 hall)
    have hj' : |f y j - c j| = r := le_antisymm
      (((Real.dist_eq _ _).symm ▸ dist_le_pi_dist (f y) c j).trans hyr) hj
    rcases abs_eq hr.1.le |>.1 hj' with h | h
    · exact ⟨j, true, by simp only [if_true]; linarith⟩
    · exact ⟨j, false, by simp only [Bool.false_eq_true, if_false]; linarith⟩
  · refine hbad ((finite_range _).mem_toFinset.2 ⟨(i, j), ?_⟩)
    cases b <;> simp only [heq, add_sub_cancel_left, if_true, Bool.false_eq_true, if_false,
      abs_neg, abs_of_pos hr.1]

/-- **Dimension from a map with finite fibres.**  A compact set with a map with finite fibres
into finitely many affine images of `ℝ^e` has dimension less than `e + 1`. -/
theorem hasDimLT_of_finite_fibres {N : ℕ} : ∀ (e : ℕ) (ι : Type) [Finite ι] {K : Set X}
    {f : X → Fin N → ℝ}, IsCompact K → ContinuousOn f K →
    (∀ v, (K ∩ f ⁻¹' {v}).Finite) → ∀ (p : ι → Fin N → ℝ)
    (L : ι → (Fin e → ℝ) →ₗ[ℝ] Fin N → ℝ), (∀ x ∈ K, ∃ i w, f x = p i + L i w) →
      HasDimLT K (e + 1) := by
  intro e
  induction e with
  | zero =>
    intro ι _ K f hK hf hfin p L hcov x hx U hU hxU
    obtain ⟨C, lev, hC, hCU, hCx, hbd, hne⟩ := exists_box hK hf hfin p L hx hU hxU
    refine ⟨C, hC, hCU, hCx, eq_empty_of_forall_notMem fun y hy => ?_⟩
    obtain ⟨i, w, hyw⟩ := hcov y (hCU hy.1).1
    obtain ⟨j, b, hj⟩ := hbd y hy
    have h0 : ∀ v : Fin 0 → ℝ, L i v j = 0 := fun v => by
      rw [Subsingleton.elim v 0, map_zero]
      rfl
    refine hne i j b (LinearMap.ext fun v => h0 v) ?_
    rw [← hj, hyw, Pi.add_apply, h0, add_zero]
  | succ e ih =>
    intro ι _ K f hK hf hfin p L hcov x hx U hU hxU
    obtain ⟨C, lev, hC, hCU, hCx, hbd, hne⟩ := exists_box hK hf hfin p L hx hU hxU
    choose w₀ P hP using fun q : ι × Fin N × Bool =>
      exists_level_map ((LinearMap.proj q.2.1).comp (L q.1)) (lev q.2.1 q.2.2 - p q.1 q.2.1)
    have hsub : C ∩ closure (K \ C) ⊆ K := fun y hy => (hCU hy.1).1
    refine ⟨C, hC, hCU, hCx, ih (ι × Fin N × Bool) (hC.inter_right isClosed_closure)
      (hf.mono hsub) (fun v => (hfin v).subset (inter_subset_inter_left _ hsub))
      (fun q => p q.1 + L q.1 (w₀ q)) (fun q => L q.1 ∘ₗ P q) fun y hy => ?_⟩
    obtain ⟨i, w, hyw⟩ := hcov y (hsub hy)
    obtain ⟨j, b, hj⟩ := hbd y hy
    have hw : (LinearMap.proj j).comp (L i) w = lev j b - p i j := by simp [← hj, hyw]
    obtain ⟨v, rfl⟩ := hP (i, j, b)
      (fun h0 => hne i j b h0 (sub_eq_zero.1 (hw.symm.trans (by rw [h0]; rfl))).symm) w hw
    exact ⟨(i, j, b), v, by rw [hyw, map_add, LinearMap.comp_apply, add_assoc]⟩

/-- The values in increasing order. -/
private def sortedValues {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x

/-- The values in increasing order depend continuously on the values. -/
private theorem continuous_sortedValues {n : ℕ} : Continuous (sortedValues (n := n)) := by
  let A : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun σ => {x | Monotone (x ∘ σ)}
  refine (locallyFinite_of_finite A).continuous
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨Tuple.sort x, Tuple.monotone_sort x⟩)
    (fun σ => ?_) fun σ => ?_
  · have : A σ = ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x | x (σ i) ≤ x (σ j)} := by
      ext x
      simp [A, Monotone]
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  · refine ContinuousOn.congr (continuous_pi fun i => continuous_apply (σ i)).continuousOn
      fun x hx => ?_
    exact (Tuple.comp_sort_eq_comp_iff_monotone.2 hx).symm

/-- **Dimension in a chart.**  A compact set with a map with finite fibres into the image in a
chart of finitely many linear images of `ℝ^e` has dimension less than `e + 1`. -/
theorem hasDimLT_of_orbifoldChart {Y : Type*} [TopologicalSpace Y] {d e : ℕ}
    (c : OrbifoldChart d Y) {K : Set X} {φ : X → Y} (hK : IsCompact K) (hφ : ContinuousOn φ K)
    (hfin : ∀ y, (K ∩ φ ⁻¹' {y}).Finite) {ι : Type} [Finite ι]
    (L : ι → (Fin e → ℝ) →ₗ[ℝ] Fin d → ℂ)
    (hcov : ∀ x ∈ K, ∃ i w, L i w ∈ c.source ∧ c.toFun (L i w) = φ x) :
    HasDimLT K (e + 1) := by
  classical
  have : Fintype c.G := Fintype.ofFinite _
  -- the real coordinates of the translates
  let part : Bool → ℂ →ₗ[ℝ] ℝ := fun b => cond b Complex.reLm Complex.imLm
  let G₀ : (Fin d → ℂ) → Fin d × Bool → Fin (Fintype.card c.G) → ℝ := fun v q m =>
    part q.2 (c.act ((Fintype.equivFin c.G).symm m) v q.1)
  let J := Fin d × Bool × Fin (Fintype.card c.G)
  let en := (Fintype.equivFin J).symm
  let g : (Fin d → ℂ) → Fin (Fintype.card J) → ℝ := fun v j =>
    sortedValues (G₀ v ((en j).1, (en j).2.1)) (en j).2.2
  have hg : Continuous g := continuous_pi fun j => (continuous_apply _).comp
    (continuous_sortedValues.comp (continuous_pi fun m =>
      (part _).continuous_of_finiteDimensional.comp ((continuous_apply _).comp
        (c.act ((Fintype.equivFin c.G).symm m)).continuous)))
  have hinv : ∀ v γ, g (c.act γ v) = g v := fun v γ => funext fun j => by
    set σ : Equiv.Perm (Fin (Fintype.card c.G)) :=
      (Fintype.equivFin c.G).symm.trans ((Equiv.mulRight γ).trans (Fintype.equivFin c.G))
    have : G₀ (c.act γ v) ((en j).1, (en j).2.1) = G₀ v ((en j).1, (en j).2.1) ∘ σ :=
      funext fun m => by simp [G₀, σ, map_mul]; rfl
    simp only [g, this, sortedValues]
    exact congrFun (Tuple.unique_monotone (f := G₀ v ((en j).1, (en j).2.1))
      (σ := (Tuple.sort (G₀ v ((en j).1, (en j).2.1) ∘ σ)).trans σ)
      (Tuple.monotone_sort (G₀ v ((en j).1, (en j).2.1) ∘ σ)) (Tuple.monotone_sort _)) _
  let f : Y → Fin (Fintype.card J) → ℝ := fun y => g (invFunOn c.toFun c.source y)
  have hf : ∀ v ∈ c.source, f (c.toFun v) = g v := fun v hv => by
    obtain ⟨γ, hγ⟩ := (c.eq_iff v hv _ (invFunOn_mem ⟨v, hv, rfl⟩)).1
      (invFunOn_eq ⟨v, hv, rfl⟩).symm
    show g _ = _
    rw [← hγ, hinv]
  have hfc : ContinuousOn f c.target := fun y ⟨v, hv, hvy⟩ => by
    subst hvy
    intro W hW
    rw [hf v hv] at hW
    obtain ⟨O, hOW, hO, hgO⟩ := mem_nhds_iff.1 hW
    refine mem_map.2 (mem_nhdsWithin_of_mem_nhds (mem_of_superset
      ((c.isOpen_image _ inter_subset_left (c.isOpen_source.inter (hO.preimage hg))).mem_nhds
        ⟨v, ⟨hv, hgO⟩, rfl⟩) ?_))
    rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
    exact mem_preimage.2 (hOW (hf u hu ▸ hu'))
  -- the pieces
  let piece : ι × (Fin d × Bool → Equiv.Perm (Fin (Fintype.card c.G))) →
      (Fin e → ℝ) →ₗ[ℝ] Fin (Fintype.card J) → ℝ := fun q => LinearMap.pi fun j =>
    (part (en j).2.1).comp (((LinearMap.proj (en j).1).comp
      (((c.act ((Fintype.equivFin c.G).symm (q.2 ((en j).1, (en j).2.1) (en j).2.2))) :
        (Fin d → ℂ) →L[ℂ] Fin d → ℂ).toLinearMap.restrictScalars ℝ)).comp (L q.1))
  have hφt : MapsTo φ K c.target := fun x hx => by
    obtain ⟨i, w, hw, hwx⟩ := hcov x hx
    exact ⟨L i w, hw, hwx⟩
  refine hasDimLT_of_finite_fibres e _ hK (hfc.comp hφ hφt) (fun a => ?_) (fun _ => 0) piece
    fun x hx => ?_
  · -- finitely many points of the domain have given ordered coordinates
    have hS : ((fun q : Fin d × Bool → Fin (Fintype.card c.G) =>
        c.toFun fun k =>
          ⟨a (en.symm (k, true, q (k, true))), a (en.symm (k, false, q (k, false)))⟩) ''
          univ).Finite := finite_univ.image _
    refine (hS.biUnion fun y _ => hfin y).subset fun x hx => ?_
    obtain ⟨i, w, hw, hwx⟩ := hcov x hx.1
    set v := L i w
    let q : Fin d × Bool → Fin (Fintype.card c.G) := fun p =>
      (Tuple.sort (G₀ v p)).symm (Fintype.equivFin c.G 1)
    refine mem_iUnion₂.2 ⟨φ x, ⟨q, mem_univ _, ?_⟩, hx.1, rfl⟩
    rw [← hwx]
    have hval : ∀ k b, a (en.symm (k, b, q (k, b))) = part b (v k) := fun k b => by
      rw [← show f (φ x) = a from hx.2, ← hwx, hf v hw]
      simp [g, sortedValues, q, G₀]
      rfl
    refine congrArg c.toFun (funext fun k => ?_)
    rw [hval k true, hval k false]
    rfl
  · obtain ⟨i, w, hw, hwx⟩ := hcov x hx
    refine ⟨(i, fun p => Tuple.sort (G₀ (L i w) p)), w, ?_⟩
    show f (φ x) = _
    rw [← hwx, hf _ hw]
    funext j
    simp [g, piece, sortedValues, G₀]

end StableMappingClass.Recon
