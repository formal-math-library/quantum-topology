/-
Chains carried by open sets which represent a class relative to the complement of a closed set.
-/
import Canon.Lemmas.Duality.OrientationSmall

/-!
# Representatives of a relative class inside open sets

Let `z` be a chain whose boundary misses the closed set `K`.  It is homologous, relative to the
complement of `K`, to a chain carried by any open set `W ⊇ K`, and two such representatives
differ inside `W` by a boundary and a chain off `K`.  For two open sets the representative may be
cut into three pieces, and conversely two classes which agree on an intersection glue.  These are
the steps of Hatcher's Lemmas 3.27 and 3.36 which do not use an orientation: in the place of the
fundamental chains of an oriented manifold one has the restrictions of one given class, which in
the application is the fundamental class of an orbifold.

## Main results

* `StableMappingClass.Moduli.exists_mem_homologousRel`: a representative inside an open set.
* `StableMappingClass.Moduli.exists_boundary_eq_of_homologousRel`: its uniqueness.
* `StableMappingClass.Moduli.exists_add_add_homologousRel`: a representative in three pieces.
* `StableMappingClass.Moduli.exists_homologousRel_union`: gluing two classes.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- A chain which is homologous relative to `S` to a chain with boundary in `S` has its boundary
in `S`. -/
theorem boundary_mem_of_homologousRel {S : Set X} {z z' : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (h : HomologousRel S z z') :
    singularChainBoundary X n z' ∈ singularChainsIn X S (n - 1) := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 := singularChainBoundary_succ_singularChainBoundary n w
  rw [hw, map_sub, map_sub, sub_sub, sub_eq_zero] at h0
  rw [h0]
  exact Submodule.add_mem _ hz (singularChainBoundary_mem_singularChainsIn hu)

/-- A chain whose boundary misses the closed set `K` is homologous, relative to the complement of
`K`, to a chain carried by the open set `W ⊇ K`. -/
theorem exists_mem_homologousRel {K W : Set X} (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    {z : singularChain X n} (hz : singularChainBoundary X n z ∈ singularChainsIn X Kᶜ (n - 1)) :
    ∃ c ∈ singularChainsIn X W n, HomologousRel Kᶜ z c := by
  obtain ⟨e, u, hu, c, hc, he⟩ := exists_boundary_eq_sub_sub_sum ({()} : Finset Unit)
    hK.isOpen_compl (W := fun _ => W) (fun _ _ => hW)
    (fun x hx => mem_biUnion (Finset.mem_singleton_self ()) (hKW (by simpa using hx))) hz
  rw [Finset.sum_singleton] at he
  exact ⟨c (), hc (), -e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩

/-- Two chains carried by the open set `W ⊇ K` which are homologous relative to the complement
of the closed set `K` differ by the boundary of a chain carried by `W` and a chain carried by
`W ∩ Kᶜ`. -/
theorem exists_boundary_eq_of_homologousRel {K W : Set X} (hK : IsClosed K) (hW : IsOpen W)
    (hKW : K ⊆ W) {c c' : singularChain X n} (hc : c ∈ singularChainsIn X W n)
    (hc' : c' ∈ singularChainsIn X W n) (h : HomologousRel Kᶜ c c') :
    ∃ w ∈ singularChainsIn X W (n + 1), ∃ u ∈ singularChainsIn X (W ∩ Kᶜ) n,
      singularChainBoundary X (n + 1) w = c' - c - u := by
  obtain ⟨w, u, hu, hw⟩ := h
  have hcover : W ∪ Kᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun hx => hKW hx) id
  have hdw : singularChainBoundary X (n + 1) w ∈
      singularChainsIn X W n ⊔ singularChainsIn X Kᶜ n := by
    rw [hw, sub_eq_add_neg]
    exact Submodule.add_mem_sup (Submodule.sub_mem _ hc' hc) (Submodule.neg_mem _ hu)
  obtain ⟨e, -, wW, hwW, wK, hwK, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hW hK.isOpen_compl (c := w)
      (by
        rw [hcover]
        exact (mem_singularChainsIn_iff w).2 fun _ _ _ => mem_univ _) hdw
  have h0 := singularChainBoundary_succ_singularChainBoundary (n + 1) e
  rw [he, map_sub, map_sub, hw, sub_eq_zero, sub_eq_iff_eq_add] at h0
  -- the boundary of the part off `K`, corrected by `u`, is carried by `W` as well
  obtain ⟨dK, hdK⟩ : ∃ d : singularChain X n, d = singularChainBoundary X (n + 1) wK := ⟨_, rfl⟩
  obtain ⟨dW, hdW⟩ : ∃ d : singularChain X n, d = singularChainBoundary X (n + 1) wW := ⟨_, rfl⟩
  rw [← hdK, ← hdW] at h0
  have hu' : u + dK = c' - c - dW :=
    calc u + dK = c' - c - dW - (c' - c - u - (dK + dW)) := by abel
      _ = c' - c - dW := by rw [h0, sub_self, sub_zero]
  refine ⟨wW, hwW, u + dK, mem_singularChainsIn_inter ?_ ?_, ?_⟩
  · rw [hu', hdW]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hc' hc)
      (singularChainBoundary_mem_singularChainsIn (n := n + 1) hwW)
  · rw [hdK]
    exact Submodule.add_mem _ hu (singularChainBoundary_mem_singularChainsIn (n := n + 1) hwK)
  · rw [hu', ← hdW]
    abel

/-- **Three pieces.**  For closed sets `K ⊆ U` and `L ⊆ V` inside open sets, a chain whose
boundary misses `K ∪ L` is homologous, relative to the complement of `K ∪ L`, to `a + b + c`
with `a` carried by `U ∖ L`, `b` by `U ∩ V` and `c` by `V ∖ K`, and then `b` represents it
relative to the complement of `K ∩ L`. -/
theorem exists_add_add_homologousRel {K L U V : Set X} (hK : IsClosed K) (hL : IsClosed L)
    (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U) (hLV : L ⊆ V) {z : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X (K ∪ L)ᶜ (n - 1)) :
    ∃ a ∈ singularChainsIn X (U \ L) n, ∃ b ∈ singularChainsIn X (U ∩ V) n,
      ∃ c ∈ singularChainsIn X (V \ K) n,
        HomologousRel (K ∪ L)ᶜ z (a + b + c) ∧ HomologousRel (K ∩ L)ᶜ z b := by
  obtain ⟨cN, hcN, hzN⟩ :=
    exists_mem_homologousRel (hK.union hL) (hU.union hV) (union_subset_union hKU hLV) hz
  have hdN := boundary_mem_of_homologousRel hz hzN
  have hWo : IsOpen (K ∪ L)ᶜ := (hK.union hL).isOpen_compl
  have hVK : IsOpen (V \ K) := hV.sdiff hK
  have hAB : U \ L ∪ V = U ∪ V := by
    ext x
    exact ⟨fun h => h.imp (fun h => h.1) id, fun h => h.elim
      (fun hx => (em (x ∈ L)).elim (fun hL' => Or.inr (hLV hL')) fun hL' => Or.inl ⟨hx, hL'⟩)
      Or.inr⟩
  have hdcN : singularChainBoundary X n cN ∈
      singularChainsIn X (U \ L ∩ (K ∪ L)ᶜ ∪ V ∩ (K ∪ L)ᶜ) (n - 1) := by
    rw [← union_inter_distrib_right, hAB]
    exact mem_singularChainsIn_inter (singularChainBoundary_mem_singularChainsIn hcN) hdN
  obtain ⟨e₂, e', he', a, ha, β, hβ, he₂⟩ :=
    exists_boundary_eq_sub_sub_sub (hU.sdiff hL) hV ((hU.sdiff hL).inter hWo) (hV.inter hWo)
      inter_subset_left inter_subset_left (c := cN) (by rw [hAB]; exact hcN) hdcN
  have he'W : e' ∈ singularChainsIn X (K ∪ L)ᶜ n :=
    singularChainsIn_mono (union_subset inter_subset_right inter_subset_right) _ he'
  -- the rest, carried by `V`, is cut along `U ∩ V` and `V ∖ K`
  have hV' : U ∩ V ∪ V \ K = V := by
    ext x
    exact ⟨fun h => h.elim (fun h => h.2) fun h => h.1, fun h =>
      (em (x ∈ K)).imp (fun hx => ⟨hKU hx, h⟩) fun hx => ⟨h, hx⟩⟩
  have hdβ : singularChainBoundary X n β ∈
      singularChainsIn X (U ∩ V) (n - 1) ⊔ singularChainsIn X (V \ K) (n - 1) := by
    have h0 := singularChainBoundary_succ_singularChainBoundary n e₂
    rw [he₂, map_sub, map_sub, map_sub, sub_eq_zero] at h0
    have h1 : singularChainBoundary X n β =
        -singularChainBoundary X n a +
          (singularChainBoundary X n cN - singularChainBoundary X n e') := by
      rw [← h0]
      abel
    refine sup_le_sup (singularChainsIn_mono ?_ _) (singularChainsIn_mono ?_ _)
      (mem_sup_inter_of_eq_add (singularChainBoundary_mem_singularChainsIn hβ)
        (Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn ha))
        (Submodule.sub_mem _ hdN (singularChainBoundary_mem_singularChainsIn he'W)) h1)
    · exact fun x hx => ⟨hx.2.1, hx.1⟩
    · exact fun x hx => ⟨hx.1, fun hxK => hx.2 (Or.inl hxK)⟩
  obtain ⟨e₃, -, b, hb, c, hc, he₃⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union (hU.inter hV) hVK
      (c := β) (by rw [hV']; exact hβ) hdβ
  have habc : HomologousRel (K ∪ L)ᶜ z (a + b + c) :=
    hzN.trans ⟨-(e₂ + e₃), -e', Submodule.neg_mem _ he'W, by
      rw [map_neg, map_add, he₂, he₃]
      abel⟩
  refine ⟨a, ha, b, hb, c, hc, habc, ?_⟩
  have haK : HomologousRel (K ∩ L)ᶜ a 0 :=
    HomologousRel.of_mem (singularChainsIn_mono
      (show U \ L ⊆ (K ∩ L)ᶜ from fun x hx hx' => hx.2 hx'.2) _ ha)
  have hcK : HomologousRel (K ∩ L)ᶜ c 0 :=
    HomologousRel.of_mem (singularChainsIn_mono
      (show V \ K ⊆ (K ∩ L)ᶜ from fun x hx hx' => hx.2 hx'.1) _ hc)
  have h := (habc.mono (compl_subset_compl.2 (inter_subset_left.trans subset_union_left))).trans
    ((haK.add (HomologousRel.refl _ b)).add hcK)
  rwa [zero_add, add_zero] at h

/-- **Gluing.**  Two chains with boundaries off the closed sets `A` and `B` which are homologous
relative to the complement of `A ∩ B` come from one chain with boundary off `A ∪ B`. -/
theorem exists_homologousRel_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    {cA cB : singularChain X n}
    (hcA : singularChainBoundary X n cA ∈ singularChainsIn X Aᶜ (n - 1))
    (hcB : singularChainBoundary X n cB ∈ singularChainsIn X Bᶜ (n - 1))
    (h : HomologousRel (A ∩ B)ᶜ cA cB) :
    ∃ c : singularChain X n, singularChainBoundary X n c ∈ singularChainsIn X (A ∪ B)ᶜ (n - 1) ∧
      HomologousRel Aᶜ cA c ∧ HomologousRel Bᶜ cB c := by
  obtain ⟨w, u, hu, hw⟩ := h
  rw [compl_inter] at hu
  have h0 := singularChainBoundary_succ_singularChainBoundary n w
  rw [hw, map_sub, map_sub, sub_eq_zero] at h0
  have hdu : singularChainBoundary X n u ∈
      singularChainsIn X Aᶜ (n - 1) ⊔ singularChainsIn X Bᶜ (n - 1) := by
    rw [← h0, sub_eq_neg_add]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ hcA) hcB
  obtain ⟨e, -, uA, huA, uB, huB, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hA.isOpen_compl hB.isOpen_compl hu hdu
  have hAc : HomologousRel Aᶜ cA (cA + uA) := ⟨0, uA, huA, by rw [map_zero]; abel⟩
  have hBc : HomologousRel Bᶜ cB (cA + uA) :=
    ⟨-(w + e), -uB, Submodule.neg_mem _ huB, by rw [map_neg, map_add, hw, he]; abel⟩
  refine ⟨cA + uA, ?_, hAc, hBc⟩
  rw [compl_union]
  exact mem_singularChainsIn_inter (boundary_mem_of_homologousRel hcA hAc)
    (boundary_mem_of_homologousRel hcB hBc)

end StableMappingClass.Moduli
