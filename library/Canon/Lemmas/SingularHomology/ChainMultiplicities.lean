/-
Chains with prescribed multiplicities at points, and local classes of images of chains.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.Push
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Canon.Lemmas.StatementNotions.CurveBound.SurfaceChain
import Canon.TopManifold.ROrientation

/-!
# Chains with prescribed multiplicities

On a closed oriented manifold a function that is constant near the points outside an open set `V`
gives the multiplicities at these points of a chain with boundary in `V`.  If the function vanishes
on a closed set `L` outside `V`, the chain can be taken off `L`.

## Main results

* `SingularSubdivision.exists_chain_of_multiplicities`: existence of the chain.
* `SingularSubdivision.relativeClass_push_eq_of_eventuallyEq`: the class at a point of the image of
  a chain depends only on the map near this point.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

noncomputable section

universe u

namespace SingularSubdivision

/-- **Chains with prescribed multiplicities.**  Let `m` be constant near the points outside the open
set `V` and zero at those of the closed set `L`.  There is a chain off `L` with boundary in `V` that
has the multiplicity `m y` at every point `y` outside `V`. -/
theorem exists_chain_of_multiplicities {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {d : ℕ}
    (hY : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin (d + 1))), y ∈ e.source)
    (μ : ROrientation ℤ (d + 1) Y) {V L : Set Y} (hV : IsOpen V) (hL : IsClosed L) (m : Y → ℤ)
    (hm : ∀ y ∉ V, ∀ᶠ x in 𝓝 y, m x = m y) (hmL : ∀ y ∈ L \ V, m y = 0) :
    ∃ e : SChain Y (d + 1), (∀ τ ∈ e.support, range τ ⊆ Lᶜ) ∧
      (∀ τ ∈ (sbdry Y d e).support, range τ ⊆ V \ L) ∧
      ∀ y ∉ V, relativeClass ({y}ᶜ : Set Y) e = m y • (μ.toFun y).val := by
  classical
  have hdet : ∀ A : Set Y, IsCompact A → IsDetectedAlong ℤ (d + 1) A :=
    fun A hA => ComplementaryLemmas.Newman.isDetectedAlong_of_charts ℤ hY hA
  set K : Set Y := Vᶜ ∪ L with hKdef
  have hK : IsCompact K := (hV.isClosed_compl.union hL).isCompact
  obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact hdet hK
    (fun x _ => if x ∈ V then 0 else m x • (μ.toFun x).val) (fun x hx => by
      by_cases hxV : x ∈ V
      · obtain ⟨A, hA, hAc, hAV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hxV)
        exact ⟨A, hA, hAc, 0, fun y hy _ => by rw [if_pos (hAV hy), map_zero]⟩
      obtain ⟨U, hU, hxU, w, -, hw⟩ := μ.locally_consistent x
      by_cases hxL : x ∈ L
      · obtain ⟨A, hA, hAc, hAV⟩ := exists_mem_nhds_isClosed_subset (hm x hxV)
        refine ⟨A, hA, hAc, 0, fun y hy _ => ?_⟩
        have hy0 : m y = 0 := (hAV hy : m y = m x).trans (hmL x ⟨hxL, hxV⟩)
        rw [map_zero, hy0, zero_smul, ite_self]
      · obtain ⟨A, hA, hAc, hAV⟩ := exists_mem_nhds_isClosed_subset
          (Filter.inter_mem (hU.mem_nhds hxU)
            (Filter.inter_mem (hL.isOpen_compl.mem_nhds hxL) (hm x hxV)))
        have hAU : A ⊆ U := fun y hy => (hAV hy).1
        refine ⟨A, hA, hAc, m x • (homologyAlong.restrict ℤ hAU _).hom w, fun y hy hyK => ?_⟩
        have hyV : y ∉ V := hyK.resolve_right (hAV hy).2.1
        have hxy : m y = m x := (hAV hy).2.2
        rw [if_neg hyV, map_zsmul, homologyAlong.restrict_restrict, hw y (hAU hy), hxy])
  obtain ⟨c, hc, rfl⟩ := StatementNotions.exists_relativeClass_eq α
  have hcl : ∀ y ∈ K, relativeClass ({y}ᶜ : Set Y) c =
      if y ∈ V then 0 else m y • (μ.toFun y).val := fun y hy =>
    (map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hy)) c hc).symm.trans
      (hα y hy)
  -- the class vanishes along `L`, so the chain can be moved off `L`
  have hcL : ∀ τ ∈ (sbdry Y d c).support, range τ ⊆ Lᶜ := fun τ hτ =>
    (hc τ hτ).trans (compl_subset_compl.2 subset_union_right)
  obtain ⟨b, e, hbe, he⟩ := (relativeClass_eq_zero_iff c hcL).1 (hdet L hL.isCompact _ fun y hy =>
    (map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hy)) c hcL).trans
      ((hcl y (Or.inr hy)).trans (by
        split_ifs with h
        · rfl
        · rw [hmL y ⟨hy, h⟩, zero_smul])))
  have hd : sbdry Y d e = sbdry Y d c := by rw [hbe, map_add, sbdry_sbdry, zero_add]
  have hdV : ∀ τ ∈ (sbdry Y d e).support, range τ ⊆ V \ L := fun τ hτ x hx => by
    have := hc τ (hd ▸ hτ) hx
    exact ⟨not_not.1 fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
  refine ⟨e, he, hdV, fun y hy => ?_⟩
  have hyV : V \ L ⊆ {y}ᶜ := fun x hx hxy => hy (hxy ▸ hx.1)
  rw [← (hcl y (Or.inl hy)).trans (if_neg hy), eq_comm, ← sub_eq_zero,
    ← relativeClass_sub c e (hd ▸ fun τ hτ => (hdV τ hτ).trans hyV)
      fun τ hτ => (hdV τ hτ).trans hyV]
  refine (relativeClass_eq_zero_iff _ ?_).2 ⟨b, 0, ?_, by simp⟩
  · rw [map_sub, hd, sub_self]
    simp
  · rw [hbe, add_sub_cancel_right, add_zero]

variable {A Y : Type u} [TopologicalSpace A] [TopologicalSpace Y] {n : ℕ}

/-- The map of local homology carries the class of a chain to that of its image. -/
theorem push_relativeClass {h : C(A, Y)} {P : Set A} {Q : Set Y} (hh : h ⁻¹' Q ⊆ P)
    (c : SChain A (n + 1)) (hc : ∀ τ ∈ (sbdry A n c).support, range τ ⊆ Pᶜ) :
    ComplementaryLemmas.Newman.push ℤ h hh (n + 1) (relativeClass Pᶜ c) =
      relativeClass Qᶜ (push h (n + 1) c) :=
  map_relativeClass h (show MapsTo h Pᶜ Qᶜ from fun _ hx hfx => hx (hh hfx)) c hc

/-- **Local classes of images.**  Two maps that agree near `p` and take no other point to `q` give
the same class at `q` to the images of a chain whose boundary misses `p`. -/
theorem relativeClass_push_eq_of_eventuallyEq [T1Space A] {f g : C(A, Y)} {p : A} {q : Y}
    (hf : f ⁻¹' {q} ⊆ {p}) (hg : g ⁻¹' {q} ⊆ {p}) (hfg : f =ᶠ[𝓝 p] g) (c : SChain A (n + 1))
    (hc : ∀ τ ∈ (sbdry A n c).support, range τ ⊆ {p}ᶜ) :
    relativeClass ({q}ᶜ : Set Y) (push f (n + 1) c) =
      relativeClass ({q}ᶜ : Set Y) (push g (n + 1) c) := by
  obtain ⟨U, hUfg, hU, hpU⟩ := mem_nhds_iff.1 hfg
  let i : C(U, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : IsOpenEmbedding i := hU.isOpenEmbedding_subtypeVal
  have hpi : ({p} : Set A) ⊆ range i := by
    rintro _ rfl
    exact ⟨⟨_, hpU⟩, rfl⟩
  obtain ⟨y, hy⟩ := (ComplementaryLemmas.Newman.bijective_push_of_isOpenEmbedding ℤ hi
    isClosed_singleton hpi rfl (n + 1)).2 (relativeClass ({p}ᶜ : Set A) c)
  have key : ∀ {h k : C(A, Y)} (hh : h ⁻¹' {q} ⊆ {p}) (hk : k.comp i = h.comp i),
      relativeClass ({q}ᶜ : Set Y) (push h (n + 1) c) =
        ComplementaryLemmas.Newman.push ℤ (k.comp i) (hk ▸ preimage_mono (f := i) hh) (n + 1) y :=
    fun {h k} hh hk => by
      rw [← push_relativeClass hh c hc, ← hy,
        ComplementaryLemmas.Newman.push_push ℤ (k := k.comp i) hk.symm]
  have hcomp : f.comp i = g.comp i := ContinuousMap.ext fun x => hUfg x.2
  exact (key hf rfl).trans (key hg hcomp).symm

end SingularSubdivision
