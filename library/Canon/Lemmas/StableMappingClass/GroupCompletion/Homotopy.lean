import Canon.Lemmas.StableMappingClass.GroupCompletion.Attaching
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Homotopies and chains

Homotopic maps agree on cycles up to boundaries; chains in the image of a subcomplex come from it.

## Main results

* `StableMappingClass.exists_chainBoundary_eq_sub`: homotopic maps agree up to boundaries.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace StableMappingClass

variable {k : Type u} [CommRing k] {K P X Y : SSet.{u}}

/-- Homotopic maps agree on cycles up to boundaries. -/
theorem exists_chainBoundary_eq_sub {f g : P ⟶ K} (H : SSet.Homotopy f g) {n : ℕ}
    (c : Chains k P n) (hc : IsRelCycle (⊥ : P.Subcomplex) c) :
    ∃ e, chainBoundary n e = chainMap f n c - chainMap g n c := by
  let F := (SimplicialObject.whiskering _ _).obj (ModuleCat.free k)
  let h := CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy
    ((SSet.Homotopy.toSimplicialObjectHomotopy H).whiskerRight (ModuleCat.free k))
  let C := fun Z : SSet.{u} => (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} k)).obj
    (F.obj Z)
  have hd : ∀ (Z : SSet.{u}) m (z : Chains k Z (m + 1)),
      ((C Z).d (m + 1) m).hom z = chainBoundary m z := fun Z m z => by
    have e : (C Z).d (m + 1) m = AlgebraicTopology.AlternatingFaceMapComplex.objD (F.obj Z) m :=
      (congrArg (fun D => D) (ChainComplex.of_d (fun q => (F.obj Z) _⦋q⦌)
        (AlgebraicTopology.AlternatingFaceMapComplex.objD (F.obj Z)) m) :)
    rw [e]
    simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul]
    rfl
  have hzero : (dNext n h.hom).hom c = 0 := by
    cases n with
    | zero => rw [dNext_eq_zero _ _ (by simp)]; rfl
    | succ n =>
      rw [dNext_eq _ (i' := n) (by simp), ModuleCat.hom_comp]
      refine (congrArg (h.hom n (n + 1)).hom (?_ : ((C P).d (n + 1) n).hom c = 0)).trans
        (map_zero _)
      refine (hd P n c).trans ?_
      have h0 : chainBoundary n c = 0 := by simpa [IsRelCycle, supp] using hc
      exact h0
  have hcomm := congrArg (fun φ => ModuleCat.Hom.hom φ c) (h.comm n)
  simp only [ModuleCat.hom_add] at hcomm
  rw [prevD_eq _ (j' := n + 1) (by simp), ModuleCat.hom_comp] at hcomm
  erw [LinearMap.add_apply, LinearMap.add_apply, hzero, zero_add] at hcomm
  refine ⟨(h.hom n (n + 1)).hom c, ?_⟩
  have := (hd K n ((h.hom n (n + 1)).hom c)).symm
  refine this.trans ?_
  exact eq_sub_of_add_eq hcomm.symm

/-- Chains on the image of a subcomplex are images of chains on it. -/
theorem exists_chainMap_eq (f : P ⟶ K) (A : P.Subcomplex) {n : ℕ} {c : Chains k K n}
    (hc : c ∈ supp (A.image f) n) : ∃ c₀ ∈ supp A n, chainMap f n c₀ = c := by
  have h : supp (A.image f) n ≤ (supp A n).map (chainMap (k := k) f n) := by
    rw [supp, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨Finsupp.single y 1, Finsupp.single_mem_supported k _ hy, Finsupp.mapDomain_single⟩
  exact h hc

/-- Chains map into images of subcomplexes. -/
theorem chainMap_mem_image (f : P ⟶ K) {A : P.Subcomplex} {n : ℕ} {c : Chains k P n}
    (hc : c ∈ supp A n) : chainMap f n c ∈ supp (A.image f) n := by
  classical
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact ⟨z, hc hz, rfl⟩

end StableMappingClass
