/-
The homology of complexes with levels in one degree and in all degrees.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Chains
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The homology in all degrees

The homology of a complex with degrees modulo an integer is the direct sum of the homologies in the
degrees.  So isomorphisms in every degree give an isomorphism in all degrees.

## Main results

* `MonopoleFloer.LevelComplex.IsHomologyEquiv.nonempty_homology_equiv`: the homology in one degree.
* `MonopoleFloer.LevelComplex.nonempty_dfinsupp_equiv`: the homology as a direct sum.
* `MonopoleFloer.LevelComplex.nonempty_totalHomology_equiv`: the homology in all degrees.
-/

open Finsupp

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R] {K K' : LevelComplex N R}

/-- An isomorphism of homologies represented by a map on the chains of bounded level. -/
theorem IsHomologyEquiv.nonempty_homology_equiv {C K : LevelComplex N R} {k : ℤ} {a₁ a : ℝ} {T}
    (h : IsHomologyEquiv C K {k - 1, k, k + 1} a₁ a T) (ha : a₁ ≤ a) :
    Nonempty (C.homology k ≃ₗ[R] K.homology k) := by
  let : AddCommGroup ↥(C.cycles k) := Submodule.addCommGroup _
  let : AddCommGroup ↥(K.cycles k) := Submodule.addCommGroup _
  have hk : k ∈ ({k - 1, k, k + 1} : Set ℤ) := by simp
  have hk' : k - 1 ∈ ({k - 1, k, k + 1} : Set ℤ) := by simp
  have hk'' : k + 1 ∈ ({k - 1, k, k + 1} : Set ℤ) := by simp
  let P := LinearMap.ker C.differential ⊓ C.chainsBelow k a₁
  let : AddCommGroup ↥P := Submodule.addCommGroup _
  have hP : P ≤ C.cycles k := inf_le_inf_left _ (C.chainsBelow_le k a₁)
  have hT (x) (hx : x ∈ P) : T x ∈ K.cycles k := by
    have hxa := C.chainsBelow_mono k ha hx.2
    refine ⟨?_, h.mem_chains hk hxa⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← h.map_differential hk hk' hxa,
      LinearMap.mem_ker.1 hx.1, map_zero]
  let f : P →ₗ[R] (C.cycles k ⧸ (LinearMap.range C.differential).submoduleOf (C.cycles k)) :=
    Submodule.mkQ _ ∘ₗ Submodule.inclusion hP
  let g : P →ₗ[R] (K.cycles k ⧸ (LinearMap.range K.differential).submoduleOf (K.cycles k)) :=
    Submodule.mkQ _ ∘ₗ T.restrict hT
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨y, hy, h1⟩ := h.exists_below hk hk' hk'' x.2
    have h2 : C.differential (x - C.differential y) = 0 := by
      rw [map_sub, C.differential_differential, LinearMap.mem_ker.1 x.2.1, sub_zero]
    refine ⟨⟨x - C.differential y, h2, h1⟩, (Submodule.Quotient.eq _).2 ⟨-y, ?_⟩⟩
    simp
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, hx, h1, h2⟩ := h.exists_sub_eq hk hk' hk'' y.2
    exact ⟨⟨x, h1, hx⟩, (Submodule.Quotient.eq _).2 h2⟩
  have hfg : LinearMap.ker f = LinearMap.ker g := by
    ext x
    have h1 : f x = 0 ↔ (x : C.Generator →₀ R) ∈ LinearMap.range C.differential :=
      Submodule.Quotient.mk_eq_zero _
    have h2 : g x = 0 ↔ T x ∈ LinearMap.range K.differential := Submodule.Quotient.mk_eq_zero _
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h1, h2, h.range_iff hk hk' hk'' x.2.2 x.2.1]
  have e₁ := f.quotKerEquivOfSurjective hf
  have e₂ := g.quotKerEquivOfSurjective hg
  rw [hfg] at e₁
  exact ⟨e₁.symm.trans e₂⟩

/-- The homology in all degrees is the direct sum of the homologies in the degrees. -/
theorem nonempty_dfinsupp_equiv (K : LevelComplex N R) {m : ZMod N → ℤ}
    (hm : ∀ j, (m j : ZMod N) = j) :
    Nonempty ((Π₀ j, K.homology (m j)) ≃ₗ[R] K.totalHomology) := by
  let (j : ZMod N) : AddCommGroup ↥(K.cycles (m j)) := Submodule.addCommGroup _
  let : AddCommGroup ↥(LinearMap.ker K.differential) := Submodule.addCommGroup _
  let i (j : ZMod N) : K.cycles (m j) →ₗ[R] LinearMap.ker K.differential :=
    Submodule.inclusion inf_le_left
  let p (j : ZMod N) : LinearMap.ker K.differential →ₗ[R] K.cycles (m j) :=
    { toFun x := ⟨x.1.filter fun y => K.degree y = m j, by
        rw [SetLike.mem_coe, LinearMap.mem_ker, differential_filter, LinearMap.mem_ker.1 x.2,
          filter_zero], K.filter_mem_chains (m j) x⟩
      map_add' x y := Subtype.ext (filter_add ..)
      map_smul' r x := Subtype.ext (filter_smul ..) }
  let ι (j : ZMod N) : K.homology (m j) →ₗ[R] K.totalHomology :=
    Submodule.mapQ _ _ (i j) fun x hx => hx
  let π (j : ZMod N) : K.totalHomology →ₗ[R] K.homology (m j) :=
    Submodule.mapQ _ _ (p j) (by
      rintro x ⟨y, hy⟩
      refine ⟨y.filter fun z => K.degree z = m j + 1, ?_⟩
      rw [differential_filter, add_sub_cancel_right, hy]
      rfl)
  have hπ (j : ZMod N) : π j ∘ₗ DFinsupp.lsum ℕ ι = DFinsupp.lapply j := by
    refine DFinsupp.lhom_ext fun l z => ?_
    rw [LinearMap.comp_apply, DFinsupp.lsum_single, DFinsupp.lapply_apply]
    obtain rfl | hlj := eq_or_ne l j
    · rw [DFinsupp.single_eq_same]
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact congrArg (Submodule.mkQ _) (Subtype.ext (filter_eq_self x.2.2))
    · rw [DFinsupp.single_eq_of_ne hlj.symm]
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      have h1 : p j (i l x) = 0 := Subtype.ext <| (filter_eq_zero_iff _ _).2 fun y hy => by
        by_contra h
        have h2 : K.degree y = m l := x.2.2 (mem_support_iff.2 h)
        exact hlj ((hm l).symm.trans (h2.symm.trans (hy.trans (hm j))))
      exact congrArg (Submodule.mkQ _) h1
  refine ⟨.ofBijective (DFinsupp.lsum ℕ ι) ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun u hu => DFinsupp.ext fun j => ?_
    have := congr($(hπ j) u)
    rwa [LinearMap.comp_apply, hu, map_zero, eq_comm] at this
  · intro z
    let q : LinearMap.ker K.differential →ₗ[R] K.totalHomology := Submodule.mkQ _
    let q' (j : ZMod N) : K.cycles (m j) →ₗ[R] K.homology (m j) := Submodule.mkQ _
    obtain ⟨x, rfl⟩ : ∃ x, q x = z := Submodule.mkQ_surjective _ z
    have h1 (j : ZMod N) : DFinsupp.lsum ℕ ι (DFinsupp.single j (q' j (p j x))) = q (i j (p j x)) :=
      DFinsupp.lsum_single ..
    have h2 : ∑ j ∈ x.1.support.image K.degree, i j (p j x) = x := by
      refine Subtype.ext (Finsupp.ext fun y => ?_)
      rw [AddSubmonoidClass.coe_finsetSum, finsetSum_apply]
      by_cases hy : y ∈ x.1.support
      · rw [Finset.sum_eq_single_of_mem (K.degree y) (Finset.mem_image_of_mem _ hy)]
        · exact filter_apply_pos (fun z => K.degree z = m (K.degree y)) _ (hm _).symm
        · exact fun j _ hj => filter_apply_neg (fun z => K.degree z = m j) _ fun h =>
            hj ((hm j).symm.trans h.symm)
      · rw [notMem_support_iff.1 hy]
        refine Finset.sum_eq_zero fun j _ => ?_
        exact (filter_apply ..).trans (by rw [notMem_support_iff.1 hy, ite_self])
    exact ⟨∑ j ∈ x.1.support.image K.degree, DFinsupp.single j (q' j (p j x)), by
      rw [map_sum, Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, h2]⟩

/-- **Isomorphisms in every degree** give an isomorphism of the homologies in all degrees. -/
theorem nonempty_totalHomology_equiv (h : ∀ k, Nonempty (K.homology k ≃ₗ[R] K'.homology k)) :
    Nonempty (K.totalHomology ≃ₗ[R] K'.totalHomology) := by
  have hm (j : ZMod N) : ((Function.surjInv ZMod.intCast_surjective j : ℤ) : ZMod N) = j :=
    Function.surjInv_eq _ j
  obtain ⟨e⟩ := K.nonempty_dfinsupp_equiv hm
  obtain ⟨e'⟩ := K'.nonempty_dfinsupp_equiv hm
  exact ⟨e.symm.trans ((DFinsupp.mapRange.linearEquiv fun j => (h _).some).trans e')⟩

end MonopoleFloer.LevelComplex
