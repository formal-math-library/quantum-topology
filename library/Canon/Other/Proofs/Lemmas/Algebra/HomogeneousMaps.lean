import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-!
# Injective homogeneous maps

An injective linear map that carries the piece of degree `p` to the piece of degree `p + d` detects
the pieces: if the source is spanned by its pieces and those of the target are independent, an
element with image in degree `p + d` has degree `p`. The hypotheses pass to finite products with
shifted degrees.

## Main statements

* `Submodule.mem_of_map_mem_of_injective`: the detection.
* `Submodule.exists_projection`: projections to the pieces.
* `Submodule.iSup_prod_pi_eq_top`, `Submodule.iSupIndep_prod_pi`: products with shifts.
-/

noncomputable section

namespace Submodule

variable {k M N : Type*} [Ring k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {G : Type*} [AddCommGroup G] {P : G → Submodule k M} {Q : G → Submodule k N}

/-- An injective homogeneous map detects the degree. -/
theorem mem_of_map_mem_of_injective (hP : iSup P = ⊤) (hQ : iSupIndep Q) {f : M →ₗ[k] N}
    (hf : Function.Injective f) {d : G} (hd : ∀ p, ∀ m ∈ P p, f m ∈ Q (p + d)) {p : G} {m : M}
    (h : f m ∈ Q (p + d)) : m ∈ P p := by
  classical
  have hm : m ∈ P p ⊔ ⨆ (q) (_ : q ≠ p), P q := by
    rw [← iSup_split_single P p, hP]
    trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hm
  have hfb : f b ∈ ⨆ (q) (_ : q ≠ p + d), Q q :=
    (iSup₂_le fun q hq y hy => mem_iSup_of_mem (q + d)
      (mem_iSup_of_mem (fun e => hq (add_right_cancel e)) (hd q y hy)) :
      ⨆ (q) (_ : q ≠ p), P q ≤ (⨆ (q) (_ : q ≠ p + d), Q q).comap f) hb
  have hfb' : f b ∈ Q (p + d) := by
    have := sub_mem h (hd p a ha)
    rwa [map_add, add_sub_cancel_left] at this
  have : f b = 0 := (disjoint_def.1 (hQ (p + d))) _ hfb' hfb
  rw [(injective_iff_map_eq_zero f).1 hf b this, add_zero]
  exact ha

omit [AddCommGroup G] in
/-- Independent pieces that span have projections. -/
theorem exists_projection (hP : iSupIndep P) (hP' : iSup P = ⊤) :
    ∃ π : G → M →ₗ[k] M, (∀ p m, π p m ∈ P p) ∧ (∀ p, ∀ m ∈ P p, π p m = m) ∧
      ∀ p q, q ≠ p → ∀ m ∈ P q, π p m = 0 := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap P)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hP hP')
  have he : ∀ q, ∀ m (hm : m ∈ P q), e.symm m = DirectSum.of (fun p => P p) q ⟨m, hm⟩ :=
    fun q m hm => e.symm_apply_eq.2 (DirectSum.coeLinearMap_of P q ⟨m, hm⟩).symm
  refine ⟨fun p => (P p).subtype ∘ₗ DirectSum.component k G (fun p => P p) p ∘ₗ e.symm.toLinearMap,
    fun p m => ((e.symm m) p).2, fun p m hm => ?_, fun p q hqp m hm => ?_⟩
  · show (((e.symm m) p : P p) : M) = m
    rw [he p m hm, DirectSum.of_eq_same]
  · show (((e.symm m) p : P p) : M) = 0
    rw [he q m hm, DirectSum.of_eq_of_ne _ _ _ hqp.symm, ZeroMemClass.coe_zero]

variable {ι : Type*}

/-- The pieces of a product with shifted degrees span it. -/
theorem iSup_prod_pi_eq_top [Finite ι] (hP : iSup P = ⊤) (hQ : iSup Q = ⊤) (s : ι → G) :
    ⨆ p, (P p).prod (pi Set.univ fun m => Q (p + s m)) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine eq_top_iff.2 fun x _ => ?_
  have h1 : (⨆ p, P p) ≤ (⨆ p, (P p).prod (pi Set.univ fun m => Q (p + s m))).comap
      (LinearMap.inl k M (ι → N)) := iSup_le fun p y hy =>
    mem_iSup_of_mem p ⟨hy, fun _ _ => zero_mem _⟩
  have h2 : ∀ i : ι, (⨆ p, Q p) ≤ (⨆ p, (P p).prod (pi Set.univ fun m => Q (p + s m))).comap
      (LinearMap.inr k M (ι → N) ∘ₗ LinearMap.single k (fun _ => N) i) := fun i =>
    iSup_le fun q y hy => mem_iSup_of_mem (q - s i) ⟨zero_mem _, fun j _ => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hy
      · simp [hj]⟩
  rw [show x = (x.1, 0) + ∑ i, ((0 : M), Pi.single i (x.2 i)) from Prod.ext
    (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, Finset.univ_sum_single])]
  exact add_mem (h1 (hP ▸ trivial)) (sum_mem fun i _ => h2 i (hQ ▸ trivial))

/-- The pieces of a product with shifted degrees are independent. -/
theorem iSupIndep_prod_pi (hP : iSupIndep P) (hQ : iSupIndep Q) (s : ι → G) :
    iSupIndep fun p => (P p).prod (pi Set.univ fun m => Q (p + s m)) := by
  refine iSupIndep_def.2 fun p => disjoint_def.2 fun x hx hx' => Prod.ext ?_ (funext fun i => ?_)
  · exact disjoint_def.1 (hP p) _ hx.1 ((iSup₂_le fun q hq y hy =>
      mem_iSup_of_mem q (mem_iSup_of_mem hq hy.1) :
      (⨆ (q) (_ : q ≠ p), (P q).prod (pi Set.univ fun m => Q (q + s m))) ≤
        (⨆ (q) (_ : q ≠ p), P q).comap (LinearMap.fst k M (ι → N))) hx')
  · exact disjoint_def.1 (hQ (p + s i)) _ (hx.2 i trivial) ((iSup₂_le fun q hq y hy =>
      mem_iSup_of_mem (q + s i) (mem_iSup_of_mem (fun e => hq (add_right_cancel e))
        (hy.2 i trivial)) :
      (⨆ (q) (_ : q ≠ p), (P q).prod (pi Set.univ fun m => Q (q + s m))) ≤
        (⨆ (q) (_ : q ≠ p + s i), Q q).comap
          (LinearMap.proj i ∘ₗ LinearMap.snd k M (ι → N))) hx')

end Submodule

end
