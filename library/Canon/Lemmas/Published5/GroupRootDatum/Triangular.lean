/-
Triangular decomposition for raising and lowering elements.
-/
import Canon.Lemmas.Lie.SplitReductive.Basic
import Mathlib.Algebra.Lie.Weights.Basic

/-!
# Triangular decomposition

* `Published5.GroupRootDatum.exists_triangular`: raising and lowering elements whose mutual brackets
  lie in a subalgebra that scales them generate by sums.
* `Published5.GroupRootDatum.lieSpan_le_iSup_rootVectors`,
  `Published5.GroupRootDatum.exists_eq_of_mem_iSup_rootVectors`: the roots of such sums.
-/

open Lie.SplitReductive

noncomputable section

namespace Published5.GroupRootDatum

section Triangular

variable {ι g : Type*} [LieRing g] [LieAlgebra ℂ g] {H : LieSubalgebra ℂ g}

/-- A subalgebra that scales some elements normalises the subalgebra that they generate. -/
theorem lie_mem_lieSpan {e : ι → g} (he : ∀ h ∈ H, ∀ i, ∃ c : ℂ, ⁅h, e i⁆ = c • e i) {h x : g}
    (hh : h ∈ H) (hx : x ∈ LieSubalgebra.lieSpan ℂ g (Set.range e)) :
    ⁅h, x⁆ ∈ LieSubalgebra.lieSpan ℂ g (Set.range e) := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc⟩ := he h hh i
    rw [hc]
    exact LieSubalgebra.smul_mem _ _ (LieSubalgebra.subset_lieSpan ⟨i, rfl⟩)
  | zero => rw [lie_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul c x _ hx => rw [lie_smul]; exact LieSubalgebra.smul_mem _ _ hx
  | lie x y hx hy hx' hy' =>
    rw [leibniz_lie]
    exact add_mem (LieSubalgebra.lie_mem _ hx' hy) (LieSubalgebra.lie_mem _ hx hy')

/-- Bracketing with a raising element maps the lowering subalgebra into its sum with `H`. -/
theorem lie_mem_sup {e f : ι → g} (hf : ∀ h ∈ H, ∀ i, ∃ c : ℂ, ⁅h, f i⁆ = c • f i)
    (hef : ∀ i j, ⁅e i, f j⁆ ∈ H) (i : ι) {x : g}
    (hx : x ∈ LieSubalgebra.lieSpan ℂ g (Set.range f)) :
    ⁅e i, x⁆ ∈ (LieSubalgebra.lieSpan ℂ g (Set.range f)).toSubmodule ⊔ H.toSubmodule := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.mem_sup_right (hef i j)
  | zero => rw [lie_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul c x _ hx => rw [lie_smul]; exact Submodule.smul_mem _ _ hx
  | lie x y hx hy hx' hy' =>
    obtain ⟨a, ha, h, hh, h1⟩ := Submodule.mem_sup.1 hx'
    obtain ⟨a', ha', h', hh', h2⟩ := Submodule.mem_sup.1 hy'
    rw [leibniz_lie, ← h1, ← h2, add_lie, lie_add, ← lie_skew x h']
    refine Submodule.mem_sup_left (add_mem (add_mem (LieSubalgebra.lie_mem _ ha hy)
      (lie_mem_lieSpan hf hh hy)) (add_mem (LieSubalgebra.lie_mem _ hx ha') (neg_mem
        (lie_mem_lieSpan hf hh' hx))))

/-- **Triangular decomposition.** -/
theorem exists_triangular {e f : ι → g} (he : ∀ h ∈ H, ∀ i, ∃ c : ℂ, ⁅h, e i⁆ = c • e i)
    (hf : ∀ h ∈ H, ∀ i, ∃ c : ℂ, ⁅h, f i⁆ = c • f i) (hef : ∀ i j, ⁅e i, f j⁆ ∈ H)
    (hgen : LieSubalgebra.lieSpan ℂ g ((H : Set g) ∪ Set.range e ∪ Set.range f) = ⊤) :
    (LieSubalgebra.lieSpan ℂ g (Set.range e)).toSubmodule ⊔ H.toSubmodule ⊔
      (LieSubalgebra.lieSpan ℂ g (Set.range f)).toSubmodule = ⊤ := by
  set E := LieSubalgebra.lieSpan ℂ g (Set.range e)
  set F := LieSubalgebra.lieSpan ℂ g (Set.range f)
  set N := E.toSubmodule ⊔ H.toSubmodule ⊔ F.toSubmodule with hN
  have hEN : E.toSubmodule ≤ N := le_sup_left.trans le_sup_left
  have hHN : H.toSubmodule ≤ N := le_sup_right.trans le_sup_left
  have hFN : F.toSubmodule ≤ N := le_sup_right
  have hEm : ∀ i, e i ∈ E := fun i => LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  have hFm : ∀ i, f i ∈ F := fun i => LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
  have hstab : ∀ y ∈ (H : Set g) ∪ Set.range e ∪ Set.range f, ∀ x ∈ N, ⁅y, x⁆ ∈ N := by
    intro y hy x hx
    obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hu
    rw [lie_add, lie_add]
    rcases hy with (hy | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact add_mem (add_mem (hEN (lie_mem_lieSpan he hy ha)) (hHN (H.lie_mem hy hc)))
        (hFN (lie_mem_lieSpan hf hy hb))
    · refine add_mem (add_mem (hEN (E.lie_mem (hEm i) ha)) (hEN ?_))
        (sup_le hFN hHN (lie_mem_sup hf hef i hb))
      rw [← lie_skew]
      exact neg_mem (lie_mem_lieSpan he hc (hEm i))
    · refine add_mem (add_mem (sup_le hEN hHN (lie_mem_sup he (fun j k => ?_) i ha)) (hFN ?_))
        (hFN (F.lie_mem (hFm i) hb))
      · rw [← lie_skew]
        exact neg_mem (hef k j)
      · rw [← lie_skew]
        exact neg_mem (lie_mem_lieSpan hf hc (hFm i))
  have hall : ∀ y x : g, x ∈ N → ⁅y, x⁆ ∈ N := fun y x hx => by
    have hy : y ∈ LieSubalgebra.lieSpan ℂ g ((H : Set g) ∪ Set.range e ∪ Set.range f) := by
      rw [hgen]; trivial
    induction hy using LieSubalgebra.lieSpan_induction generalizing x with
    | mem y hy => exact hstab y hy x hx
    | zero => rw [zero_lie]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_lie]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy => rw [smul_lie]; exact Submodule.smul_mem _ _ (hy x hx)
    | lie y z _ _ hy hz => rw [lie_lie]; exact sub_mem (hy _ (hz x hx)) (hz _ (hy x hx))
  let M : LieSubalgebra ℂ g := { N with lie_mem' := fun {x y} _ hy => hall x y hy }
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ LieSubalgebra.lieSpan ℂ g ((H : Set g) ∪ Set.range e ∪ Set.range f) := by
    rw [hgen]; trivial
  refine (LieSubalgebra.lieSpan_le (K := M)).2 ?_ hx
  rintro _ ((hy | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [hHN hy, hEN (hEm i), hFN (hFm i)]

/-- The subalgebra that root vectors generate lies in the sum of the root spaces of the sums of
their roots. -/
theorem lieSpan_le_iSup_rootVectors [Fintype ι] {α : ι → Module.Dual ℂ H} {e : ι → g}
    (he : ∀ i, e i ∈ rootVectors H (α i)) :
    (LieSubalgebra.lieSpan ℂ g (Set.range e)).toSubmodule ≤
      ⨆ c : ι → ℕ, rootVectors H (∑ i, c i • α i) := by
  classical
  set N := ⨆ c : ι → ℕ, rootVectors H (∑ i, c i • α i) with hN
  have hlie : ∀ x ∈ N, ∀ y ∈ N, ⁅x, y⁆ ∈ N := by
    intro x hx y hy
    induction hx using Submodule.iSup_induction' with
    | mem c x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem c' y hy =>
        refine Submodule.mem_iSup_of_mem (c + c') ?_
        have h := lie_mem_rootVectors hx hy
        rwa [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ =>
          (add_smul (c i) (c' i) (α i)).symm] at h
      | zero => rw [lie_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
    | zero => rw [zero_lie]; exact zero_mem _
    | add x z _ _ hx hz => rw [add_lie]; exact add_mem hx hz
  let M : LieSubalgebra ℂ g := { N with lie_mem' := fun {x y} hx hy => hlie x hx y hy }
  refine (LieSubalgebra.lieSpan_le (K := M)).2 ?_
  rintro _ ⟨i, rfl⟩
  refine Submodule.mem_iSup_of_mem (Pi.single i 1) ?_
  rw [show ∑ j, (Pi.single i 1 : ι → ℕ) j • α j = α i by simp [Pi.single_apply]]
  exact he i

/-- A root vector in a sum of root spaces has one of their roots. -/
theorem exists_eq_of_mem_iSup_rootVectors [IsLieAbelian H] {κ : Type*} {χ : κ → Module.Dual ℂ H}
    {β : Module.Dual ℂ H} {x : g} (hx : x ∈ rootVectors H β) (hx0 : x ≠ 0)
    (h : x ∈ ⨆ k, rootVectors H (χ k)) : ∃ k, β = χ k := by
  by_contra! hne
  have hle : ∀ ψ : Module.Dual ℂ H,
      rootVectors H ψ ≤ (LieModule.genWeightSpace g (ψ : H → ℂ)).toSubmodule := fun ψ y hy => by
    rw [LieSubmodule.mem_toSubmodule, LieModule.mem_genWeightSpace]
    exact fun u => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply]
      exact sub_eq_zero.2 (mem_rootVectors.1 hy u)⟩
  have hind := (LieModule.iSupIndep_genWeightSpace ℂ H g) (β : H → ℂ)
  have h2 : x ∈ ⨆ (ψ : H → ℂ) (_ : ψ ≠ β), LieModule.genWeightSpace g ψ := by
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule]
    refine (iSup_le fun k => ?_ : ⨆ k, rootVectors H (χ k) ≤ _) h
    refine le_iSup_of_le (χ k : H → ℂ) ?_
    rw [LieSubmodule.iSup_toSubmodule]
    exact le_iSup_of_le (fun e => hne k (DFunLike.coe_injective e.symm)) (hle _)
  exact hx0 ((LieSubmodule.mem_bot x).1 (hind.le_bot ⟨hle β hx, h2⟩))

end Triangular

end Published5.GroupRootDatum
