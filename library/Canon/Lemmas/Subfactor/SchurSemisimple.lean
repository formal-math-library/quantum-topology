import Canon.Lemmas.Subfactor.LeftMaschke
import Canon.Lemmas.Subfactor.BimodulePowers

/-!
# Semisimplicity of the tensor powers as bimodules over `N` or `M` on either side

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` and a finite dual basis of
`M` over `N` whose index is an invertible scalar. If the tensor powers `M ⊗_N ⋯ ⊗_N M` are
semisimple with ranks as `N`-`N` bimodules (`Subfactor.IsRankedSemisimple`), then they are
semisimple, finitely generated and with scalar endomorphisms on their simple sub-bimodules
(`Subfactor.TensorPowerSucc.IsSchurSemisimple`) as bimodules over `P` and `Q`, for each of `P`, `Q`
equal to `N` or to the whole algebra.

## Main results

* `Subfactor.TensorPowerSucc.isSchurSemisimple_of_isRankedSemisimple`: from semisimplicity with
  ranks.
* `Subfactor.TensorPowerSucc.IsSchurSemisimple.top_left`: from `N`-`Q` bimodules to `M`-`Q`
  bimodules.
* `Subfactor.TensorPowerSucc.isSchurSemisimple_of_forall_isRankedSemisimple`: the four cases
  together.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

namespace TensorPowerSucc

/-- Tensor powers that are semisimple with ranks as `N`-`Q` bimodules are semisimple in the
sense of `Subfactor.TensorPowerSucc.IsSchurSemisimple`: the ranks are forgotten. -/
theorem isSchurSemisimple_of_isRankedSemisimple {Q : Subalgebra ℂ M} {hNQ : N ≤ Q} {τ : ↥N →+ ℂ}
    (h : ∀ k : ℕ, IsRankedSemisimple N hNQ τ (TensorPowerSucc N k)) : IsSchurSemisimple N N Q :=
  fun k => ⟨(h k).1, (h k).2.1, fun S hS => ((h k).2.2 S hS).1⟩

section Left

variable {Q : Subalgebra ℂ M}

/-- An element of the restriction of an `M`-`Q` sub-bimodule, as an element of the
sub-bimodule. -/
def ofRestrictLeft {k : ℕ}
    {S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (w : ↥(restrictLeft Q S)) : ↥S :=
  ⟨w.1, (mem_restrictLeft Q).1 w.2⟩

/-- A map of `M`-`Q` bimodules of an `M`-`Q` sub-bimodule of a tensor power, as a map of `N`-`Q`
bimodules of its restriction. -/
noncomputable def restrictLeftEnd {k : ℕ}
    {S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (g : ↥S →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥S) :
    ↥(restrictLeft Q S) →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥(restrictLeft Q S) :=
  linearMapOfTmul (A := ↥N) (B := (↥Q)ᵐᵒᵖ)
    (AddMonoidHom.mk' (fun w => (⟨(g (ofRestrictLeft w) : TensorPowerSucc N k),
        (mem_restrictLeft Q).2 (g (ofRestrictLeft w)).2⟩ : ↥(restrictLeft Q S)))
      (fun w w' => Subtype.ext (by
        show (g (ofRestrictLeft (w + w')) : TensorPowerSucc N k) =
          (g (ofRestrictLeft w) : TensorPowerSucc N k) +
            (g (ofRestrictLeft w') : TensorPowerSucc N k)
        have h : ofRestrictLeft (w + w') = ofRestrictLeft w + ofRestrictLeft w' := rfl
        rw [h, map_add, Submodule.coe_add])))
    (fun a q w => Subtype.ext (by
      show (g (ofRestrictLeft ((a ⊗ₜ[ℂ] q : ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) • w)) : TensorPowerSucc N k) =
        (a ⊗ₜ[ℂ] q : ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) • (g (ofRestrictLeft w) : TensorPowerSucc N k)
      have h : ofRestrictLeft ((a ⊗ₜ[ℂ] q : ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) • w) =
          ((⟨(a : M), Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] q :
            ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • ofRestrictLeft w := rfl
      rw [h, g.map_smul, Submodule.coe_smul]
      rfl))

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) {r : ℂ} (hr : r ≠ 0)
  (hbr : ∑ j, b j * bs j = r • (1 : M))

set_option maxSynthPendingDepth 2 in
include hEN hb hbs hr hbr in
/-- For a subalgebra `N` of `M` with a dual basis whose index is an invertible scalar: tensor
powers that are semisimple, finitely generated and with scalar endomorphisms on their simple
sub-bimodules as `N`-`Q` bimodules are so as `M`-`Q` bimodules. -/
theorem IsSchurSemisimple.top_left (h : IsSchurSemisimple N N Q) : IsSchurSemisimple N ⊤ Q := by
  intro k
  obtain ⟨hss, hfin, hsimple⟩ := h k
  refine ⟨isSemisimpleModule_top_left hEN b bs hb hbs hr hbr k, ?_, fun S hS g => ?_⟩
  · obtain ⟨s, hs⟩ := Module.finite_def.1 hfin
    refine Module.finite_def.2 ⟨s, eq_top_iff.2 fun x _ => ?_⟩
    have h1 : Submodule.span (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (s : Set (TensorPowerSucc N k)) ≤
        restrictLeft Q (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ)
          (s : Set (TensorPowerSucc N k))) :=
      Submodule.span_le.2 fun y hy => Submodule.subset_span hy
    exact h1 (hs ▸ Submodule.mem_top)
  · obtain ⟨m, S', e, hS'⟩ := exists_simple_decomposition_submodule (R := ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ)
      (restrictLeft Q S)
    have hfinEnd : Module.Finite ℂ
        (↥(restrictLeft Q S) →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥(restrictLeft Q S)) :=
      Canon.finite_end_of_simple_decomposition (K := ℂ) (R := ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ)
        (W := ↥(restrictLeft Q S)) (S := fun i => ↥(S' i)) e hS'
        fun i => hsimple (S' i) (hS' i)
    exact exists_eq_smul_id_of_finite_end (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ)
      (R₂ := ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (X := ↥S) (W := ↥(restrictLeft Q S))
      { toFun := fun s => ⟨s.1, (mem_restrictLeft Q).2 s.2⟩
        invFun := ofRestrictLeft
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl } (fun _ _ => rfl) g (restrictLeftEnd g) fun _ => rfl

include hEN hb hbs hr hbr in
/-- For a subalgebra `N` of `M` with a dual basis whose index is an invertible scalar, whose
tensor powers are semisimple with ranks as `N`-`N` bimodules: the tensor powers are semisimple,
finitely generated and with scalar endomorphisms on their simple sub-bimodules as bimodules over
`P` and `Q`, for each of `P` and `Q` equal to `N` or to the whole algebra. -/
theorem isSchurSemisimple_of_forall_isRankedSemisimple {τ : ↥N →+ ℂ}
    (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl τ (TensorPowerSucc N k)) :
    IsSchurSemisimple N N N ∧ IsSchurSemisimple N N ⊤ ∧ IsSchurSemisimple N ⊤ N ∧
      IsSchurSemisimple N ⊤ ⊤ := by
  have hNN : IsSchurSemisimple N N N := isSchurSemisimple_of_isRankedSemisimple hX
  have hNM : IsSchurSemisimple N N ⊤ :=
    isSchurSemisimple_of_isRankedSemisimple (hNQ := le_top) (τ := τ) fun k =>
      isRankedSemisimple_top (l := k.succPNat) hEN b bs hb hbs hr hbr (hX k)
  exact ⟨hNN, hNM, hNN.top_left hEN b bs hb hbs hr hbr, hNM.top_left hEN b bs hb hbs hr hbr⟩

end Left

end TensorPowerSucc

end Subfactor
