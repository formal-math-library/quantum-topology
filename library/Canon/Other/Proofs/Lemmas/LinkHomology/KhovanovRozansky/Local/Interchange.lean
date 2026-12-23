import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InsideWords

/-!
# Maps of two tangles apart interchange

Two tangles in one marked diagram are changed one after the other, in either order, by maps that
are pure in the tangle they change, linear over the other tangle and act as one map on the chains
of each tangle. The two composites differ by the sign of the parities of the changes.

## Main results

* `LinkMarking.chain_induction`: what the generators of the chains of a diagram generate;
* `TangleEmbedding.comp_eq_smul_comp`: the two orders differ by a sign.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial Outside

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D)

lemma rowUp_eq_stateRowUp (r : Fin μ.numRows) (v : μ.Chain) :
    μ.rowUp r v = (Marking.stateRowUp μ r v : μ.Chain) :=
  funext fun s => μ.rowUp_apply_eq_koszulTerm r v s

lemma wideUp_eq_stateWideUp (x : Fin D.numCrossings) (v : μ.Chain) :
    μ.wideUp x v = (Marking.stateWideUp μ x v : μ.Chain) := by
  funext s
  rw [μ.wideUp_apply]
  show _ = if x ∈ s then (koszulSign s x : μ.Ring) • v (symmDiff s {x}) else 0
  split
  · funext S
    simp only [Pi.smul_apply, Algebra.smul_def, map_koszulSign]
  · rfl

/-- What holds of the empty chain and is kept by sums, rational multiples, the marks and the
operators of the rows and crossings holds of every chain. -/
theorem chain_induction {motive : μ.Chain → Prop} (vac : motive μ.baseChain)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u + v))
    (rat : ∀ (q : ℚ) v, motive v → motive (q • v))
    (mark : ∀ m v, motive v → motive ((X m : μ.Ring) • v))
    (row : ∀ r v, motive v → motive (μ.rowUp r v))
    (wide : ∀ x v, motive v → motive (μ.wideUp x v)) (v : μ.Chain) : motive v := by
  classical
  have hpoly : ∀ (P : μ.Ring) (w : μ.Chain), motive w → motive (P • w) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C q =>
      intro w hw
      obtain ⟨r, rfl⟩ := C_surjective (Fin 0) q
      rw [show (C (C r) : μ.Ring) = algebraMap ℚ μ.Ring r from rfl, algebraMap_smul]
      exact rat r w hw
    | add P Q hP hQ => exact fun w hw => by rw [add_smul]; exact add _ _ (hP w hw) (hQ w hw)
    | mul_X P m hP => exact fun w hw => by rw [mul_smul]; exact hP _ (mark m w hw)
  refine (Marking.sum_single (ν := μ) v) ▸ ?_
  refine Finset.sum_induction _ motive add zero fun t _ =>
    Finset.sum_induction _ motive add zero fun S _ => ?_
  exact Marking.induction_single (ν := μ) (motive := fun _ _ => motive) vac
    (fun P _ _ w hw => hpoly P w hw)
    (fun r _ _ w hw => μ.rowUp_eq_stateRowUp r w ▸ row r w hw)
    (fun x _ _ w hw => μ.wideUp_eq_stateWideUp x w ▸ wide x w hw) t S _

end LinkMarking

namespace TangleEmbedding

variable {D₀ D₁ D₂ D₃ : LinkDiagram} {μ₀ : LinkMarking D₀} {μ₁ : LinkMarking D₁}
  {μ₂ : LinkMarking D₂} {μ₃ : LinkMarking D₃} {b b' d d' : ℕ} {T : VirtualTangleDiagram b}
  {T' : VirtualTangleDiagram b'} {U : VirtualTangleDiagram d} {U' : VirtualTangleDiagram d'}
  {ν : Marking T} {ν' : Marking T'} {τ : Marking U} {τ' : Marking U'}

variable {ι₀ : TangleEmbedding μ₀ ν} {ι₁ : TangleEmbedding μ₁ ν'} {ι₂ : TangleEmbedding μ₂ ν}
  {ι₃ : TangleEmbedding μ₃ ν'} {κ₀ : TangleEmbedding μ₀ τ} {κ₁ : TangleEmbedding μ₁ τ}
  {κ₂ : TangleEmbedding μ₂ τ'} {κ₃ : TangleEmbedding μ₃ τ'}

/-- Maps of two tangles apart interchange up to the sign of their parities: `f` and `f₂` change the
first tangle by `φ`, `g` and `g₁` the second by `ψ`, each map carries along the tangle that it
leaves, and both composites agree on what is in neither tangle. -/
theorem comp_eq_smul_comp {α β p p' γ δ k k' : ZMod 2} {f : μ₀.Chain →ₗ[ℚ] μ₁.Chain}
    {g₁ : μ₁.Chain →ₗ[ℚ] μ₃.Chain} {g : μ₀.Chain →ₗ[ℚ] μ₂.Chain}
    {f₂ : μ₂.Chain →ₗ[ℚ] μ₃.Chain} {φ : ν.StateChain → ν'.StateChain}
    {ψ : τ.StateChain → τ'.StateChain}
    (hf : ∀ w, f (ι₀.extend w) = ι₁.extend (φ w))
    (hf₂ : ∀ w, f₂ (ι₂.extend w) = ι₃.extend (φ w))
    (hg : ∀ w, g (κ₀.extend w) = κ₂.extend (ψ w))
    (hg₁ : ∀ w, g₁ (κ₁.extend w) = κ₃.extend (ψ w))
    (hφ : ∀ a c w, ν.HasParities a c w → ν'.HasParities (a + α) (c + γ) (φ w))
    (hψ : ∀ a c w, τ.HasParities a c w → τ'.HasParities (a + β) (c + δ) (ψ w))
    (hfκ : Intertwines κ₀ κ₁ p k f) (hf₂κ : Intertwines κ₂ κ₃ p k f₂)
    (hgι : Intertwines ι₀ ι₂ p' k' g) (hg₁ι : Intertwines ι₁ ι₃ p' k' g₁)
    (hrow : ∀ r, r ∈ Set.range ι₀.row ∨ r ∈ Set.range κ₀.row ∨
      ∃ R : μ₃.Chain →ₗ[ℚ] μ₃.Chain, ∀ v, g₁ (f (μ₀.rowUp r v)) = R (g₁ (f v)) ∧
        f₂ (g (μ₀.rowUp r v)) = R (f₂ (g v)))
    (hwide : ∀ x, x ∈ Set.range ι₀.crossing ∨ x ∈ Set.range κ₀.crossing ∨
      ∃ R : μ₃.Chain →ₗ[ℚ] μ₃.Chain, ∀ v, g₁ (f (μ₀.wideUp x v)) = R (g₁ (f v)) ∧
        f₂ (g (μ₀.wideUp x v)) = R (f₂ (g v)))
    (hmark : ∀ m, m ∈ Set.range ι₀.mark ∨ m ∈ Set.range κ₀.mark ∨
      ∃ R : μ₃.Chain →ₗ[ℚ] μ₃.Chain, ∀ v, g₁ (f ((X m : μ₀.Ring) • v)) = R (g₁ (f v)) ∧
        f₂ (g ((X m : μ₀.Ring) • v)) = R (f₂ (g v))) :
    g₁ ∘ₗ f = (-1 : ℚ) ^ (α * p' + β * p + α * β + γ * k' + δ * k + γ * δ).val • f₂ ∘ₗ g := by
  set ε : ℚ := (-1 : ℚ) ^ (α * p' + β * p + α * β + γ * k' + δ * k + γ * δ).val
  suffices h : ∀ v a c w A A' b e u B B', InsideWord ι₀ ι₂ a c w A A' →
      InsideWord κ₀ κ₁ b e u B B' → g₁ (f (A (B v))) = ε • f₂ (g (A (B v))) from
    LinearMap.ext fun v => h v 0 0 _ _ _ 0 0 _ _ _ .one .one
  intro v
  induction v using μ₀.chain_induction with
  | zero => intros; simp
  | add u v hu hv =>
    intro a c w A A' b e x B B' hA hB
    simp only [map_add, smul_add, hu a c w A A' b e x B B' hA hB, hv a c w A A' b e x B B' hA hB]
  | rat q v hv =>
    intro a c w A A' b e u B B' hA hB
    simp only [map_smul, hv a c w A A' b e u B B' hA hB]
    exact smul_comm _ _ _
  | vac =>
    intro a c w A A' b e u B B' hA hB
    obtain ⟨E, E₃, hE⟩ := exists_insideWord ι₁ ι₃ (φ w) (hφ a c w hA.hasParities)
    obtain ⟨G, G₃, hG⟩ := exists_insideWord κ₂ κ₃ (ψ u) (hψ b e u hB.hasParities)
    have hl : g₁ (f (A (B μ₀.baseChain))) = ((-1 : ℚ) ^ (a * b + c * e).val *
        (-1) ^ (b * p + e * k).val * (-1) ^ (b * (a + α) + e * (c + γ)).val *
        (-1) ^ ((a + α) * p' + (c + γ) * k').val) • E₃ (G₃ μ₃.baseChain) := by
      rw [hA.comm hB, map_smul, map_smul, hB.map_apply hfκ, map_smul, hA.apply_vacuum.1, hf,
        ← hE.apply_vacuum.1, (InsideWord.comm (κ := ι₁) (κ' := ι₃) hB.swap hE), map_smul,
        hE.map_apply hg₁ι, hB.swap.apply_vacuum.1, hg₁, ← hG.apply_vacuum.2]
      simp only [smul_smul, mul_assoc]
    have hr : f₂ (g (A (B μ₀.baseChain))) = ((-1 : ℚ) ^ (a * p' + c * k').val *
        (-1) ^ (a * (b + β) + c * (e + δ)).val * (-1) ^ ((b + β) * p + (e + δ) * k).val *
        (-1) ^ ((b + β) * (a + α) + (e + δ) * (c + γ)).val) • E₃ (G₃ μ₃.baseChain) := by
      rw [hA.map_apply hgι, map_smul, hB.apply_vacuum.1, hg, ← hG.apply_vacuum.1,
        InsideWord.comm (κ := κ₂) (κ' := κ₃) hA.swap hG, map_smul, hG.map_apply hf₂κ,
        hA.swap.apply_vacuum.1, hf₂, ← hE.apply_vacuum.2,
        InsideWord.comm (κ := ι₃) (κ' := ι₁) hG.swap hE.swap]
      simp only [smul_smul, mul_assoc]
    rw [hl, hr, smul_smul]
    congr 1
    have hadd : ∀ x y : ZMod 2, (-1 : ℚ) ^ x.val * (-1) ^ y.val = (-1) ^ (x + y).val :=
      fun x y => (mul_comm _ _).trans (neg_one_pow_val_add x y).symm
    simp only [ε, hadd]
    congr 2
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination -(a * β + c * δ + β * p + δ * k + α * β + γ * δ) * h2
  | mark m v hv =>
    intro a c w A A' b e u B B' hA hB
    rcases hmark m with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨R, hR⟩
    · rw [hB.apply_smul, hA.apply_smul]
      cases i with
      | inl i =>
        rw [← ι₀.eval_X]
        exact hv a c _ _ _ b e u B B' (hA.scale (X i)) hB
      | inr i =>
        rw [← ι₀.eval_C_X]
        exact hv a c _ _ _ b e u B B' (hA.scale (C (X i))) hB
    · rw [hB.apply_smul]
      cases i with
      | inl i =>
        rw [← κ₀.eval_X]
        exact hv a c w A A' b e _ _ _ hA (hB.scale (X i))
      | inr i =>
        rw [← κ₀.eval_C_X]
        exact hv a c w A A' b e _ _ _ hA (hB.scale (C (X i)))
    · rw [hB.apply_smul, hA.apply_smul, (hR _).1, (hR _).2, hv a c w A A' b e u B B' hA hB,
        map_smul]
  | row r v hv =>
    intro a c w A A' b e u B B' hA hB
    rcases hrow r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨R, hR⟩
    · rw [hB.apply_rowUp, map_smul, hA.apply_rowUp]
      have h := hv _ c _ _ _ b e u B B' (hA.row i) hB
      simp only [LinearMap.comp_apply] at h
      simp only [map_smul, h]
      module
    · rw [hB.apply_rowUp, map_smul]
      have h := hv a c w A A' _ e _ _ _ hA (hB.row i)
      simp only [LinearMap.comp_apply] at h
      simp only [map_smul, h]
      exact smul_comm _ _ _
    · rw [hB.apply_rowUp, map_smul, hA.apply_rowUp]
      simp only [map_smul, (hR _).1, (hR _).2, hv a c w A A' b e u B B' hA hB]
      module
  | wide x v hv =>
    intro a c w A A' b e u B B' hA hB
    rcases hwide x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨R, hR⟩
    · rw [hB.apply_wideUp, map_smul, hA.apply_wideUp]
      have h := hv a _ _ _ _ b e u B B' (hA.wide i) hB
      simp only [LinearMap.comp_apply] at h
      simp only [map_smul, h]
      module
    · rw [hB.apply_wideUp, map_smul]
      have h := hv a c w A A' b _ _ _ _ hA (hB.wide i)
      simp only [LinearMap.comp_apply] at h
      simp only [map_smul, h]
      exact smul_comm _ _ _
    · rw [hB.apply_wideUp, map_smul, hA.apply_wideUp]
      simp only [map_smul, (hR _).1, (hR _).2, hv a c w A A' b e u B B' hA hB]
      module

end TangleEmbedding

end Canon.LinkHomology.KhovanovRozansky

end
