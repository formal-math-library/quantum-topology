/-
The edges after a chain of vertex erasures.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceTurns

/-!
# Edges after chains of vertex erasures

A chain of erasures of vertices of valency two joins the edges along the paths through them: the
step `flip ∘ rot` below is the first return of this step above to the darts that are kept.

## Main results

* `VertexChain.step_first_return`: the first return.
* `VertexChain.flip_eq_of_path`: the other end of a path of edges through erased vertices.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- At an erasure of a vertex the step `flip ∘ rot` is the first return. -/
theorem step_first_return_eraseVertex {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (x : D') : ∃ n, ι ((M'.flip * M'.rot) x) = (⇑(M.flip * M.rot))^[n + 1] (ι x) ∧
      ∀ m < n, (⇑(M.flip * M.rot))^[m + 1] (ι x) ∉ Set.range ι := by
  have hr : ι (M'.rot x) = M.rot (ι x) := h.rot_apply x
  have key : ∀ v w : D, M.rot v = w → M.rot (ι x) = M.flip v →
      ι (M'.flip (M'.rot x)) = M.flip w → v ∉ Set.range ι →
      ∃ n, ι ((M'.flip * M'.rot) x) = (⇑(M.flip * M.rot))^[n + 1] (ι x) ∧
        ∀ m < n, (⇑(M.flip * M.rot))^[m + 1] (ι x) ∉ Set.range ι := by
    intro v w hvw hv hw hm
    refine ⟨1, ?_, fun m hm' => ?_⟩
    · simp only [Equiv.Perm.mul_apply, Function.iterate_succ_apply', Function.iterate_zero_apply,
        hw, hv, M.flip_flip, hvw]
    · obtain rfl : m = 0 := by omega
      simpa [Equiv.Perm.mul_apply, hv, M.flip_flip] using hm
  by_cases h₁ : M.rot (ι x) = M.flip d
  · exact key d _ rfl h₁ (h.flip_apply_flip _ (hr.trans h₁)) fun ⟨z, hz⟩ => h.ne_left z hz
  · by_cases h₂ : M.rot (ι x) = M.flip (M.rot d)
    · exact key (M.rot d) d h.rot_rot h₂ (h.flip_apply_flip_rot _ (hr.trans h₂))
        fun ⟨z, hz⟩ => h.ne_right z hz
    · refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
      simp only [Equiv.Perm.mul_apply, Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [h.flip_apply _ (hr ▸ h₁) (hr ▸ h₂), hr]

namespace VertexChain

variable {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {l : List D}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}
  (P : VertexChain k M o base Z M' o' base' Z' ι l T)

include P

/-- **The step `flip ∘ rot` below is the first return of that above.** -/
theorem step_first_return (x : D') :
    ∃ n, ι ((M'.flip * M'.rot) x) = (⇑(M.flip * M.rot))^[n + 1] (ι x) ∧
      ∀ m < n, (⇑(M.flip * M.rot))^[m + 1] (ι x) ∉ Set.range ι := by
  induction P with
  | refl => exact ⟨0, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | step h _ _ _ _ P' ih =>
    obtain ⟨n, hn, hm⟩ := ih x
    obtain ⟨N, hN, hNm⟩ := firstReturn_comp (step_first_return_eraseVertex h) h.injective n _ hm
    exact ⟨N, (congrArg _ hn).trans hN, hNm⟩

/-- **The other end of a path through erased vertices.** -/
theorem flip_eq_of_path {x y : D'} {n : ℕ}
    (hy : (⇑(M.flip * M.rot))^[n] (M.flip (ι x)) = ι y)
    (hm : ∀ m < n, (⇑(M.flip * M.rot))^[m] (M.flip (ι x)) ∉ Set.range ι) : M'.flip x = y := by
  obtain ⟨z, rfl⟩ := M'.rot.surjective x
  obtain ⟨N, hN, hNm⟩ := P.step_first_return z
  have hstep : ∀ i, (⇑(M.flip * M.rot))^[i] (M.flip (ι (M'.rot z))) =
      (⇑(M.flip * M.rot))^[i + 1] (ι z) := fun i => by
    rw [Function.iterate_succ_apply, VertexChain.rot_apply k P, Equiv.Perm.mul_apply]
  rw [hstep] at hy
  simp only [hstep] at hm
  refine VertexChain.injective k P ?_
  rw [Equiv.Perm.mul_apply] at hN
  rcases lt_trichotomy N n with hlt | rfl | hgt
  · exact absurd ⟨_, hN⟩ (hm N hlt)
  · exact hN.trans hy
  · exact absurd ⟨y, hy.symm⟩ (hNm n hgt)

end VertexChain

end ShortProofs.TuraevViroExtended
