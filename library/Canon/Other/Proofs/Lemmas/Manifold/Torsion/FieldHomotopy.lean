import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure

/-!
# Homotopies of fields without zeros

Homotopies of vector fields without zeros on a set can be reversed, concatenated and restricted.

## Main results

* `Canon.AreHomotopicOn.symm`, `Canon.AreHomotopicOn.mono`, `Canon.AreHomotopicOn.trans`
-/

noncomputable section

open Set
open scoped Manifold unitInterval

namespace Canon.AreHomotopicOn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {A B : Set M} {u v w : ∀ x : M, TangentSpace (𝓡 n) x}

/-- A homotopy of fields without zeros runs backwards. -/
theorem symm (h : AreHomotopicOn A u v) : AreHomotopicOn A v u := by
  obtain ⟨H, hc, hne, h0, h1⟩ := h
  refine ⟨fun s x => H (unitInterval.symm s) x, ?_, fun s x => hne _ x, fun x => ?_, fun x => ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  · simpa using h1 x
  · simpa using h0 x

/-- A homotopy of fields without zeros restricts to smaller sets. -/
theorem mono (h : AreHomotopicOn A u v) (hBA : B ⊆ A) : AreHomotopicOn B u v := by
  obtain ⟨H, hc, hne, h0, h1⟩ := h
  exact ⟨fun s x => H s ⟨x, hBA x.2⟩,
    hc.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)),
    fun s x => hne s ⟨x, hBA x.2⟩, fun x => h0 ⟨x, hBA x.2⟩, fun x => h1 ⟨x, hBA x.2⟩⟩

/-- Homotopies of fields without zeros are concatenated. -/
theorem trans (h : AreHomotopicOn A u v) (h' : AreHomotopicOn A v w) : AreHomotopicOn A u w := by
  classical
  obtain ⟨H, hc, hne, h0, h1⟩ := h
  obtain ⟨H', hc', hne', h0', h1'⟩ := h'
  let l : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ))
  let r : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  have hl : Continuous l := continuous_projIcc.comp (by fun_prop)
  have hr : Continuous r := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun s x => if (s : ℝ) ≤ 1 / 2 then H (l s) x else H' (r s) x, ?_, fun s x => ?_,
    fun x => ?_, fun x => ?_⟩
  · have e : (fun p : I × A => (⟨p.2, if (p.1 : ℝ) ≤ 1 / 2 then H (l p.1) p.2
        else H' (r p.1) p.2⟩ : TangentBundle (𝓡 n) M)) = fun p => if (p.1 : ℝ) ≤ 1 / 2 then
          (⟨p.2, H (l p.1) p.2⟩ : TangentBundle (𝓡 n) M) else ⟨p.2, H' (r p.1) p.2⟩ :=
      funext fun p => by split_ifs <;> rfl
    rw [e]
    refine Continuous.if_le (hc.comp ((hl.comp continuous_fst).prodMk continuous_snd))
      (hc'.comp ((hr.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have e1 : l p.1 = 1 := by
      simp [l, show (p.1 : ℝ) = 1 / 2 from hp, projIcc_of_right_le]
    have e2 : r p.1 = 0 := by
      simp [r, show (p.1 : ℝ) = 1 / 2 from hp, projIcc_of_le_left]
    show (⟨p.2, H (l p.1) p.2⟩ : TangentBundle (𝓡 n) M) = ⟨p.2, H' (r p.1) p.2⟩
    rw [e1, e2, h1, h0']
  · beta_reduce
    split_ifs
    exacts [hne _ x, hne' _ x]
  · beta_reduce
    rw [if_pos (by simp), show l 0 = 0 by simp [l]]
    exact h0 x
  · beta_reduce
    rw [if_neg (by norm_num), show r 1 = 1 by norm_num [r]]
    exact h1' x

end Canon.AreHomotopicOn

end
