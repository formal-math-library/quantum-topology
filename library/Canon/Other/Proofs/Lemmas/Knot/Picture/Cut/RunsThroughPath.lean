import Canon.Other.Proofs.Knot.Diagram.PicturePiece
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Paths along a link as runs through a part of the plane

A path in the points of a link that moves forwards along it is a run of the link, and one that
closes up covers a whole component.

## Main results

* `Canon.Link.RunsThrough.of_path`, `Canon.Link.range_curve_eq_of_loop`.
-/

noncomputable section

open Set

namespace Canon.Link

variable {N : Link} {p : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}

/-- A forward path in the link is read by an increasing parameter of one component. -/
theorem exists_increasing_lift (hab : a < b) (hp : ContinuousOn p (Icc a b))
    (hmem : ∀ t ∈ Icc a b, p t ∈ N.image)
    (hd : ∀ t ∈ Ioo a b, ∀ j u, N.curve j u = p t →
      ∃ r : ℝ, 0 < r ∧ HasDerivAt p (r • deriv (N.curve j) u) t) :
    ∃ (j : Fin N.numComponents) (φ : ℝ → ℝ), ContinuousOn φ (Icc a b) ∧
      StrictMonoOn φ (Icc a b) ∧ ∀ t ∈ Icc a b, N.curve j (φ t) = p t := by
  obtain ⟨j, u, hju⟩ := mem_iUnion.1 (hmem a (left_mem_Icc.2 hab.le))
  obtain ⟨φ, hφc, -, hφ⟩ := N.exists_lift (left_mem_Icc.2 hab.le) hp hmem hju
  exact ⟨j, φ, hφc, strictMonoOn_lift hφc hφ fun t ht =>
    hd t ht j (φ t) (hφ t (Ioo_subset_Icc_self ht)), hφ⟩

/-- A forward path in the link through a part of the plane is a run of the link through it. -/
theorem RunsThrough.of_path (hab : a < b) (hp : ContinuousOn p (Icc a b))
    (hmem : ∀ t ∈ Icc a b, p t ∈ N.image)
    (hd : ∀ t ∈ Ioo a b, ∀ j u, N.curve j u = p t →
      ∃ r : ℝ, 0 < r ∧ HasDerivAt p (r • deriv (N.curve j) u) t)
    {U : Set (ℝ × ℝ)} (ha : ((p a 0, p a 1) : ℝ × ℝ) ∉ U) (hb : ((p b 0, p b 1) : ℝ × ℝ) ∉ U)
    (hin : ∀ t ∈ Ioo a b, ((p t 0, p t 1) : ℝ × ℝ) ∈ U) : N.RunsThrough U (p a) (p b) := by
  obtain ⟨j, φ, hφc, hmono, hφ⟩ := exists_increasing_lift hab hp hmem hd
  have hlt : φ a < φ b := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hsh : ∀ t ∈ Icc a b, N.shadow j (φ t) = (p t 0, p t 1) := fun t ht =>
    congrArg (fun x => (x 0, x 1)) (hφ t ht)
  refine ⟨j, φ a, φ b - φ a, sub_pos.2 hlt, hφ a (left_mem_Icc.2 hab.le), ?_, ?_, ?_,
    fun v hv => ?_⟩
  · rw [add_sub_cancel, hφ b (right_mem_Icc.2 hab.le)]
  · rwa [hsh a (left_mem_Icc.2 hab.le)]
  · rwa [add_sub_cancel, hsh b (right_mem_Icc.2 hab.le)]
  · rw [add_sub_cancel] at hv
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hab.le hφc hv
    rw [hsh t (Ioo_subset_Icc_self ht)]
    exact hin t ht

/-- A forward closed path in the link covers a component. -/
theorem range_curve_eq_of_loop (hab : a < b) (hp : ContinuousOn p (Icc a b))
    (hmem : ∀ t ∈ Icc a b, p t ∈ N.image)
    (hd : ∀ t ∈ Ioo a b, ∀ j u, N.curve j u = p t →
      ∃ r : ℝ, 0 < r ∧ HasDerivAt p (r • deriv (N.curve j) u) t)
    (hclosed : p a = p b) : ∃ j, range (N.curve j) = p '' Icc a b := by
  obtain ⟨j, φ, hφc, hmono, hφ⟩ := exists_increasing_lift hab hp hmem hd
  have hlt : φ a < φ b := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  obtain ⟨-, k, hk⟩ := N.eq_imp j j (φ a) (φ b) ((hφ a (left_mem_Icc.2 hab.le)).trans
    (hclosed.trans (hφ b (right_mem_Icc.2 hab.le)).symm))
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast this : 1 ≤ k)
  refine ⟨j, subset_antisymm ?_ (image_subset_iff.2 fun t ht => ⟨φ t, hφ t ht⟩)⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw, e⟩ := (N.periodic j).exists_mem_Ico one_pos v (φ a)
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab.le hφc
    (show w ∈ Icc (φ a) (φ b) from ⟨hw.1, by linarith [hw.2]⟩)
  exact ⟨t, ht, ((hφ t ht).symm.trans e.symm)⟩

end Canon.Link

end
