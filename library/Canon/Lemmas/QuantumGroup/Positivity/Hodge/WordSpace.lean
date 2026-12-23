/-
The mixed Hodge–Riemann property of a configuration from its tower of flags and line layer.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Presentation.Degree
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeKahler
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.BundleKahler
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.SplitBundleSpace
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.WordModel

/-!
# The space of a configuration

The projective bundle of the line layer over the atlas of the flags of a nested configuration
without groups has the dimension of the configuration, and the lines of the nodes and the
tautological line represent the nef generators.  So the configuration is mixed Hodge–Riemann as
soon as the relations of the nodes and of the layer are exact.

* `HodgeRiemann.Configuration.IsValidWith.lefschetz_dim_eq`: the dimension.
* `HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_layer`: the mixed property.
-/

noncomputable section

namespace HodgeRiemann.Configuration

open ChartAtlas ChartAtlas.ProjectiveFrame

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- The dimension of a configuration without groups is that of the atlas of its flags and one
for every entry of the layer. -/
theorem IsValidWith.lefschetz_dim_eq (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] :
    h.lefschetz.dim = c.nodeDim + Fintype.card (c.Entry arr) := by
  classical
  obtain ⟨q⟩ := ‹Nonempty c.FlagPoint›
  have hcard := h.valid.card_slot ⟨q.1.2, q.2.2.1⟩
  rw [Fintype.card_sigma] at hcard
  simp only [Fintype.card_coe] at hcard
  have hdeg := h.degree_topExponent_eq
  have htop : (c.topExponent arr).degree = c.nodeDim + Fintype.card (c.Entry arr) := by
    rw [Finsupp.degree_eq_sum, ← hcard]
    simp only [topExponent, Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_sum_type, genBound,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Fintype.card_unit, Finset.card_univ, one_smul,
      Nat.sub_self, smul_zero, zero_add, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← h.valid.card_kernel_sdiff_lowSet q.2.2.1 r, Nat.add_sub_cancel]
  have hdim : h.lefschetz.dim = (c.dimension arr).toNat := rfl
  omega

/-- The index types of the lines of the nef generators: the tuples of the minors of a node, the
index type of the frame for the others. -/
abbrev coneLineType (c : Configuration X V) (m : Type) : c.Gen → Type :=
  Sum.elim (fun r => Fin (c.kernelCard r) → X) fun _ => m

instance {m : Type} [Fintype m] : ∀ x, Fintype (coneLineType c m x)
  | .inl r => inferInstanceAs (Fintype (Fin (c.kernelCard r) → X))
  | .inr _ => inferInstanceAs (Fintype m)

/-- The mixed Hodge–Riemann property of a nested configuration without groups from a frame of
its line layer over the atlas of the flags, given exactness of the relations and the sign of
middle integrals of Kähler forms. -/
theorem IsValidWith.isMixedHR_of_layer (h : c.IsValidWith arr) [IsEmpty (Fin c.numGroups)]
    [Nonempty c.FlagPoint] (hn : c.IsNested)
    (hsign : ∀ (ι : Type) [Fintype ι] (d m : ℕ) (Y : ChartAtlas ι d)
      (z a : ι → (Fin d → ℂ) → Form d), Y.IsKahler z → d = 2 * m → Y.IsGlobal a →
      a ∈ ChartAtlas.gr (2 * m) → ChartAtlas.extD a = 0 →
      (∀ σ x, Form.J d (a σ x) = a σ x) →
      (∃ β, Y.IsGlobal β ∧ ChartAtlas.extD β = z * a) → 0 ≤ (-1) ^ m * Y.integral (a * a))
    {m : Type} [Fintype m] {n : ℕ} (hnum : n = Fintype.card (c.Entry arr))
    (F : ProjectiveFrame (h.valid.nodeAtlas hn) m n)
    (hnode : ∀ r, classMap (h.valid.nodeClasses hn) (h.valid.nodeClasses_mem hn)
      (c.nodeRelation r) ∈ (h.valid.nodeAtlas hn).exactIdeal)
    (hlayer : classMap (layerClasses F arr (h.valid.nodeClasses hn))
        (layerClasses_mem (h.valid.nodeClasses_mem hn)) (c.layerRelation arr) ∈
      F.step.exactIdeal) :
    IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim := by
  classical
  obtain ⟨q⟩ := ‹Nonempty c.FlagPoint›
  have : Nonempty c.PickIndex := ⟨⟨q.1.2, q.2.2.1⟩⟩
  have hrad : ∀ f ∈ c.radical arr, classMap (layerClasses F arr (h.valid.nodeClasses hn))
      (layerClasses_mem (h.valid.nodeClasses_mem hn)) f ∈ F.step.exactIdeal :=
    fun f hf => h.classMap_mem_exactIdeal _ hnode hlayer hf
  let L : ∀ x, F.step.LineFamily (coneLineType c m x)
    | .inl r => F.pullbackLine (h.valid.nodeLine hn r)
    | .inr _ => F.tautological
  have hK : ∀ t : c.Gen → ℕ, (∀ x, 0 < t x) →
      F.step.IsKahler (∑ x, (t x : ℝ) • (L x).curvature) := fun t ht => by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type (fun x => (t (Sum.inr x) : ℝ) •
      (L (Sum.inr x)).curvature), Finset.univ_eq_empty (α := Fin c.numGroups), Finset.sum_empty,
      zero_add]
    simp only [Fintype.sum_unique]
    exact LineFamily.isKahler_sum_stepLines F (fun r => h.valid.nodeLine hn r)
      (h.valid.isKahler_sum_nodeLine hn fun r => Nat.cast_pos.2 (ht (Sum.inl r)))
      (Nat.cast_pos.2 (ht _))
  have hcone : ∀ x, (classMap (layerClasses F arr (h.valid.nodeClasses hn))
      (layerClasses_mem (h.valid.nodeClasses_mem hn)) (c.coneGen arr x) : _ → _ → Form _) =
        (L x).curvature := by
    rintro (r | g | u)
    · exact (classMap_X _).trans (F.curvature_pullbackLine _).symm
    · exact isEmptyElim g
    · exact (classMap_coneGen_layer (h.valid.nodeClasses_mem hn) u).trans
        F.curvature_tautological.symm
  exact h.isMixedHR_of_lines hsign (by rw [h.lefschetz_dim_eq, hnum]) L hK
    (layerClasses_mem (h.valid.nodeClasses_mem hn))
    (J_layerClasses (h.valid.J_nodeClasses hn)) hcone hrad

end HodgeRiemann.Configuration
