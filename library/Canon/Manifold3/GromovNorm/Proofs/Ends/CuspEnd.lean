/-
An end of a cusped hyperbolic 3-manifold is homotopy equivalent to a torus.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Manifold3.GromovNorm.Proofs.Ends.Sandwich

/-!
# Product ends of cusped hyperbolic manifolds

The deep part of a cusp is the product of a torus and a line.  A product end `A × ℝ` with compact
connected cross-section and closed upper parts is cofinal with one of the cusps, so `A` is
homotopy equivalent to the torus.

## Main results

* `Manifold3.GromovThurston.exists_isEmbedding_cusp`: the deep part of a
  cusp as a product of a torus and a line.
* `Manifold3.GromovThurston.nonempty_homotopyEquiv_torus_of_end`: the
  cross-section of a product end is homotopy equivalent to the torus.
-/

noncomputable section

open Set Matrix Topology Hyperbolic Hyperbolic.CompleteStructure

namespace Manifold3.GromovThurston

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}

/-- The deep part of height two of a cusp is the product of a torus and a line, with the deep
parts of greater height as its upper parts. -/
theorem exists_isEmbedding_cusp (h : S.IsCuspCoordinates m l g a b) (i : Fin k) :
    ∃ φ : (Circle × Circle) × ℝ → X, IsEmbedding φ ∧
      ∀ s : ℝ, φ '' {q | s < q.2} = S.deepCusp (g i) (2 * (1 + Real.exp s)) := by
  have := S.t2Space_and_secondCountableTopology.1
  set g' := g i * dilationMatrix 2 two_pos
  have hm := apply_mul_dilationMatrix_smul (h.shift_meridian i) 2 two_pos
  have hl := apply_mul_dilationMatrix_smul (h.shift_longitude i) 2 two_pos
  have hli := linearIndependent_pair_div (h.linearIndependent i) (two_ne_zero (α := ℝ))
  have hg' : ∀ p : UpperHalfSpace, g' • p = g i • dilationMatrix 2 two_pos • p :=
    fun p => mul_smul _ _ p
  have hinj : ∀ p q : UpperHalfSpace, 1 ≤ p.t → 1 ≤ q.t → S.proj (g' • p) = S.proj (g' • q) →
      ∃ x y : ℤ, q.z = p.z + (x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ))) ∧ q.t = p.t := by
    intro p q hp hq hpq
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hpq
    have hd : ∀ r : UpperHalfSpace, 1 ≤ r.t → 1 < (dilationMatrix 2 two_pos • r).t := by
      intro r hr
      rw [dilationMatrix_smul_t]
      linarith
    obtain ⟨-, hcl⟩ := h.eq_of_apply_eq hγ (hd p hp) (hd q hq) (by rw [← hg', ← hg']; exact hγp)
    obtain ⟨x, y, hxy⟩ := exists_int_shift_of_mem_closure hm hl hcl
    rw [hxy] at hγp
    obtain rfl := smul_left_cancel _ hγp
    exact ⟨x, y, rfl, rfl⟩
  obtain ⟨G, hG, hGr, hGe⟩ := exists_isClosedEmbedding_torus_prod_Ici (m i).2 (l i).2 hm hl hli hinj
  let r : ℝ → Ici (1 : ℝ) := fun s => ⟨1 + Real.exp s, le_add_of_nonneg_right (Real.exp_pos s).le⟩
  have hr : IsEmbedding r :=
    .of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding)
  refine ⟨fun q => G (q.1.1, q.1.2, r q.2),
    hG.isEmbedding.comp ((Homeomorph.prodAssoc _ _ _).isEmbedding.comp
      (IsEmbedding.id.prodMap hr)), fun s => ?_⟩
  have hdeep : S.deepCusp (g i) (2 * (1 + Real.exp s)) =
      S.proj '' ((fun p : UpperHalfSpace => g' • p) '' {p | 1 + Real.exp s < p.t}) := by
    rw [deepCusp, ← image_dilationMatrix_smul_setOf_lt 2 two_pos, image_image _ _ {p | _ < _}]
    exact congrArg _ (image_congr fun p _ => (hg' p).symm)
  rw [hdeep]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨z, w⟩, u⟩, hu, rfl⟩
    obtain ⟨x, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective z
    obtain ⟨y, rfl⟩ := Circle.isOpenQuotientMap_exp_two_pi_mul.surjective w
    refine ⟨_, ⟨_, ?_, rfl⟩, (hGe x y (r u)).symm⟩
    show 1 + Real.exp s < 1 + Real.exp u
    gcongr
    exact hu
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, p.z = x * (a i / (2 : ℝ)) + y * (b i / (2 : ℝ)) := by
      set B := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hB
      have hz := B.sum_repr p.z
      rw [Fin.sum_univ_two, hB, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hz
      exact ⟨_, _, hz.symm⟩
    have hp' : Real.exp s < p.t - 1 := by linarith [show 1 + Real.exp s < p.t from hp]
    have hpos : 0 < p.t - 1 := (Real.exp_pos s).trans hp'
    refine ⟨((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), Real.log (p.t - 1)),
      (Real.lt_log_iff_exp_lt hpos).2 hp', (hGe x y _).trans ?_⟩
    congr 2
    refine UpperHalfSpace.ext hxy.symm ?_
    show 1 + Real.exp (Real.log (p.t - 1)) = p.t
    rw [Real.exp_log hpos]
    ring

variable {A : Type*} [TopologicalSpace A] {e : A × ℝ → X}

/-- A product end with compact levels, closed upper parts and connected cross-section is cofinal
with one of the cusps. -/
theorem exists_cusp_of_end [CompactSpace A] [ConnectedSpace A] (h : S.IsCuspCoordinates m l g a b)
    (he : IsOpenEmbedding e) (hcl : ∀ t : ℝ, IsClosed (e '' {q | t ≤ q.2})) :
    ∃ i, (∀ T, 1 ≤ T → ∃ t, e '' {q | t < q.2} ⊆ S.deepCusp (g i) T) ∧
      ∀ t, ∃ T, 1 ≤ T ∧ S.deepCusp (g i) T ⊆ e '' {q | t < q.2} := by
  have hne : ∀ t : ℝ, (e '' {q | t < q.2}).Nonempty := fun t =>
    ⟨_, (Classical.arbitrary A, t + 1), lt_add_one t, rfl⟩
  have hpre : ∀ t : ℝ, IsPreconnected (e '' {q | t < q.2}) := fun t => by
    have : {q : A × ℝ | t < q.2} = univ ×ˢ Ioi t := by ext q; simp
    rw [this]
    exact (isPreconnected_univ.prod isPreconnected_Ioi).image _ he.continuous.continuousOn
  -- the upper parts leave every compact set
  have hleave : ∀ T, ∃ t, e '' {q | t < q.2} ⊆ ⋃ i, S.deepCusp (g i) T := by
    intro T
    have hK := (h.isCompact_compl_iUnion_deepCusp T).inter_right (hcl 0)
    obtain ⟨u, hu⟩ := ((he.isEmbedding.isInducing.isCompact_preimage' hK
      (inter_subset_right.trans (image_subset_range _ _))).image continuous_snd).bddAbove
    refine ⟨max 0 u, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : 0 ≤ q.2 := (le_max_left 0 u).trans (le_of_lt hq)
    by_contra hqK
    exact (hu ⟨q, ⟨hqK, q, hq0, rfl⟩, rfl⟩).not_gt
      ((le_max_right 0 u).trans_lt hq)
  have hone : ∀ T, 1 ≤ T → ∃ j t, e '' {q | t < q.2} ⊆ S.deepCusp (g j) T := fun T hT => by
    obtain ⟨t, ht⟩ := hleave T
    obtain ⟨j, hj⟩ := (hpre t).exists_subset_of_subset_iUnion (hne t)
      (fun i => S.isOpen_deepCusp (g i) T) (fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · exact Or.inl rfl
        · exact Or.inr (h.disjoint_deepCusp hij hT hT)) ht
    exact ⟨j, t, hj⟩
  obtain ⟨i, t₁, h₁⟩ := hone 1 le_rfl
  have hsub : ∀ T, 1 ≤ T → ∃ t, e '' {q | t < q.2} ⊆ S.deepCusp (g i) T := fun T hT => by
    obtain ⟨j, t, ht⟩ := hone T hT
    obtain rfl : j = i := by
      by_contra hij
      obtain ⟨_, q, hq, rfl⟩ := hne (max t t₁)
      obtain ⟨hqt, hqt₁⟩ := max_lt_iff.1 (show max t t₁ < q.2 from hq)
      exact disjoint_left.1 (h.disjoint_deepCusp hij hT le_rfl)
        (ht ⟨q, hqt, rfl⟩) (h₁ ⟨q, hqt₁, rfl⟩)
    exact ⟨t, ht⟩
  refine ⟨i, hsub, fun t => ?_⟩
  have hlevel : IsCompact (e '' {q | q.2 = t + 1}) := by
    have : {q : A × ℝ | q.2 = t + 1} = univ ×ˢ {t + 1} := by ext q; simp
    rw [this]
    exact (isCompact_univ.prod isCompact_singleton).image he.continuous
  obtain ⟨T, hT, hTd⟩ := h.exists_forall_disjoint_deepCusp hlevel
  refine ⟨T, hT, Subset.trans ?_ (image_mono fun q hq => (lt_add_one t).trans hq)⟩
  obtain ⟨t', ht'⟩ := hsub T hT
  obtain ⟨_, q, hq, rfl⟩ := hne (max t' (t + 1))
  obtain ⟨hqt', hqt⟩ := max_lt_iff.1 (show max t' (t + 1) < q.2 from hq)
  refine (S.isPreconnected_deepCusp (g i) (zero_le_one.trans hT)).subset_left_of_subset_union
    (he.isOpenMap _ (isOpen_lt continuous_const continuous_snd)) (hcl (t + 1)).isOpen_compl ?_
    (fun x hx => ?_) ⟨e q, ht' ⟨q, hqt', rfl⟩, q, hqt, rfl⟩
  · rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hx'
    exact hx' ⟨q, le_of_lt (show t + 1 < q.2 from hq), rfl⟩
  · by_cases hx' : x ∈ e '' {q | t + 1 ≤ q.2}
    · obtain ⟨q, hq, rfl⟩ := hx'
      exact Or.inl ⟨q, lt_of_le_of_ne hq fun heq =>
        disjoint_left.1 (hTd i) hx ⟨q, heq.symm, rfl⟩, rfl⟩
    · exact Or.inr hx'

/-- The cross-section of a product end of a cusped manifold is homotopy equivalent to the
torus. -/
theorem nonempty_homotopyEquiv_torus_of_end [CompactSpace A] [ConnectedSpace A]
    (h : S.IsCuspCoordinates m l g a b) (he : IsOpenEmbedding e)
    (hcl : ∀ t : ℝ, IsClosed (e '' {q | t ≤ q.2})) :
    Nonempty (ContinuousMap.HomotopyEquiv A (Circle × Circle)) := by
  obtain ⟨i, hin, hout⟩ := exists_cusp_of_end h he hcl
  obtain ⟨φ, hφ, hφd⟩ := exists_isEmbedding_cusp h i
  have hT : ∀ s : ℝ, 1 ≤ 2 * (1 + Real.exp s) := fun s => by linarith [Real.exp_pos s]
  have hA : ∀ s, ∃ t, e '' {q | t < q.2} ⊆ φ '' {q | s < q.2} := fun s =>
    hφd s ▸ hin _ (hT s)
  obtain ⟨t₁, h₁⟩ := hA 0
  obtain ⟨T, hT1, hT₁⟩ := hout t₁
  obtain ⟨s₁, hs₁⟩ : ∃ s : ℝ, T ≤ 2 * (1 + Real.exp s) :=
    ⟨T, by linarith [Real.add_one_le_exp T]⟩
  obtain ⟨t₂, h₃⟩ := hA s₁
  exact nonempty_homotopyEquiv_of_interleaved he.isEmbedding hφ
    (h₁.trans (image_subset_range _ _))
    ((hφd s₁ ▸ S.deepCusp_subset_deepCusp (g i) hs₁).trans hT₁) h₃

end Manifold3.GromovThurston

end
