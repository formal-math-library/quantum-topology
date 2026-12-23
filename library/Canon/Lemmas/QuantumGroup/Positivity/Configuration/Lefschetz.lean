import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Dimension
import Canon.Lemmas.QuantumGroup.Positivity.Induction.Members

/-!
# The ring of a configuration is a Lefschetz algebra

The radical of a valid configuration is homogeneous, so the ring is graded by the images of the
homogeneous polynomials, and the degree functional makes its pairing perfect.  The nef
generators span the classes of degree `1`, so the ample cone is open.

## Main definitions and results

* `HodgeRiemann.Configuration.IsValidWith.lefschetz`
* `HodgeRiemann.Configuration.IsValidWith.isRingModel_lefschetz`
* `HodgeRiemann.Configuration.IsValidWith.isOpenCone_ampleCone`
-/

open Finset MvPolynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}
  (arr : Fin k → c.Arrow)

/-- The classes of degree `n`: the images of the homogeneous polynomials. -/
noncomputable def gradePiece (n : ℕ) : Submodule ℝ (c.CohomologyRing arr) :=
  (homogeneousSubmodule c.Gen ℝ n).map (Ideal.Quotient.mkₐ ℝ (c.radical arr)).toLinearMap

variable {c} {arr}

theorem mk_mem_gradePiece {n : ℕ} {f : MvPolynomial c.Gen ℝ} (hf : f.IsHomogeneous n) :
    Ideal.Quotient.mk (c.radical arr) f ∈ c.gradePiece arr n :=
  ⟨f, hf, rfl⟩

theorem exists_eq_mk_of_mem_gradePiece {n : ℕ} {x : c.CohomologyRing arr}
    (hx : x ∈ c.gradePiece arr n) :
    ∃ f : MvPolynomial c.Gen ℝ, f.IsHomogeneous n ∧ Ideal.Quotient.mk (c.radical arr) f = x :=
  hx

theorem iSup_gradePiece : ⨆ n, c.gradePiece arr n = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← sum_homogeneousComponent f, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    (mk_mem_gradePiece (homogeneousComponent_isHomogeneous i f))

/-- The radical is homogeneous. -/
theorem IsValidWith.homogeneousComponent_mem_radical (h : c.IsValidWith arr)
    {f : MvPolynomial c.Gen ℝ} (hf : f ∈ c.radical arr) (n : ℕ) :
    homogeneousComponent n f ∈ c.radical arr := by
  classical
  refine h.mem_radical_iff.2 fun g => ?_
  rw [← sum_homogeneousComponent g, mul_sum, ← h.degreeMap_apply, map_sum]
  refine sum_eq_zero fun m _ => ?_
  rw [h.degreeMap_apply]
  by_cases hd : ((n + m : ℕ) : ℤ) = c.dimension arr
  · have key := h.mem_radical_iff.1 hf (homogeneousComponent m g)
    rw [← sum_homogeneousComponent f, sum_mul, ← h.degreeMap_apply, map_sum,
      sum_eq_single n] at key
    · exact key
    · exact fun i _ hi => h.degree_eq_zero ((homogeneousComponent_isHomogeneous i f).mul
        (homogeneousComponent_isHomogeneous m g)) (by omega)
    · exact fun hn => by
        rw [homogeneousComponent_eq_zero n f (by simpa using hn), zero_mul, map_zero]
  · exact h.degree_eq_zero ((homogeneousComponent_isHomogeneous n f).mul
      (homogeneousComponent_isHomogeneous m g)) hd

theorem IsValidWith.isInternal_gradePiece (h : c.IsValidWith arr) :
    DirectSum.IsInternal (c.gradePiece arr) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun n => Submodule.disjoint_def.2 fun x hx hx' => ?_) iSup_gradePiece
  obtain ⟨f, hf, rfl⟩ := exists_eq_mk_of_mem_gradePiece hx
  simp only [gradePiece, ← Submodule.map_iSup] at hx'
  obtain ⟨g, hg, hfg⟩ := Submodule.mem_map.1 hx'
  have hg0 : homogeneousComponent n g = 0 :=
    iSup₂_le (a := LinearMap.ker (homogeneousComponent n)) (fun m hm u hu => by
      rw [LinearMap.mem_ker, homogeneousComponent_of_mem hu, if_neg (Ne.symm hm)]) hg
  have := h.homogeneousComponent_mem_radical (Ideal.Quotient.eq.1 hfg) n
  rw [map_sub, hg0, homogeneousComponent_of_mem hf, if_pos rfl, zero_sub, neg_mem_iff] at this
  exact Ideal.Quotient.eq_zero_iff_mem.2 this

/-- The grading of the ring of a valid configuration. -/
@[instance_reducible]
noncomputable def IsValidWith.gradedAlgebra (h : c.IsValidWith arr) :
    GradedAlgebra (c.gradePiece arr) where
  one_mem := mk_mem_gradePiece (isHomogeneous_one _ _)
  mul_mem := by
    rintro i j _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact mk_mem_gradePiece (hf.mul hg)
  toDecomposition := h.isInternal_gradePiece.chooseDecomposition

/-- The ring of a valid configuration as a Lefschetz algebra. -/
noncomputable def IsValidWith.lefschetz (h : c.IsValidWith arr) :
    LefschetzAlgebra (c.CohomologyRing arr) where
  gr := c.gradePiece arr
  graded := h.gradedAlgebra
  dim := (c.dimension arr).toNat
  deg := Submodule.liftQ ((c.radical arr).restrictScalars ℝ) h.degreeMap fun f hf => by
    simpa using h.mem_radical_iff.1 hf 1
  deg_eq_zero n hn := by
    rintro _ ⟨f, hf, rfl⟩
    exact h.degree_eq_zero hf (by omega)
  perfect x hx := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (h.mem_radical_iff.2 fun g => hx (Ideal.Quotient.mk _ g))
  finite := h.finite_and_finrank_cohomologyRing.1
  generated := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : f ∈ Algebra.adjoin ℝ (Set.range (MvPolynomial.X : c.Gen → _)) := by
      rw [MvPolynomial.adjoin_range_X]
      trivial
    refine Algebra.adjoin_mono ?_ ((AlgHom.map_adjoin (Ideal.Quotient.mkₐ ℝ (c.radical arr)) _).le
      ⟨f, hf, rfl⟩)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mk_mem_gradePiece (isHomogeneous_X _ _)

theorem IsValidWith.isRingModel_lefschetz (h : c.IsValidWith arr) : IsRingModel h.lefschetz :=
  ⟨fun _ => rfl, rfl, fun _ => rfl⟩

/-- The nef generators are homogeneous of degree `1`. -/
theorem coneGen_isHomogeneous (x : c.Gen) : (c.coneGen arr x).IsHomogeneous 1 := by
  rcases x with r | g | u
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · refine (isHomogeneous_X _ _).add (IsHomogeneous.sum _ _ 1 fun a _ => ?_)
    cases (arr a).tgt 0 with
    | none => exact isHomogeneous_zero _ _ _
    | some r => exact isHomogeneous_X _ _

/-- The nef generators span the classes of degree `1`. -/
theorem gradePiece_one_le :
    c.gradePiece arr 1 ≤
      Submodule.span ℝ (Set.range
        fun x => Ideal.Quotient.mk (c.radical arr) (c.coneGen arr x)) := by
  set S := Submodule.span ℝ
    (Set.range fun x => Ideal.Quotient.mk (c.radical arr) (c.coneGen arr x))
  rw [gradePiece, homogeneousSubmodule_one_eq_span_X, Submodule.map_span, Submodule.span_le]
  have hgen : ∀ x, Ideal.Quotient.mk (c.radical arr) (c.coneGen arr x) ∈ S := fun x =>
    Submodule.subset_span ⟨x, rfl⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rcases i with r | g | u
  · exact hgen (Sum.inl r)
  · exact hgen (Sum.inr (Sum.inl g))
  · show Ideal.Quotient.mk (c.radical arr) (MvPolynomial.X (Sum.inr (Sum.inr u))) ∈ S
    rw [← add_sub_cancel_right (MvPolynomial.X (Sum.inr (Sum.inr u)))
      (∑ a, c.nodeClass ((arr a).tgt 0)), map_sub, map_sum]
    refine S.sub_mem (hgen (Sum.inr (Sum.inr u))) (S.sum_mem fun a _ => ?_)
    cases (arr a).tgt 0 with
    | none => simp [nodeClass]
    | some r => exact hgen (Sum.inl r)

/-- The ample cone is an open cone in the classes of degree `1`. -/
theorem IsValidWith.isOpenCone_ampleCone (h : c.IsValidWith arr) :
    IsOpenCone h.lefschetz (c.ampleCone arr) where
  nonempty := ⟨_, fun _ => 1, fun _ => one_pos, rfl⟩
  subset := by
    rintro _ ⟨t, -, rfl⟩
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (mk_mem_gradePiece (coneGen_isHomogeneous x))
  smul_mem := by
    rintro s hs _ ⟨t, ht, rfl⟩
    exact ⟨fun x => s * t x, fun x => mul_pos hs (ht x), by simp [smul_sum, smul_smul]⟩
  add_mem := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    exact ⟨fun x => t x + t' x, fun x => add_pos (ht x) (ht' x),
      by simp [add_smul, sum_add_distrib]⟩
  exists_add_mem := by
    rintro _ ⟨t, ht, rfl⟩ v hv
    obtain ⟨s, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (gradePiece_one_le hv)
    obtain ⟨x₀, -, hmin⟩ := univ.exists_min_image (fun x => t x / (|s x| + 1))
      ⟨Sum.inr (Sum.inr ()), mem_univ _⟩
    refine ⟨t x₀ / (|s x₀| + 1), div_pos (ht x₀) (by positivity), fun u hu =>
      ⟨fun x => t x + u * s x, fun x => ?_, by
        simp [add_smul, sum_add_distrib, smul_sum, smul_smul]⟩⟩
    have h1 : |u| * (|s x| + 1) < t x :=
      (lt_div_iff₀ (by positivity)).1 (hu.trans_le (hmin x (mem_univ x)))
    nlinarith [abs_nonneg u, neg_abs_le (u * s x), abs_mul u (s x)]

end HodgeRiemann.Configuration
