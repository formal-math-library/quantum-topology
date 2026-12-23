import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy
import Canon.Other.Proofs.Lemmas.Topology.SegmentCollapse
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The homology of the complement of a tube's core in the three-sphere

The core of a tube is the union of two arcs that meet in their ends. The complement of an arc is
that of a point, so contractible, and two Mayer–Vietoris sequences shift the reduced homology of
the complement of the core to that of the sphere two degrees higher: it is `ℤ` in degree one and
zero elsewhere.

## Main results

* `Canon.IsTube.reducedHomology_compl_tubeCore`
* `Canon.IsTube.subsingleton_singularHomology_knotExterior`
-/

noncomputable section

open Set Topology Real

namespace Canon

/-- The complement of the circle `z ↦ f (z, 0)` of an open embedding of `S¹ × ℂ` in the sphere is,
in reduced homology, the sphere two degrees higher. -/
theorem nonempty_reducedHomology_compl_core {f : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (k : ℕ) :
    Nonempty (ReducedHomology ↥(range fun z => f (z, 0))ᶜ k ≃+
      ReducedHomology SphereThree (k + 2)) := by
  let θ : ℝ → Circle := fun x => Circle.exp (2 * arctan x)
  have hθinj : Function.Injective θ := fun a b h => by
    have h' : Complex.arg (Circle.exp (2 * arctan a)) = Complex.arg (Circle.exp (2 * arctan b)) :=
      congrArg (fun z : Circle => Complex.arg z) h
    rw [Circle.arg_exp, Circle.arg_exp] at h'
    · exact arctan_injective (by linarith)
    all_goals
      linarith [neg_pi_div_two_lt_arctan a, arctan_lt_pi_div_two a, neg_pi_div_two_lt_arctan b,
        arctan_lt_pi_div_two b]
  have hθ : IsOpenEmbedding θ := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) hθinj ?_
    refine isLocalHomeomorph_circleExp.isOpenMap.comp ?_
    refine (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap.comp ?_
    exact (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      tanOrderIso.symm.toHomeomorph.isOpenEmbedding).isOpenMap
  have himage : θ '' Icc (-1) 1 = {z : Circle | 0 ≤ (z : ℂ).re} := by
    ext z
    refine ⟨fun ⟨x, hx, hz⟩ => ?_, fun hz => ?_⟩
    · subst hz
      have h1 := arctan_mono hx.1
      have h2 := arctan_mono hx.2
      rw [arctan_neg, arctan_one] at h1
      rw [arctan_one] at h2
      show 0 ≤ (Circle.exp (2 * arctan x) : ℂ).re
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    · obtain ⟨ha, hb⟩ := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hz)
      refine ⟨tan (Complex.arg z / 2), ?_, ?_⟩
      · have hlt : ∀ a : ℝ, -π / 4 ≤ a → a ≤ π / 4 → a ∈ Ioo (-(π / 2)) (π / 2) := fun a h h' =>
          ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        constructor
        · rw [← arctan_le_arctan_iff, arctan_neg, arctan_one,
            arctan_tan (hlt _ (by linarith) (by linarith)).1 (hlt _ (by linarith) (by linarith)).2]
          linarith
        · rw [← arctan_le_arctan_iff, arctan_one,
            arctan_tan (hlt _ (by linarith) (by linarith)).1 (hlt _ (by linarith) (by linarith)).2]
          linarith
      · show Circle.exp (2 * arctan (tan (Complex.arg z / 2))) = z
        rw [arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos]),
          mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]
  let half : Circle → Set SphereThree := fun c =>
    (fun z => f (z, 0)) '' {z : Circle | 0 ≤ ((c⁻¹ * z : Circle) : ℂ).re}
  have hg : ∀ c : Circle, IsOpenEmbedding fun q : ℝ × ℂ => f (c * θ q.1, q.2) := fun c =>
    hf.comp (((Homeomorph.mulLeft c).isOpenEmbedding.comp hθ).prodMap .id)
  have hhalf : ∀ c : Circle, (fun q : ℝ × ℂ => f (c * θ q.1, q.2)) '' (Icc (-1) 1 ×ˢ {0}) =
      half c := fun c => by
    ext y
    simp only [half, mem_image, mem_prod, mem_singleton_iff, mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨x, w, ⟨hx, hw⟩, hy⟩
      subst hw hy
      refine ⟨c * θ x, ?_, rfl⟩
      rw [inv_mul_cancel_left]
      exact himage.le ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hx'⟩ := himage.ge hz
      exact ⟨x, 0, ⟨hx, rfl⟩, by rw [hx', mul_inv_cancel_left]⟩
  have hclosed : ∀ c, IsClosed (half c) := fun c => by
    rw [← hhalf c]
    exact ((isCompact_Icc.prod isCompact_singleton).image (hg c).continuous).isClosed
  have hcontract : ∀ c, ContractibleSpace ↥(half c)ᶜ := fun c => by
    obtain ⟨h⟩ := nonempty_homeomorph_compl_segment (hg c)
    rw [hhalf c] at h
    set p : SphereThree := f (c * θ (0 : ℝ × ℂ).1, (0 : ℝ × ℂ).2)
    have : ContractibleSpace ↥({p}ᶜ : Set SphereThree) :=
      contractibleSpace_sphere_compl (mem_sphere_zero_iff_norm.1 p.2)
    exact h.toHomotopyEquiv.contractibleSpace
  have hsub : ∀ {A : Type} [TopologicalSpace A] [ContractibleSpace A] (n : ℕ),
      Subsingleton (ReducedHomology A n) := fun _ => subsingleton_reducedHomology_of_contractible
  -- the two halves and their ends
  let i : Circle := Circle.exp (π / 2)
  have hi : (i : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  let j : Circle := Circle.exp π * i
  have hneg : ∀ z : Circle, (((Circle.exp π)⁻¹ * z : Circle) : ℂ) = -(z : ℂ) := fun z => by
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hji : (j : ℂ) = -Complex.I := by
    simp [j, hi, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hmem : ∀ (c : Circle) (z : Circle), f (z, 0) ∈ half c ↔
      0 ≤ ((c⁻¹ * z : Circle) : ℂ).re := fun c z =>
    (show Function.Injective fun z => f (z, 0) from
      fun a b h => (Prod.ext_iff.1 (hf.injective h)).1).mem_set_image
  have hunion : half 1 ∪ half (Circle.exp π) = range fun z => f (z, 0) := by
    refine Subset.antisymm (union_subset (image_subset_range _ _) (image_subset_range _ _)) ?_
    rintro _ ⟨z, rfl⟩
    simp only [mem_union, hmem, inv_one, one_mul, hneg,
      Complex.neg_re]
    exact (le_total 0 (z : ℂ).re).imp id fun h => by linarith
  have hinter : half 1 ∩ half (Circle.exp π) = {f (i, 0), f (j, 0)} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
      rw [hmem] at hz'
      simp only [mem_ofPred_eq, inv_one, one_mul, hneg,
        Complex.neg_re] at hz hz'
      have hre : (z : ℂ).re = 0 := by linarith
      have him : (z : ℂ).im = 1 ∨ (z : ℂ).im = -1 := by
        have := Circle.normSq_coe z
        rw [Complex.normSq_apply, hre] at this
        exact mul_self_eq_one_iff.1 (by linarith)
      rcases him with h | h
      · exact Or.inl (by rw [show z = i from Circle.ext (by rw [hi]; exact Complex.ext (by simpa) (by simpa))])
      · exact Or.inr (by
          rw [show z = j from Circle.ext (by rw [hji]; exact Complex.ext (by simpa) (by simpa))]
          exact rfl)
    · have : ∀ z : Circle, (z : ℂ).re = 0 → f (z, 0) ∈ half 1 ∩ half (Circle.exp π) :=
        fun z hz => ⟨(hmem _ _).2 (by simp [hz]), (hmem _ _).2 (by
          simp only [hneg, Complex.neg_re, hz, neg_zero, le_refl])⟩
      rintro (rfl | rfl)
      exacts [this i (by simp [hi]), this j (by simp [hji])]
  have hne : f (i, 0) ≠ f (j, 0) := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).im) (Prod.ext_iff.1 (hf.injective h)).1
    simp [hi, hji] at this
    norm_num at this
  -- the complement of the ends
  let p := f (i, 0)
  let q := f (j, 0)
  let P : Set SphereThree := {p}ᶜ ∩ {q}ᶜ
  have hPhalf : P = (half 1)ᶜ ∪ (half (Circle.exp π))ᶜ := by
    rw [← compl_inter, hinter]; ext y; simp [P, p, q]
  let U : Set P := Subtype.val ⁻¹' (half 1)ᶜ
  let V : Set P := Subtype.val ⁻¹' (half (Circle.exp π))ᶜ
  have hU : IsOpen U := (hclosed _).isOpen_compl.preimage continuous_subtype_val
  have hV : IsOpen V := (hclosed _).isOpen_compl.preimage continuous_subtype_val
  have hcover : U ∪ V = univ := eq_univ_of_forall fun x => hPhalf.le x.2
  have eU : ↥U ≃ₜ ↥(half 1)ᶜ := IsEmbedding.subtypeVal.homeomorphImage U |>.trans
    (Homeomorph.setCongr (by rw [Subtype.image_preimage_coe, hPhalf]; simp))
  have eV : ↥V ≃ₜ ↥(half (Circle.exp π))ᶜ := IsEmbedding.subtypeVal.homeomorphImage V |>.trans
    (Homeomorph.setCongr (by rw [Subtype.image_preimage_coe, hPhalf]; simp))
  have eUV : ↥(U ∩ V) ≃ₜ ↥(range fun z => f (z, 0))ᶜ :=
    IsEmbedding.subtypeVal.homeomorphImage (U ∩ V) |>.trans
    (Homeomorph.setCongr (by
      rw [← hunion, compl_union, show U ∩ V = Subtype.val ⁻¹'
        ((half 1)ᶜ ∩ (half (Circle.exp π))ᶜ) from rfl, Subtype.image_preimage_coe, hPhalf]
      exact inter_eq_right.2 (inter_subset_left.trans subset_union_left)))
  have := hcontract 1
  have := hcontract (Circle.exp π)
  have : ContractibleSpace U := eU.toHomotopyEquiv.contractibleSpace
  have : ContractibleSpace V := eV.toHomotopyEquiv.contractibleSpace
  have hp := contractibleSpace_sphere_compl (mem_sphere_zero_iff_norm.1 p.2)
  have hq := contractibleSpace_sphere_compl (mem_sphere_zero_iff_norm.1 q.2)
  have : ContractibleSpace ↥({p}ᶜ : Set SphereThree) := hp
  have : ContractibleSpace ↥({q}ᶜ : Set SphereThree) := hq
  have hcover' : ({p}ᶜ ∪ {q}ᶜ : Set SphereThree) = univ := by
    rw [← compl_inter, singleton_inter_eq_empty.2 (by simpa [p, q] using hne), compl_empty]
  have := hsub (A := U) (k + 1)
  have := hsub (A := U) k
  have := hsub (A := V) (k + 1)
  have := hsub (A := V) k
  have := hsub (A := ↥({p}ᶜ : Set SphereThree)) (k + 2)
  have := hsub (A := ↥({p}ᶜ : Set SphereThree)) (k + 1)
  have := hsub (A := ↥({q}ᶜ : Set SphereThree)) (k + 2)
  have := hsub (A := ↥({q}ᶜ : Set SphereThree)) (k + 1)
  exact ⟨(reducedEquivOfHomotopyEquiv eUV.toHomotopyEquiv k).symm.trans
    ((AddEquiv.ofBijective _ (connectingMap_bijective hU hV hcover (n := k))).symm.trans
      (AddEquiv.ofBijective _
        (connectingMap_bijective isOpen_compl_singleton isOpen_compl_singleton hcover'
          (n := k + 1))).symm)⟩

variable {τ : SolidTorus → SphereThree}

/-- The reduced homology of the complement of the core of a tube in the three-sphere is `ℤ` in
degree one and zero in every other degree. -/
theorem IsTube.reducedHomology_compl_tubeCore (hτ : IsTube τ) :
    Nonempty (ReducedHomology ↥(tubeCore τ)ᶜ 1 ≃+ ℤ) ∧
      ∀ k, k ≠ 1 → Subsingleton (ReducedHomology ↥(tubeCore τ)ᶜ k) := by
  obtain ⟨f, hf, hτf⟩ := hτ
  rw [show tubeCore τ = range fun z => f (z, 0) from
    congrArg range (funext fun z => hτf (SolidTorus.core z))]
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1 := by simp
  obtain ⟨⟨e⟩, h⟩ := reducedHomology_sphere 3 _ hE
  refine ⟨(nonempty_reducedHomology_compl_core hf 1).map fun a => a.trans e, fun k hk => ?_⟩
  obtain ⟨a⟩ := nonempty_reducedHomology_compl_core hf k
  have := h (k + 2) (by omega)
  exact a.injective.subsingleton

/-- The complement of the core of a tube in the three-sphere has no homology from degree two on. -/
theorem IsTube.subsingleton_singularHomology_compl_tubeCore (hτ : IsTube τ) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (singularHomology n ↥(tubeCore τ)ᶜ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := hτ.reducedHomology_compl_tubeCore.2 (1 + n + 1) (by omega)
  rw [show 2 + n = (1 + n) + 1 by omega]
  exact (reducedHomologyEquiv _ (1 + n)).symm.injective.subsingleton

/-- The exterior of a tube in the three-sphere has no homology from degree two on. -/
theorem IsTube.subsingleton_singularHomology_knotExterior (hτ : IsTube τ) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (singularHomology n ↥(knotExterior τ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨e, -⟩ := hτ.exists_exteriorHomotopyEquiv
  have := hτ.subsingleton_singularHomology_compl_tubeCore (n := (1 + n) + 1) (by omega)
  have := (reducedHomologyEquiv ↥(tubeCore τ)ᶜ (1 + n)).injective.subsingleton
  rw [show 2 + n = (1 + n) + 1 by omega]
  exact ((reducedHomologyEquiv _ (1 + n)).symm.trans
    (reducedEquivOfHomotopyEquiv e _)).injective.subsingleton

end Canon
