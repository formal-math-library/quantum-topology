/-
First homology acts freely and transitively on the Euler structures of the solid torus.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Models.FurtherTheory.ChargeChern.SolidTorusHomologous

/-!
# The Euler structures of the solid torus and their Chern classes

A twist along a knot raises the degree of a vector field by the winding of the knot, and the degree
determines the structure.  So first homology acts freely and transitively on the structures, and
the Chern class gives a bijection from them to the odd multiples of the class of the core.

## Main results

* `FurtherTheory.SolidTorusModel.exists_homologyAction`: the action is transitive.
* `FurtherTheory.SolidTorusModel.eq_of_homologyAction`: the action is free.
* `FurtherTheory.SolidTorusModel.existsUnique_homologyAction`: a class carries a structure to one
  structure.
* `FurtherTheory.SolidTorusModel.existsUnique_isEulerChernClass`: every structure has one class.
* `FurtherTheory.SolidTorusModel.exists_eq_odd_zsmul`: the class is an odd multiple of the core.
* `FurtherTheory.SolidTorusModel.existsUnique_isEulerChernClass_odd`: each of these is the class of
  one structure.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold

noncomputable section

namespace FurtherTheory.SolidTorusModel

open IsEulerChernClass SingularHomology

/-- The winding around the circle is `1` on the class of the core. -/
theorem exists_isWindingHom_fst (y : ClosedBall 2) :
    ∃ α : integralH1 (Circle × ClosedBall 2) →+ ℤ,
      IsWindingHom (fun x : Circle × ClosedBall 2 => (x.1 : ℂ)) α ∧ α (longitudeClass y) = 1 := by
  obtain ⟨α, hα⟩ := exists_isWindingHom
    (F := fun x : Circle × ClosedBall 2 => (x.1 : ℂ))
    (continuous_subtype_val.comp continuous_fst) fun x => Circle.norm_coe _
  refine ⟨α, hα, ?_⟩
  have h := hα.2.2 (longitude y) ⟨fun s => (s : Fin 2 → ℝ) 1,
    (continuous_apply 1).comp continuous_subtype_val⟩ ?_ fun s => ?_
  · have h1 : ((α (longitudeClass y) : ℤ) : ℝ) = 1 := h.trans (by simp [stdSimplex.vertex])
    exact_mod_cast h1
  · refine Prod.ext (show Circle.exp (2 * π * (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) 1) =
      Circle.exp (2 * π * (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) 1) from ?_) rfl
    simp [stdSimplex.vertex]
  · exact (Circle.coe_exp _).trans (by push_cast; rfl)

variable {g : integralH1 (Circle × ClosedBall 2)}
  {s t : SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)}

/-- **The action of a class raises the degree by its winding.** -/
theorem HasDegree.add_of_homologyAction {α : integralH1 (Circle × ClosedBall 2) →+ ℤ}
    (hα : IsWindingHom (fun x : Circle × ClosedBall 2 => (x.1 : ℂ)) α)
    {u v : ∀ x : Circle × ClosedBall 2, TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x}
    {hu : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) u}
    (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v)
    (h : HomologyAction g (SmoothEulerStructure.mk u hu) (SmoothEulerStructure.mk v hv)) {d : ℤ}
    (hd : HasDegree u d) : HasDegree v (d + α g) := by
  refine h.induction (motive := fun g t => ∀ (v : ∀ x : Circle × ClosedBall 2,
    TangentSpace ((𝓡 1).prod (𝓡∂ 2)) x) (hv : IsRelativeVectorField ((𝓡 1).prod (𝓡∂ 2)) v),
      t = SmoothEulerStructure.mk v hv → HasDegree v (d + α g)) (fun v hv e => ?_)
    (fun g g' V γ u' v' hu' hv' hγ hg huv ih v hv e => ?_) v hv rfl
  · rw [map_zero, add_zero]
    exact hd.congr (Quotient.exact e)
  · rw [map_add, ← add_assoc, ← hg]
    exact (HasDegree.add_winding hα hγ hu' hv' huv (ih u' hu' rfl)).congr (Quotient.exact e)

attribute [local instance] SmoothEulerStructure.hasTorusBoundary_solidTorus

/-- Every multiple of the class of the core acts on the standard structure. -/
theorem exists_homologyAction_zsmul (y : ClosedBall 2) (m : ℤ) :
    ∃ t, HomologyAction (m • longitudeClass y) (standard (-1) (by norm_num)) t := by
  have key : ∀ n : ℕ,
      ∃ t, HomologyAction (n • longitudeClass y) (standard (-1) (by norm_num)) t := fun n => by
    obtain ⟨u, hu, h, -⟩ := exists_homologyAction_nsmul y n n le_rfl
    rw [← show standard (-1) (by norm_num) = SmoothEulerStructure.mk backField
      isRelativeVectorField_backField from Quotient.sound homologous_backField] at h
    exact ⟨_, h⟩
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨t, ht⟩ := key m.toNat
    rw [← natCast_zsmul, Int.toNat_of_nonneg hm] at ht
    exact ⟨t, ht⟩
  · obtain ⟨t, ht⟩ := key (1 - m).toNat
    have h1 := ht.conj
    rw [conj_standard] at h1
    have h2 := (homologyAction_standard y).trans h1
    rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), sub_zsmul, one_zsmul, neg_add,
      neg_neg, add_neg_cancel_left] at h2
    exact ⟨_, h2⟩

/-- **First homology acts transitively** on the structures of the solid torus. -/
theorem exists_homologyAction
    (s t : SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) :
    ∃ g : integralH1 (Circle × ClosedBall 2), HomologyAction g s t := by
  obtain ⟨α, hα, hα1⟩ := exists_isWindingHom_fst (.mk 0 (by simp))
  have hreach : ∀ s, ∃ g : integralH1 (Circle × ClosedBall 2),
      HomologyAction g (standard (-1) (by norm_num)) s := fun s => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep s
    obtain ⟨d, hd⟩ := exists_hasDegree (isRelativeVectorField_standardField (s := -1) (by norm_num))
    obtain ⟨e, he⟩ := exists_hasDegree hv
    obtain ⟨t, ht⟩ := exists_homologyAction_zsmul (.mk 0 (by simp)) (e - d)
    obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep t
    have h1 := hd.add_of_homologyAction hα hw ht
    rw [map_zsmul, hα1, smul_eq_mul, mul_one, add_sub_cancel] at h1
    have h2 : SmoothEulerStructure.mk w hw = SmoothEulerStructure.mk v hv :=
      Quotient.sound (homologous_of_hasDegree hw hv h1 he)
    exact ⟨_, (congrArg (HomologyAction _ _) h2).mp ht⟩
  obtain ⟨g, hg⟩ := hreach s
  obtain ⟨g', hg'⟩ := hreach t
  exact ⟨-g + g', hg.symm.trans hg'⟩

/-- **First homology acts freely.** -/
theorem eq_of_homologyAction {g' : integralH1 (Circle × ClosedBall 2)} (h : HomologyAction g s t)
    (h' : HomologyAction g' s t) : g = g' := by
  obtain ⟨α, hα, hα1⟩ := exists_isWindingHom_fst (.mk 0 (by simp))
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep t
  obtain ⟨d, hd⟩ := exists_hasDegree hu
  have h1 := add_left_cancel (HasDegree.unique hv (hd.add_of_homologyAction hα hv h)
    (hd.add_of_homologyAction hα hv h'))
  obtain ⟨m, rfl, -⟩ := existsUnique_zsmul_longitudeClass (.mk 0 (by simp)) g
  obtain ⟨m', rfl, -⟩ := existsUnique_zsmul_longitudeClass (.mk 0 (by simp)) g'
  simp only [map_zsmul, hα1, smul_eq_mul, mul_one] at h1
  rw [h1]

/-- Every class carries a structure to one structure. -/
theorem existsUnique_homologyAction (g : integralH1 (Circle × ClosedBall 2))
    (s : SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) :
    ∃! t, HomologyAction g s t := by
  obtain ⟨g', hg'⟩ := exists_homologyAction s (standard (-1) (by norm_num))
  obtain ⟨m, hm, -⟩ := existsUnique_zsmul_longitudeClass (.mk 0 (by simp)) (-g' + g)
  obtain ⟨t, ht⟩ := exists_homologyAction_zsmul (.mk 0 (by simp)) m
  have h := hg'.trans ht
  rw [← hm, add_neg_cancel_left] at h
  refine ⟨t, h, fun t' h' => ?_⟩
  obtain ⟨α, hα, -⟩ := exists_isWindingHom_fst (.mk 0 (by simp))
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  obtain ⟨⟨v, hv⟩, rfl⟩ := Quotient.exists_rep t
  obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep t'
  obtain ⟨d, hd⟩ := exists_hasDegree hu
  exact Quotient.sound (homologous_of_hasDegree hw hv (hd.add_of_homologyAction hα hw h')
    (hd.add_of_homologyAction hα hv h))

variable {o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)}
  {c : integralH1 (Circle × ClosedBall 2)}

/-- Every structure of the solid torus has one Chern class. -/
theorem existsUnique_isEulerChernClass
    (s : SmoothEulerStructure ((𝓡 1).prod (𝓡∂ 2)) (Circle × ClosedBall 2)) :
    ∃! c, IsEulerChernClass o s c := by
  obtain ⟨c, hc⟩ := exists_homologyAction s.conj s
  exact ⟨c, ⟨⟨inferInstance, by simp⟩, hc⟩, fun c' h => eq_of_homologyAction h.2 hc⟩

/-- The Chern classes of the solid torus are odd multiples of the class of the core. -/
theorem exists_eq_odd_zsmul (y : ClosedBall 2) (h : IsEulerChernClass o s c) :
    ∃ m : ℤ, c = (2 * m + 1) • longitudeClass y := by
  obtain ⟨g, hg⟩ := exists_homologyAction (standard (-1) (by norm_num)) s
  obtain ⟨m, rfl, -⟩ := existsUnique_zsmul_longitudeClass y g
  refine ⟨m - 1, (existsUnique_isEulerChernClass s).unique h
    ((congrArg (IsEulerChernClass o s) ?_).mp
      ((isEulerChernClass_standard_neg_one o y).add_two_smul hg))⟩
  rw [← mul_zsmul, ← neg_one_zsmul, ← add_zsmul]
  congr 1
  ring

/-- Every odd multiple of the class of the core is the Chern class of one structure. -/
theorem existsUnique_isEulerChernClass_odd (y : ClosedBall 2) (m : ℤ) :
    ∃! s, IsEulerChernClass o s ((2 * m + 1) • longitudeClass y) := by
  obtain ⟨s, hs⟩ := exists_isEulerChernClass_odd o y m
  refine ⟨s, hs, fun t ht => ?_⟩
  obtain ⟨g, hg⟩ := exists_homologyAction s t
  obtain ⟨k, rfl, -⟩ := existsUnique_zsmul_longitudeClass y g
  have h1 := (existsUnique_isEulerChernClass t).unique (hs.add_two_smul hg) ht
  rw [add_eq_left, ← mul_zsmul] at h1
  obtain rfl : k = 0 := by
    have h2 := (existsUnique_zsmul_longitudeClass y 0).unique h1.symm (zero_zsmul _).symm
    omega
  rw [zero_zsmul] at hg
  exact (existsUnique_homologyAction 0 s).unique hg (.zero s)

end FurtherTheory.SolidTorusModel
