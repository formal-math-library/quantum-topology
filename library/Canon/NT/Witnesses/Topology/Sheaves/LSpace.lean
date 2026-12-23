import Canon.Topology.Sheaves.LSpace
import Canon.Topology.Sheaves.LSpace.Sanity
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open CategoryTheory Opposite TopologicalSpace Topology

noncomputable section

namespace NT.Witnesses.Topology.Sheaves.LSpace

/-- The `2`-adic numbers form an l-space (locally compact, ultrametric hence totally
disconnected, Hausdorff). -/
theorem isLSpace_padic_two : IsLSpace ℚ_[2] :=
  isLSpace_of_locallyCompact_totallyDisconnected ℚ_[2]

/-- The additive group of `ℤ_[2]`, written multiplicatively. -/
abbrev G₂ : Type := Multiplicative ℤ_[2]

/-- The l-space `ℤ_[2]` as a topological space. -/
abbrev X₂ : TopCat.{0} := TopCat.of ℤ_[2]

/-- `ℤ_[2]` acts on itself by translation `g • x = g + x`. -/
instance : MulAction G₂ X₂ := inferInstanceAs (MulAction (Multiplicative ℤ_[2]) ℤ_[2])

@[simp]
theorem smul_def (g : G₂) (x : X₂) : g • x = (Multiplicative.toAdd g + x : ℤ_[2]) := rfl

instance : ContinuousSMul G₂ X₂ :=
  ⟨(continuous_toAdd.comp continuous_fst).add
    (continuous_snd : Continuous fun p : G₂ × ℤ_[2] => p.2)⟩

/-- The open subgroup of translations by elements of norm `< δ` (ultrametric inequality). -/
def ballSubgroup {δ : ℝ} (hδ : 0 < δ) : Subgroup G₂ where
  carrier := {k | ‖Multiplicative.toAdd k‖ < δ}
  one_mem' := by simpa using hδ
  mul_mem' {a b} ha hb := by
    change ‖Multiplicative.toAdd a‖ < δ at ha
    change ‖Multiplicative.toAdd b‖ < δ at hb
    change ‖Multiplicative.toAdd a + Multiplicative.toAdd b‖ < δ
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  inv_mem' {a} ha := by simpa using ha

theorem isOpen_ballSubgroup {δ : ℝ} (hδ : 0 < δ) : IsOpen (ballSubgroup hδ : Set G₂) :=
  isOpen_lt (continuous_norm.comp continuous_toAdd) continuous_const

/-- A locally constant function on `ℤ_[2]` is uniformly locally constant. -/
theorem exists_uniform (s : LocallyConstant (⊤ : Opens X₂) ℂ) :
    ∃ δ > 0, ∀ y y' : (⊤ : Opens X₂), dist (y.1 : ℤ_[2]) y'.1 < δ → s y = s y' := by
  let f : ℤ_[2] → ℂ := fun x => s ⟨x, trivial⟩
  have hf : IsLocallyConstant f :=
    s.isLocallyConstant.comp_continuous (continuous_id.subtype_mk _)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun z : ℂ => f ⁻¹' {z})
    (isCompact_univ (X := ℤ_[2])) (fun z => hf.isOpen_fiber z)
    (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  refine ⟨δ, hδ, fun y y' hyy' => ?_⟩
  obtain ⟨z, hz⟩ := hball y'.1 trivial
  have h1 : f y.1 = z := hz hyy'
  have h2 : f y'.1 = z := hz (Metric.mem_ball_self hδ)
  exact h1.trans h2.symm

/-- The structure sheaf `C^∞` of `ℤ_[2]` with the translation action of `ℤ_[2]`: a G-sheaf for
a non-discrete l-group. -/
noncomputable def translationGSheaf : GSheaf G₂ X₂ where
  sheaf := SheafOfModules.unit (locallyConstantSheaf X₂)
  act g U := (locallyConstantTranslate g U).toAddMonoidHom
  act_smul g U f s := map_mul (locallyConstantTranslate g U) f s
  act_res _ _ _ _ _ := LocallyConstant.ext fun _ => rfl
  act_one U s := LocallyConstant.ext fun x =>
    DFunLike.congr_arg (show LocallyConstant U ℂ from s) (Subtype.ext (one_smul G₂ x.1))
  act_mul g h U s := LocallyConstant.ext fun x =>
    DFunLike.congr_arg (show LocallyConstant U ℂ from s) (Subtype.ext (mul_smul g h x.1))
  smooth s _ := by
    obtain ⟨δ, hδ, hs⟩ := exists_uniform (show LocallyConstant (⊤ : Opens X₂) ℂ from s)
    refine ⟨ballSubgroup hδ, isOpen_ballSubgroup hδ, fun k hk =>
      LocallyConstant.ext fun x => ?_⟩
    refine hs ⟨k • x.1, trivial⟩ ⟨x.1, trivial⟩ ?_
    change dist (Multiplicative.toAdd k + (x.1 : ℤ_[2])) x.1 < δ
    change ‖Multiplicative.toAdd k‖ < δ at hk
    simpa [dist_eq_norm] using hk

/-- Multiplication by `2` (`𝟙 + 𝟙`) is a G-equivariant endomorphism of `translationGSheaf`. -/
noncomputable def twoHom : GSheaf.Hom translationGSheaf translationGSheaf where
  hom := 𝟙 _ + 𝟙 _
  comm g U s := by
    change (translationGSheaf.act g U s) + (translationGSheaf.act g U s) =
      translationGSheaf.act g U (s + s)
    rw [map_add]

end NT.Witnesses.Topology.Sheaves.LSpace

end

