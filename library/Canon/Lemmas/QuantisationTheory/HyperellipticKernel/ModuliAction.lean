/-
The half turn of the standard surface of genus two acts trivially on the moduli space of flat
SU(2) connections.
-/
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.Extension
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.SpecialUnitaryTriples
import Canon.Lemmas.Surface.PunctureLoop
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Surface.ExtensionAut
import Canon.Surface.Hyperelliptic

/-!
# The half turn in genus two and the moduli space of flat `SU(2)` connections

For `n = 2` and `d = 0` the moduli space is that of the homomorphisms of the surface group into
`SU(2)` up to conjugation.  An automorphism induced by a diffeomorphism that inverts a system
turns each such homomorphism into a conjugate, so it fixes the moduli space.  At the puncture
`(1, 0, 0)` and the base point `(-1, 0, 0)` of the standard surface the half turn does so.

## Main results

* `QuantisationTheory.HyperellipticKernel.smul_moduli_eq_self_of_induces`: over an inverted system
  the induced automorphism fixes every point of the moduli space.
* `QuantisationTheory.HyperellipticKernel.standardRotDiffeo_mem_moduliKernel`: in every marking at
  these points the hyperelliptic class has over it a class fixing the moduli space and is not
  trivial.
* `QuantisationTheory.HyperellipticKernel.exists_hyperelliptic_mem_moduliKernel`: some marking at
  these points lies over one of the surface, and in it a class over a hyperelliptic involution fixes
  the moduli space.
-/

open FlatConnection Surface Surface.Hyperelliptic Surface.PunctureMarking
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- The base point `(-1, 0, 0)` off the puncture `(1, 0, 0)`. -/
def offPoint : ({farPoint}ᶜ : Set (standard 2)) := ⟨basePoint, basePoint_ne_farPoint⟩

/-- The half turn fixes the puncture, so it is a diffeomorphism of the pointed surface. -/
theorem standardRot_mem_diffeoGroup_farPoint :
    standardRot 2 ∈ diffeoGroup (standardOrientation 2) ({farPoint} : Set (standard 2)) :=
  ⟨(standardRot_mem_diffeoGroup 2).1,
    (Set.image_singleton).trans (congrArg _ standardRot_farPoint)⟩

/-- The half turn as a diffeomorphism fixing the puncture. -/
def pointedHalfTurn :
    diffeoGroup (standardClosedOriented 2).orientation ({farPoint} : Set (standard 2)) :=
  ⟨standardRot 2, standardRot_mem_diffeoGroup_farPoint⟩

/-- The central element that `SU(2)` assigns to the degree zero is the identity. -/
theorem specialUnitaryCentre_two_zero :
    ((specialUnitaryCentre 2 (0 : ZMod 2)) : Matrix.specialUnitaryGroup (Fin 2) ℂ) = 1 := by
  refine Subtype.ext ?_
  simp [specialUnitaryCentre]

/-- An automorphism induced over an inverted system fixes every point of the moduli space. -/
theorem smul_moduli_eq_self_of_induces {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {Sg : ClosedOriented S 2}
    {p : S} {q : ({p}ᶜ : Set S)} {μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    {f : diffeoGroup Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut 2}
    (hα : Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α)
    (hinv : InvertsSystemAt (f : S ≃ₜ S) q.1)
    (x : SpecialUnitaryModuli 2 2 (0 : ZMod 2)) : α • x = x := by
  induction x using Quotient.inductionOn' with
  | h ρ =>
    obtain ⟨A, B, C, D, c, hrel, -, hK⟩ := exists_quadruple_of_induces hα hinv
      (PresentedGroup.toGroup ρ.2.1)
      ((PresentedGroup.toGroup.of ρ.2.1).trans (ρ.2.2.trans specialUnitaryCentre_two_zero))
    obtain ⟨K, hK'⟩ := exists_forall_conj_eq_inv A B C D hrel
    refine Quotient.sound' ⟨ConjAct.toConjAct (c * K)⁻¹, Subtype.ext (funext fun o => ?_)⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct (c * K)⁻¹) * ρ.1 o *
      (ConjAct.ofConjAct (ConjAct.toConjAct (c * K)⁻¹))⁻¹ =
        PresentedGroup.toGroup ρ.2.1 ((α⁻¹).1 (PresentedGroup.of o))
    have h := hK (MulAut.conj K).toMonoidHom hK' ((α⁻¹).1 (PresentedGroup.of o))
    rw [show (α : MulAut (SurfaceGroupExtension 2)) ((α⁻¹).1 (PresentedGroup.of o)) =
      PresentedGroup.of o from MulEquiv.apply_symm_apply _ _, PresentedGroup.toGroup.of] at h
    rw [ConjAct.ofConjAct_toConjAct, h]
    simp [mul_assoc]

/-- In every marking at these points some automorphism is induced by the half turn fixing the
puncture. -/
theorem exists_inducesExtensionAut_pointedHalfTurn
    (μ : PuncturedExtension farPoint offPoint ≃* SurfaceGroupExtension 2) :
    ∃ α : SurfaceGroupExtension.centreAut 2,
      Mod.InducesExtensionAut (standardClosedOriented 2) μ
        (QuotientGroup.mk pointedHalfTurn) α := by
  let Sg := standardClosedOriented 2
  have : T2Space (standard 2) := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({farPoint}ᶜ : Set (standard 2)) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton farPoint)).pathConnectedSpace
  obtain ⟨μ₀, m, hl⟩ := exists_liesOver two_pos Sg.isOfType farPoint offPoint
  let f := pointedHalfTurn
  have hfq : puncturedHomeo f offPoint = offPoint := Subtype.ext standardRot_basePoint
  let γ : Path (puncturedHomeo f offPoint) offPoint := (Path.refl offPoint).cast hfq rfl
  let A := puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ
  have hA : MulAut.congr μ₀ A (SurfaceGroupExtension.centre 2) = SurfaceGroupExtension.centre 2 :=
    congr_puncturedExtensionAut_centre hl Sg.orientation f.2.1.1.1 (f.2.1.1.2.2 farPoint)
      standardRot_farPoint (puncturedHomeo f) (fun _ => rfl) γ
  let τ : MulAut (SurfaceGroupExtension 2) := μ₀.symm.trans μ
  obtain ⟨j, hj⟩ := exists_centre_zpow_eq_symm_centre le_rfl τ
  have hcongr : ∀ y, MulAut.congr μ A y = τ (MulAut.congr μ₀ A (τ.symm y)) := fun y => by
    simp [MulAut.congr, τ]
  have hfix : MulAut.congr μ A (SurfaceGroupExtension.centre 2) =
      SurfaceGroupExtension.centre 2 := by
    rw [hcongr, ← hj, map_zpow, hA, hj, τ.apply_symm_apply]
  exact ⟨⟨MulAut.congr μ A, hfix⟩, diffeoExtensionClass_eq Sg μ f γ⟩

/-- **The hyperelliptic involution induces the identity of the moduli space.**  For the standard
surface of genus two, `n = 2`, `d = 0` and every marking at these points, the class of the half
turn is a hyperelliptic involution, a class over it fixing the puncture fixes every point of the
moduli space, so that it lies in the moduli kernel, and it is not trivial. -/
theorem standardRotDiffeo_mem_moduliKernel
    (μ : PuncturedExtension farPoint offPoint ≃* SurfaceGroupExtension 2) :
    (∃ φ : Mod (standardClosedOriented 2).orientation ({farPoint} : Set (standard 2)),
      (∃ (f : diffeoGroup (standardClosedOriented 2).orientation ({farPoint} : Set (standard 2)))
        (f₀ : diffeoGroup (standardClosedOriented 2).orientation (∅ : Set (standard 2))),
          (f₀ : standard 2 ≃ₜ standard 2) = f ∧
          (QuotientGroup.mk f : Mod (standardClosedOriented 2).orientation
            ({farPoint} : Set (standard 2))) = φ ∧
          (QuotientGroup.mk f₀ : Mod (standardClosedOriented 2).orientation
            (∅ : Set (standard 2))) = QuotientGroup.mk (standardRotDiffeo 2)) ∧
      ∃ α, Mod.InducesExtensionAut (standardClosedOriented 2) μ φ α ∧
        ∀ x : SpecialUnitaryModuli 2 2 (0 : ZMod 2), α • x = x) ∧
    (QuotientGroup.mk (standardRotDiffeo 2) :
        Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))) ≠ 1 ∧
    IsHyperellipticInvolution (standardClosedOriented 2)
      (QuotientGroup.mk (standardRotDiffeo 2)) := by
  refine ⟨?_, fun h => ?_, standardRotDiffeo 2,
    ⟨standardRot_standardRot 2, ncard_fixedPoints_standardRot 2⟩, rfl⟩
  swap
  · have h2 := orderOf_mk_standardRot (g := 2) (by norm_num)
    rw [show (QuotientGroup.mk ⟨standardRot 2, standardRot_mem_diffeoGroup 2⟩ :
      Mod (standardOrientation 2) (∅ : Set (standard 2))) = 1 from h, orderOf_one] at h2
    norm_num at h2
  obtain ⟨α, hα⟩ := exists_inducesExtensionAut_pointedHalfTurn μ
  exact ⟨QuotientGroup.mk pointedHalfTurn, ⟨pointedHalfTurn, standardRotDiffeo 2, rfl, rfl, rfl⟩,
    α, hα, smul_moduli_eq_self_of_induces hα invertsSystemAt_standardRot⟩

/-- Some marking at these points lies over one of the surface, and in it a hyperelliptic involution
that is not trivial has over it a class fixing the moduli space: it lies in the moduli kernel. -/
theorem exists_hyperelliptic_mem_moduliKernel :
    ∃ (μ : PuncturedExtension farPoint offPoint ≃* SurfaceGroupExtension 2)
      (m : FundamentalGroup.Concat (standard 2) offPoint.1 ≃*
        PresentedGroup {FreeGroup.mk (surfaceWord 2)})
      (H : Mod (standardClosedOriented 2).orientation (∅ : Set (standard 2))),
      LiesOver μ m ∧ IsHyperellipticInvolution (standardClosedOriented 2) H ∧ H ≠ 1 ∧
        (∃ φ : Mod (standardClosedOriented 2).orientation ({farPoint} : Set (standard 2)),
      (∃ (f : diffeoGroup (standardClosedOriented 2).orientation ({farPoint} : Set (standard 2)))
        (f₀ : diffeoGroup (standardClosedOriented 2).orientation (∅ : Set (standard 2))),
          (f₀ : standard 2 ≃ₜ standard 2) = f ∧
          (QuotientGroup.mk f : Mod (standardClosedOriented 2).orientation
            ({farPoint} : Set (standard 2))) = φ ∧
          (QuotientGroup.mk f₀ : Mod (standardClosedOriented 2).orientation
            (∅ : Set (standard 2))) = H) ∧
      ∃ α, Mod.InducesExtensionAut (standardClosedOriented 2) μ φ α ∧
        ∀ x : SpecialUnitaryModuli 2 2 (0 : ZMod 2), α • x = x) := by
  obtain ⟨μ, m, hl⟩ := exists_liesOver two_pos
    (standardClosedOriented 2).isOfType farPoint offPoint
  obtain ⟨h1, h2, h3⟩ := standardRotDiffeo_mem_moduliKernel μ
  exact ⟨μ, m, _, hl, h3, h2, h1⟩

end QuantisationTheory.HyperellipticKernel

end
