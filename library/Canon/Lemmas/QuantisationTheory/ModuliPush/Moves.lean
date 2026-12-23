/-
A point push that moves a point of the moduli space of odd degree in genus two.
-/
import Canon.Lemmas.QuantisationTheory.ModuliPush.Crossing
import Canon.Lemmas.QuantisationTheory.ModuliPush.Pauli
import Canon.Lemmas.Surface.GenusTwoHandleCurves
import Canon.Lemmas.Surface.StandardHalfTurnClass

/-!
# Pushes of the puncture in odd degree

For `SU(2)`, odd degree and genus two a push of the puncture across a curve moves a point of the
moduli space, in every marking over the surface group.  So the lifts of the trivial class of the
closed surface do not act alike.

## Main results

* `QuantisationTheory.ModuliPush.exists_forgetsTo_one_moves`: the push.
* `QuantisationTheory.ModuliPush.exists_forgetsTo_one_moves_standard`: on the standard surface.
-/

open Set FlatConnection Surface Surface.PunctureMarking
open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.ModuliPush

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- If an automorphism fixes the class of a point, the traces of the point at an element and at
its image are equal. -/
theorem trace_apply_of_smul_eq {g n : ℕ} {d : ZMod n} {α : SurfaceGroupExtension.centreAut g}
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (h : α • (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) = Quotient.mk'' ρ)
    (w : SurfaceGroupExtension g) :
    Matrix.trace (PresentedGroup.toGroup ρ.2.1 ((α : MulAut (SurfaceGroupExtension g)) w)).1 =
      Matrix.trace (PresentedGroup.toGroup ρ.2.1 w).1 := by
  obtain ⟨k, hk⟩ := Quotient.eq''.1 h
  set ψ := PresentedGroup.toGroup ρ.2.1
  set c := ConjAct.ofConjAct k
  have e : ψ.comp (α⁻¹).1.toMonoidHom = (MulAut.conj c).toMonoidHom.comp ψ :=
    PresentedGroup.ext fun o => by
      have h1 := congrFun (congrArg Subtype.val hk) o
      refine Eq.trans h1.symm ?_
      change c * ρ.1 o * c⁻¹ = c * ψ (PresentedGroup.of o) * c⁻¹
      rw [PresentedGroup.toGroup.of]
  have h2 := DFunLike.congr_fun e ((α : MulAut (SurfaceGroupExtension g)) w)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    show (α⁻¹).1 ((α : MulAut (SurfaceGroupExtension g)) w) = w from
      (α : MulAut (SurfaceGroupExtension g)).symm_apply_apply w] at h2
  rw [h2, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← mul_assoc,
    ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]

/-- Conjugate elements have equal traces at a point. -/
theorem trace_eq_of_isConj {g n : ℕ} {d : ZMod n}
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) {x y : SurfaceGroupExtension g}
    (h : IsConj x y) :
    Matrix.trace (PresentedGroup.toGroup ρ.2.1 x).1 =
      Matrix.trace (PresentedGroup.toGroup ρ.2.1 y).1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm,
    ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]

/-- For `SU(2)` and odd degree in genus two some push of the puncture across a curve forgets to
the trivial class, induces an automorphism, and every automorphism it induces moves a point. -/
theorem exists_forgetsTo_one_moves (Sg : ClosedOriented S 2) {a b : Set S}
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (hab : CrossOnce a b) :
    ∃ (p : S) (q : ({p}ᶜ : Set S)) (φ : Mod Sg.orientation ({p} : Set S)),
      (∃ (f : diffeoGroup Sg.orientation ({p} : Set S))
        (f₀ : diffeoGroup Sg.orientation (∅ : Set S)), (f₀ : S ≃ₜ S) = f ∧
          (QuotientGroup.mk f : Mod Sg.orientation ({p} : Set S)) = φ ∧
            (QuotientGroup.mk f₀ : Mod Sg.orientation (∅ : Set S)) = 1) ∧
        (∃ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2)
          (m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord 2)}),
            LiesOver μ m) ∧
        ∀ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2)
          (m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord 2)}),
          LiesOver μ m →
            (∃ α, Mod.InducesExtensionAut Sg μ φ α) ∧
              ∀ α, Mod.InducesExtensionAut Sg μ φ α →
                ∃ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • x ≠ x := by
  obtain ⟨p, q, φ, hφ, hφm⟩ := exists_forgetsTo_one_isConj Sg ha hb hab
  refine ⟨p, q, φ, hφ, exists_liesOver two_pos Sg.isOfType p q, fun μ m hl => ⟨?_, fun α hα => ?_⟩⟩
  · induction φ using QuotientGroup.induction_on with
    | _ f =>
      have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
      have : PathConnectedSpace ({p}ᶜ : Set S) :=
        (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
      let γ := PathConnectedSpace.somePath (puncturedHomeo f q) q
      exact ⟨⟨_, congr_puncturedExtensionAut_centre hl Sg.orientation f.2.1.1.1 (f.2.1.1.2.2 p)
        (apply_eq_of_mem_diffeoGroup_singleton f.2) (puncturedHomeo f) (fun _ => rfl) γ⟩,
        diffeoExtensionClass_eq Sg μ f γ⟩
  · obtain ⟨X, Z, i, j, hZ, hJ, hα'⟩ := hφm μ m hl
    obtain ⟨ρ, hρ⟩ := exists_trace_ne_zero X
    refine ⟨Quotient.mk'' ρ, fun h => hρ ?_⟩
    set ψ := PresentedGroup.toGroup ρ.2.1
    have hψJ : ψ (SurfaceGroupExtension.centre 2) = sign 1 := by
      rw [SurfaceGroupExtension.centre, PresentedGroup.toGroup.of]
      exact ρ.2.2
    have hψZ : ψ Z = sign 1 := by
      rcases Int.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
      · exfalso
        have h1 : ψ Z = 1 := by
          rw [hZ, map_zpow, hψJ, hr, ← two_mul, _root_.zpow_mul]
          rw [zpow_two, ← sign_add, show (1 : ZMod 2) + 1 = 0 from rfl, sign_zero, _root_.one_zpow]
        have h2 := congrArg ψ hJ
        rw [map_zpow, h1, _root_.one_zpow, hψJ] at h2
        have h3 := congrFun (congrFun (congrArg Subtype.val h2) 0) 0
        rw [coe_sign_one] at h3
        norm_num at h3
      · rw [hZ, map_zpow, hψJ, hr, zpow_add_one, _root_.zpow_mul, zpow_two, ← sign_add,
          show (1 : ZMod 2) + 1 = 0 from rfl, sign_zero, _root_.one_zpow, one_mul]
    have e := (trace_apply_of_smul_eq h (Z * X)).symm.trans (trace_eq_of_isConj ρ (hα' α hα))
    rw [map_mul, hψZ, Submonoid.coe_mul, coe_sign_one, neg_one_mul, Matrix.trace_neg] at e
    linear_combination (-1 / 2 : ℂ) * e

/-- On the standard surface of genus two some push of the puncture forgets to the trivial class
and, in some marking over the surface group, induces automorphisms, all of which move a point of
the moduli space of odd degree. -/
theorem exists_forgetsTo_one_moves_standard :
    ∃ (p : standard 2) (q : ({p}ᶜ : Set (standard 2)))
      (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2)
      (φ : Mod (Hyperelliptic.standardClosedOriented 2).orientation ({p} : Set (standard 2))),
      (∃ (f : diffeoGroup (Hyperelliptic.standardClosedOriented 2).orientation
          ({p} : Set (standard 2)))
        (f₀ : diffeoGroup (Hyperelliptic.standardClosedOriented 2).orientation
          (∅ : Set (standard 2))), (f₀ : standard 2 ≃ₜ standard 2) = f ∧
          (QuotientGroup.mk f : Mod (Hyperelliptic.standardClosedOriented 2).orientation
            ({p} : Set (standard 2))) = φ ∧
          (QuotientGroup.mk f₀ : Mod (Hyperelliptic.standardClosedOriented 2).orientation
            (∅ : Set (standard 2))) = 1) ∧
        (∃ α, Mod.InducesExtensionAut (Hyperelliptic.standardClosedOriented 2) μ φ α) ∧
          ∀ α, Mod.InducesExtensionAut (Hyperelliptic.standardClosedOriented 2) μ φ α →
            ∃ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • x ≠ x := by
  obtain ⟨h₁, h₂, -⟩ := GenusTwo.isSimpleClosedCurve_chain
  obtain ⟨p, q, φ, hφ, ⟨μ, m, hl⟩, h⟩ := exists_forgetsTo_one_moves
    (Hyperelliptic.standardClosedOriented 2) h₁ h₂ GenusTwo.crossOnce_chain.1
  exact ⟨p, q, μ, φ, hφ, h μ m hl⟩

end QuantisationTheory.ModuliPush
