/-
Lifts of the mapping classes to the line bundle of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.TwistFrame
import Canon.Lemmas.QuantumRep.TwistLifts

/-!
# The mapping classes act on the line bundle up to rotations

A mapping class acts on the moduli space, and this action lifts to the line bundle with its
connection. Two lifts differ by a rotation, so it is a central extension of the mapping class group
by the circle which acts on the bundle.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.BundleLift.trans`, `QuantumRep.SUn.QuantumModuli.BundleLift.symm`:
  composites and inverses of lifts.
* `QuantumRep.SUn.QuantumModuli.rotationLift`: the rotations.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_centralExtension`: the central extension.
-/

open FurtherTheory.Faithful FlatConnection
open scoped ContDiff Manifold

noncomputable section

namespace QuantumRep.SUn

/-- The inverse of a map that preserves a one-form preserves it. -/
theorem PreservesForm.symm {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace P] [ChartedSpace F P] {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
    {e : P ≃ P} (h : PreservesForm 𝓘(ℝ, F) θ e) (he : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) e)
    (he' : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) e.symm) : PreservesForm 𝓘(ℝ, F) θ e.symm := fun p v => by
  have key := form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, F)) (g := e ∘ e.symm) (g' := id) (x := p)
    (.of_forall e.apply_symm_apply) v
  rw [mfderiv_comp p (he _) (he' p), mfderiv_id] at key
  exact (h (e.symm p) _).symm.trans key

namespace QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {R R' R'' : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop}

/-- The composite of two lifts. -/
def BundleLift.trans (Ψ : Q.BundleLift R) (Ψ' : Q.BundleLift R')
    (h : ∀ a b c, R a b → R' b c → R'' a c) : Q.BundleLift R'' where
  toHomeomorph := Ψ.toHomeomorph.trans Ψ'.toHomeomorph
  map_smul c p := (congrArg Ψ'.toHomeomorph (Ψ.map_smul c p)).trans (Ψ'.map_smul c _)
  rel_proj p := h _ _ _ (Ψ.rel_proj p) (Ψ'.rel_proj _)
  restrict := Ψ.restrict.trans Ψ'.restrict
  restrict_apply p := (Ψ'.restrict_apply _).trans (congrArg Ψ'.toHomeomorph (Ψ.restrict_apply p))
  contMDiff_restrict := Ψ'.contMDiff_restrict.comp Ψ.contMDiff_restrict
  contMDiff_restrict_symm := Ψ.contMDiff_restrict_symm.comp Ψ'.contMDiff_restrict_symm
  map_θ p v := by
    rw [Equiv.coe_trans, mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
      (Ψ'.contMDiff_restrict.mdifferentiable (by simp) _)
      (Ψ.contMDiff_restrict.mdifferentiable (by simp) p)]
    exact (Ψ'.map_θ _ _).trans (Ψ.map_θ p v)

/-- The inverse of a lift. -/
def BundleLift.symm (Ψ : Q.BundleLift R) (h : ∀ a b, R a b → R' b a) : Q.BundleLift R' where
  toHomeomorph := Ψ.toHomeomorph.symm
  map_smul c p := Ψ.toHomeomorph.symm_apply_eq.2 (by
    rw [Ψ.map_smul c, Homeomorph.apply_symm_apply])
  rel_proj p := h _ _ (by simpa using Ψ.rel_proj (Ψ.toHomeomorph.symm p))
  restrict := Ψ.restrict.symm
  restrict_apply p := Ψ.toHomeomorph.eq_symm_apply.2 (by
    rw [← Ψ.restrict_apply, Equiv.apply_symm_apply])
  contMDiff_restrict := Ψ.contMDiff_restrict_symm
  contMDiff_restrict_symm := Ψ.contMDiff_restrict
  map_θ := PreservesForm.symm Ψ.map_θ (Ψ.contMDiff_restrict.mdifferentiable (by simp))
    (Ψ.contMDiff_restrict_symm.mdifferentiable (by simp))

attribute [local instance] irrAction

variable (Q) in
/-- The rotation by an angle is a lift of the identity. -/
def rotationLift (t : ℝ) :
    Q.BundleLift fun m m' => m' = (1 : SurfaceGroupExtension.centreAut g) • m where
  toHomeomorph := Homeomorph.smul (Circle.exp t)
  map_smul c p := smul_comm (Circle.exp t) c p
  rel_proj p := ((one_smul _ _).trans ((Q.proj_eq_iff p _).2 ⟨Circle.exp t, rfl⟩)).symm
  restrict := MulAction.toPerm (Circle.exp t)
  restrict_apply _ := rfl
  contMDiff_restrict := Q.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id
    (f := fun _ : IrrTotal Q => t))
  contMDiff_restrict_symm := by
    rw [show ⇑(MulAction.toPerm (Circle.exp t)).symm = fun p : IrrTotal Q => Circle.exp (-t) • p
      from funext fun p => by rw [Circle.exp_neg]; rfl]
    exact Q.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id
      (f := fun _ : IrrTotal Q => -t))
  map_θ p v := Q.θ_invariant t p v

variable (Q) in
/-- **The mapping classes act up to rotations.** The lifts of all mapping classes to the line bundle
with its connection form a group, a central extension of the mapping class group by the circle of
rotations. -/
theorem exists_centralExtension :
    ∃ G : Subgroup (SurfaceGroupExtension.centreAut g × (Q.Total ≃ₜ Q.Total)),
      (∀ x, x ∈ G ↔ ∃ Ψ : Q.BundleLift fun m m' => m' = x.1 • m, Ψ.toHomeomorph = x.2) ∧
        (∀ α, ∃ f, (α, f) ∈ G) ∧ (∀ f, (1, f) ∈ G ↔ ∃ c : Circle, ∀ p, f p = c • p) ∧
          ∀ x ∈ G, x.1 = 1 → ∀ y ∈ G, x * y = y * x := by
  have hC := LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos
  have := hC.preconnectedSpace_irrTotal Q
  have h0 : (rotationLift Q 0).toHomeomorph = 1 := Homeomorph.ext fun p => by
    show Circle.exp 0 • p = p
    rw [Circle.exp_zero, one_smul]
  let G : Subgroup (SurfaceGroupExtension.centreAut g × (Q.Total ≃ₜ Q.Total)) :=
    { carrier := {x | ∃ Ψ : Q.BundleLift fun m m' => m' = x.1 • m, Ψ.toHomeomorph = x.2}
      mul_mem' := by
        rintro x y ⟨Ψ, hx⟩ ⟨Ψ', hy⟩
        exact ⟨Ψ'.trans Ψ fun a b c h h' => by rw [h', h, ← mul_smul]; rfl, by
          rw [Prod.snd_mul, ← hx, ← hy]
          rfl⟩
      one_mem' := ⟨rotationLift Q 0, h0⟩
      inv_mem' := by
        rintro x ⟨Ψ, hx⟩
        exact ⟨Ψ.symm fun a b h => by rw [h]; exact (inv_smul_smul x.1 a).symm, by
          rw [Prod.snd_inv, ← hx]
          rfl⟩ }
  have hker : ∀ f : Q.Total ≃ₜ Q.Total, (1, f) ∈ G ↔ ∃ c : Circle, ∀ p, f p = c • p := fun f => by
    constructor
    · rintro ⟨Ψ, hf⟩
      obtain ⟨c, hc⟩ := exists_lift_eq_smul (rotationLift Q 0) Ψ
      refine ⟨c, congrFun (f.continuous.ext_on (dense_preimage_proj hC.dense)
        (continuous_const_smul c) fun p hp => ?_)⟩
      have h1 : c • (rotationLift Q 0).toHomeomorph p = (Ψ.restrict ⟨p, hp⟩).1 :=
        congrArg Subtype.val (hc ⟨p, hp⟩)
      rw [h0, Ψ.restrict_apply] at h1
      exact (DFunLike.congr_fun hf p).symm.trans h1.symm
    · rintro ⟨c, hc⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = c := ⟨_, Circle.exp_arg c⟩
      exact ⟨rotationLift Q t, Homeomorph.ext fun p => (hc p).symm⟩
  refine ⟨G, fun x => Iff.rfl, fun α => ?_, hker, ?_⟩
  · obtain ⟨Ψ⟩ := hC.hasPhaseFunctions.nonempty_bundleLift_smul (Q := Q) α
    exact ⟨_, Ψ, rfl⟩
  · rintro ⟨α, f⟩ hf rfl y ⟨Ψ, hy⟩
    obtain ⟨c, hc⟩ := (hker f).1 hf
    refine Prod.ext ((one_mul y.1).trans (mul_one y.1).symm) (Homeomorph.ext fun p => ?_)
    show f (y.2 p) = y.2 (f p)
    rw [hc, hc, ← hy, Ψ.map_smul c]

end QuantumModuli

end QuantumRep.SUn

end
