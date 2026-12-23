/-
The orientation double cover of a gluing with the signs of the proofs.
-/
import Canon.Lemmas.NormalSurfaces.Closing.SignCover
import Canon.Lemmas.Topology.TetrahedralGluing.MoveSequences
import Canon.Published3.Triangulation.OrientationCover

/-!
# The orientation double cover of a gluing

The double cover `NormalSurfaces.signCover` of a gluing takes two copies of each tetrahedron, with
the signs `0` and `1` modulo `2`; the official `Published3.orientationCover` has the signs `1` and
`-1`.
They are the same gluing and have the same map to the glued space, with the signs renamed.

## Main results

* `Published3.Links.reindex_signCover`: the gluings agree.
* `Published3.Links.exists_homeomorph_signCover`: the maps agree.
-/

open TetrahedralGluing NormalSurfaces

namespace Published3.Links

/-- The sign `(-1) ^ b`. -/
def coverSign : ZMod 2 ≃ ℤˣ where
  toFun b := if b = 0 then 1 else -1
  invFun s := if s = 1 then 0 else 1
  left_inv := by decide
  right_inv := by decide

variable {τ : Type} (g : TetrahedralGluing τ)

/-- The faces of the two covers are glued alike. -/
theorem partner_coverSign (f : (τ × ZMod 2) × Fin 4) :
    (orientationCover g).partner ((f.1.1, coverSign f.1.2), f.2) =
      (((signCover g).partner f).1.map id coverSign, ((signCover g).partner f).2) := by
  have key : ∀ (σ : ℤˣ) (b : ZMod 2),
      -σ * coverSign b = coverSign (b + if σ = 1 then 1 else 0) := by decide
  exact Prod.ext (Prod.ext rfl (key _ _)) rfl

/-- **The two covers are the same gluing**, with the signs renamed. -/
theorem reindex_signCover :
    (signCover g).reindex ((Equiv.refl τ).prodCongr coverSign) = orientationCover g := by
  have h1 : ((signCover g).reindex ((Equiv.refl τ).prodCongr coverSign)).partner =
      (orientationCover g).partner := funext fun f => by
    have h2 := partner_coverSign g ((f.1.1, coverSign.symm f.1.2), f.2)
    rw [coverSign.apply_symm_apply] at h2
    exact h2.symm
  have h2 : ∀ {A B : TetrahedralGluing (τ × ℤˣ)}, A.partner = B.partner →
      A.vertexMap = B.vertexMap → A = B := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  exact h2 h1 rfl

/-- **The two covers have the same map to the glued space.** -/
theorem exists_homeomorph_signCover : ∃ φ : (signCover g).space ≃ₜ (orientationCover g).space,
    orientationCoverMap g ∘ φ = coverMap g := by
  obtain ⟨φ, hφ, -⟩ := exists_homeomorph_of_relabel (K := signCover g) (L := orientationCover g)
    (e := (Equiv.refl τ).prodCongr coverSign) (π := fun _ => 1)
    fun f => ⟨partner_coverSign g f, by simp [orientationCover, signCover]⟩
  refine ⟨φ, funext fun x => ?_⟩
  induction x using Quot.ind with
  | mk p => exact congrArg (orientationCoverMap g) (hφ p)

end Published3.Links
