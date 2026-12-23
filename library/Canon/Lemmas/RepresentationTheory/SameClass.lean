/-
Projective unitary representations of one class.
-/
import Canon.Lemmas.RepresentationTheory.ProjectiveClass

/-!
# Projective unitary representations of one class

Of two projective unitary representations of one class, the second multiplied by suitable phases
multiplies up to exactly the same cocycle as the first.

## Main results

* `Representation.HasProjectiveClass.exists_same_cocycle`.
-/

open groupCohomology

namespace Representation

variable {G : Type} [Group G] {R : Type*} [Semiring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  {S : Type*} [Semiring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]

/-- Phases bring a representation to the cocycle of another one of the same class. -/
theorem HasProjectiveClass.exists_same_cocycle {u : G → unitary R} {v : G → unitary S}
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hu : HasProjectiveClass u κ)
    (hv : HasProjectiveClass v κ) :
    ∃ (c : G → G → Circle) (v' : G → unitary S),
      (∀ g, ∃ z : Circle, (v' g : S) = (z : ℂ) • (v g : S)) ∧
      (∀ g h, (u g : R) * u h = (c g h : ℂ) • (u (g * h) : R)) ∧
      ∀ g h, (v' g : S) * v' h = (c g h : ℂ) • (v' (g * h) : S) := by
  obtain ⟨c, hc, rfl⟩ := hasProjectiveClass_iff.1 hu
  obtain ⟨c', hc', heq⟩ := hasProjectiveClass_iff.1 hv
  obtain ⟨x, hx⟩ := (H2π_eq_iff c c').1 heq.symm
  have hmem : ∀ g, ((Additive.toMul (x g : Additive Circle) : Circle) : ℂ) • (v g : S) ∈ unitary S :=
    fun g => by
    have h1 : star ((Additive.toMul (x g : Additive Circle) : Circle) : ℂ) *
        ((Additive.toMul (x g : Additive Circle) : Circle) : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', Circle.norm_coe]
      simp
    constructor
    · rw [star_smul, smul_mul_smul_comm, h1, Unitary.star_mul_self_of_mem (v g).2, one_smul]
    · rw [star_smul, smul_mul_smul_comm, mul_comm, h1, Unitary.mul_star_self_of_mem (v g).2,
        one_smul]
  refine ⟨fun g h => Additive.toMul (c (g, h) : Additive Circle), fun g => ⟨_, hmem g⟩,
    fun g => ⟨_, rfl⟩, hc, fun g h => ?_⟩
  have h1 : (x h : Additive Circle) - (x (g * h) : Additive Circle) + (x g : Additive Circle) =
      (c (g, h) : Additive Circle) - (c' (g, h) : Additive Circle) := congrFun hx (g, h)
  obtain ⟨a, ha⟩ : ∃ a : Additive Circle, a = x g := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Additive Circle, b = x h := ⟨_, rfl⟩
  obtain ⟨ab, hab⟩ : ∃ ab : Additive Circle, ab = x (g * h) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Additive Circle, d = c (g, h) := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : Additive Circle, d' = c' (g, h) := ⟨_, rfl⟩
  have h2 : Additive.toMul a * Additive.toMul b * Additive.toMul d' =
      Additive.toMul d * Additive.toMul ab := by
    rw [← toMul_add, ← toMul_add, ← toMul_add]
    congr 1
    have h3 : b - ab + a = d - d' := by rw [ha, hb, hab, hd, hd']; exact h1
    rw [← sub_eq_zero] at h3 ⊢
    rw [← h3]
    abel
  show ((Additive.toMul (x g : Additive Circle) : Circle) : ℂ) • (v g : S) *
      (((Additive.toMul (x h : Additive Circle) : Circle) : ℂ) • (v h : S)) =
    ((Additive.toMul (c (g, h) : Additive Circle) : Circle) : ℂ) •
      (((Additive.toMul (x (g * h) : Additive Circle) : Circle) : ℂ) • (v (g * h) : S))
  rw [smul_mul_smul_comm, hc', smul_smul, smul_smul]
  exact congrArg (fun z : ℂ => z • (v (g * h) : S))
    (by subst ha hb hab hd hd'
        rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_mul]
        exact congrArg _ h2)

end Representation
