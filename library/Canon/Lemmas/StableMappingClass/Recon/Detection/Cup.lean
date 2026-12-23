/-
Pull-back followed by the product with a cocycle, as a map of germs.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Germ
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Basic

/-!
# The maps of germs of a stratum

Two targets of germs are of interest: the space itself with a closed support, and a space over it
with a finite group acting over it, whose cochains are averaged over the group.  The maps into
them pull a cochain back and multiply it by a fixed cocycle of even degree.

## Main definitions

* `StableMappingClass.Recon.GermTarget.ofSupport`: the space with a support.
* `StableMappingClass.Recon.GermTarget.ofGroup`: a space over it with a finite group acting.
* `StableMappingClass.Recon.GermMap.cupPull`: the maps.

## Main results

* `StableMappingClass.Recon.killsRelCycles_cup_right`: the product with a cocycle of a cochain
  killing cycles kills relative cycles.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X] {P : Type v} [TopologicalSpace P]

/-- The pull-back vanishes over a set on which the cochain does. -/
theorem isVanishingOn_transport (f : C(P, X)) {k : ℕ} {w : singularCochain X ℂ k} {N : Set X}
    (h : IsVanishingOn w N) :
    IsVanishingOn (singularCochainTransport ℂ f k w) (f ⁻¹' N) := fun σ hσ =>
  h _ fun t => by rw [SingularSimplex.toMap_ofMap]; exact hσ t

/-- Pull-back along the identity. -/
theorem singularCochainTransport_id (k : ℕ) (w : singularCochain X ℂ k) :
    singularCochainTransport ℂ (ContinuousMap.id X) k w = w := funext fun σ => by
  change w (SingularSimplex.ofMap ((ContinuousMap.id X).comp (SingularSimplex.toMap σ))) = w σ
  rw [ContinuousMap.id_comp, SingularSimplex.ofMap_toMap]

/-- Pull-back along a composite. -/
theorem singularCochainTransport_comp {Y : Type*} [TopologicalSpace Y] (f : C(P, X))
    (g : C(X, Y)) (k : ℕ) (w : singularCochain Y ℂ k) :
    singularCochainTransport ℂ f k (singularCochainTransport ℂ g k w) =
      singularCochainTransport ℂ (g.comp f) k w := funext fun σ => by
  change w (SingularSimplex.ofMap (g.comp (SingularSimplex.toMap
    (SingularSimplex.ofMap (f.comp (SingularSimplex.toMap σ)))))) =
      w (SingularSimplex.ofMap ((g.comp f).comp (SingularSimplex.toMap σ)))
  rw [SingularSimplex.toMap_ofMap, ContinuousMap.comp_assoc]

/-- The front face of full degree is the simplex. -/
theorem map_frontFace_self (S : SSet.{u}) (n : ℕ) (t : S _⦋n⦌) :
    S.map (frontFace n n).op t = t := by
  have h : frontFace n n = 𝟙 _ := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val]
    have := i.isLt
    show min i.val n = i.val
    omega
  rw [h]
  simp

namespace GermTarget

/-- The space itself with a closed support. -/
abbrev ofSupport (S : Set X) (hS : IsClosed S) : GermTarget.{u, u} X where
  carrier := X
  proj := ContinuousMap.id X
  supp := S
  isClosed_supp := hS
  avg _ := LinearMap.id
  avg_avg _ _ := rfl
  avg_coboundary _ _ := rfl
  avg_vanishing h := h
  avg_vanishing_supp h := h

variable (A : Type*) [Group A] [Fintype A] [MulAction A P] [ContinuousConstSMul A P]

/-- The average of the translates of a cochain. -/
def groupAverage (j : ℕ) : singularCochain P ℂ j →ₗ[ℂ] singularCochain P ℂ j :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a : A, singularCochainTransport ℂ (translateMap A a) j

/-- The average, evaluated. -/
theorem groupAverage_apply (j : ℕ) (w : singularCochain P ℂ j) :
    groupAverage A j w =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, singularCochainTransport ℂ (translateMap A a) j w := by
  rw [groupAverage, LinearMap.smul_apply, LinearMap.sum_apply]

/-- An invariant cochain is its average. -/
theorem groupAverage_eq_self {j : ℕ} {w : singularCochain P ℂ j}
    (h : ∀ a : A, singularCochainTransport ℂ (translateMap A a) j w = w) :
    groupAverage A j w = w := by
  rw [groupAverage_apply, Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- The average is invariant. -/
theorem transport_groupAverage (b : A) (j : ℕ) (w : singularCochain P ℂ j) :
    singularCochainTransport ℂ (translateMap A b) j (groupAverage A j w) =
      groupAverage A j w := by
  rw [groupAverage_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight b) _ _ fun a => ?_
  rw [singularCochainTransport_comp]
  congr 2
  ext y
  exact (mul_smul a b y).symm

/-- The average of a cochain vanishing on an invariant set vanishes there. -/
theorem isVanishingOn_groupAverage {j : ℕ} {w : singularCochain P ℂ j} {B : Set P}
    (h : IsVanishingOn w B) (hB : ∀ a : A, ∀ y ∈ B, a • y ∈ B) :
    IsVanishingOn (groupAverage A j w) B := by
  rw [groupAverage_apply]
  refine IsVanishingOn.smul _ fun σ hσ => ?_
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun a _ =>
    isVanishingOn_transport (translateMap A a) h σ fun t => hB a _ (hσ t)

/-- A space over `X` with an invariant closed support and a finite group acting over `X`. -/
abbrev ofGroup (π : C(P, X)) (hπ : ∀ (a : A) y, π (a • y) = π y) (S : Set P) (hS : IsClosed S)
    (hSA : ∀ (a : A) (y : P), a • y ∈ S → y ∈ S) : GermTarget.{u, v} X where
  carrier := P
  proj := π
  supp := S
  isClosed_supp := hS
  avg := groupAverage A
  avg_avg j w := groupAverage_eq_self A fun a => transport_groupAverage A a j w
  avg_coboundary j w := by
    rw [groupAverage_apply, groupAverage_apply, map_smul, map_sum]
    simp only [singularCochainTransport_singularCoboundary]
  avg_vanishing h := isVanishingOn_groupAverage A h fun a y hy => by
    rwa [mem_preimage, hπ]
  avg_vanishing_supp h := isVanishingOn_groupAverage A h fun a y hy =>
    ⟨by rw [mem_preimage, hπ]; exact hy.1, fun h => hy.2 (hSA a y h)⟩

end GermTarget

/-- The coboundary of the product with a cocycle of even degree on the left. -/
theorem isVanishingOn_coboundary_cup {s j : ℕ} (hs : Even s) {τ : singularCochain P ℂ s}
    {W : Set P} (hτ : IsVanishingOn (singularCoboundary ℂ P ℂ s τ) W)
    (w : singularCochain P ℂ j) :
    IsVanishingOn (cochainCupAux (LinearMap.mul ℂ ℂ) s (j + 1) (s + (j + 1)) τ
        (singularCoboundary ℂ P ℂ j w) -
      singularCoboundary ℂ P ℂ (s + j) (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ w)) W := by
  rw [singularCoboundary_cochainCupAux, hs.neg_one_pow, one_smul]
  have h := (isVanishingOn_zero (X := P) (A := ℂ) (s + (j + 1)) W).sub
    (hτ.cochainCupAux_left (LinearMap.mul ℂ ℂ) j (s + j + 1) w)
  intro σ hσ
  have h' := h σ hσ
  simp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply] at h' ⊢
  linear_combination h'

namespace GermMap

/-- **The maps.**  The pull-back followed by the product with a fixed cocycle of even degree
vanishing off the support, when the result is averaged. -/
def cupPull (D : GermTarget.{u, v} X) {V : Set X} {s : ℕ} (hs : Even s)
    (τ : singularCochain D.carrier ℂ s) (hτ : IsRelCocycleOn D.supp (D.proj ⁻¹' V) τ)
    (havg : ∀ j w, D.avg (s + j) (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ
        (singularCochainTransport ℂ D.proj j w)) =
      cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ (singularCochainTransport ℂ D.proj j w)) :
    GermMap D s V where
  toFun j := (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ).comp
    (singularCochainTransport ℂ D.proj j)
  avg_apply := havg
  vanishing {j} _ _ _ h := by
    rw [LinearMap.comp_apply]
    exact (isVanishingOn_transport D.proj h).cochainCupAux_right (LinearMap.mul ℂ ℂ) s (s + j) τ
  vanishing_supp j w := by
    rw [LinearMap.comp_apply]
    exact hτ.1.cochainCupAux_left (LinearMap.mul ℂ ℂ) j (s + j) _
  coboundary j w := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, singularCochainTransport_singularCoboundary]
    exact isVanishingOn_coboundary_cup hs hτ.2 _

end GermMap

/-- The product of a cocycle vanishing off `S` with a cochain killing the cycles of `W` kills the
relative cycles of `W`. -/
theorem killsRelCycles_cup_right {s j : ℕ} (hs : Even s) {S W : Set P} (hS : IsClosed S)
    {τ : singularCochain P ℂ s} (hτ : IsRelCocycleOn S W τ) {w : singularCochain P ℂ j}
    (hw : KillsRelCycles univ W w) :
    KillsRelCycles S W (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ w) := by
  let D := GermTarget.ofSupport S hS
  have h : D.IsNull W (cochainCupAux (LinearMap.mul ℂ ℂ) s j (s + j) τ
      (singularCochainTransport ℂ (ContinuousMap.id P) j w)) :=
    (GermMap.cupPull D hs τ hτ fun _ _ => rfl).isNull_apply Subset.rfl hw
  rw [singularCochainTransport_id] at h
  exact h

end StableMappingClass.Recon
