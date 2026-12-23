/-
Homotopic maps send singular cycles to homologous ones.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology

/-!
# Homotopic images of cycles

A homotopy `F : ℝ × X → Y` moves a singular cycle of positive degree at time zero to a homologous
cycle at time one: on `ℝ × X` the translations of the first coordinate give doubled simplices,
whose prism is pushed forward by `F`.

## Main results

* `SingularSubdivision.exists_sbdry_eq_push_sub_push`: the two images are homologous.
-/

noncomputable section

open Finsupp

namespace SingularSubdivision

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- Induced maps compose. -/
theorem push_push (φ : C(X, Y)) (ψ : C(Y, Z)) (c : SChain X n) :
    push ψ n (push φ n c) = push (ψ.comp φ) n c := by
  suffices h : push ψ n ∘ₗ push φ n = push (ψ.comp φ) n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp [push_single, ContinuousMap.comp_assoc]

/-- A chain whose simplices take their values in a subset comes from that subset. -/
theorem exists_push_val_eq {S : Set X} {c : SChain X n}
    (hc : ∀ σ ∈ c.support, Set.range σ ⊆ S) :
    ∃ d : SChain S n, push ⟨Subtype.val, continuous_subtype_val⟩ n d = c := by
  rw [← c.sum_single]
  refine ⟨∑ σ ∈ c.support.attach, single ⟨fun t => ⟨σ.1 t, hc σ.1 σ.2 ⟨t, rfl⟩⟩,
    σ.1.continuous.subtype_mk _⟩ (c σ.1), ?_⟩
  rw [Finsupp.sum, map_sum, ← Finset.sum_attach c.support]
  exact Finset.sum_congr rfl fun σ _ => push_single _ _ _

/-- An injective map induces an injective map of chains. -/
theorem push_injective {φ : C(X, Y)} (hφ : Function.Injective φ) :
    Function.Injective (push φ n) :=
  Finsupp.mapDomain_injective fun _ _ h =>
    ContinuousMap.ext fun t => hφ (DFunLike.congr_fun h t)

/-- The translation of the first coordinate, read on the doubled simplices. -/
def translatePrism (n : ℕ) (σ : C(Splx n, ℝ × X)) : C(Splx (n + 1 + n), ℝ × X) :=
  ⟨fun x => (Manifold.secondWeight n x + (σ (Manifold.collapse n x)).1,
    (σ (Manifold.collapse n x)).2), by
      have hl : Continuous fun x : Splx (n + 1 + n) => Manifold.secondWeight n x :=
        continuous_finsetSum _ fun l _ =>
          ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
      have hc := σ.continuous.comp (Manifold.collapse n).continuous
      exact (hl.add hc.fst).prodMk hc.snd⟩

/-- The translation on a half of the vertices. -/
theorem translatePrism_half (σ : C(Splx n, ℝ × X)) (e : Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1))
    (a : ℝ) (he : Sum.elim id id ∘ e = id)
    (ha : ∀ i, Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) (e i) = a) (t : Splx n) :
    translatePrism n σ (affine (doubledVertex n ∘ e) t) = (a + (σ t).1, (σ t).2) := by
  have h1 : Manifold.collapse n (affine (doubledVertex n ∘ e) t) = t := by
    rw [Manifold.collapse_affine, he, Function.comp_id]
    exact affine_vertices t
  have h2 : Manifold.secondWeight n (affine (doubledVertex n ∘ e) t) = a := by
    simp only [Manifold.secondWeight_affine, Function.comp_apply,
      Manifold.secondWeight_doubledVertex, ha]
    rw [← Finset.sum_mul, show ∑ i, t i = 1 from t.2.2, one_mul]
  simp [translatePrism, h1, h2]

/-- **Homotopy invariance.** The images of a cycle under homotopic maps are homologous. -/
theorem exists_sbdry_eq_push_sub_push (F : C(ℝ × X, Y)) {z : SChain X (n + 1)}
    (hz : sbdry X n z = 0) :
    ∃ w, sbdry Y (n + 1) w = push (F.comp ((ContinuousMap.const X 1).prodMk (.id X))) (n + 1) z -
      push (F.comp ((ContinuousMap.const X 0).prodMk (.id X))) (n + 1) z := by
  let i₀ : C(X, ℝ × X) := (ContinuousMap.const X 0).prodMk (.id X)
  let i₁ : C(X, ℝ × X) := (ContinuousMap.const X 1).prodMk (.id X)
  let T : C(ℝ × X, ℝ × X) := ⟨fun p => (1 + p.1, p.2), by fun_prop⟩
  have h := sbdry_prismChain (H := translatePrism (X := X)) n (c := push i₀ (n + 1) z)
    fun σ _ => ⟨ContinuousMap.ext fun t =>
        (translatePrism_half σ Sum.inl 0 rfl (fun _ => rfl) t).trans (by simp),
      fun i => ContinuousMap.ext fun x => by
        simp [translatePrism, Manifold.secondWeight_doubledFace, Manifold.collapse_doubledFace]⟩
  have hm : moveChain (translatePrism (X := X)) (n + 1) = push T (n + 1) := by
    refine schain_hom_ext fun σ => ?_
    simp only [moveChain, Finsupp.linearCombination_single, one_smul, push_single]
    exact congrArg (fun τ => single τ (1 : ℤ)) (ContinuousMap.ext fun t =>
      translatePrism_half σ Sum.inr 1 rfl (fun _ => rfl) t)
  rw [← push_sbdry, hz, map_zero, map_zero, add_zero, hm, push_push] at h
  refine ⟨push F (n + 2) (prismChain translatePrism (n + 1) (push i₀ (n + 1) z)), ?_⟩
  rw [← push_sbdry, h, map_sub, push_push, push_push]
  congr 3
  exact ContinuousMap.ext fun x => congrArg F (by simp [T, i₀])

end SingularSubdivision
