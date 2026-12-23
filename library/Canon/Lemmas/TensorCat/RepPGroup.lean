/-
Representations of a finite p-group in characteristic p: simple ones are one-dimensional.
-/
import Canon.Lemmas.TensorCat.TensorInverseVec
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.FDRep

/-!
# Representations of a `p`-group in characteristic `p`

In Mathlib's terms alone. Let `G` be a finite `p`-group and `k` a field of characteristic `p`.

* `TensorCat.fdRep_exists_fixed_ne_zero_of_isPGroup`: `G` fixes a non-zero vector of every
  non-zero finite-dimensional representation over `k`. The additive group spanned by the orbit
  of a non-zero vector is finite, of order divisible by `p`, and stable under `G`; the number
  of its fixed points is then divisible by `p`, and `0` is one of them.
* `TensorCat.fdRepHomOfFixed`: a fixed vector is a morphism from the trivial representation.
* `TensorCat.fdRep_finrank_eq_one_of_simple_of_isPGroup`: every simple finite-dimensional
  representation of `G` over `k` is one-dimensional.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe v u

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- A finite `p`-group acting linearly on a vector space over a field of characteristic `p`
fixes a non-zero vector as soon as the space is not zero. -/
theorem fdRep_exists_fixed_ne_zero_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G]
    (hG : IsPGroup p G) (V : FDRep k G) {v : V} (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ g : G, V.ρ g w = w := by
  classical
  let S : Set V := Set.range fun g : G => V.ρ g v
  have hS : S.Finite := Set.finite_range _
  let A : Submodule ℤ V := Submodule.span ℤ S
  have hstable : ∀ (g : G) (x : V), x ∈ A → V.ρ g x ∈ A := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      refine Submodule.subset_span ⟨g * h, ?_⟩
      simp [map_mul]
    | zero => simp
    | add x y _ _ hx hy => simpa using A.add_mem hx hy
    | smul a x _ hx => simpa using A.smul_mem a hx
  have htors : ∀ x : V, p • x = 0 := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have : Module.Finite ℤ A := Module.Finite.span_of_finite ℤ hS
  have : Finite A := by
    refine Module.finite_of_fg_torsion A ?_
    intro x
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    refine ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero hp⟩, ?_⟩
    apply Subtype.ext
    change (p : ℤ) • (x : V) = 0
    rw [natCast_zsmul]
    exact htors x
  let _ : MulAction G A :=
    { smul := fun g a => ⟨V.ρ g a, hstable g a a.2⟩
      one_smul := fun a => Subtype.ext (by change V.ρ 1 (a : V) = a; simp)
      mul_smul := fun g h a => Subtype.ext (by
        change V.ρ (g * h) (a : V) = V.ρ g (V.ρ h (a : V)); simp [map_mul]) }
  have hvA : v ∈ A := Submodule.subset_span ⟨1, by simp⟩
  have hcard : p ∣ Nat.card A := by
    have h1 : addOrderOf (⟨v, hvA⟩ : A) = p :=
      addOrderOf_eq_prime (Subtype.ext (htors v)) (fun h => hv (congrArg Subtype.val h))
    rw [← h1]
    exact addOrderOf_dvd_natCard _
  have h0 : (0 : A) ∈ MulAction.fixedPoints G A := fun g => Subtype.ext (map_zero (V.ρ g))
  obtain ⟨b, hb, hb0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hcard h0
  exact ⟨b, fun h => hb0 (Subtype.ext h.symm), fun g => congrArg Subtype.val (hb g)⟩

/-- The morphism from the trivial representation (the unit object) to a representation `V`
that sends `1` to a vector `w` fixed by the group. -/
noncomputable def fdRepHomOfFixed (V : FDRep k G) (w : V) (hw : ∀ g : G, V.ρ g w = w) :
    𝟙_ (FDRep k G) ⟶ V where
  hom := ObjectProperty.homMk (P := ModuleCat.isFG k) (X := 𝟙_ (FGModuleCat k)) (Y := V.V)
    (ModuleCat.ofHom (X := ModuleCat.of k k) (LinearMap.toSpanSingleton k V w))
  comm g := by
    ext : 2
    change (1 : k) • w = V.ρ g ((1 : k) • w)
    simp [hw g]

theorem fdRepHomOfFixed_apply (V : FDRep k G) (w : V) (hw : ∀ g : G, V.ρ g w = w) (c : k) :
    (fdRepHomOfFixed V w hw).hom.hom.hom c = c • w := rfl

/-- Over a field of characteristic `p`, a simple finite-dimensional representation of a finite
`p`-group is one-dimensional: it contains a non-zero fixed vector, whose span is a
subrepresentation. -/
theorem fdRep_finrank_eq_one_of_simple_of_isPGroup (p : ℕ) [Fact p.Prime] [CharP k p]
    [Finite G] (hG : IsPGroup p G) (V : FDRep k G) [Simple V] : finrank k V = 1 := by
  have hV : ¬ IsZero V := Simple.not_isZero V
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    apply hV
    rw [IsZero.iff_id_eq_zero]
    ext x
    change x = 0
    exact h x
  obtain ⟨w, hw0, hw⟩ := fdRep_exists_fixed_ne_zero_of_isPGroup p hG V hv
  let f := fdRepHomOfFixed V w hw
  have hinj : Function.Injective f.hom.hom.hom := by
    intro a b hab
    have h : (a - b) • w = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 hab
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hw0)
  have hmono' : Mono f.hom := (fgModuleCat_mono_iff_injective f.hom).2 hinj
  have hmono : Mono f := Functor.mono_of_mono_map (Action.forget (FGModuleCat.{u} k) G) hmono'
  have hne : f ≠ 0 := by
    intro h
    apply hw0
    have h1 : f.hom.hom.hom (1 : k) = 0 := by rw [h]; rfl
    rw [fdRepHomOfFixed_apply, one_smul] at h1
    exact h1
  have hiso : IsIso f := isIso_of_mono_of_nonzero hne
  have e : 𝟙_ (FGModuleCat.{u} k) ≅ V.V :=
    (Action.forget (FGModuleCat.{u} k) G).mapIso (asIso f)
  have h : finrank k (𝟙_ (FGModuleCat.{u} k)) = 1 := Module.finrank_self k
  rw [← h]
  exact (LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv e)).symm

end TensorCat
