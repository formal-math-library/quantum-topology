/-
Open subsets of Euclidean spaces are generated from balls by collar-gluings.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing open subsets of Euclidean spaces along collars

The open subsets of `ℝⁿ` that are obtained from smooth images of `ℝⁿ` by finite disjoint unions,
gluings along collars and sequential unions are all open subsets.  No handles are used: an open
set whose lines parallel to a first axis meet it in intervals is an increasing union of regions
between smooth graphs over an open set of one dimension less, and an open set is an increasing
union of sets in which the gaps on these lines are bounded below, which hyperplanes cut into
pieces of that first kind.

## Main definitions

* `Topology.Conical.IsSmoothPartialDiffeo ρ`: a partial homeomorphism smooth in both directions.
* `Topology.Conical.IsGluedFromCells U`: the smallest class of sets with the closure properties.

## Main results

* `Topology.Conical.IsGluedFromCells.of_isOpen`: every open subset of `ℝⁿ` is in the class.
-/

open Set Filter OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace Topology.Conical

/-- A partial homeomorphism of normed spaces which is smooth with smooth inverse. -/
def IsSmoothPartialDiffeo {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (ρ : OpenPartialHomeomorph A B) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) ρ ρ.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) ρ.symm ρ.target

namespace IsSmoothPartialDiffeo

variable {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

theorem refl : IsSmoothPartialDiffeo (OpenPartialHomeomorph.refl A) :=
  ⟨contDiffOn_id, contDiffOn_id⟩

theorem ofEquiv (e : A ≃L[ℝ] B) :
    IsSmoothPartialDiffeo e.toHomeomorph.toOpenPartialHomeomorph :=
  ⟨e.contDiff.contDiffOn, e.symm.contDiff.contDiffOn⟩

theorem trans {ρ : OpenPartialHomeomorph A B} {σ : OpenPartialHomeomorph B C}
    (hρ : IsSmoothPartialDiffeo ρ) (hσ : IsSmoothPartialDiffeo σ) :
    IsSmoothPartialDiffeo (ρ.trans σ) :=
  ⟨hσ.1.comp (hρ.1.mono fun _ h => h.1) fun _ h => h.2,
    hρ.2.comp (hσ.2.mono fun _ h => h.1) fun _ h => h.2⟩

theorem symm {ρ : OpenPartialHomeomorph A B} (hρ : IsSmoothPartialDiffeo ρ) :
    IsSmoothPartialDiffeo ρ.symm :=
  ⟨hρ.2, hρ.1⟩

theorem prod {ρ : OpenPartialHomeomorph A B} {σ : OpenPartialHomeomorph C D}
    (hρ : IsSmoothPartialDiffeo ρ) (hσ : IsSmoothPartialDiffeo σ) :
    IsSmoothPartialDiffeo (ρ.prod σ) :=
  ⟨hρ.1.prodMap hσ.1, hρ.2.prodMap hσ.2⟩

theorem restrOpen {ρ : OpenPartialHomeomorph A B} (hρ : IsSmoothPartialDiffeo ρ) (s : Set A)
    (hs : IsOpen s) : IsSmoothPartialDiffeo (ρ.restrOpen s hs) :=
  ⟨hρ.1.mono fun _ h => h.1, hρ.2.mono fun _ h => h.1⟩

end IsSmoothPartialDiffeo

/-- A set of `ℝⁿ` *is glued from cells* when it is obtained from smooth images of `ℝⁿ` by
disjoint unions, gluings along collars and unions of increasing sequences: a gluing is given by a
function to `[-1, 1]` and a collar, a smooth parametrisation of its part over `(-1, 1)` by the
product of the line with an open set in which the function is the standard map of the line to
`(-1, 1)`. -/
inductive IsGluedFromCells {n : ℕ} : Set (EuclideanSpace ℝ (Fin n)) → Prop
  | cell (ρ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (hs : ρ.source = univ) (hρ : IsSmoothPartialDiffeo ρ) : IsGluedFromCells ρ.target
  | empty : IsGluedFromCells ∅
  | union {U V : Set (EuclideanSpace ℝ (Fin n))} (hd : Disjoint U V) :
      IsGluedFromCells U → IsGluedFromCells V → IsGluedFromCells (U ∪ V)
  | glue {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
      (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContinuousOn f U)
      (hf' : MapsTo f U (Icc (-1) 1)) (k : ℕ) (H : Set (EuclideanSpace ℝ (Fin k)))
      (hH : IsOpen H) (ρ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin n))) (hρ : IsSmoothPartialDiffeo ρ)
      (hs : ρ.source = univ ×ˢ H) (ht : ρ.target = U ∩ f ⁻¹' Ioo (-1) 1)
      (hval : ∀ z ∈ ρ.source, f (ρ z) = univUnitBall z.1) :
      IsGluedFromCells (U ∩ f ⁻¹' Ico (-1) 1) → IsGluedFromCells (U ∩ f ⁻¹' Ioc (-1) 1) →
      IsGluedFromCells (U ∩ f ⁻¹' Ioo (-1) 1) → IsGluedFromCells U
  | sequential (U : ℕ → Set (EuclideanSpace ℝ (Fin n))) (hU : Monotone U) :
      (∀ j, IsGluedFromCells (U j)) → IsGluedFromCells (⋃ j, U j)

/-- The standard map of the line to `(-1, 1)`. -/
theorem univUnitBall_mem_Ioo (t : ℝ) : (univUnitBall t : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
  have h := (univUnitBall (E := ℝ)).map_source (mem_univ t)
  rw [show (univUnitBall (E := ℝ)).target = Metric.ball 0 1 from rfl,
    Real.ball_zero_eq_Ioo] at h
  exact h

theorem univUnitBall_symm_apply_of_mem {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    univUnitBall ((univUnitBall (E := ℝ)).symm u) = u :=
  (univUnitBall (E := ℝ)).right_inv
    (show u ∈ Metric.ball (0 : ℝ) 1 by rwa [Real.ball_zero_eq_Ioo])

namespace IsGluedFromCells

variable {n m : ℕ}

theorem isOpen {U : Set (EuclideanSpace ℝ (Fin n))} (h : IsGluedFromCells U) : IsOpen U := by
  induction h with
  | cell ρ _ _ => exact ρ.open_target
  | empty => exact isOpen_empty
  | union _ _ _ h₁ h₂ => exact h₁.union h₂
  | glue hU => exact hU
  | sequential _ _ _ h => exact isOpen_iUnion h

/-- The product of the line with a set glued from cells, moved by a diffeomorphism, is glued
from cells. -/
theorem image_cylinder {H : Set (EuclideanSpace ℝ (Fin m))} (h : IsGluedFromCells H)
    (σ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin (m + 1))))
    (hσ : IsSmoothPartialDiffeo σ) (hsub : univ ×ˢ H ⊆ σ.source) :
    IsGluedFromCells (σ '' (univ ×ˢ H)) := by
  induction h generalizing σ with
  | cell ρ hs hρ =>
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
    let τ := (e.toHomeomorph.toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.refl ℝ).prod ρ)).trans σ
    have hτs : τ.source = univ := by
      refine eq_univ_of_forall fun x => ⟨⟨trivial, trivial, hs ▸ mem_univ _⟩, hsub ⟨trivial, ?_⟩⟩
      exact ρ.map_source (hs ▸ mem_univ _)
    convert IsGluedFromCells.cell τ hτs
      (((IsSmoothPartialDiffeo.ofEquiv e).trans (IsSmoothPartialDiffeo.refl.prod hρ)).trans hσ)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
      have hmem : e.symm (t, ρ.symm y) ∈ τ.source := hτs ▸ mem_univ _
      have := τ.map_source hmem
      rwa [show τ (e.symm (t, ρ.symm y)) = σ (t, y) from by
        simp [τ, ρ.right_inv hy]] at this
    · intro x hx
      refine ⟨σ.symm x, ⟨trivial, ?_⟩, σ.right_inv hx.1⟩
      exact (hx.2.1 : σ.symm x ∈ _).2
  | empty =>
    rw [prod_empty, image_empty]
    exact .empty
  | @union U V hd _ _ ihU ihV =>
    rw [prod_union, image_union]
    refine .union ?_ (ihU σ hσ fun z hz => hsub ⟨trivial, .inl hz.2⟩)
      (ihV σ hσ fun z hz => hsub ⟨trivial, .inr hz.2⟩)
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    have hzz := σ.injOn (hsub ⟨trivial, .inr hz'.2⟩) (hsub ⟨trivial, .inl hz.2⟩) he
    exact disjoint_left.1 hd hz.2 (hzz ▸ hz'.2)
  | @glue U hU f hf hf' k H hH ρ hρ hs ht hval h₁ h₂ h₃ ih₁ ih₂ ih₃ =>
    let e : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
    -- the coordinate of the collar comes first, then that of the cylinder
    let c : (ℝ × EuclideanSpace ℝ (Fin (k + 1))) ≃L[ℝ] ℝ × (ℝ × EuclideanSpace ℝ (Fin k)) :=
      (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e).trans
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ _).symm).trans
          (((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr
            (ContinuousLinearEquiv.refl ℝ _)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ _))
    have hc : ∀ s x, c (s, x) = ((e x).1, s, (e x).2) := fun _ _ => rfl
    let τ := ((c.toHomeomorph.toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.refl ℝ).prod ρ)).trans σ).restrOpen
        (univ ×ˢ (e ⁻¹' (univ ×ˢ H)))
        (isOpen_univ.prod ((isOpen_univ.prod hH).preimage e.continuous))
    have hρU : ∀ {z}, z ∈ ρ.source → ρ z ∈ U := fun hz => by
      have := ρ.map_source hz
      rw [ht] at this
      exact this.1
    have hinv : ∀ {t y}, y ∈ U → σ.symm (σ (t, y)) = (t, y) := fun hy =>
      σ.left_inv (hsub ⟨trivial, hy⟩)
    have key : ∀ s : Set ℝ, σ '' (univ ×ˢ U) ∩ (fun x => f (σ.symm x).2) ⁻¹' s =
        σ '' (univ ×ˢ (U ∩ f ⁻¹' s)) := fun s => by
      ext x
      constructor
      · rintro ⟨⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩, hx⟩
        refine ⟨(t, y), ⟨trivial, hy, ?_⟩, rfl⟩
        simpa [hinv hy] using hx
      · rintro ⟨⟨t, y⟩, ⟨-, hy, hy'⟩, rfl⟩
        refine ⟨⟨(t, y), ⟨trivial, hy⟩, rfl⟩, ?_⟩
        simpa [hinv hy] using hy'
    have hUo : IsOpen (σ '' (univ ×ˢ U)) :=
      σ.isOpen_image_of_subset_source (isOpen_univ.prod hU) hsub
    refine .glue hUo (fun x => f (σ.symm x).2) (hf.comp ?_ ?_) ?_ (k + 1) (e ⁻¹' (univ ×ˢ H))
      ((isOpen_univ.prod hH).preimage e.continuous) τ
      ((((IsSmoothPartialDiffeo.ofEquiv c).trans (IsSmoothPartialDiffeo.refl.prod hρ)).trans
        hσ).restrOpen _ _) ?_ ?_ ?_ ?_ ?_ ?_
    · refine continuous_snd.comp_continuousOn (σ.continuousOn_symm.mono ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact σ.map_source (hsub hz)
    · rintro _ ⟨⟨t, y⟩, hy, rfl⟩
      simpa [hinv hy.2] using hy.2
    · rintro _ ⟨⟨t, y⟩, hy, rfl⟩
      simpa [hinv hy.2] using hf' hy.2
    · refine Subset.antisymm (fun z hz => hz.2) fun ⟨s, x⟩ hx => ⟨⟨⟨trivial, trivial, ?_⟩, ?_⟩, hx⟩
      · rw [hs]
        exact ⟨trivial, hx.2.2⟩
      · exact hsub ⟨trivial, hρU (hs.symm ▸ ⟨trivial, hx.2.2⟩)⟩
    · rw [key]
      refine Subset.antisymm ?_ ?_
      · intro x hx
        have h' := τ.map_target hx
        refine ⟨σ.symm x, ⟨trivial, ?_⟩, σ.right_inv hx.1.1⟩
        exact ht ▸ (hx.1.2.1 : σ.symm x ∈ _).2
      · rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
        have hy' : y ∈ ρ.target := ht ▸ hy
        have hz : ρ.symm y ∈ univ ×ˢ H := hs ▸ ρ.map_target hy'
        let z : ℝ × EuclideanSpace ℝ (Fin (k + 1)) :=
          ((ρ.symm y).1, e.symm (t, (ρ.symm y).2))
        have hez : c z = (t, ρ.symm y) := by simp [hc, z]
        have hz' : z ∈ τ.source := by
          refine ⟨⟨⟨trivial, trivial, ?_⟩, ?_⟩, trivial, trivial, ?_⟩
          · show (c z).2 ∈ ρ.source
            rw [hez]
            exact ρ.map_target hy'
          · refine hsub ⟨trivial, ?_⟩
            show ρ (c z).2 ∈ U
            rw [hez]
            exact hρU (ρ.map_target hy')
          · simpa [z] using hz.2
        have hτ : τ z = σ (t, y) := by
          show σ ((c z).1, ρ (c z).2) = σ (t, y)
          rw [hez, ρ.right_inv hy']
        exact hτ ▸ τ.map_source hz'
    · rintro ⟨s, x⟩ hx
      show f (σ.symm (σ ((c (s, x)).1, ρ (c (s, x)).2))).2 = univUnitBall s
      have hmem : (c (s, x)).2 ∈ ρ.source := by
        rw [hs, hc]
        exact ⟨trivial, hx.2.2.2⟩
      rw [hinv (hρU hmem), hval _ hmem, hc]
    · rw [key]
      exact ih₁ σ hσ fun z hz => hsub ⟨trivial, hz.2.1⟩
    · rw [key]
      exact ih₂ σ hσ fun z hz => hsub ⟨trivial, hz.2.1⟩
    · rw [key]
      exact ih₃ σ hσ fun z hz => hsub ⟨trivial, hz.2.1⟩
  | @sequential U hU h ih =>
    rw [prod_iUnion, image_iUnion]
    exact .sequential _ (fun i j hij => image_mono (prod_mono_right (hU hij)))
      fun j => ih j σ hσ fun z hz => hsub ⟨trivial, mem_iUnion.2 ⟨j, hz.2⟩⟩

section Line

variable (e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m))

/-- The region between two smooth graphs over an open set is a diffeomorphic image of the
cylinder on it, hence glued from cells when this set is. -/
theorem of_graphs {H : Set (EuclideanSpace ℝ (Fin m))} (hH : IsGluedFromCells H)
    {φ ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ H)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ H) (hlt : ∀ y ∈ H, φ y < ψ y) :
    IsGluedFromCells (e ⁻¹' {z | z.2 ∈ H ∧ φ z.2 < z.1 ∧ z.1 < ψ z.2}) := by
  let u : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    φ z.2 + (ψ z.2 - φ z.2) * ((univUnitBall z.1 + 1) / 2)
  let v : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    2 * (z.1 - φ z.2) / (ψ z.2 - φ z.2) - 1
  let R : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {z | z.2 ∈ H ∧ φ z.2 < z.1 ∧ z.1 < ψ z.2}
  have hv : ∀ z ∈ R, v z ∈ Ioo (-1 : ℝ) 1 := fun z ⟨hy, h₁, h₂⟩ => by
    have hd := sub_pos.2 (hlt _ hy)
    simp only [v, mem_Ioo]
    constructor
    · have : 0 < 2 * (z.1 - φ z.2) / (ψ z.2 - φ z.2) := by have := sub_pos.2 h₁; positivity
      linarith
    · have : 2 * (z.1 - φ z.2) / (ψ z.2 - φ z.2) < 2 := by rw [div_lt_iff₀ hd]; linarith
      linarith
  have hu : ∀ z ∈ (univ : Set ℝ) ×ˢ H, (u z, z.2) ∈ R := fun z ⟨_, hy⟩ => by
    have hs := univUnitBall_mem_Ioo z.1
    have hd := sub_pos.2 (hlt _ hy)
    refine ⟨hy, ?_, ?_⟩ <;> simp only [u] <;> nlinarith [hs.1, hs.2]
  have hvu : ∀ z ∈ (univ : Set ℝ) ×ˢ H, v (u z, z.2) = univUnitBall z.1 := fun z ⟨_, hy⟩ => by
    have hd := (sub_pos.2 (hlt _ hy)).ne'
    simp only [v, u]
    field_simp
    ring
  have huv : ∀ z ∈ R, u ((univUnitBall (E := ℝ)).symm (v z), z.2) = z.1 := fun z hz => by
    have hd := (sub_pos.2 (hlt _ hz.1)).ne'
    simp only [u, univUnitBall_symm_apply_of_mem (hv z hz)]
    simp only [v]
    field_simp
    ring
  have huc : ContDiffOn ℝ (⊤ : ℕ∞) u (univ ×ˢ H) :=
    (hφ.comp contDiffOn_snd fun _ h => h.2).add (((hψ.comp contDiffOn_snd fun _ h => h.2).sub
      (hφ.comp contDiffOn_snd fun _ h => h.2)).mul
        (((contDiff_univUnitBall.comp contDiff_fst).add contDiff_const).div_const 2).contDiffOn)
  have hvc : ContDiffOn ℝ (⊤ : ℕ∞) v R :=
    (((contDiffOn_fst.sub (hφ.comp contDiffOn_snd fun _ h => h.1)).const_smul (2 : ℝ)).div
      ((hψ.comp contDiffOn_snd fun _ h => h.1).sub (hφ.comp contDiffOn_snd fun _ h => h.1))
      fun z hz => (sub_pos.2 (hlt _ hz.1)).ne').sub contDiffOn_const
  have hwc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ((univUnitBall (E := ℝ)).symm (v z), z.2)) R :=
    (contDiffOn_univUnitBall_symm.comp hvc fun z hz => by
      rw [Real.ball_zero_eq_Ioo]
      exact hv z hz).prodMk contDiffOn_snd
  have hRo : IsOpen R := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hy := (hH.isOpen.preimage continuous_snd).mem_nhds (show z ∈ Prod.snd ⁻¹' H from hz.1)
    have h₁ : ∀ᶠ w in 𝓝 z, φ w.2 < w.1 :=
      ((hφ.continuousOn.continuousAt (hH.isOpen.mem_nhds hz.1)).comp continuousAt_snd).eventually_lt
        continuousAt_fst hz.2.1
    have h₂ : ∀ᶠ w in 𝓝 z, w.1 < ψ w.2 :=
      continuousAt_fst.eventually_lt ((hψ.continuousOn.continuousAt
        (hH.isOpen.mem_nhds hz.1)).comp continuousAt_snd) hz.2.2
    filter_upwards [hy, h₁, h₂] with w a b c using ⟨a, b, c⟩
  let σ₀ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin m))
      (ℝ × EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun z => (u z, z.2)
      invFun := fun z => ((univUnitBall (E := ℝ)).symm (v z), z.2)
      source := univ ×ˢ H
      target := R
      map_source' := hu
      map_target' := fun _ hz => ⟨trivial, hz.1⟩
      left_inv' := fun z hz => Prod.ext
        ((congrArg (univUnitBall (E := ℝ)).symm (hvu z hz)).trans
          ((univUnitBall (E := ℝ)).left_inv (mem_univ z.1))) rfl
      right_inv' := fun z hz => Prod.ext (huv z hz) rfl
      open_source := isOpen_univ.prod hH.isOpen
      open_target := hRo
      continuousOn_toFun := (huc.prodMk contDiffOn_snd).continuousOn
      continuousOn_invFun := hwc.continuousOn }
  have hσ₀ : IsSmoothPartialDiffeo σ₀ := ⟨huc.prodMk contDiffOn_snd, hwc⟩
  have h := hH.image_cylinder (σ₀.trans e.symm.toHomeomorph.toOpenPartialHomeomorph)
    (hσ₀.trans (.ofEquiv e.symm)) fun z hz => ⟨hz, trivial⟩
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨σ₀.symm (e x), σ₀.map_target hx, ?_⟩
    show e.symm (σ₀ (σ₀.symm (e x))) = x
    rw [σ₀.right_inv hx, e.symm_apply_apply]
  · rintro ⟨z, hz, rfl⟩
    show e (e.symm (σ₀ z)) ∈ R
    rw [e.apply_symm_apply]
    exact σ₀.map_source hz

/-- A number below all first coordinates of the points of a compact set over a point, as a
condition on the point, holds on an open set. -/
theorem isOpen_setOf_forall_lt {C : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hC : IsCompact C)
    (a : ℝ) : IsOpen {y : EuclideanSpace ℝ (Fin m) | ∀ t, (t, y) ∈ C → a < t} := by
  have : {y : EuclideanSpace ℝ (Fin m) | ∀ t, (t, y) ∈ C → a < t} =
      (Prod.snd '' (C ∩ {z | z.1 ≤ a}))ᶜ := by
    ext y
    simp only [mem_compl_iff, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists,
      exists_eq_right, not_exists, not_and, not_le]
  rw [this]
  exact ((hC.inter_right (isClosed_le continuous_fst continuous_const)).image
    continuous_snd).isClosed.isOpen_compl

/-- Below a smooth section of an open set with intervals as fibres there is a smooth section
below a given compact part. -/
theorem exists_section_lt {T : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hT : IsOpen T)
    (hconv : ∀ y, OrdConnected {t | (t, y) ∈ T}) {C : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    (hC : IsCompact C) (hCT : C ⊆ T) {H : Set (EuclideanSpace ℝ (Fin m))} (hH : IsOpen H)
    {γ : EuclideanSpace ℝ (Fin m) → ℝ} (hγ : ContinuousOn γ H) (hγT : ∀ y ∈ H, (γ y, y) ∈ T) :
    ∃ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ H ∧
      ∀ y ∈ H, (φ y, y) ∈ T ∧ φ y < γ y ∧ ∀ t, (t, y) ∈ C → φ y < t := by
  classical
  have hsc : SigmaCompactSpace (⟨H, hH⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))) := by
    have : LocallyCompactSpace H := hH.locallyCompactSpace
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  have hloc : ∀ y : (⟨H, hH⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))),
      ∃ a : ℝ, ∀ᶠ y in 𝓝 y, a ∈ {a : ℝ | (a, y.1) ∈ T} ∩ (Iio (γ y.1) ∩ {a | ∀ t, (t, y.1) ∈ C → a < t}) := fun y => by
    obtain ⟨y, hy⟩ := y
    -- the least first coordinate of the compact part over the point, or the given section
    have hK : IsCompact (insert (γ y) (Prod.fst '' (C ∩ Prod.snd ⁻¹' {y}))) :=
      ((hC.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst).insert _
    obtain ⟨t₀, ht₀⟩ := hK.exists_isLeast (insert_nonempty _ _)
    have ht₀T : (t₀, y) ∈ T := by
      rcases ht₀.1 with rfl | ⟨⟨t, y'⟩, ⟨hzC, hy'⟩, rfl⟩
      · exact hγT y hy
      · obtain rfl : y' = y := hy'
        exact hCT hzC
    have hmem : ∀ᶠ a in 𝓝[<] t₀, (a, y) ∈ T :=
      mem_nhdsWithin_of_mem_nhds
        ((hT.preimage (continuous_id.prodMk continuous_const)).mem_nhds ht₀T)
    obtain ⟨a, haT, ha⟩ := (hmem.and (self_mem_nhdsWithin (a := t₀) (s := Iio t₀))).exists
    refine ⟨a, ?_⟩
    have hcont : ContinuousAt (fun z : (⟨H, hH⟩ : TopologicalSpace.Opens
        (EuclideanSpace ℝ (Fin m))) => γ z.1) ⟨y, hy⟩ :=
      (hγ.continuousAt (hH.mem_nhds hy)).comp continuous_subtype_val.continuousAt
    filter_upwards [(hT.preimage (continuous_const.prodMk continuous_subtype_val)).mem_nhds haT,
      hcont.eventually_const_lt (ha.trans_le (ht₀.2 (mem_insert _ _))),
      ((isOpen_setOf_forall_lt hC a).preimage continuous_subtype_val).mem_nhds
        (show (⟨y, hy⟩ : H).1 ∈ {y | ∀ t, (t, y) ∈ C → a < t} from fun t ht =>
          ha.trans_le (ht₀.2 (mem_insert_of_mem _ ⟨(t, y), ⟨ht, rfl⟩, rfl⟩)))]
      with z h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
    (M := (⟨H, hH⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))))
    (t := fun y => {a : ℝ | (a, y.1) ∈ T} ∩ (Iio (γ y.1) ∩ {a | ∀ t, (t, y.1) ∈ C → a < t}))
    (fun y => ((hconv y.1).inter (ordConnected_Iio.inter
      (⟨fun a _ b hb c hc t ht => hc.2.trans_lt (hb t ht)⟩ :
        OrdConnected {a : ℝ | ∀ t, (t, y.1) ∈ C → a < t}))).convex) hloc
  refine ⟨fun y => if h : y ∈ H then g ⟨y, h⟩ else 0, fun y hy => ?_, fun y hy => ?_⟩
  · refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    refine (contMDiffAt_subtype_iff (U := ⟨H, hH⟩) (x := ⟨y, hy⟩)).1 ?_
    refine (g.contMDiff ⟨y, hy⟩).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact dif_pos z.2
  · simp only [dif_pos hy]
    exact ⟨(hg ⟨y, hy⟩).1, (hg ⟨y, hy⟩).2.1, (hg ⟨y, hy⟩).2.2⟩

/-- An open set whose lines parallel to the first axis meet it in intervals is glued from cells,
if the open sets of one dimension less are. -/
theorem of_ordConnected (hm : ∀ H : Set (EuclideanSpace ℝ (Fin m)), IsOpen H → IsGluedFromCells H)
    {T : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hT : IsOpen T)
    (hconv : ∀ y, OrdConnected {t | (t, y) ∈ T}) : IsGluedFromCells (e ⁻¹' T) := by
  classical
  let H := Prod.snd '' T
  have hH : IsOpen H := isOpenMap_snd T hT
  -- a first smooth section
  have hneg : IsOpen {z : ℝ × EuclideanSpace ℝ (Fin m) | (-z.1, z.2) ∈ T} :=
    hT.preimage (continuous_fst.neg.prodMk continuous_snd)
  have hnegconv : ∀ y, OrdConnected {t | (t, y) ∈ {z : ℝ × EuclideanSpace ℝ (Fin m) |
      (-z.1, z.2) ∈ T}} := fun y =>
    ⟨fun a ha b hb c hc => (hconv y).out hb ha ⟨neg_le_neg hc.2, neg_le_neg hc.1⟩⟩
  have hsc : SigmaCompactSpace (⟨H, hH⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))) := by
    have : LocallyCompactSpace H := hH.locallyCompactSpace
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
    (M := (⟨H, hH⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))))
    (t := fun y => {a : ℝ | (a, y.1) ∈ T}) (fun y => (hconv y.1).convex) fun y => by
      obtain ⟨⟨a, y'⟩, hz, rfl⟩ := y.2
      exact ⟨a, (hT.preimage (continuous_const.prodMk continuous_subtype_val)).mem_nhds hz⟩
  let γ : EuclideanSpace ℝ (Fin m) → ℝ := fun y => if h : y ∈ H then g ⟨y, h⟩ else 0
  have hγT : ∀ y ∈ H, (γ y, y) ∈ T := fun y hy => by
    simp only [γ, dif_pos hy]
    exact hg ⟨y, hy⟩
  have hγc : ContinuousOn γ H := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine g.contMDiff.continuous.congr fun z => ?_
    show g z = γ z.1
    simp only [γ]
    rw [dif_pos (show z.1 ∈ H from z.2)]
  -- an exhaustion by compact parts
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : SigmaCompactSpace T := sigmaCompactSpace_of_locallyCompact_secondCountable
  let K := CompactExhaustion.choice T
  let C : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin m)) := fun j => Subtype.val '' K j
  have hCc : ∀ j, IsCompact (C j) := fun j => (K.isCompact j).image continuous_subtype_val
  have hCT : ∀ j, C j ⊆ T := fun j => by rintro _ ⟨z, -, rfl⟩; exact z.2
  -- decreasing lower and increasing upper sections
  have lo : ∀ (j : ℕ) (δ : {δ : EuclideanSpace ℝ (Fin m) → ℝ //
      ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T}),
      ∃ φ : {δ : EuclideanSpace ℝ (Fin m) → ℝ // ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T},
        ContDiffOn ℝ (⊤ : ℕ∞) φ.1 H ∧ ∀ y ∈ H, φ.1 y < δ.1 y ∧ ∀ t, (t, y) ∈ C j → φ.1 y < t :=
    fun j δ => by
      obtain ⟨φ, h₁, h₂⟩ := exists_section_lt hT hconv (hCc j) (hCT j) hH δ.2.1 δ.2.2
      exact ⟨⟨φ, h₁.continuousOn, fun y hy => (h₂ y hy).1⟩, h₁, fun y hy => (h₂ y hy).2⟩
  have hi : ∀ (j : ℕ) (δ : {δ : EuclideanSpace ℝ (Fin m) → ℝ //
      ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T}),
      ∃ ψ : {δ : EuclideanSpace ℝ (Fin m) → ℝ // ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T},
        ContDiffOn ℝ (⊤ : ℕ∞) ψ.1 H ∧ ∀ y ∈ H, δ.1 y < ψ.1 y ∧ ∀ t, (t, y) ∈ C j → t < ψ.1 y :=
    fun j δ => by
      obtain ⟨φ, h₁, h₂⟩ := exists_section_lt hneg hnegconv (C := (fun z => (-z.1, z.2)) '' C j)
        ((hCc j).image (continuous_fst.neg.prodMk continuous_snd))
        (by rintro _ ⟨z, hz, rfl⟩; simpa using hCT j hz) hH δ.2.1.neg
        (fun y hy => by simpa using δ.2.2 y hy)
      refine ⟨⟨fun y => -φ y, h₁.neg.continuousOn, fun y hy => (h₂ y hy).1⟩, h₁.neg,
        fun y hy => ⟨lt_neg.1 (h₂ y hy).2.1, fun t ht => ?_⟩⟩
      exact lt_neg.1 ((h₂ y hy).2.2 (-t) ⟨(t, y), ht, rfl⟩)
  choose lo hlo using lo
  choose hi hhi using hi
  let δ₀ : {δ : EuclideanSpace ℝ (Fin m) → ℝ // ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T} :=
    ⟨γ, hγc, hγT⟩
  let φ : ℕ → {δ : EuclideanSpace ℝ (Fin m) → ℝ // ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T} :=
    fun j => Nat.rec (lo 0 δ₀) (fun j δ => lo (j + 1) δ) j
  let ψ : ℕ → {δ : EuclideanSpace ℝ (Fin m) → ℝ // ContinuousOn δ H ∧ ∀ y ∈ H, (δ y, y) ∈ T} :=
    fun j => Nat.rec (hi 0 δ₀) (fun j δ => hi (j + 1) δ) j
  have hφ : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (φ j).1 H ∧ ∀ y ∈ H, (φ j).1 y < γ y ∧
      ((φ (j + 1)).1 y < (φ j).1 y) ∧ ∀ t, (t, y) ∈ C j → (φ j).1 y < t := by
    intro j
    induction j with
    | zero => exact ⟨(hlo 0 δ₀).1, fun y hy =>
        ⟨((hlo 0 δ₀).2 y hy).1, ((hlo 1 _).2 y hy).1, ((hlo 0 δ₀).2 y hy).2⟩⟩
    | succ j ih => exact ⟨(hlo (j + 1) _).1, fun y hy =>
        ⟨((hlo (j + 1) _).2 y hy).1.trans (ih.2 y hy).1, ((hlo (j + 1 + 1) _).2 y hy).1,
          ((hlo (j + 1) _).2 y hy).2⟩⟩
  have hψ : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (ψ j).1 H ∧ ∀ y ∈ H, γ y < (ψ j).1 y ∧
      ((ψ j).1 y < (ψ (j + 1)).1 y) ∧ ∀ t, (t, y) ∈ C j → t < (ψ j).1 y := by
    intro j
    induction j with
    | zero => exact ⟨(hhi 0 δ₀).1, fun y hy =>
        ⟨((hhi 0 δ₀).2 y hy).1, ((hhi 1 _).2 y hy).1, ((hhi 0 δ₀).2 y hy).2⟩⟩
    | succ j ih => exact ⟨(hhi (j + 1) _).1, fun y hy =>
        ⟨(ih.2 y hy).1.trans ((hhi (j + 1) _).2 y hy).1, ((hhi (j + 1 + 1) _).2 y hy).1,
          ((hhi (j + 1) _).2 y hy).2⟩⟩
  let R : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun j =>
    e ⁻¹' {z | z.2 ∈ H ∧ (φ j).1 z.2 < z.1 ∧ z.1 < (ψ j).1 z.2}
  have hR : ∀ j, IsGluedFromCells (R j) := fun j =>
    of_graphs e (hm H hH) (hφ j).1 (hψ j).1
      fun y hy => ((hφ j).2 y hy).1.trans ((hψ j).2 y hy).1
  convert IsGluedFromCells.sequential R (monotone_nat_of_le_succ fun j x hx => ?_) hR
  · refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun j x hx => ?_)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (K.iUnion_eq.symm ▸ mem_univ (⟨e x, hx⟩ : T))
      have hxH : (e x).2 ∈ H := ⟨_, hx, rfl⟩
      exact mem_iUnion.2 ⟨j, hxH, ((hφ j).2 _ hxH).2.2 _ ⟨_, hj, rfl⟩,
        ((hψ j).2 _ hxH).2.2 _ ⟨_, hj, rfl⟩⟩
    · exact (hconv (e x).2).out ((φ j).2.2 _ hx.1) ((ψ j).2.2 _ hx.1) ⟨hx.2.1.le, hx.2.2.le⟩
  · exact ⟨hx.1, ((hφ j).2 _ hx.1).2.1.trans hx.2.1, hx.2.2.trans ((hψ j).2 _ hx.1).2.1⟩

/-- An open set in a slab of width at most `k δ` in which the gaps on the lines parallel to the
first axis are wider than `2 δ` is glued from cells. -/
theorem of_gaps (hm : ∀ H : Set (EuclideanSpace ℝ (Fin m)), IsOpen H → IsGluedFromCells H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) (a : ℝ) (T : Set (ℝ × EuclideanSpace ℝ (Fin m))), IsOpen T →
      (∀ z ∈ T, z.1 ∈ Ioo a (a + (k + 2) * δ)) →
      (∀ y t₁ t₂, (t₁, y) ∈ T → (t₂, y) ∈ T → t₂ ≤ t₁ + 2 * δ → ∀ t ∈ Icc t₁ t₂, (t, y) ∈ T) →
      IsGluedFromCells (e ⁻¹' T) := by
  intro k
  induction k with
  | zero =>
    intro a T hT hsl hgap
    refine of_ordConnected e hm hT fun y => ⟨fun t₁ h₁ t₂ h₂ t ht => hgap y t₁ t₂ h₁ h₂ ?_ t ht⟩
    have := hsl _ h₁
    have := hsl _ h₂
    simp only [Nat.cast_zero, mem_Ioo] at *
    linarith
  | succ k ih =>
    intro a T hT hsl hgap
    -- cut at `c`, inside collars of half-width `2 η j` shrinking to zero
    let c : ℝ := a + ((k : ℝ) + 2) * δ - δ / 2
    let η : ℕ → ℝ := fun j => δ / (4 * (j + 1))
    have hη : ∀ j, 0 < η j := fun j => by positivity
    have hη4 : ∀ j, η j ≤ δ / 4 := fun j => by
      refine div_le_div_of_nonneg_left hδ.le (by norm_num) ?_
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      linarith
    have hηmono : ∀ j, η (j + 1) ≤ η j := fun j => by
      refine div_le_div_of_nonneg_left hδ.le (by positivity) ?_
      push_cast
      linarith
    let H : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun j =>
      {y | ∀ t ∈ Icc (c - 2 * η j) (c + 2 * η j), (t, y) ∈ T}
    have hHo : ∀ j, IsOpen (H j) := fun j => by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
        ((continuous_swap.tendsto (y, t)).eventually (hT.mem_nhds (hy t ht)))
    let W : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin m)) := fun j =>
      (T ∩ {z | z.1 ∉ Icc (c - η j) (c + η j)}) ∪ Ioo (c - 2 * η j) (c + 2 * η j) ×ˢ H j
    have hWT : ∀ j, W j ⊆ T := fun j z hz =>
      hz.elim (fun h => h.1) fun h => h.2 z.1 (Ioo_subset_Icc_self h.1)
    have hWo : ∀ j, IsOpen (W j) := fun j =>
      (hT.inter (isClosed_Icc.isOpen_compl.preimage continuous_fst)).union
        (isOpen_Ioo.prod (hHo j))
    -- the three pieces of `W j`
    have hmid : ∀ j, ∀ z ∈ W j, z.1 ∈ Icc (c - η j) (c + η j) → z.2 ∈ H j := fun j z hz hzc =>
      hz.elim (fun h => absurd hzc h.2) fun h => h.2
    have hstrip : ∀ j t, t ∈ Ioo (c - 2 * η j) (c + 2 * η j) → ∀ y ∈ H j, (t, y) ∈ W j :=
      fun j t ht y hy => .inr ⟨ht, hy⟩
    have hgapW : ∀ j y t₁ t₂, (t₁, y) ∈ W j → (t₂, y) ∈ W j → t₂ ≤ t₁ + 2 * δ →
        (t₁ ∈ Icc (c - η j) (c + η j) ∨ t₂ ∈ Icc (c - η j) (c + η j) ∨
          t₂ < c - η j ∨ c + η j < t₁) → ∀ t ∈ Icc t₁ t₂, (t, y) ∈ W j := by
      intro j y t₁ t₂ h₁ h₂ hle hcase t ht
      have hmT := hgap y t₁ t₂ (hWT j h₁) (hWT j h₂) hle t ht
      by_cases htc : t ∈ Icc (c - η j) (c + η j)
      · refine hstrip j t ⟨by linarith [htc.1, hη j], by linarith [htc.2, hη j]⟩ y ?_
        rcases hcase with h | h | h | h
        · exact hmid j _ h₁ h
        · exact hmid j _ h₂ h
        · linarith [ht.2, htc.1]
        · linarith [ht.1, htc.2]
      · exact .inl ⟨hmT, htc⟩
    have hW : ∀ j, IsGluedFromCells (e ⁻¹' W j) := fun j => by
      let f : ℝ → ℝ := fun t => max (-1) (min 1 ((t - c) / η j))
      have hfm : ∀ t, f t ∈ Icc (-1 : ℝ) 1 := fun t =>
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hlow : ∀ t, f t < 1 ↔ t < c + η j := fun t => by
        simp only [f, max_lt_iff, min_lt_iff, lt_irrefl, false_or, div_lt_one (hη j)]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨by norm_num, by linarith⟩⟩
      have hupp : ∀ t, -1 < f t ↔ c - η j < t := fun t => by
        simp only [f, lt_max_iff, lt_irrefl, false_or, lt_min_iff, lt_div_iff₀ (hη j)]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨by norm_num, by linarith⟩⟩
      have hpre : ∀ s : Set ℝ, ∀ p : ℝ × EuclideanSpace ℝ (Fin m) → Prop,
          (∀ z, f z.1 ∈ s ↔ p z) →
          e ⁻¹' W j ∩ (fun x => f (e x).1) ⁻¹' s = e ⁻¹' (W j ∩ {z | p z}) :=
        fun s p h => Set.ext fun x => and_congr_right' (h (e x))
      -- the collar
      let aff : OpenPartialHomeomorph ℝ ℝ :=
        ((univUnitBall (E := ℝ)).trans ((Homeomorph.mulLeft₀ (η j) (hη j).ne').trans
          (Homeomorph.addLeft c)).toOpenPartialHomeomorph)
      have haff : IsSmoothPartialDiffeo aff := by
        refine IsSmoothPartialDiffeo.trans ⟨contDiff_univUnitBall.contDiffOn,
          contDiffOn_univUnitBall_symm⟩ ⟨?_, ?_⟩
        · exact ((contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffOn
        · exact ((contDiff_const.mul (contDiff_const.add contDiff_id))).contDiffOn
      let ρ := (((aff.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin m)))).restrOpen
        (univ ×ˢ H j) (isOpen_univ.prod (hHo j))).trans
          e.symm.toHomeomorph.toOpenPartialHomeomorph)
      have haffval : ∀ t, aff t = c + η j * univUnitBall t := fun t => rfl
      have haffIoo : ∀ t, aff t ∈ Ioo (c - η j) (c + η j) := fun t => by
        have := univUnitBall_mem_Ioo t
        rw [haffval]
        constructor <;> nlinarith [this.1, this.2, hη j]
      refine .glue ((hWo j).preimage e.continuous) (fun x => f (e x).1) (by fun_prop)
        (fun x _ => hfm _) m (H j) (hHo j) ρ
        (((haff.prod .refl).restrOpen _ _).trans (.ofEquiv e.symm)) ?_ ?_ ?_ ?_ ?_ ?_
      · refine Subset.antisymm (fun z hz => hz.1.2) fun z hz => ?_
        exact ⟨⟨⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩, hz⟩, mem_univ _⟩
      · rw [hpre (Ioo (-1) 1) (fun z => z.1 ∈ Ioo (c - η j) (c + η j))
          (fun z => and_congr (hupp z.1) (hlow z.1))]
        refine Subset.antisymm ?_ ?_
        · intro x hx
          obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ρ.source, ρ z = x := ⟨_, ρ.map_target hx, ρ.right_inv hx⟩
          have hval : e (ρ z) = (aff z.1, z.2) := e.apply_symm_apply _
          rw [mem_preimage, hval]
          exact ⟨hstrip j _ ⟨by linarith [(haffIoo z.1).1, hη j],
            by linarith [(haffIoo z.1).2, hη j]⟩ _ hz.1.2.2, haffIoo z.1⟩
        · intro x ⟨hx, hxc⟩
          have hy := hmid j _ hx (Ioo_subset_Icc_self hxc)
          have hu : ((e x).1 - c) / η j ∈ Ioo (-1 : ℝ) 1 :=
            ⟨by rw [lt_div_iff₀ (hη j)]; linarith [hxc.1],
              by rw [div_lt_one (hη j)]; linarith [hxc.2]⟩
          let z : ℝ × EuclideanSpace ℝ (Fin m) :=
            ((univUnitBall (E := ℝ)).symm (((e x).1 - c) / η j), (e x).2)
          have hz : z ∈ ρ.source :=
            ⟨⟨⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩, mem_univ _, hy⟩, mem_univ _⟩
          have hρz : ρ z = x := by
            show e.symm (c + η j * univUnitBall z.1, z.2) = x
            rw [univUnitBall_symm_apply_of_mem hu, mul_div_cancel₀ _ (hη j).ne',
              add_sub_cancel, e.symm_apply_apply]
          exact hρz ▸ ρ.map_source hz
      · rintro z -
        show f (e (e.symm (c + η j * univUnitBall z.1, z.2))).1 = _
        rw [e.apply_symm_apply]
        have := univUnitBall_mem_Ioo z.1
        simp only [f, add_sub_cancel_left, mul_div_cancel_left₀ _ (hη j).ne']
        rw [min_eq_right this.2.le, max_eq_right this.1.le]
      · rw [hpre (Ico (-1) 1) (fun z => z.1 < c + η j)
          (fun z => (and_iff_right (hfm z.1).1).trans (hlow z.1))]
        refine ih a _ ((hWo j).inter (isOpen_lt continuous_fst continuous_const))
          (fun z hz => ⟨(hsl z (hWT j hz.1)).1, ?_⟩) fun y t₁ t₂ h₁ h₂ hle t ht =>
            ⟨hgapW j y t₁ t₂ h₁.1 h₂.1 hle ?_ t ht, lt_of_le_of_lt ht.2 h₂.2⟩
        · have := hη4 j
          have hz2 : z.1 < c + η j := hz.2
          simp only [c] at hz2
          linarith
        · rcases lt_or_ge t₂ (c - η j) with h | h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inl ⟨h, (h₂.2 : t₂ < c + η j).le⟩)
      · rw [hpre (Ioc (-1) 1) (fun z => c - η j < z.1)
          (fun z => (and_iff_left (hfm z.1).2).trans (hupp z.1))]
        refine of_ordConnected e hm ((hWo j).inter (isOpen_lt continuous_const continuous_fst))
          fun y => ⟨fun t₁ h₁ t₂ h₂ t ht => ⟨hgapW j y t₁ t₂ h₁.1 h₂.1 ?_ ?_ t ht,
            lt_of_lt_of_le h₁.2 ht.1⟩⟩
        · have := hη4 j
          have h₁' : c - η j < t₁ := h₁.2
          have h₂' := (hsl _ (hWT j h₂.1)).2
          simp only [c, Nat.cast_add, Nat.cast_one] at h₁' h₂'
          linarith
        · rcases lt_or_ge (c + η j) t₁ with h | h
          · exact .inr (.inr (.inr h))
          · exact .inl ⟨(h₁.2 : c - η j < t₁).le, h⟩
      · rw [hpre (Ioo (-1) 1) (fun z => z.1 ∈ Ioo (c - η j) (c + η j))
          (fun z => and_congr (hupp z.1) (hlow z.1))]
        refine of_ordConnected e hm ((hWo j).inter (isOpen_Ioo.preimage continuous_fst))
          fun y => ⟨fun t₁ h₁ t₂ h₂ t ht => ?_⟩
        have htc : t ∈ Ioo (c - η j) (c + η j) :=
          ⟨lt_of_lt_of_le h₁.2.1 ht.1, lt_of_le_of_lt ht.2 h₂.2.2⟩
        exact ⟨hstrip j t ⟨by linarith [htc.1, hη j], by linarith [htc.2, hη j]⟩ y
          (hmid j _ h₁.1 (Ioo_subset_Icc_self h₁.2)), htc⟩
    convert IsGluedFromCells.sequential _ (monotone_nat_of_le_succ fun j => ?_) hW using 1
    · rw [← preimage_iUnion]
      refine congrArg _ (Subset.antisymm (fun z hz => ?_) (iUnion_subset hWT))
      have hlim : Tendsto η atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 4)
        rw [mul_zero] at h
        refine h.congr fun j => ?_
        simp only [η]
        field_simp
      by_cases hzc : z.1 = c
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
          (hT.preimage (continuous_id.prodMk continuous_const : Continuous fun t => (t, z.2)))
          z.1 hz
        obtain ⟨j, hj⟩ := (hlim.eventually_lt_const (show (0 : ℝ) < r / 2 by positivity)).exists
        refine mem_iUnion.2 ⟨j, .inr ⟨⟨by linarith [hη j], by linarith [hη j]⟩,
          fun t ht => hball ?_⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      · obtain ⟨j, hj⟩ :=
          (hlim.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hzc))).exists
        refine mem_iUnion.2 ⟨j, .inl ⟨hz, fun h => ?_⟩⟩
        exact absurd (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) (not_le.2 hj)
    · intro x hx
      have hm2 : ∀ y ∈ H j, y ∈ H (j + 1) := fun y hy t ht =>
        hy t ⟨by linarith [ht.1, hηmono j], by linarith [ht.2, hηmono j]⟩
      by_cases hc1 : (e x).1 ∈ Icc (c - η (j + 1)) (c + η (j + 1))
      · refine .inr ⟨⟨by linarith [hc1.1, hη (j + 1)], by linarith [hc1.2, hη (j + 1)]⟩,
          hm2 _ (hmid j _ hx ⟨by linarith [hc1.1, hηmono j], by linarith [hc1.2, hηmono j]⟩)⟩
      · exact .inl ⟨hWT j hx, hc1⟩

/-- An open set is glued from cells, if the open sets of one dimension less are. -/
theorem of_isOpen_succ (hm : ∀ H : Set (EuclideanSpace ℝ (Fin m)), IsOpen H → IsGluedFromCells H)
    {T : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hT : IsOpen T) : IsGluedFromCells (e ⁻¹' T) := by
  let N : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hN : ∀ j, 0 < N j := fun j => by positivity
  let E : ℕ → Set (ℝ × EuclideanSpace ℝ (Fin m)) := fun j =>
    {z | (∀ s ∈ Icc (-(N j)⁻¹) (N j)⁻¹, (z.1 + s, z.2) ∈ T) ∧ z.1 ∈ Ioo (-N j) (N j)}
  have hEo : ∀ j, IsOpen (E j) := fun j => by
    refine IsOpen.inter (s := {z | ∀ s ∈ Icc (-(N j)⁻¹) (N j)⁻¹, (z.1 + s, z.2) ∈ T})
      (isOpen_iff_mem_nhds.2 fun z hz => ?_) (isOpen_Ioo.preimage continuous_fst)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    exact ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd).continuousAt.eventually
      (hT.mem_nhds (hz s hs))
  have hE : ∀ j, IsGluedFromCells (e ⁻¹' E j) := fun j => by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * N j * N j)
    refine of_gaps e hm (inv_pos.2 (hN j)) k (-N j) (E j) (hEo j)
      (fun z hz => ⟨hz.2.1, hz.2.2.trans_le ?_⟩) fun y t₁ t₂ h₁ h₂ hle t ht => ?_
    · rw [← div_eq_mul_inv, le_neg_add_iff_add_le, le_div_iff₀ (hN j)]
      nlinarith
    · refine ⟨fun s hs => ?_, ⟨h₁.2.1.trans_le ht.1, ht.2.trans_lt h₂.2.2⟩⟩
      simp only
      rcases le_or_gt (t + s) (t₁ + (N j)⁻¹) with h | h
      · have := h₁.1 (t + s - t₁) ⟨by linarith [hs.1, ht.1], by linarith⟩
        simpa using this
      · have := h₂.1 (t + s - t₂) ⟨by linarith, by linarith [hs.2, ht.2]⟩
        simpa using this
  convert IsGluedFromCells.sequential _ (monotone_nat_of_le_succ fun j => ?_) hE using 1
  · rw [← preimage_iUnion]
    refine congrArg _ (Subset.antisymm (fun z hz => ?_) (iUnion_subset fun j z hz => ?_))
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hT.preimage
        ((continuous_const.add continuous_id).prodMk continuous_const :
          Continuous fun s : ℝ => (z.1 + s, z.2))) 0 (by simpa using hz)
      obtain ⟨j, hj⟩ := exists_nat_gt (max |z.1| (1 / r))
      have hj' : (j : ℝ) < N j := lt_add_one _
      refine mem_iUnion.2 ⟨j, fun s hs => hball ?_, abs_lt.1 ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        refine (abs_le.2 hs).trans_lt ?_
        rw [inv_lt_comm₀ (hN j) hr, ← one_div]
        linarith [le_max_right |z.1| (1 / r)]
      · linarith [le_max_left |z.1| (1 / r)]
    · simpa using hz.1 0 ⟨by linarith [inv_pos.2 (hN j)], (inv_pos.2 (hN j)).le⟩
  · intro x hx
    have h1 : N j ≤ N (j + 1) := by simp only [N]; push_cast; linarith
    have h2 : (N (j + 1))⁻¹ ≤ (N j)⁻¹ := inv_anti₀ (hN j) h1
    exact ⟨fun s hs => hx.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩⟩

end Line

/-- Every open subset of a Euclidean space is glued from cells. -/
theorem of_isOpen : ∀ {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
    IsGluedFromCells U
  | 0, U, _ => by
    rcases eq_empty_or_nonempty U with rfl | ⟨x, hx⟩
    · exact .empty
    · rw [show U = univ from eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx]
      exact .cell (OpenPartialHomeomorph.refl _) rfl .refl
  | m + 1, U, hU => by
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
    have h := of_isOpen_succ e (fun H hH => of_isOpen hH) (hU.preimage e.symm.continuous)
    rwa [← preimage_comp, show (e.symm : _ → _) ∘ e = id from funext e.symm_apply_apply,
      preimage_id] at h

end IsGluedFromCells

end Topology.Conical
