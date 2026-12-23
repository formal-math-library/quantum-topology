/-
The dual torus of a resolved point as a framed surface, and their transverse meeting.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.GraphTorus
import Canon.Lemmas.TopologicalTheories.Rank.FramedSurfaces
import Canon.Lemmas.Surface.TorusType

/-!
# The dual torus of a resolved point

In the disc times a torus `X`, the torus over `1/2` is a framed surface of depth `0`, and inside
the open disc times `X` it meets the resolved point once, transversely.

## Main results

* `FarTopology.Rank.Base.isFramedDerivedSurface_dualTorus`: the torus is framed.
* `FarTopology.Rank.Base.meetOnceTransversely_graphTube`: the meeting.
-/

open Metric Set Topology Function

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type*} [TopologicalSpace X]

/-- The torus over `1/2`. -/
def dualTorus (X : Type*) : Set (closedBall (0 : ℂ) 1 × X) := {q | (q.1 : ℂ) = 2⁻¹}

/-- The points over the open disc. -/
def openSolid (X : Type*) : Set (closedBall (0 : ℂ) 1 × X) := {q | ‖(q.1 : ℂ)‖ < 1}

/-- The points over the open disc form an open set. -/
theorem isOpen_openSolid : IsOpen (openSolid X) :=
  isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const

omit [TopologicalSpace X] in
/-- The torus over `1/2` lies over the open disc. -/
theorem dualTorus_subset_openSolid : dualTorus X ⊆ openSolid X := fun q (hq : (q.1 : ℂ) = 2⁻¹) => by
  show ‖(q.1 : ℂ)‖ < 1
  rw [hq, norm_inv, Complex.norm_two]
  norm_num

/-- A chart of the disc at `1/2`. -/
theorem exists_dualChart : ∃ d : EuclideanSpace ℝ (Fin 2) → closedBall (0 : ℂ) 1,
    IsOpenEmbedding d ∧ (d 0 : ℂ) = 2⁻¹ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have he : e 0 = 0 := map_zero Complex.orthonormalBasisOneI.repr.symm
  have hmem : ∀ v, 2⁻¹ + halfBall (e v) ∈ closedBall (0 : ℂ) 1 := fun v => by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_inv, Complex.norm_two]
    linarith [norm_halfBall_lt (e v)]
  have h' : IsOpenEmbedding fun v => (2⁻¹ : ℂ) + halfBall (e v) :=
    (Homeomorph.addLeft (2⁻¹ : ℂ)).isOpenEmbedding.comp
      (isOpenEmbedding_halfBall.comp e.isOpenEmbedding)
  refine ⟨fun v => ⟨_, hmem v⟩, ⟨h'.isEmbedding.codRestrict _ hmem, ?_⟩, ?_⟩
  · convert h'.isOpen_range.preimage continuous_subtype_val using 1
    ext u
    exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩
  · show (2⁻¹ : ℂ) + halfBall (e 0) = _
    rw [he, halfBall_zero, add_zero]

/-- The torus over `1/2` is a framed surface of depth `0`. -/
theorem isFramedDerivedSurface_dualTorus (h : X ≃ₜ Surface.standard 1) :
    TopManifold.IsFramedDerivedSurface 0 (dualTorus X) := by
  let c : closedBall (0 : ℂ) 1 :=
    ⟨2⁻¹, by rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_two]; norm_num⟩
  let π : dualTorus X ≃ₜ X :=
    { toFun := fun q => q.1.2
      invFun := fun x => ⟨(c, x), rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext (Subtype.ext q.2.symm) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (by fun_prop : Continuous fun x : X => (c, x)).subtype_mk _ }
  obtain ⟨d, hd, hd0⟩ := exists_dualChart
  have hν : IsOpenEmbedding (Prod.map d π ∘ Prod.swap) :=
    (hd.prodMap π.isOpenEmbedding).comp (Homeomorph.prodComm _ _).isOpenEmbedding
  exact isFramedDerivedSurface_zero ⟨1, Surface.isOfType_of_homeomorph_standard (π.trans h)⟩
    ⟨_, hν, fun s => Prod.ext (Subtype.ext (hd0.trans s.2.symm)) rfl⟩

/-- The coordinates of `ℝ⁴` as two complex numbers. -/
def complexPair : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun p := !₂[p.1.re, p.1.im, p.2.re, p.2.im]
  invFun y := (⟨y 0, y 1⟩, ⟨y 2, y 3⟩)
  left_inv p := rfl
  right_inv y := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_ <;>
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (PiLp.continuous_apply 2 _ _) (PiLp.continuous_apply 2 _ _))

/-- A chart which matches `S` with `P` maps its part of `S` onto its part of `P`. -/
theorem image_source_inter {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (Φ : OpenPartialHomeomorph Y Z) {S : Set Y} {P : Set Z}
    (h : ∀ q ∈ Φ.source, (q ∈ S ↔ Φ q ∈ P)) : Φ '' (Φ.source ∩ S) = Φ.target ∩ P := by
  ext y
  constructor
  · rintro ⟨q, ⟨hq, hS⟩, rfl⟩
    exact ⟨Φ.map_source hq, (h q hq).1 hS⟩
  · rintro ⟨hy, hP⟩
    exact ⟨Φ.symm y, ⟨Φ.map_target hy, (h _ (Φ.map_target hy)).2 (by rwa [Φ.right_inv hy])⟩,
      Φ.right_inv hy⟩

variable {ι : ℂ → X} (hι : IsOpenEmbedding ι)
include hι

/-- **The resolved point and the dual torus meet once, transversely.** -/
theorem meetOnceTransversely_graphTube [T2Space X] :
    TopManifold.MeetOnceTransversely
      ((range fun p => graphTube hι (p, 0)) ∩ openSolid X) (dualTorus X) := by
  obtain ⟨Φ, hp, hS, hT⟩ := exists_crossingChart_graphTube hι
  refine ⟨dualPoint ι, ?_, (Φ.restrOpen _ isOpen_openSolid).transHomeomorph complexPair,
    ?_, ?_, ?_⟩
  · rw [inter_assoc, inter_eq_right.2 dualTorus_subset_openSolid]
    exact meetOnce_graphTube hι
  · exact ⟨hp, dualTorus_subset_openSolid ((meetOnce_graphTube hι).ge rfl).2⟩
  · refine image_source_inter _ fun q hq => ?_
    obtain ⟨hq, hU⟩ : q ∈ Φ.source ∧ q ∈ openSolid X := hq
    show _ ∧ _ ↔ (Φ q).2.re = 0 ∧ (Φ q).2.im = 0
    rw [and_iff_left hU, hS q hq, Complex.ext_iff]
    rfl
  · refine image_source_inter _ fun q hq => ?_
    obtain ⟨hq, -⟩ : q ∈ Φ.source ∧ q ∈ openSolid X := hq
    show (q.1 : ℂ) = 2⁻¹ ↔ (Φ q).1.re = 0 ∧ (Φ q).1.im = 0
    rw [hT q hq, Complex.ext_iff]
    rfl

end FarTopology.Rank.Base

end
