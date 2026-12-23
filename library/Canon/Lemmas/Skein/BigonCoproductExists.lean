/-
The coproduct of the bigon in terms of its middle line, and its existence from a linear map.
-/
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Skein.BigonHalves
import Canon.Lemmas.Skein.CutProduct
import Canon.Lemmas.Skein.StripJointTransverse
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.Moves

/-!
# The coproduct of the bigon and its middle line

The coproduct of the stated skein algebra of the bigon (`Skein.Bigon.IsCoproduct`) is the state
sum for the cut of the strip `[0, 1] × ℝ` into its two halves.  The only cut is the middle line
`{1 / 2} × ℝ`, so the tangles to which the state sum applies are those vertically transverse to
the middle line, and these are the tangles transverse to the wall over the middle line.

## Main results

* `Skein.Bigon.isWallCurve_vLine`: a vertical line inside the strip is a wall curve.
* `Skein.Bigon.isWallTransverse_midLine_iff`,
  `Skein.Bigon.isJointlyVerticallyTransverse_half_iff`: transversality to the wall over the
  middle line, vertical transversality to the middle line and vertical transversality to all the
  cuts of the two halves at once are the same.
* `Skein.Bigon.isCoproduct_iff`: an algebra homomorphism is a coproduct of the bigon exactly when
  it sends the class of every stated tangle vertically transverse to the middle line to the sum
  over its lifts to the two halves.
* `Skein.Bigon.exists_isCoproduct_of_linearMap`: a linear map with this property on the tangles
  transverse to the wall over the middle line is a coproduct, if every class has such a
  representative.
-/

open scoped Manifold ContDiff Topology TensorProduct
open Set

namespace Skein

namespace Bigon

/-! ### The vertical lines of the strip are wall curves -/

/-- The first coordinate of the strip, shifted by a constant, is smooth. -/
theorem contMDiff_fst_sub (a : ℝ) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ) - a) := by
  have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : ℝ => x - a) :=
    (contDiff_id.sub contDiff_const).contMDiff
  exact h2.comp h1

/-- The differential of the first coordinate of the strip, shifted by a constant, does not
vanish at any point. -/
theorem mfderiv_fst_sub_ne_zero (a : ℝ) (z : Icc (0 : ℝ) 1 × ℝ) :
    mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (fun w : Icc (0 : ℝ) 1 × ℝ => (w.1 : ℝ) - a) z ≠ 0 := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.1 :=
    (contMDiff_subtypeVal_Icc (n := 1) z.1).mdifferentiableAt one_ne_zero
  have hfst : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 1)
      (Prod.fst : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1) z :=
    mdifferentiableAt_fst
  have hg : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => x - a) (z.1 : ℝ) :=
    (differentiableAt_id.sub_const a).mdifferentiableAt
  have h1 : mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ)
        (fun w : Icc (0 : ℝ) 1 × ℝ => (w.1 : ℝ) - a) z =
      (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => x - a) (z.1 : ℝ)).comp
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.1).comp
          (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 1)
            (Prod.fst : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1) z)) := by
    rw [← mfderiv_comp z hval hfst]
    exact mfderiv_comp z hg (hval.comp z hfst)
  intro h0
  rw [h0, mfderiv_fst, mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id] at h1
  have hv : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h
    have := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 1) => (x : Fin 1 → ℝ)) h) 0
    simp at this
  have h2 := congrArg (fun L : TangentSpace ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) z →L[ℝ] ℝ =>
    L ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin 1) × ℝ)) h1
  have h3 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.1
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) = 0 := h2.symm
  exact hv (Manifold.injective_mfderiv_subtypeVal_Icc z.1 (h3.trans (map_zero _).symm))

/-- A vertical line of the strip is closed. -/
theorem isClosed_vLine (a : ℝ) : IsClosed (vLine a) :=
  isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const

/-- A vertical line inside the strip does not meet the boundary. -/
theorem disjoint_vLine_boundary {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Disjoint (vLine a) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) := by
  rw [Set.disjoint_left]
  intro z hz hb
  have hza : (z.1 : ℝ) = a := hz
  rcases (mem_boundary_strip_iff z).1 hb with h | h
  · exact ha.1.ne' (hza.symm.trans h)
  · exact ha.2.ne (hza.symm.trans h)

/-- A vertical line inside the strip is a wall curve: it is closed, does not meet the boundary,
and is the zero set of the first coordinate shifted by a constant, whose differential does not
vanish. -/
theorem isWallCurve_vLine {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    IsWallCurve ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (vLine a) := by
  refine ⟨isClosed_vLine a, disjoint_vLine_boundary ha, fun x _ =>
    ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - a, (contMDiff_fst_sub a).contMDiffOn, ?_,
      fun z _ => mfderiv_fst_sub_ne_zero a z⟩⟩
  ext z
  simp [vLine, sub_eq_zero]

/-- The middle line of the strip is a wall curve. -/
theorem isWallCurve_midLine : IsWallCurve ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine :=
  isWallCurve_vLine (a := 1 / 2) ⟨by norm_num, by norm_num⟩

/-- A vertical line of the strip is connected: it is the image of the line. -/
theorem isPreconnected_vLine {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : IsPreconnected (vLine a) := by
  have h : vLine a = range fun y : ℝ => ((⟨a, ha⟩, y) : Icc (0 : ℝ) 1 × ℝ) := by
    ext z
    constructor
    · intro hz
      exact ⟨z.2, Prod.ext (Subtype.ext (Eq.symm hz)) rfl⟩
    · rintro ⟨y, rfl⟩
      rfl
  rw [h]
  exact isPreconnected_range (by fun_prop)

/-- The middle line of the strip is connected. -/
theorem isPreconnected_midLine : IsPreconnected midLine :=
  isPreconnected_vLine (a := 1 / 2) ⟨by norm_num, by norm_num⟩

/-! ### Transversality to the middle line -/

/-- For the strip, transversality to the wall over the middle line is vertical transversality to
the middle line. -/
theorem isWallTransverse_midLine_iff
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    T.IsWallTransverse midLine ↔ T.IsVerticallyTransverse midLine :=
  StatedTangle.isWallTransverse_iff isPreconnected_midLine T

/-- The boundary point `(1, 0)` of the strip is sent by the left half to the middle line, not to
the boundary. -/
theorem half_zero_right_notMem_boundary :
    IsCoproduct.half 0 ((⟨1, right_mem_Icc.2 zero_le_one⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∉
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
  rw [mem_boundary_strip_iff, (half_fst_snd _ _).1]
  norm_num

/-- The cuts of the strip into its two halves are all the middle line, so vertical
transversality to all the cuts at once is vertical transversality to the middle line. -/
theorem isJointlyVerticallyTransverse_half_iff
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    T.IsJointlyVerticallyTransverse
        (fun e : {e : Fin 2 × (Icc (0 : ℝ) 1 × ℝ) //
            e.2 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
              IsCoproduct.half e.1 e.2 ∉
                ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)} =>
          IsCoproduct.half e.1.1 '' connectedComponentIn
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) e.1.2) ↔
      T.IsVerticallyTransverse midLine := by
  have : Nonempty {e : Fin 2 × (Icc (0 : ℝ) 1 × ℝ) //
      e.2 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
        IsCoproduct.half e.1 e.2 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)} :=
    ⟨⟨(0, (⟨1, right_mem_Icc.2 zero_le_one⟩, 0)),
      (mem_boundary_strip_iff _).2 (Or.inr rfl), half_zero_right_notMem_boundary⟩⟩
  exact StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq
    fun e => image_connectedComponentIn_eq_midLine half_fst_snd e.2.1 e.2.2

/-! ### The coproduct -/

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The coproduct of the bigon in terms of the middle line.**  An algebra homomorphism `Δ`
from the stated skein algebra of the bigon to its tensor square is a coproduct exactly when it
sends the class of every stated tangle that is vertically transverse to the middle line to the
sum, over the lifts of the tangle to the two halves, of the tensor products of the classes of
the two pieces. -/
theorem isCoproduct_iff
    {Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r} :
    IsCoproduct R r Δ ↔
      ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        T.IsVerticallyTransverse midLine →
        Δ (StatedSkein.mk orientation R r T) =
          ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
            PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f) := by
  constructor
  · intro h T hT
    exact h.2 T ((isJointlyVerticallyTransverse_half_iff T).2 hT)
  · intro h
    exact ⟨isCutFamily_half.1, fun T hT => h T ((isJointlyVerticallyTransverse_half_iff T).1 hT)⟩

/-- A coproduct of the bigon sends the class of a stated tangle that is vertically transverse to
the middle line to the sum over its lifts to the two halves. -/
theorem IsCoproduct.apply_mk
    {Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r}
    (hΔ : IsCoproduct R r Δ)
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : T.IsVerticallyTransverse midLine) :
    Δ (StatedSkein.mk orientation R r T) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f) :=
  isCoproduct_iff.1 hΔ T hT

/-- **A linear state sum over the middle line is a coproduct.**  Let `θ` be a linear map from
the stated skein algebra of the bigon to its tensor square that sends the class of every stated
tangle transverse to the wall over the middle line to the sum over its lifts to the two halves.
If every isotopy class of stated tangles has a representative transverse to the wall over the
middle line, then `θ` is a homomorphism of algebras, and a coproduct of the bigon. -/
theorem exists_isCoproduct_of_linearMap
    (θ : StatedSkein orientation R r →ₗ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hθ : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.IsWallTransverse midLine →
      θ (StatedSkein.mk orientation R r T) =
        ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts IsCoproduct.half T,
          PiTensorProduct.tprod R fun f => StatedSkein.mk orientation R r (T₀ f))
    (hrep : ∀ x : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ,
      ∃ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        T.IsWallTransverse midLine ∧ Quot.mk _ T = x) :
    ∃ Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r,
      IsCoproduct R r Δ ∧ ∀ x, Δ x = θ x := by
  have hiff : ∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.IsJointlyVerticallyTransverse (fun _ : Unit => midLine) ↔ T.IsWallTransverse midLine :=
    fun T => (StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq fun _ => rfl).trans
      (isWallTransverse_midLine_iff T).symm
  obtain ⟨Δ, hΔ⟩ := IsTriangularDecomposition.exists_algHom_of_linearMap IsCoproduct.half
    (fun _ : Unit => midLine) θ
    (fun T => by
      obtain ⟨T', hT', e⟩ := hrep (Quot.mk _ T)
      refine ⟨T', (hiff T').2 hT', ?_⟩
      rw [StatedSkein.mk, StatedSkein.mk, e])
    fun T hT => hθ T ((hiff T).1 hT)
  exact ⟨Δ, isCoproduct_iff.2 fun T hT =>
    (hΔ _).trans (hθ T ((isWallTransverse_midLine_iff T).2 hT)), hΔ⟩

end Bigon

end Skein
