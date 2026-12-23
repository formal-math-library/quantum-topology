/-
The rotation of the bigon by a half turn and the homomorphism of its stated skein algebra.
-/
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.BigonBasis

/-!
# The rotation of the bigon

The bigon is the strip `[0, 1] × ℝ`.  The rotation by a half turn about the point `(1/2, 0)`,
`(x, y) ↦ (1 - x, -y)`, is an orientation-preserving diffeomorphism of the strip that exchanges
its two edges.  It is an embedding of surfaces with boundary, so it induces a homomorphism of the
stated skein algebra of the bigon to itself, which exchanges the two states of every single arc.
A relation among arcs that is proved at the right edge therefore holds at the left edge as well.

## Main definitions and statements

* `Skein.Bigon.flip`, `Skein.Bigon.rotate`: the reflection of the segment and the rotation of
  the strip.
* `Skein.Bigon.preservesAt_flip`: the reflection reverses the orientation of the segment.
* `Skein.Bigon.preserves_rotate`: the rotation preserves the orientation of the bigon.
* `Skein.Bigon.isMarkedEmbedding_rotate`: the rotation is an embedding of surfaces with
  boundary.
* `Skein.Bigon.mapEmbedding_rotate_arcs`: the image of a single arc.
* `Skein.StatedSkein.exists_algHom_mapEmbedding`: an embedding of surfaces with boundary induces
  a homomorphism of stated skein algebras.
* `Skein.Bigon.exists_algHom_rotate`: the homomorphism induced by the rotation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The reflection `x ↦ 1 - x` of the segment `[0, 1]`. -/
def flip (z : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - (z : ℝ), by constructor <;> linarith [z.2.1, z.2.2]⟩

/-- The reflection of the segment is an involution. -/
theorem flip_flip (z : Icc (0 : ℝ) 1) : flip (flip z) = z :=
  Subtype.ext (by simp [flip])

/-- The reflection of the segment is smooth. -/
theorem contMDiff_flip : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ flip := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨?_, ?_⟩
  · exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  · have h : ((fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∘ flip) =
        (fun t : ℝ => 1 - t) ∘ fun z : Icc (0 : ℝ) 1 => (z : ℝ) := rfl
    rw [h]
    exact (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_subtypeVal_Icc

/-- The reflection of the segment as a diffeomorphism. -/
def flipDiffeomorph : Diffeomorph (𝓡∂ 1) (𝓡∂ 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∞ where
  toEquiv := ⟨flip, flip, flip_flip, flip_flip⟩
  contMDiff_toFun := contMDiff_flip
  contMDiff_invFun := contMDiff_flip

/-- The reflection of the segment reverses its orientation at the interior points. -/
theorem preservesAt_flip_of_mem_Ioo {z : Icc (0 : ℝ) 1} (h0 : 0 < (z : ℝ)) (h1 : (z : ℝ) < 1) :
    (Manifold.Orientation.icc 0 1).PreservesAt (-Manifold.Orientation.icc 0 1) flip z := by
  have hcomp : flip = Set.projIcc (0 : ℝ) 1 zero_le_one ∘ (fun t : ℝ => 1 - t) ∘
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
    funext w
    exact (Set.projIcc_of_mem zero_le_one (flip w).2).symm
  have ha : (Manifold.Orientation.icc 0 1).PreservesAt Manifold.lineOrientation
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z := Manifold.Orientation.preservesAt_subtypeVal_icc h1
  have hder : HasDerivAt (fun t : ℝ => 1 - t) (-1) (z : ℝ) := by
    simpa using (hasDerivAt_id (z : ℝ)).const_sub 1
  have hb : Manifold.lineOrientation.PreservesAt (-Manifold.lineOrientation)
      (fun t : ℝ => 1 - t) (z : ℝ) :=
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hder (by norm_num) _
  have h0' : (0 : ℝ) < 1 - (z : ℝ) := by linarith
  have h1' : 1 - (z : ℝ) < 1 := by linarith
  have hc : (-Manifold.lineOrientation).PreservesAt (-Manifold.Orientation.icc 0 1)
      (Set.projIcc (0 : ℝ) 1 zero_le_one) (1 - (z : ℝ)) :=
    Manifold.Orientation.preservesAt_neg_neg_iff.2
      (Manifold.Orientation.preservesAt_projIcc h0' h1')
  have hda : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hdb : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 1 - t) (z : ℝ) :=
    hder.differentiableAt.mdifferentiableAt
  have hdc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (1 - (z : ℝ)) :=
    ((contMDiffOn_projIcc (n := 1) (1 - (z : ℝ)) ⟨h0'.le, h1'.le⟩).contMDiffAt
      (Icc_mem_nhds h0' h1')).mdifferentiableAt one_ne_zero
  rw [hcomp]
  exact Manifold.Orientation.PreservesAt.comp (f := (fun t : ℝ => 1 - t) ∘ Subtype.val) (x := z)
    hc (hb.comp ha hdb hda) hdc (hdb.comp z hda)

/-- The reflection of the segment reverses its orientation. -/
theorem preservesAt_flip (z : Icc (0 : ℝ) 1) :
    (Manifold.Orientation.icc 0 1).PreservesAt (-Manifold.Orientation.icc 0 1) flip z := by
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) (flipDiffeomorph.isLocalDiffeomorph z) ?_
  have hsub : {w : Icc (0 : ℝ) 1 | 0 < (w : ℝ) ∧ (w : ℝ) < 1} ⊆
      {x | (Manifold.Orientation.icc 0 1).PreservesAt (-Manifold.Orientation.icc 0 1) flip x} :=
    fun w hw => preservesAt_flip_of_mem_Ioo hw.1 hw.2
  refine closure_mono hsub ?_
  rw [closure_subtype]
  have himg : ((↑) : Icc (0 : ℝ) 1 → ℝ) '' {w : Icc (0 : ℝ) 1 | 0 < (w : ℝ) ∧ (w : ℝ) < 1} =
      Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro ht
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, ht, rfl⟩
  rw [himg, closure_Ioo zero_ne_one]
  exact z.2

/-- The rotation of the strip `[0, 1] × ℝ` by a half turn about the point `(1/2, 0)`:
`(x, y) ↦ (1 - x, -y)`.  It exchanges the two edges of the bigon. -/
def rotate (p : Icc (0 : ℝ) 1 × ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (flip p.1, -p.2)

/-- The first coordinate of the image of a point under the rotation. -/
theorem rotate_fst_coe (p : Icc (0 : ℝ) 1 × ℝ) : ((rotate p).1 : ℝ) = 1 - (p.1 : ℝ) := rfl

/-- The second coordinate of the image of a point under the rotation. -/
theorem rotate_snd (p : Icc (0 : ℝ) 1 × ℝ) : (rotate p).2 = -p.2 := rfl

/-- The rotation of the strip is an involution. -/
theorem rotate_rotate (p : Icc (0 : ℝ) 1 × ℝ) : rotate (rotate p) = p :=
  Prod.ext (flip_flip p.1) (neg_neg p.2)

/-- The rotation of the strip is injective. -/
theorem rotate_injective : Function.Injective rotate :=
  Function.LeftInverse.injective rotate_rotate

/-- The rotation of the strip is smooth. -/
theorem contMDiff_rotate :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ rotate :=
  contMDiff_flip.prodMap contDiff_neg.contMDiff

/-- The rotation of the strip preserves the orientation of the bigon. -/
theorem preserves_rotate : orientation.Preserves orientation rotate := by
  intro p
  have h1 := preservesAt_flip p.1
  have hder : HasDerivAt (fun t : ℝ => -t) (-1) p.2 := hasDerivAt_neg' p.2
  have h2 : Manifold3.realLine.PreservesAt (-Manifold3.realLine) (fun t : ℝ => -t) p.2 :=
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hder (by norm_num) _
  have hd1 : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) flip p.1 :=
    (contMDiff_flip p.1).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) p.2 :=
    hder.differentiableAt.mdifferentiableAt
  have h3 := Manifold.Orientation.PreservesAt.prodMap h1 h2 hd1 hd2
  rw [Manifold.Orientation.neg_prod_neg] at h3
  exact h3

/-- The rotation of the strip is an embedding of surfaces with boundary of the bigon into
itself: it is smooth, injective and orientation preserving, and it exchanges the two boundary
lines. -/
theorem isMarkedEmbedding_rotate :
    IsMarkedEmbedding orientation orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) rotate := by
  have hb : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      rotate x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    intro x hx
    rw [mem_boundary_strip_iff] at hx ⊢
    rw [rotate_fst_coe]
    rcases hx with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  refine ⟨contMDiff_rotate, rotate_injective, preserves_rotate, hb, hb, fun x hx y hy h => ?_⟩
  rw [connectedComponentIn_boundary_strip (hb x hx),
    connectedComponentIn_boundary_strip (hb y hy)] at h
  have hmem : rotate x ∈ {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((rotate y).1 : ℝ)} := by
    rw [← h]
    exact rfl
  have e : ((rotate x).1 : ℝ) = ((rotate y).1 : ℝ) := hmem
  rw [rotate_fst_coe, rotate_fst_coe] at e
  have e' : (x.1 : ℝ) = (y.1 : ℝ) := by linarith
  rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy, e']

/-- A point lies in the image of a set of the thickened strip under the rotation exactly when
its own image lies in the set. -/
theorem mem_image_rotate_iff (A : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map rotate (id : ℝ → ℝ) '' A ↔ (rotate q.1, q.2) ∈ A := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have e : ((rotate (Prod.map rotate (id : ℝ → ℝ) p).1, (Prod.map rotate (id : ℝ → ℝ) p).2) :
        (Icc (0 : ℝ) 1 × ℝ) × ℝ) = p := Prod.ext (rotate_rotate p.1) rfl
    rwa [e]
  · intro h
    exact ⟨(rotate q.1, q.2), h, Prod.ext (rotate_rotate q.1) rfl⟩

/-- The rotation of the bigon carries the single arc with the states `s` on the left and `t` on
the right to the single arc with the states `t` on the left and `s` on the right. -/
theorem mapEmbedding_rotate_arcs (s t : ℤˣ) :
    (arcs.tangle 1 ![s] ![t]).mapEmbedding isMarkedEmbedding_rotate = arcs.tangle 1 ![t] ![s] := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · ext q
    rw [StatedTangle.mapEmbedding_fst, mem_image_rotate_iff, mem_arcs_bands, mem_arcs_bands]
    refine exists_congr fun j => ?_
    have hj : ((j : ℕ) : ℝ) = 0 := by simp
    rw [rotate_snd, rotate_fst_coe, hj]
    simp
  · ext q
    rw [StatedTangle.mapEmbedding_snd, mem_image_rotate_iff, mem_arcs_ends, mem_arcs_ends]
    refine exists_congr fun j => ?_
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    rw [rotate_snd, rotate_fst_coe]
    simp only [Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, neg_eq_zero]
    refine and_congr Iff.rfl ?_
    rw [or_comm]
    refine or_congr (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
      (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith

end Bigon

namespace StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {j : S → S'}

/-- **An embedding of surfaces with boundary induces a homomorphism of stated skein algebras**:
there is a homomorphism of algebras from the stated skein algebra of `S` to the stated skein
algebra of `S'` that sends the class of every stated tangle to the class of its image. -/
theorem exists_algHom_mapEmbedding (R : Type*) [CommRing R] (r : Rˣ)
    (h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j) :
    ∃ F : StatedSkein o R r →ₐ[R] StatedSkein o' R r,
      ∀ T : StatedTangle I (I.boundary S) ℤˣ,
        F (mk o R r T) = mk o' R r (T.mapEmbedding h) := by
  obtain ⟨F, hF⟩ := exists_linearMap_mapEmbedding R r h
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    induction x using induction_on with
    | hmk T₁ =>
      induction y using induction_on with
      | hmk T₂ =>
        rw [mk_mul_mk, hF, hF, hF, mk_mul_mk, StatedTangle.mapEmbedding_stack]
      | hzero => simp
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hzero => simp
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  have hone : F 1 = 1 := by
    rw [one_def, hF, StatedTangle.mapEmbedding_empty, ← one_def]
  exact ⟨AlgHom.ofLinearMap F hone hmul, hF⟩

end StatedSkein

namespace Bigon

/-- **The rotation of the bigon on its stated skein algebra.**  There is a homomorphism of
algebras of the stated skein algebra of the bigon to itself that sends the single arc with the
states `s` on the left and `t` on the right to the single arc with the states `t` on the left
and `s` on the right: the map induced by the rotation of the bigon by a half turn. -/
theorem exists_algHom_rotate (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ ρ : StatedSkein orientation R r →ₐ[R] StatedSkein orientation R r,
      ∀ s t : ℤˣ, ρ (arcs R r ![s] ![t]) = arcs R r ![t] ![s] := by
  obtain ⟨F, hF⟩ := StatedSkein.exists_algHom_mapEmbedding R r isMarkedEmbedding_rotate
  exact ⟨F, fun s t => by rw [arcs, hF, mapEmbedding_rotate_arcs]; rfl⟩

end Bigon

end Skein
