/-
The tracks of the coupons in the drawings of a surgery presentation.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeTracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.Viewpoint
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Labels
import Mathlib.Analysis.Convex.Contractible

/-!
# The tracks of the coupons in a drawing

In a drawing of a surgery presentation the tracks of the coupons run high above the link and the
graph and then straight down.  So they are the same in all drawings, up to homotopy.

## Main results

* `Supplements.GraphHQFT.drawnBox_unique`: the coupons are drawn in the same place.
* `Supplements.GraphHQFT.between_eq_one`: the tracks of the coupons have the same images.
* `Supplements.GraphHQFT.linkTrack_unique`: the tracks of the coupons on the link are the same.
-/

open Set DefectTQFT HQFT
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : SurgeryPresentation P}

/-- Two diagrams have the same drawn coupons. -/
theorem drawnBox_unique (D D' : ClosedBraidDiagram Q) (c : Fin P.graph.coupons ⊕ Fin Q.components)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    drawnBox D.boxes (c.map .inl id) D.slots (boxWidth P) (s, t, z) =
      drawnBox D'.boxes (c.map .inl id) D'.slots (boxWidth P) (s, t, z) := by
  have key (D : ClosedBraidDiagram Q) (z : ℝ) :
      drawnBox D.boxes (c.map .inl id) D.slots (boxWidth P) (s, t, z) = DiagramPicture.lifted
        (drawnBox D.boxes (c.map .inl id) D.slots (boxWidth P) (s, t, 0)) z := by
    obtain ⟨a, -, θ, -, h⟩ := DiagramPicture.exists_drawnBox_eq D (c.map .inl id) hs ht
    rw [h, h, DiagramPicture.lifted_zero]
  have hq : (s, t, (0 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box := ⟨hs, ht, by norm_num⟩
  rw [key D, key D', DiagramPicture.injective_ofSphere
    ((D.coupon_eq c _ hq).symm.trans (D'.coupon_eq c _ hq))]

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- The tracks of the coupons in two drawings have the same images. -/
theorem between_eq_one (D D' : Q.Drawing φ) (c : Fin P.graph.coupons) :
    GGraph.between φ D.tracks D'.tracks (.inr c) = 1 := by
  obtain ⟨p, hp, h⟩ := D.track_eq c
  obtain ⟨p', hp', h'⟩ := D'.track_eq c
  have hc : (fun s : ℝ => Q.surgery (Knot.stereoInv (drawnBox D'.boxes (.inl (.inl c)) D'.slots
      (boxWidth P) (1 / 2, 1 / 2, 8 - 7 * s)))) = fun s => Q.surgery (Knot.stereoInv
        (drawnBox D.boxes (.inl (.inl c)) D.slots (boxWidth P) (1 / 2, 1 / 2, 8 - 7 * s))) :=
    funext fun s => congrArg (fun p => Q.surgery (Knot.stereoInv p))
      (drawnBox_unique _ _ (.inl c) (by norm_num) (by norm_num) _)
  rw [path_eq_of_liesAlong hp (hc ▸ hp'), ← h'] at h
  refine (MappedGraph.elem_trans_symm φ (P := { P with
    map := Q.map.1.1, map_basepoint := Q.map.1.2, mk_map := Q.map.2 }) _ _).trans ?_
  exact (congrArg (quot φ · _) h).trans (quot_self φ _)

/-- The half-space above the height `1` and a vertical line up to it. -/
def above (b : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | 1 ≤ p 2} ∪ DiagramPicture.lifted b '' Icc 1 8

/-- The region above a point can be contracted. -/
theorem contractibleSpace_above {b : EuclideanSpace ℝ (Fin 3)} (hb : b 2 = 0) :
    ContractibleSpace (above b) := by
  have h₈ : DiagramPicture.lifted b 8 ∈ above b := .inr ⟨8, by norm_num, rfl⟩
  refine StarConvex.contractibleSpace (x := DiagramPicture.lifted b 8) ?_ ⟨_, h₈⟩
  rintro p (hp | ⟨z, hz, rfl⟩) a c ha hc hac
  · left
    have hp : 1 ≤ p 2 := hp
    have h : (DiagramPicture.lifted b 8) 2 = 1 := by simp [DiagramPicture.lifted, hb]
    change 1 ≤ (a • DiagramPicture.lifted b 8 + c • p) 2
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h, smul_eq_mul, smul_eq_mul]
    nlinarith
  · right
    refine ⟨a * 8 + c * z, ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩, ?_⟩
    obtain rfl : c = 1 - a := by linarith
    ext i
    fin_cases i <;> simp [DiagramPicture.lifted] <;> ring

/-- Paths that run high above and then straight down to a point over `b` are homotopic. -/
theorem mk_eq_of_above {b : EuclideanSpace ℝ (Fin 3)} (hb : b 2 = 0)
    {w v : ↥Q.stabilised.graph.supportᶜ} {γ γ' : Path w v}
    (hw : ∃ p : EuclideanSpace ℝ (Fin 3), w = place Q p ∧ 1 ≤ p 2)
    (hv : v = place Q (DiagramPicture.lifted b 1))
    (hγ : ∀ s, ∃ p ∈ above b, γ s = place Q p) (hγ' : ∀ s, ∃ p ∈ above b, γ' s = place Q p) :
    Path.Homotopic.Quotient.mk γ = .mk γ' := by
  have hi := (isEmbedding_place Q).injective
  obtain ⟨p₀, hp₀, h₀⟩ := hw
  choose c hc hγ using hγ
  choose c' hc' hγ' using hγ'
  have hcont {γ : Path w v} {c : unitInterval → EuclideanSpace ℝ (Fin 3)}
      (h : ∀ s, (γ s : Q.stabilised.space.W) = place Q (c s)) : Continuous c :=
    (isEmbedding_place Q).continuous_iff.2
      ((continuous_subtype_val.comp γ.continuous).congr h)
  have hstart {γ : Path w v} {c : unitInterval → EuclideanSpace ℝ (Fin 3)}
      (h : ∀ s, (γ s : Q.stabilised.space.W) = place Q (c s)) : c 0 = p₀ :=
    hi ((h 0).symm.trans ((congrArg Subtype.val γ.source).trans hp₀))
  have hend {γ : Path w v} {c : unitInterval → EuclideanSpace ℝ (Fin 3)}
      (h : ∀ s, (γ s : Q.stabilised.space.W) = place Q (c s)) :
      c 1 = DiagramPicture.lifted b 1 :=
    hi ((h 1).symm.trans ((congrArg Subtype.val γ.target).trans hv))
  have hz (z : ℝ) : (DiagramPicture.lifted b z) 2 = z / 8 := by simp [DiagramPicture.lifted, hb]
  -- the region is off the link and the graph
  have hoff : ∀ p ∈ above b, place Q p ∈ Q.stabilised.graph.supportᶜ := by
    rintro p (hp | ⟨z, ⟨hz₁, hz₂⟩, rfl⟩)
    · exact fun h => (Q.apply_two_lt h).not_ge hp
    rcases hz₂.eq_or_lt with rfl | hz₂
    · exact fun h => (Q.apply_two_lt h).ne (by rw [hz]; norm_num)
    obtain ⟨s, hs⟩ : ∃ s, c s 2 = z / 8 := by
      have := hcont hγ
      refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨1, ?_⟩ ⟨0, ?_⟩
      · rw [hend hγ, hz]
        linarith
      · rw [hstart hγ]
        linarith
    rcases hc s with h | ⟨z', -, h⟩
    · exact absurd (hs ▸ h : 1 ≤ z / 8) (by linarith)
    · obtain rfl : z' = z := by
        have := hz z'
        rw [h, hs] at this
        linarith
      rw [h, ← hγ]
      exact (γ s).2
  have := contractibleSpace_above hb
  let Φ : C(above b, ↥Q.stabilised.graph.supportᶜ) := ⟨fun p => ⟨place Q p, hoff p p.2⟩,
    ((isEmbedding_place Q).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hm₀ : p₀ ∈ above b := .inl h₀
  have hm₁ : DiagramPicture.lifted b 1 ∈ above b := .inr ⟨1, by norm_num, rfl⟩
  obtain rfl : w = Φ ⟨p₀, hm₀⟩ := Subtype.ext hp₀
  obtain rfl : v = Φ ⟨_, hm₁⟩ := Subtype.ext hv
  let C : Path (⟨p₀, hm₀⟩ : above b) ⟨_, hm₁⟩ :=
    { toFun := fun s => ⟨c s, hc s⟩
      continuous_toFun := (hcont hγ).subtype_mk _
      source' := Subtype.ext (hstart hγ)
      target' := Subtype.ext (hend hγ) }
  let C' : Path (⟨p₀, hm₀⟩ : above b) ⟨_, hm₁⟩ :=
    { toFun := fun s => ⟨c' s, hc' s⟩
      continuous_toFun := (hcont hγ').subtype_mk _
      source' := Subtype.ext (hstart hγ')
      target' := Subtype.ext (hend hγ') }
  have e : γ = C.map Φ.continuous := Path.ext (funext fun s => Subtype.ext (hγ s))
  have e' : γ' = C'.map Φ.continuous := Path.ext (funext fun s => Subtype.ext (hγ' s))
  rw [e, e']
  exact Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic C C').map Φ)

/-- The base point of `Ω̄` is the point of the viewer. -/
theorem eq_viewpoint (p : Q.stabilised.Point) :
    (p : Q.stabilised.space.W) = place Q Q.viewpoint := by
  refine Q.point_eq p (p.2.resolve_left fun h => ?_)
  have hp : (p : Q.stabilised.space.W) ∈ (𝓡∂ (2 + 1)).boundary Q.stabilised.space.W := by
    refine Q.stabilised.space.range_union.subset ?_
    rcases h with ⟨m, -, h⟩ | ⟨m, -, h⟩
    exacts [.inl ⟨m, h⟩, .inr ⟨m, h⟩]
  obtain ⟨y, hy⟩ := Q.ofSphere.surjective (p : Q.stabilised.space.W)
  rw [← hy, ← ModelWithCorners.compl_interior] at hp
  exact hp (MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
    (Q.ofSphere.mdifferentiable (by simp) y)
    (Q.ofSphere.mfderivToContinuousLinearEquiv (by simp) y).surjective
    BoundarylessManifold.isInteriorPoint)

/-- **The tracks of the coupons on the link** are the same in all drawings. -/
theorem linkTrack_unique (D D' : Q.Drawing φ) : D.linkTrack = D'.linkTrack := funext fun i => by
  have hi : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨a, -, θ, -, hb⟩ := DiagramPicture.exists_drawnBox_eq D.toClosedBraidDiagram (.inr i) hi hi
  set b := FieldTheoryResults.SurgeryHQFT.spacePoint D.slots a θ with hab
  have hb' (z : ℝ) := (drawnBox_unique D'.toClosedBraidDiagram D.toClosedBraidDiagram (.inr i) hi hi
    z).trans (hb z)
  have hb₀ : b 2 = 0 := by simp [hab, FieldTheoryResults.SurgeryHQFT.spacePoint_apply_two]
  have hcopy : (Q.stabilised.graph.copy (.inr (Q.coupon (.inr i))) : Q.stabilised.space.W) =
      place Q (DiagramPicture.lifted b 1) := by
    rw [← hb]
    exact D.coupon_eq (.inr i) (1 / 2, 1 / 2, 1) ⟨hi, hi, by norm_num⟩
  have key : ∀ (t t' : (p : Q.stabilised.Point) × Q.stabilised.Track p (.inr (Q.coupon (.inr i)))),
      (∃ γ : Path t.1.1 _, t.2 = .mk γ ∧ ∀ s, ∃ p ∈ above b, γ s = place Q p) →
      (∃ γ : Path t'.1.1 _, t'.2 = .mk γ ∧ ∀ s, ∃ p ∈ above b, γ s = place Q p) → t = t' := by
    rintro ⟨p, _⟩ ⟨p', _⟩ ⟨γ, h, H⟩ ⟨γ', h', H'⟩
    obtain rfl : p = p' := Subtype.ext (Subtype.ext ((eq_viewpoint p).trans (eq_viewpoint p').symm))
    exact Sigma.ext rfl (heq_of_eq (h.trans ((mk_eq_of_above hb₀
      ⟨_, eq_viewpoint p, Q.viewpoint_high⟩ hcopy H H').trans h'.symm)))
  refine key _ _ ?_ ?_
  · obtain ⟨γ, hγ, H⟩ := D.linkTrack_eq i
    refine ⟨γ, hγ, fun s => ?_⟩
    obtain ⟨p, hp, h | ⟨z, hz, rfl⟩⟩ := H s
    exacts [⟨p, .inl h, hp⟩, ⟨_, .inr ⟨z, hz, (hb z).symm⟩, hp⟩]
  · obtain ⟨γ, hγ, H⟩ := D'.linkTrack_eq i
    refine ⟨γ, hγ, fun s => ?_⟩
    obtain ⟨p, hp, h | ⟨z, hz, rfl⟩⟩ := H s
    exacts [⟨p, .inl h, hp⟩, ⟨_, .inr ⟨z, hz, (hb' z).symm⟩, hp⟩]

end Supplements.GraphHQFT

end
