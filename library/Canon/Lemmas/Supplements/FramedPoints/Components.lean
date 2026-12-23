import Canon.Bordism.Higher.SignedPoint
import Canon.Lemmas.Bordism.Higher.LinearAction
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.Supplements.FramedPoints.Shrink

/-!
# Path components of framed objects of the bordism categories

A framed object is joined by a path to the unit boxes placed over its points at any place of its
box.  A unit box placed over a point of `ℝ^r` with a constant framing is joined to the `+` point or
to the `-` point, depending on the sign of the determinant.

## Main definitions and results

* `Supplements.FramedPoints.unitBox`: the unit box placed over a point, as an object.
* `Supplements.FramedPoints.π₀_mk_unitBox`: its path component.
* `Supplements.FramedPoints.exists_unitBoxes`: every framed object is joined by a path to unit
  boxes.
-/

open CategoryTheory Opposite Simplicial Bundle Matrix Filter Topology HigherCat
open scoped ContDiff

noncomputable section

namespace Supplements.FramedPoints

open HigherBord

variable {r n l : ℕ} [NeZero n]

/-- A framed family of objects, as a tuple with one entry. -/
def object (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    r n n (fun _ => 0) l) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))).obj (op ⦋l⦌) :=
  ⟨(σ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The path of `exists_edge` as an equality of path components. -/
theorem π₀_mk_object (τ : PBordSimplex r n n (fun _ => 0) 0)
    (G : C(τ.M, GeneralLinearGroup (Fin n) ℝ)) {c : Fin n → ℝ}
    (hc : (c, ExtSimplex.vertex 0) ∈ boxFamily τ.I)
    {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌}
    (hI : q.1.1 = fun _ => IntSimplex.unitFamily 0 0)
    (hG : q.1.2 = fun _ => ⋃ x : {x : τ.M // (x : Total r n 0).2.1 = c},
      strand (extendZero r (x.1 : Total r n 0).1) (G x.1)) :
    SSet.π₀.mk (object (framed τ G)) = SSet.π₀.mk q := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_edge τ G hc
  refine SSet.π₀.sound (SSet.Edge.mk (object ρ) ?_ ?_)
  · exact Subtype.ext (Prod.ext h1 (funext fun _ => h2))
  · exact Subtype.ext (Prod.ext (h3.trans hI.symm) ((funext fun _ => h4).trans hG.symm))

/-- A curve in `ℝ^r` with a family of matrices gives a framed object whose points over the places
`(u, …, u)` run through the curve. -/
theorem exists_curve {c : ℝ → Fin r → ℝ} (hc : ContDiff ℝ ∞ c)
    (γ : C(ℝ, GeneralLinearGroup (Fin n) ℝ)) :
    ∃ (τ : PBordSimplex r n n (fun _ => 0) 0) (G : C(τ.M, GeneralLinearGroup (Fin n) ℝ)),
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, ((fun _ => u, ExtSimplex.vertex 0) ∈ boxFamily τ.I) ∧
        ⋃ x : {x : τ.M // (x : Total r n 0).2.1 = fun _ => u},
          strand (extendZero r (x.1 : Total r n 0).1) (G x.1) =
            strand (extendZero r (c u)) (γ u) := by
  obtain ⟨τ, hI, hM⟩ := PBordSimplex.exists_graph (r := r) (k := fun _ : Fin n => 0)
    (fun _ => IntSimplex.unitFamily 0 0) (c := fun t => c (t 0)) (hc.comp (contDiff_apply ℝ ℝ 0))
  refine ⟨τ, γ.comp ⟨fun x => x.1.2.1 0, (continuous_apply 0).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))⟩, fun u hu =>
      ⟨fun i => hI ▸ hu, ?_⟩⟩
  have : Nonempty {x : τ.M // (x : Total r n 0).2.1 = fun _ => u} :=
    ⟨⟨⟨(c u, fun _ => u, ExtSimplex.vertex 0), hM ▸ ⟨rfl, fun i => hu⟩⟩, rfl⟩⟩
  refine (Set.iUnion_congr fun x => ?_).trans (Set.iUnion_const _)
  obtain ⟨⟨x, hx⟩, hxu⟩ := x
  have h0 : x.2.1 0 = u := congrFun hxu 0
  have h1 : x.1 = c (x.2.1 0) := (hM.subset hx).1
  show strand (extendZero r x.1) (γ (x.2.1 0)) = _
  rw [h1, h0]

/-- The unit box placed over a point, framed by a matrix, is a framed object. -/
theorem exists_strand (v : Fin r → ℝ) (g : GeneralLinearGroup (Fin n) ℝ) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n
      (fun _ => 0) 0, σ.I = (fun _ => IntSimplex.unitFamily 0 0) ∧
        σ.graphInf = strand (extendZero r v) g := by
  obtain ⟨τ, G, h⟩ := exists_curve (c := fun _ => v) contDiff_const (.const ℝ g)
  obtain ⟨hc, h⟩ := h (1 / 2) (by norm_num)
  obtain ⟨ρ, -, -, h3, h4⟩ := exists_edge τ G hc
  exact ⟨ρ.spatial fun _ => 1, h3, (ρ.graphInf_spatial _).trans (h4.trans h)⟩

/-- The unit box placed over the point `v`, framed by the matrix `g`. -/
def unitBox (v : Fin r → ℝ) (g : GeneralLinearGroup (Fin n) ℝ) :
    (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ :=
  ⟨(fun _ => IntSimplex.unitFamily 0 0, fun _ => strand (extendZero r v) g),
    ⟨r, fun _ => exists_strand v g⟩, Subsingleton.pairwise⟩

/-- Unit boxes that move along a curve, with a moving frame, are joined by a path. -/
theorem π₀_mk_unitBox_eq {c : ℝ → Fin r → ℝ} (hc : ContDiff ℝ ∞ c)
    (γ : C(ℝ, GeneralLinearGroup (Fin n) ℝ)) {u u' : ℝ} (hu : u ∈ Set.Ioo 0 1)
    (hu' : u' ∈ Set.Ioo 0 1) :
    SSet.π₀.mk (unitBox (c u) (γ u)) = SSet.π₀.mk (unitBox (c u') (γ u')) := by
  obtain ⟨τ, G, h⟩ := exists_curve hc γ
  exact (π₀_mk_object τ G (h u hu).1 rfl (funext fun _ => (h u hu).2.symm)).symm.trans
    (π₀_mk_object τ G (h u' hu').1 rfl (funext fun _ => (h u' hu').2.symm))

/-- The point of a sign is a unit box. -/
theorem unitBox_zero (r : ℕ) (ε : ℤˣ) :
    unitBox (0 : Fin r → ℝ) (firstSignMatrix n ε) = PBordFrGamma.signedPoint n ε := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => Set.ext fun z => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine Iff.trans ?_ (PBordFrGamma.mem_reframe_point_graph n (firstSignMatrix n ε) z).symm
  have h : extendZero r 0 = 0 := funext fun i => by simp [extendZero]
  show z ∈ strand (extendZero r 0) _ ↔ _
  rw [h]
  exact Iff.rfl

/-- The matrix of a sign has the sign as its determinant. -/
theorem det_firstSignMatrix (ε : ℤˣ) :
    (firstSignMatrix n ε : Matrix (Fin n) (Fin n) ℝ).det = ((ε : ℤ) : ℝ) :=
  Matrix.det_diagonal.trans (by simp)

/-- **A framed unit box is joined to the point of the sign of its frame.** -/
theorem π₀_mk_unitBox (v : Fin r → ℝ) {g : GeneralLinearGroup (Fin n) ℝ} {ε : ℤˣ}
    (h : 0 < ((ε : ℤ) : ℝ) * (g : Matrix (Fin n) (Fin n) ℝ).det) :
    SSet.π₀.mk (unitBox v g) = SSet.π₀.mk (PBordFrGamma.signedPoint n ε) := by
  let D := firstSignMatrix n ε
  have hD : D * D = 1 := Units.ext (diagonal_sign_mul_self n ε)
  let p := (isPathConnected_detPos.joinedIn (1 : Matrix (Fin n) (Fin n) ℝ)
    (by simp [DetPos]) (D * g : GeneralLinearGroup (Fin n) ℝ)
    (by simpa [DetPos, D, det_firstSignMatrix] using h))
  have hp : ∀ u : ℝ, IsUnit (p.somePath.extend u) := fun u =>
    (Matrix.isUnit_iff_isUnit_det _).2 (p.somePath_mem _).ne'.isUnit
  let γ : C(ℝ, GeneralLinearGroup (Fin n) ℝ) := ⟨fun u => D * (hp (2 * u - 1 / 2)).unit,
    continuous_const.mul ((continuous_unit p.somePath.continuous_extend hp).comp (by fun_prop))⟩
  have h1 := π₀_mk_unitBox_eq (c := fun u => (2 * u - 1 / 2) • v) (by fun_prop) γ
    (u := 3 / 4) (u' := 1 / 4) (by norm_num) (by norm_num)
  have h2 : γ (3 / 4) = g := by
    have h : (hp (2 * (3 / 4) - 1 / 2)).unit = D * g := Units.ext (by norm_num)
    show D * _ = g
    rw [h, ← mul_assoc, hD, one_mul]
  have h3 : γ (1 / 4) = D := by
    have h : (hp (2 * (1 / 4) - 1 / 2)).unit = 1 := Units.ext (by norm_num)
    show D * _ = D
    rw [h, mul_one]
  rw [h2, h3] at h1
  rw [← unitBox_zero r]
  norm_num at h1
  exact h1

/-- Every framed bordism with one interval in each direction is joined by a path to a disjoint union
of framed unit boxes. -/
theorem exists_unitBoxes
    (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) :
    ∃ (r : ℕ) (ι : Type) (_ : Fintype ι) (v : ι → Fin r → ℝ)
      (a : ι → GeneralLinearGroup (Fin n) ℝ)
      (q' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌),
      Function.Injective v ∧ (q'.1.1 = fun _ => IntSimplex.unitFamily 0 0) ∧
        (q'.1.2 = fun _ => ⋃ i, strand (extendZero r (v i)) (a i)) ∧
          SSet.π₀.mk q = SSet.π₀.mk q' := by
  obtain ⟨⟨r, hq⟩, -⟩ := q.2
  obtain ⟨σ, hI, hG⟩ := hq 0
  obtain ⟨G, hG'⟩ := exists_framed σ
  have hσ : q = object (framed σ.toPBordSimplex G) := by
    refine Subtype.ext (Prod.ext hI.symm (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact hG.symm.trans hG'.symm
  let c : Fin n → ℝ := fun i =>
    ((σ.I i).a 0 (ExtSimplex.vertex 0) + (σ.I i).b 0 (ExtSimplex.vertex 0)) / 2
  have hc : (c, ExtSimplex.vertex 0) ∈ boxFamily σ.I := fun i =>
    ⟨left_lt_add_div_two.2 ((σ.I i).lt 0 _), add_div_two_lt_right.2 ((σ.I i).lt 0 _)⟩
  obtain ⟨ρ, -, -, hρI, hρG⟩ := exists_edge σ.toPBordSimplex G hc
  have : Finite {x | x ∈ σ.M ∧ x.2.1 = c} := (finite_fibre σ.toPBordSimplex hc).to_subtype
  have : Finite {x : σ.M // (x : Total r n 0).2.1 = c} := .of_injective
    (fun x => (⟨x.1.1, x.1.2, x.2⟩ : {x | x ∈ σ.M ∧ x.2.1 = c})) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
  refine ⟨r, {x : σ.M // (x : Total r n 0).2.1 = c}, .ofFinite _,
    fun x => (x.1 : Total r n 0).1, fun x => G x.1,
    object (ρ.spatial fun _ => 1), fun x y h => ?_, hρI,
    funext fun _ => (ρ.graphInf_spatial _).trans hρG, hσ ▸ π₀_mk_object σ.toPBordSimplex G hc hρI
      (funext fun _ => (ρ.graphInf_spatial _).trans hρG)⟩
  exact Subtype.ext (Subtype.ext (Prod.ext h (Prod.ext (x.2.trans y.2.symm)
    (Subsingleton.elim _ _))))

end Supplements.FramedPoints
