import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.Skein.GraphScalarEvaluation

/-!
# The element of the fundamental group of a curve

Given a path from the base point to every point of a space, a curve gives the element of the
fundamental group of the loop that runs along the chosen path to its beginning, along the curve,
and back along the chosen path to its end, the left factor of a product being traversed first.
This is multiplicative for concatenation, so along a curve it has a potential: the element of the
initial segment up to a parameter.

## Main results

* `Skein.SLnWeb.curveClass_square`: the square lemma.
* `Skein.SLnWeb.potential_mul_curveClass_comp`: a reparametrised piece of a curve is the quotient
  of two values of the potential.
-/

universe u

open unitInterval

noncomputable section

namespace Skein.SLnWeb

open CharacterWeight (segment)

variable {X : Type u} [TopologicalSpace X] {x₀ : X}
  (c : ∀ x : X, Path.Homotopic.Quotient x₀ x)

/-- The element of the fundamental group of a class of paths from `a` to `b`, for the chosen paths
`c`: first `c a`, then the path, then `c b` backwards. -/
def pathClass {a b : X} (q : Path.Homotopic.Quotient a b) : FundamentalGroup.Concat X x₀ :=
  MulOpposite.op (FundamentalGroup.fromPath (((c a).trans q).trans (c b).symm))

/-- The element of a concatenation is the product of the elements, in the order of traversal. -/
theorem pathClass_trans {a b d : X} (q : Path.Homotopic.Quotient a b)
    (q' : Path.Homotopic.Quotient b d) :
    pathClass c (q.trans q') = pathClass c q * pathClass c q' := by
  refine MulOpposite.unop_injective ?_
  simp only [pathClass, MulOpposite.unop_mul, MulOpposite.unop_op]
  rw [FundamentalGroup.mul_def]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (c b).symm (c b),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The element of a constant path is `1`. -/
theorem pathClass_refl (a : X) : pathClass c (Path.Homotopic.Quotient.refl a) = 1 := by
  refine MulOpposite.unop_injective ?_
  simp only [pathClass, MulOpposite.unop_op, MulOpposite.unop_one]
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  rfl

/-- A loop at the base point gives its element conjugated by the chosen loop at the base point. -/
theorem pathClass_mk (p : Path x₀ x₀) :
    pathClass c (Path.Homotopic.Quotient.mk p) =
      MulOpposite.op (FundamentalGroup.fromPath (c x₀)) * FundamentalGroup.Concat.mk p *
        (MulOpposite.op (FundamentalGroup.fromPath (c x₀)))⁻¹ := by
  refine MulOpposite.unop_injective ?_
  simp only [pathClass, FundamentalGroup.Concat.mk, MulOpposite.unop_mul, MulOpposite.unop_op,
    MulOpposite.unop_inv, FundamentalGroup.mul_def, FundamentalGroup.inv_def]

/-- The element of a curve: the element of its class of paths from its beginning to its end. -/
def curveClass (q : C(I, X)) : FundamentalGroup.Concat X x₀ :=
  pathClass c (Path.Homotopic.Quotient.mk (⟨q, rfl, rfl⟩ : Path (q 0) (q 1)))

/-- The element of the curve of a path is the element of the class of the path. -/
theorem curveClass_of_path {a b : X} (p : Path a b) :
    curveClass c p.toContinuousMap = pathClass c (Path.Homotopic.Quotient.mk p) := by
  obtain ⟨f, rfl, rfl⟩ := p
  rfl

/-- The element of a constant curve is `1`. -/
theorem curveClass_const (x : X) : curveClass c (ContinuousMap.const I x) = 1 :=
  (curveClass_of_path c (Path.refl x)).trans (pathClass_refl c x)

/-- The elements of the images of two consecutive paths in the unit interval multiply to the
element of the image of any path between the same outer ends. -/
theorem curveClass_comp_mul (Γ : C(I, X)) {a b d : I} (p : Path a b) (p' : Path b d)
    (p'' : Path a d) :
    curveClass c (Γ.comp p.toContinuousMap) * curveClass c (Γ.comp p'.toContinuousMap) =
      curveClass c (Γ.comp p''.toContinuousMap) := by
  have h := Path.Homotopic.map (homotopic_of_unitInterval (p.trans p') p'') Γ
  rw [← Path.Homotopic.Quotient.eq, Path.map_trans, Path.Homotopic.Quotient.mk_trans] at h
  have h' := congrArg (pathClass c) h
  rw [pathClass_trans] at h'
  exact ((congrArg₂ (· * ·) (curveClass_of_path c (p.map Γ.continuous))
    (curveClass_of_path c (p'.map Γ.continuous))).trans h').trans
      (curveClass_of_path c (p''.map Γ.continuous)).symm

/-- **The square lemma**: for a map of the square, the element of the bottom side times that of
the right side is the element of the left side times that of the top side. -/
theorem curveClass_square (S : C(I × I, X)) :
    curveClass c (S.comp (.prodMk (.const I 0) (.id I))) *
        curveClass c (S.comp (.prodMk (.id I) (.const I 1))) =
      curveClass c (S.comp (.prodMk (.id I) (.const I 0))) *
        curveClass c (S.comp (.prodMk (.const I 1) (.id I))) := by
  let idP : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let P₁ : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod idP
  let P₂ : Path ((0, 1) : I × I) (1, 1) := idP.prod (Path.refl 1)
  let P₃ : Path ((0, 0) : I × I) (1, 0) := idP.prod (Path.refl 0)
  let P₄ : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod idP
  have h : (P₁.trans P₂).Homotopic (P₃.trans P₄) :=
    homotopic_of_fst_snd _ _ (homotopic_of_unitInterval _ _) (homotopic_of_unitInterval _ _)
  have h' := Path.Homotopic.map h S
  rw [← Path.Homotopic.Quotient.eq, Path.map_trans, Path.map_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
  have h'' := congrArg (pathClass c) h'
  rw [pathClass_trans, pathClass_trans] at h''
  exact ((congrArg₂ (· * ·) (curveClass_of_path c (P₁.map S.continuous))
    (curveClass_of_path c (P₂.map S.continuous))).trans h'').trans
      (congrArg₂ (· * ·) (curveClass_of_path c (P₃.map S.continuous))
        (curveClass_of_path c (P₄.map S.continuous))).symm

/-- The element of the part of a curve from its beginning to the parameter `s`. -/
def potential (Γ : C(I, X)) (s : I) : FundamentalGroup.Concat X x₀ :=
  curveClass c (Γ.comp (segment s).toContinuousMap)

/-- The potential of a curve at the parameter `0` is `1`. -/
theorem potential_zero (Γ : C(I, X)) : potential c Γ 0 = 1 := by
  have h : Γ.comp (segment 0).toContinuousMap = ContinuousMap.const I (Γ 0) :=
    ContinuousMap.ext fun t ↦ congrArg Γ (Subtype.ext (zero_mul _))
  unfold potential
  rw [h, curveClass_const]

/-- The potential of a curve at the parameter `1` is the element of the curve. -/
theorem potential_one (Γ : C(I, X)) : potential c Γ 1 = curveClass c Γ := by
  have h : Γ.comp (segment 1).toContinuousMap = Γ :=
    ContinuousMap.ext fun t ↦ congrArg Γ (Subtype.ext (one_mul _))
  unfold potential
  rw [h]

/-- The element of a curve run through a reparametrisation `r` is the quotient of the values of
the potential at the beginning and at the end of `r`. -/
theorem potential_mul_curveClass_comp (Γ : C(I, X)) (r : C(I, I)) :
    potential c Γ (r 0) * curveClass c (Γ.comp r) = potential c Γ (r 1) :=
  curveClass_comp_mul c Γ (segment (r 0)) (⟨r, rfl, rfl⟩ : Path (r 0) (r 1)) (segment (r 1))

/-- The element of a reparametrised piece of a curve. -/
theorem curveClass_comp (Γ : C(I, X)) (r : C(I, I)) :
    curveClass c (Γ.comp r) = (potential c Γ (r 0))⁻¹ * potential c Γ (r 1) :=
  eq_inv_mul_iff_mul_eq.2 (potential_mul_curveClass_comp c Γ r)

end Skein.SLnWeb
