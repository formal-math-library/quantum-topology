/-
Composition and union of the chains of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Orientations
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Laws
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Feeding

/-!
# Composition and union of the chains of surfaces

The composite and the disjoint union of the chains of two surfaces are the chains of the surface
glued from them and of their disjoint union.  If one of them varies in a family and the other does
not, the same holds up to a sign.
-/

open CategoryTheory Simplicial ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet TwistedSimplex

variable {L : Type u} {K : Type u} [CommRing K] {d e e' : ℤ} {α α' β β' γ γ' : OpenBoundary L}
  {n : ℕ}

namespace IsCompatible

variable {P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
    ((surfaceCategory L).hom γ γ')}
  {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
    TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
  (hR : IsCompatible P R)

include hR

theorem cross_toChain_vertex {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') 0 e'} {z : TwistedSimplex (det K d γ γ') 0 (e + e')}
    (h : R x y z) : P.cross K d x.toChain y.toChain = z.toChain := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', hz, ho⟩ := hR.2 h hr hr'
  rw [toChain_eq hr, toChain_eq hr', map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    OrientedPairing.cross_vertex_right _ _ _ (𝟙 _), op_id, CategoryTheory.Functor.map_id,
    toChain_eq hz, ← ho, mul_comm]
  rfl

theorem cross_toChain_left {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') n e'} {z : TwistedSimplex (det K d γ γ') n (e + e')}
    (h : R (x.comap fun _ => 0) y z) :
    P.cross K d x.toChain y.toChain = (((e * n).negOnePow : ℤ) : K) • z.toChain := by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', hz, ho⟩ := hR.2 h (line_comap (fun _ => 0) hr) hr'
  rw [toChain_eq hr, toChain_eq hr', map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    OrientedPairing.cross_vertex _ _ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
    OrientedFamily.map_cls, toChain_eq hz, ← ho, mul_comm, OrientedFamily.degree_cls, smul_comm]
  by_cases he : e = d * x.1.degree
  · exact congrArg (fun k : ℤ => (((k * n).negOnePow : ℤ) : K) • _) he.symm
  · rw [eq_zero_of_ne hr he, zero_mul, zero_smul, zero_smul, smul_zero, smul_zero]

end IsCompatible

/-- The determinant line of a disc with `k` outgoing boundaries has degree `1 - k`. -/
theorem OpenClosedFamily.degree_of_simplyConnected (X : OpenClosedFamily α.1 β.1 n)
    [SimplyConnectedSpace X.carrier] : X.degree = 1 - β.1.numOpen :=
  (nonempty_detOrientation X.toOpen).elim fun o => (OrientedFamily.degree_cls ⟨X, o⟩).symm.trans
    (((surfaceSystem L).degree_cls ⟨X.toOpen, o⟩).trans X.toOpen.degree_of_simplyConnected)

theorem TwistedSimplex.ne_zero_of_line_eq {x : TwistedSimplex (det K d α β) n e} (hx : x.2 ≠ 0)
    {o : x.1.toOpen.DetOrientation} {r : K} (h : x.line = r • o.power K d) : r ≠ 0 := by
  rintro rfl
  exact hx (line_eq_zero_iff.1 (h.trans (zero_smul K _)))

/-- The product of sections that are not zero is not zero. -/
theorem IsCompatible.ne_zero [NoZeroDivisors K]
    {P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
      ((surfaceCategory L).hom γ γ')}
    {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
    (hR : IsCompatible P R)
    {x : TwistedSimplex (det K d α α') n e} {y : TwistedSimplex (det K d β β') n e'}
    {z : TwistedSimplex (det K d γ γ') n (e + e')} (h : R x y z) (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    z.2 ≠ 0 := fun h₀ => by
  obtain ⟨o, r, hr⟩ := x.exists_line_eq
  obtain ⟨o', r', hr'⟩ := y.exists_line_eq
  obtain ⟨o'', hz, -⟩ := hR.2 h hr hr'
  exact mul_ne_zero (TwistedSimplex.ne_zero_of_line_eq hx hr)
    (TwistedSimplex.ne_zero_of_line_eq hy hr') (eq_of_smul_power_eq
      (hz.symm.trans ((line_eq_zero_iff.2 h₀).trans (zero_smul K (o''.power K d)).symm)))

variable (K d) in
/-- Every family has a section that is not zero. -/
theorem TwistedSimplex.exists_ne_zero [Nontrivial K] (X : OpenClosedFamily α.1 β.1 n) :
    ∃ s : (detSystem K d α.1 β.1).obj (.op X.simplex) (d * X.degree), s ≠ 0 := by
  refine (nonempty_detOrientation X.toOpen).elim fun o =>
    ⟨(ofOriented ⟨X, o⟩).2, fun h => one_ne_zero (α := K) ?_⟩
  exact eq_of_smul_power_eq ((line_ofOriented (K := K) (d := d) ⟨X, o⟩).symm.trans
    ((line_eq_zero_iff.2 h).trans (zero_smul K (o.power K d)).symm))

/-- Sections over the same family are multiples of each other. -/
theorem TwistedSimplex.exists_surfaceChain_eq_smul {K : Type u} [Field K]
    {X : OpenClosedFamily α.1 β.1 n} {s : (detSystem K d α.1 β.1).obj (.op X.simplex) e}
    (hs : s ≠ 0) (t : (detSystem K d α.1 β.1).obj (.op X.simplex) e') :
    ∃ r : K, surfaceChain (⟨X, t⟩ : TwistedSimplex (det K d α β) n e') =
      r • surfaceChain (⟨X, s⟩ : TwistedSimplex (det K d α β) n e) := by
  refine (nonempty_detOrientation X.toOpen).elim fun o => ?_
  obtain ⟨a, ha⟩ := exists_eq_smul_power (line ⟨X, s⟩) o
  obtain ⟨b, hb⟩ := exists_eq_smul_power (line ⟨X, t⟩) o
  refine ⟨b * a⁻¹, ?_⟩
  rw [surfaceChain_eq_smul ⟨X, t⟩ hb, surfaceChain_eq_smul ⟨X, s⟩ ha, smul_smul, mul_assoc,
    inv_mul_cancel₀ (ne_zero_of_line_eq (x := ⟨X, s⟩) hs ha), mul_one]

theorem TwistedSimplex.IsStrip.toOpen {f : BoundaryIso α.1 β.1}
    {x : TwistedSimplex (det K d α β) n 0} (h : x.IsStrip f) : SurfaceFamily.IsStrip f x.1.toOpen :=
  h.1

theorem TwistedSimplex.IsStrip.ne_zero [Nontrivial K] {f : BoundaryIso α.1 β.1}
    {x : TwistedSimplex (det K d α β) n 0} (h : x.IsStrip f) : x.2 ≠ 0 := fun h' => by
  obtain ⟨-, k, y, z, w, -, h⟩ := h
  exact zero_ne_one ((congrArg (fun s : x.1.detSections K d 0 => s.1.1 _ _
    ((y.prod z).reindex finSumFinEquiv) w) h').symm.trans h)

variable (K d) in
/-- A family of strips that begins with the thinnest ones and ends with longer ones. -/
theorem exists_isLongStrip (α : OpenBoundary L) : ∃ x : TwistedSimplex (det K d α α) 1 0,
    (x.comap (Fin.succAbove 1)).IsStrip (.refl α.1) ∧
      (x.comap (Fin.succAbove 0)).1.toOpen.IsLongStrip := by
  obtain ⟨X, hX, hX'⟩ := SurfaceFamily.exists_isLongStrip α.2
  obtain ⟨s, hs⟩ := exists_isStrip_mk (K := K) (d := d)
    (X := X.toOpenClosed.comap (Fin.succAbove 1)) hX
  obtain ⟨t, rfl⟩ := (bijective_detSystem_map
    (ModuliSimplex.proj (Fin.succAbove 1) X.toOpenClosed) 0).2 s
  exact ⟨⟨X.toOpenClosed, t⟩, hs, hX'⟩

namespace SurfaceChains

/-- The chain of thinnest strips is that of all families of thinnest strips. -/
theorem surfaceChain_eq_strips {f : BoundaryIso α.1 β.1} {x : TwistedSimplex (det K d α β) 0 0}
    (h : x.IsStrip f) : surfaceChain x = strips K d f :=
  (equiv K d α β).injective (by rw [equiv_surfaceChain, equiv_strips, h.toChain_eq]; rfl)

/-- A family of thinnest strips over a simplex of positive dimension is degenerate. -/
theorem surfaceChain_eq_zero_of_isStrip {f : BoundaryIso α.1 β.1}
    {x : TwistedSimplex (det K d α β) (n + 1) 0} (h : x.IsStrip f) : surfaceChain x = 0 :=
  (equiv K d α β).injective (by
    rw [equiv_surfaceChain, h.toChain_eq, map_zero,
      ← (surfaceCategory L).map_strip (SimplexCategory.σ 0) f]
    exact chain_degenerate (SSet.σ_mem_degenerate _ _ _))

/-- The degree of a family with simply connected surfaces. -/
theorem surfaceChain_mem_of_simplyConnected (x : TwistedSimplex (det K d α β) n e)
    [SimplyConnectedSpace x.1.carrier] :
    surfaceChain x ∈ ofDegree (det K d α β) (n + d * (1 - β.1.numOpen)) := by
  by_cases h : x.2 = 0
  · obtain ⟨X, s⟩ := x
    obtain rfl : s = 0 := h
    rw [TwistedSimplex.surfaceChain_zero]
    exact zero_mem _
  · have he : e = d * (1 - β.1.numOpen) := by
      by_contra he
      exact h (Subtype.ext ((x.2 : x.1.detSections K d e).2 (by
        rwa [x.1.degree_of_simplyConnected])))
    exact Submodule.subset_span ⟨n, e, x, by rw [he], rfl⟩

/-- The boundary of a family over an interval is its end minus its start. -/
theorem boundary_surfaceChain_one {α β : OpenClosedBoundary L} {E : LocalSystem K α β}
    (x : TwistedSimplex E 1 e) : boundary E (surfaceChain x) =
      surfaceChain (x.comap (Fin.succAbove 0)) - surfaceChain (x.comap (Fin.succAbove 1)) := by
  rw [boundary_surfaceChain, faceSum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg]

/-- The composite of two surfaces is the surface glued from them. -/
theorem comp_surfaceChain {x : TwistedSimplex (det K d α β) 0 e}
    {y : TwistedSimplex (det K d β γ) 0 e'} {z : TwistedSimplex (det K d α γ) 0 (e' + e)}
    (h : y.IsComposite x z) :
    comp K d α β γ (surfaceChain y) (surfaceChain x) = surfaceChain z :=
  (equiv K d α γ).injective (by
    rw [equiv_comp, equiv_surfaceChain, equiv_surfaceChain, equiv_surfaceChain]
    exact (isCompatible_isComposite α β γ).cross_toChain_vertex h)

/-- The union of two surfaces. -/
theorem union_surfaceChain {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') 0 e'}
    {z : TwistedSimplex (det K d (α.union β) (α'.union β')) 0 (e + e')} (h : x.IsUnion y z) :
    union K d α α' β β' (surfaceChain x) (surfaceChain y) = surfaceChain z :=
  (equiv K d (α.union β) (α'.union β')).injective (by
    rw [equiv_union, equiv_surfaceChain, equiv_surfaceChain, equiv_surfaceChain]
    exact (isCompatible_isUnion α α' β β').cross_toChain_vertex h)

/-- The union of a surface with surfaces that vary in a family. -/
theorem union_surfaceChain_right {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') n e'}
    {z : TwistedSimplex (det K d (α.union β) (α'.union β')) n (e + e')}
    (h : (x.comap fun _ => 0).IsUnion y z) :
    union K d α α' β β' (surfaceChain x) (surfaceChain y) =
      (((e * n).negOnePow : ℤ) : K) • surfaceChain z :=
  (equiv K d (α.union β) (α'.union β')).injective (by
    rw [equiv_union, map_smul, equiv_surfaceChain, equiv_surfaceChain, equiv_surfaceChain]
    exact (isCompatible_isUnion α α' β β').cross_toChain_left h)

/-- The composite of a surface with earlier surfaces that vary in a family. -/
theorem comp_surfaceChain_right {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β γ) 0 e'} {z : TwistedSimplex (det K d α γ) n (e' + e)}
    (h : (y.comap fun _ => 0).IsComposite x z) :
    comp K d α β γ (surfaceChain y) (surfaceChain x) =
      (((e' * n).negOnePow : ℤ) : K) • surfaceChain z :=
  (equiv K d α γ).injective (by
    rw [equiv_comp, map_smul, equiv_surfaceChain, equiv_surfaceChain, equiv_surfaceChain]
    exact (isCompatible_isComposite α β γ).cross_toChain_left h)

/-- The composite of two families over intervals: their square is cut into two triangles. -/
theorem comp_surfaceChain_one_one {x : TwistedSimplex (det K d α β) 1 e}
    {y : TwistedSimplex (det K d β γ) 1 e'} {z z' : TwistedSimplex (det K d α γ) 2 (e' + e)}
    (h : (y.comap (Fin.predAbove 1)).IsComposite (x.comap (Fin.predAbove 0)) z)
    (h' : (y.comap (Fin.predAbove 0)).IsComposite (x.comap (Fin.predAbove 1)) z') :
    comp K d α β γ (surfaceChain y) (surfaceChain x) =
      ((e'.negOnePow : ℤ) : K) • (surfaceChain z - surfaceChain z') := by
  have h0 : pathVertex 1 {0} = Fin.predAbove (n := 2) 1 := by decide
  have h1 : pathVertex 1 {1} = Fin.predAbove (n := 2) 0 := by decide
  have hS : (Finset.range (1 + 1)).powersetCard 1 = {{0}, {1}} := by decide
  have hc0 : Finset.range (1 + 1) \ {0} = {1} := by decide
  have hc1 : Finset.range (1 + 1) \ {1} = {0} := by decide
  have s0 : EilenbergZilber.EZ.sgn 1 {0} = 1 := by decide
  have s1 : EilenbergZilber.EZ.sgn 1 {1} = -1 := by decide
  have H := (existsUnique_isProductMap_isComposite K d α β γ).choose_spec.1 y x
    (fun S => if S = {0} then z else z') (by
      rw [hS]
      intro S hS
      obtain rfl | rfl : S = {0} ∨ S = {1} := by simpa using hS
      · rw [if_pos rfl, hc0]
        exact (congrArg₂ (fun θ θ' => IsComposite (y.comap θ) (x.comap θ') z) h0 h1).mpr h
      · rw [if_neg (by decide), hc1]
        exact (congrArg₂ (fun θ θ' => IsComposite (y.comap θ) (x.comap θ') z') h1 h0).mpr h')
  rwa [hS, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), s0, s1, Int.cast_one,
    one_smul, Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg, Nat.cast_one,
    mul_one] at H

end SurfaceChains

end StatementNotions.OpenModuli
