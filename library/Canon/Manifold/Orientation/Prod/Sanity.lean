/-
Tests for the product orientation of a product of two oriented manifolds.
-/
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.Orientation.Circle
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Tests for `Manifold.Orientation.prod`

The product of constant orientations of model spaces, the plane `ℝ × ℝ` as an example, positive
bases of the factors, the rules for reversal, the torus `S¹ × S¹` covered by the plane, products
of orientation-preserving maps, orientability of products, the sign `(-1) ^ (dim M * dim N)`
under exchange of the factors, and associativity.
-/

namespace Manifold

namespace Orientation

open scoped Manifold Topology
open Module

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)

/-- Value. For constant orientations of two model spaces, the product orientation of `H × G` is
at every point the product of the two orientations of the model vector spaces. -/
theorem prod_ofModel_toFun (oE : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (oF : _root_.Orientation ℝ F (Fin (finrank ℝ F))) (p : H × G) :
    ((ofModel I oE).prod (ofModel J oF)).toFun p = _root_.Orientation.prod oE oF :=
  rfl

/-- Example. Orient the line `ℝ` so that `1` is positive. The product orientation of the plane
`ℝ × ℝ` is at every point the one in which the basis `(1, 0)`, `(0, 1)` is positive. -/
theorem prod_ofModel_real_toFun (p : ℝ × ℝ) :
    ((ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation).prod
      (ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex
          (finCongr (finrank_self ℝ).symm)).orientation)).toFun p =
      ((Basis.finTwoProd ℝ).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation :=
  _root_.Orientation.prod_singleton_orientation

/-- Non-example. The product orientation of the plane is nowhere the orientation in which the
basis `(0, 1)`, `(1, 0)` is positive. -/
theorem prod_ofModel_real_toFun_ne (p : ℝ × ℝ) :
    ((ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation).prod
      (ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex
          (finCongr (finrank_self ℝ).symm)).orientation)).toFun p ≠
      (((Basis.finTwoProd ℝ).reindex (Equiv.swap 0 1)).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation := by
  intro h
  rw [prod_ofModel_real_toFun] at h
  have h' : ((Basis.finTwoProd ℝ).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation =
      (((Basis.finTwoProd ℝ).reindex (Equiv.swap 0 1)).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation := h
  rw [Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.det_apply,
    Matrix.det_fin_two] at h'
  simp [Basis.toMatrix_apply, Basis.coe_finTwoProd_repr] at h'
  linarith

end Model

section Bases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- Property. If `b` is a positive basis of the tangent space of `M` at `x` and `c` is a positive
basis of the tangent space of `N` at `y`, then `b` followed by `c` is a positive basis of the
tangent space of `M × N` at `(x, y)`. -/
theorem prod_toFun_of_bases (o : Orientation I M) (o' : Orientation J N) (p : M × N)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1))
    (c : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J p.2))
    (hb : b.orientation = o.toFun p.1) (hc : c.orientation = o'.toFun p.2) :
    (o.prod o').toFun p =
      (((b : Basis (Fin (finrank ℝ E)) ℝ E).prod (c : Basis (Fin (finrank ℝ F)) ℝ F)).reindex
        (_root_.Orientation.finSumFinrankEquiv ℝ E F)).orientation := by
  rw [prod_toFun, ← hb, ← hc]
  exact _root_.Orientation.prod_basis_orientation (R := ℝ) (E := E) (F := F) b c

end Bases

section Reversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- Property. Reversing the first factor reverses the product orientation. -/
theorem reverse_prod (o : Orientation I M) (o' : Orientation J N) :
    (-o).prod o' = -(o.prod o') :=
  neg_prod o o'

/-- Property. Reversing the second factor reverses the product orientation. -/
theorem prod_reverse (o : Orientation I M) (o' : Orientation J N) :
    o.prod (-o') = -(o.prod o') :=
  prod_neg o o'

/-- Property. Reversing both factors does not change the product orientation. -/
theorem reverse_prod_reverse (o : Orientation I M) (o' : Orientation J N) :
    (-o).prod (-o') = o.prod o' :=
  neg_prod_neg o o'

/-- Non-example. On a non-empty product, the product with the first factor reversed is not the
product orientation. -/
theorem reverse_prod_ne [Nonempty M] [Nonempty N] (o : Orientation I M) (o' : Orientation J N) :
    (-o).prod o' ≠ o.prod o' := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨y⟩ := ‹Nonempty N›
  have h1 : ((-o).prod o').toFun (x, y) = (o.prod o').toFun (x, y) := by rw [h]
  rw [neg_prod, neg_toFun] at h1
  exact Module.Ray.ne_neg_self _ h1.symm

end Reversal

section Torus

/-- Example. The torus `S¹ × S¹`, both circles oriented counterclockwise, with the product
orientation: the covering `(s, t) ↦ (exp (i s), exp (i t))` preserves orientation from the plane
oriented so that the basis `(1, 0)`, `(0, 1)` is positive. So the velocities of the two
coordinate circles, in this order, form a positive basis at every point of the torus. -/
theorem prod_circle_preserves_cover (L : Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ))
    (hL : ∀ q, L.toFun q = ((Basis.finTwoProd ℝ).reindex
      (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation) :
    L.Preserves (Surface.circleOrientation.prod Surface.circleOrientation)
      (Prod.map Circle.exp Circle.exp) := by
  have hexp : (ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves Surface.circleOrientation
      Circle.exp := fun s =>
    preservesAt_circleExp_of_pos rfl (Surface.circleFrame (Circle.exp s)) rfl
      ((Surface.circleFrame_apply _ 0).trans (Surface.circleTangent_exp s)) one_pos
  have h : L = (ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation).prod
      (ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) :=
    Orientation.ext fun q => (hL q).trans (prod_ofModel_real_toFun q).symm
  rw [h]
  exact hexp.prodMap hexp (fun s => mdifferentiableAt_circleExp s)
    (fun s => mdifferentiableAt_circleExp s)

/-- Non-example. With the first circle oriented clockwise, the covering of the torus by the
plane, oriented so that `(1, 0)`, `(0, 1)` is positive, does not preserve orientation. -/
theorem neg_prod_circle_not_preserves_cover (L : Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ))
    (hL : ∀ q, L.toFun q = ((Basis.finTwoProd ℝ).reindex
      (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation) :
    ¬ L.Preserves ((-Surface.circleOrientation).prod Surface.circleOrientation)
      (Prod.map Circle.exp Circle.exp) := by
  intro h
  obtain ⟨A, hA, hAo⟩ := h (0, 0)
  obtain ⟨B, hB, hBo⟩ := prod_circle_preserves_cover L hL (0, 0)
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  rw [hAo, reverse_prod, neg_toFun] at hBo
  exact Module.Ray.ne_neg_self _ hBo.symm

end Torus

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']

/-- Property. A product of differentiable orientation-preserving maps preserves the product
orientations. -/
theorem preserves_prodMap {o₁ : Orientation I M} {o₁' : Orientation I' M'}
    {o₂ : Orientation J N} {o₂' : Orientation J' N'} {f : M → M'} {g : N → N'}
    (hf : o₁.Preserves o₁' f) (hg : o₂.Preserves o₂' g)
    (hfd : MDifferentiable I I' f) (hg' : MDifferentiable J J' g) :
    (o₁.prod o₂).Preserves (o₁'.prod o₂') (Prod.map f g) :=
  hf.prodMap hg hfd hg'

/-- Property. A product of a differentiable orientation-reversing map with a differentiable
orientation-preserving map reverses the product orientations. -/
theorem reverses_prodMap {o₁ : Orientation I M} {o₁' : Orientation I' M'}
    {o₂ : Orientation J N} {o₂' : Orientation J' N'} {f : M → M'} {g : N → N'}
    (hf : o₁.Reverses o₁' f) (hg : o₂.Preserves o₂' g)
    (hfd : MDifferentiable I I' f) (hg' : MDifferentiable J J' g) :
    (o₁.prod o₂).Reverses (o₁'.prod o₂') (Prod.map f g) := by
  unfold Reverses at hf ⊢
  rw [← neg_prod]
  exact hf.prodMap hg hfd hg'

/-- Property. A product of orientable manifolds is orientable. -/
theorem isOrientable_prod (hM : IsOrientableB I M) (hN : IsOrientableB J N) :
    IsOrientableB (I.prod J) (M × N) := by
  obtain ⟨o⟩ := hM
  obtain ⟨o'⟩ := hN
  exact ⟨o.prod o'⟩

end Maps

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold K 1 P]

/-- Property. When `dim M * dim N` is even, the exchange of factors `M × N → N × M` preserves
the product orientations. -/
theorem swap_preserves_of_even (o : Orientation I M) (o' : Orientation J N)
    (h : Even (finrank ℝ E * finrank ℝ F)) :
    (o.prod o').Preserves (o'.prod o) Prod.swap :=
  preserves_prod_swap_of_even o o' h

/-- Property. When `dim M * dim N` is odd, the exchange of factors `M × N → N × M` reverses the
product orientations. -/
theorem swap_reverses_of_odd (o : Orientation I M) (o' : Orientation J N)
    (h : Odd (finrank ℝ E * finrank ℝ F)) :
    (o.prod o').Reverses (o'.prod o) Prod.swap :=
  reverses_prod_swap_of_odd o o' h

/-- Example. For constant orientations `a` and `b` of the line, the exchange of coordinates
`(x, y) ↦ (y, x)` of the plane reverses the product orientations. -/
theorem swap_reverses_real (a b : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ((ofModel 𝓘(ℝ, ℝ) a).prod (ofModel 𝓘(ℝ, ℝ) b)).Reverses
      ((ofModel 𝓘(ℝ, ℝ) b).prod (ofModel 𝓘(ℝ, ℝ) a)) Prod.swap :=
  reverses_prod_swap_of_odd _ _ (by rw [finrank_self]; exact odd_one)

/-- Non-example. For constant orientations `a` and `b` of the line, the exchange of coordinates
of the plane does not preserve the product orientations. -/
theorem swap_not_preserves_real (a b : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ¬ ((ofModel 𝓘(ℝ, ℝ) a).prod (ofModel 𝓘(ℝ, ℝ) b)).Preserves
      ((ofModel 𝓘(ℝ, ℝ) b).prod (ofModel 𝓘(ℝ, ℝ) a)) Prod.swap := by
  intro h
  obtain ⟨A, hA, hAo⟩ := h (0, 0)
  obtain ⟨B, hB, hBo⟩ := swap_reverses_real a b (0, 0)
  have hAB : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  subst hAB
  rw [hAo] at hBo
  exact Module.Ray.ne_neg_self _ hBo

/-- Example. For constant orientations `a` of the line and `b` of the plane, the exchange
`(x, (y, z)) ↦ ((y, z), x)` of the factors of `ℝ × (ℝ × ℝ)` preserves the product orientations:
the product `1 * 2` of the dimensions is even. -/
theorem swap_preserves_real_plane (a : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (b : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))) :
    ((ofModel 𝓘(ℝ, ℝ) a).prod (ofModel 𝓘(ℝ, ℝ × ℝ) b)).Preserves
      ((ofModel 𝓘(ℝ, ℝ × ℝ) b).prod (ofModel 𝓘(ℝ, ℝ) a)) Prod.swap :=
  preserves_prod_swap_of_even _ _ (by simp)

/-- Property. The product orientation is associative: the reassociation
`(M × N) × P → M × (N × P)` preserves the iterated product orientations. -/
theorem prodAssoc_preserves (o : Orientation I M) (o' : Orientation J N) (o'' : Orientation K P) :
    ((o.prod o').prod o'').Preserves (o.prod (o'.prod o'')) (Equiv.prodAssoc M N P) :=
  preserves_prodAssoc o o' o''

end Exchange

end Orientation

end Manifold
