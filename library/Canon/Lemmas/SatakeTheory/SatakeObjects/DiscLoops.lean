import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.SatakeTheory.SatakeObjects.DiscSubstitution
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Automorphisms of the disc on loops

The automorphisms `t ↦ a₁ t + a₂ t² + ⋯` of the disc, with `a₁` invertible, are the substitutions
`t ↦ t u(t)` for the invertible series `u`, so their jets are those of the multiplicative group. On
the slots of level `N` the general one is a matrix over the algebra of jets of order `2N`. The
substitution in a loop of level `N` moves its windows by the values of this matrix, and it keeps
the orbits of the arc group: it changes `tˡ` by the arc `l(u)`.

## Main definitions and results

* `SatakeTheory.AutDisc.DiscJets`, `SatakeTheory.AutDisc.discMatrix`, `SatakeTheory.AutDisc.discLoop`.
* `SatakeTheory.AutDisc.window_discLoop`, `SatakeTheory.AutDisc.discLoop_mem_arcOrbit`.
-/

noncomputable section

universe u

open PowerSeries LaurentSeries Matrix CategoryTheory AlgebraicGeometry LanglandsStatement WithConv
open scoped TensorProduct

namespace SatakeTheory.AutDisc

/-- The algebra of the jets of order `m` of the automorphisms `t ↦ a₁ t + a₂ t² + ⋯` of the disc,
with `a₁` invertible: the jets of the invertible series `a₁ + a₂ t + ⋯`. -/
abbrev DiscJets (k : Type u) [Field k] (m : ℕ) : Type u :=
  JetAlgebra k (LaurentPolynomial k) m

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Units

/-- The invertible series of an arc in the multiplicative group. -/
def arcUnit (h : ArcGroup k (LaurentPolynomial k) k) : k⟦X⟧ˣ where
  val := h.val.ofConv (LaurentPolynomial.T 1)
  inv := h.val.ofConv (LaurentPolynomial.T (-1))
  val_inv := by rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    map_one]
  inv_val := by rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
    map_one]

theorem arcUnit_zpow (h : ArcGroup k (LaurentPolynomial k) k) (m : ℤ) :
    ((arcUnit h ^ m : k⟦X⟧ˣ) : k⟦X⟧) = h.val.ofConv (LaurentPolynomial.T m) := by
  induction m with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add, map_mul]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add, map_mul]
    rfl

/-- Every invertible series comes from an arc. -/
theorem exists_arcUnit_eq (u : k⟦X⟧ˣ) :
    ∃ h : ArcGroup k (LaurentPolynomial k) k, arcUnit h = u := by
  let φ : LaurentPolynomial k →ₐ[k] k⟦X⟧ := AddMonoidAlgebra.lift k k⟦X⟧ ℤ
    ((Units.coeHom k⟦X⟧).comp (zpowersHom k⟦X⟧ˣ u))
  refine ⟨HopfAlgebra.Points.ofAlgHom k (LaurentPolynomial k) φ, Units.ext ?_⟩
  refine (AddMonoidAlgebra.lift_single (R := k) _ (1 : ℤ) (1 : k)).trans ?_
  simp

end Units

/-- The substitution `t ↦ t u(t)` in a loop. -/
def discLoop (u : k⟦X⟧ˣ) : LoopGroup k H k →* LoopGroup k H k :=
  HopfAlgebra.pointsMap k H (discAut u).toAlgHom

section Window

variable (ρ : MatrixRealisation k H) (N : ℕ)

/-- The matrix on the slots of the substitution of `t u(t)` for `t`, `u` the general invertible
series. -/
def discMatrix (j : Fin ρ.count) :
    Matrix (ρ.Slots j N) (ρ.Slots j N) (DiscJets k (2 * N)) :=
  Matrix.of fun p q => if p.down.1 = q.down.1 ∧ p.down.2 ≤ q.down.2 then
    JetAlgebra.coordinate (LaurentPolynomial.T ((p.down.2 : ℤ) - N)) (q.down.2.1 - p.down.2.1)
  else 0

theorem discMatrix_rightInverse (j : Fin ρ.count) : ∃ D, discMatrix ρ N j * D = 1 := by
  have htri : (discMatrix ρ N j).BlockTriangular fun p => p.down.2 := fun p q hpq =>
    if_neg fun h => absurd h.2 (not_le.2 hpq)
  refine ⟨(discMatrix ρ N j)⁻¹, Matrix.mul_nonsing_inv _ ?_⟩
  rw [htri.det_fintype]
  refine IsUnit.prod_univ_iff.2 fun s => ?_
  have hs : 0 < 2 * N := s.pos
  let c : DiscJets k (2 * N) := JetAlgebra.coordinate (LaurentPolynomial.T ((s : ℤ) - N)) 0
  have hc : IsUnit c := by
    refine IsUnit.of_mul_eq_one (JetAlgebra.coordinate (LaurentPolynomial.T (-((s : ℤ) - N))) 0) ?_
    have h := JetAlgebra.coordinate_mul (k := k) (LaurentPolynomial.T (R := k) ((s : ℤ) - N))
      (LaurentPolynomial.T (-((s : ℤ) - N))) hs
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      JetAlgebra.coordinate_one hs, if_pos rfl] at h
    simpa using h.symm
  have hblock : (discMatrix ρ N j).toSquareBlock (fun p => p.down.2) s =
      Matrix.diagonal fun _ => c := by
    ext ⟨p, hp⟩ ⟨q, hq⟩
    subst hp
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, discMatrix, Matrix.of_apply]
    by_cases h : p.down.1 = q.down.1
    · have hpq : p = q := ULift.down_injective (Prod.ext h hq.symm)
      subst hpq
      simp [c]
    · rw [if_neg fun h' => h h'.1, Matrix.diagonal_apply_ne _ fun h' => h (by
        rw [Subtype.mk.injEq] at h'
        rw [h'])]
  rw [hblock, Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.2 fun _ => hc

/-- At the jet of an arc the matrix is the substitution on the window. -/
theorem vecMul_discMatrix (h : ArcGroup k (LaurentPolynomial k) k) (j : Fin ρ.count)
    (y : Fin (ρ.size j) × Fin (2 * N) → k) (q : ρ.Slots j N) :
    ((fun p : ρ.Slots j N => y p.down) ᵥ*
        (discMatrix ρ N j).map (ArcGroup.jetPoint h (2 * N))) q =
      truncate N (fun i => discAut (arcUnit h) (windowVec N y i)) q.down := by
  obtain ⟨⟨a, s⟩⟩ := q
  have hR : truncate N (fun i => discAut (arcUnit h) (windowVec N y i)) (a, s) =
      ∑ r : Fin (2 * N), y (a, r) * if r ≤ s then
        PowerSeries.coeff (s.1 - r.1) (h.val.ofConv (LaurentPolynomial.T ((r : ℤ) - N)))
      else 0 := by
    change (discAut (arcUnit h) (∑ r : Fin (2 * N), HahnSeries.single ((r : ℤ) - N)
      (y (a, r)))).coeff ((s : ℤ) - N) = _
    rw [map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [discAut_single_coeff, arcUnit_zpow]
    congr 1
    refine (PowerSeries.coeff_coe _ _).trans ?_
    split_ifs with h1 h2 h2
    · exact absurd h2 (by rw [Fin.le_def]; omega)
    · rfl
    · congr 2
      omega
    · exact absurd (Fin.le_def.2 (by omega)) h2
  rw [hR, Matrix.vecMul, dotProduct, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    simp only [Equiv.ulift_symm_apply, Matrix.map_apply, discMatrix, Matrix.of_apply, true_and]
    split_ifs with hr
    · exact ArcGroup.jetPoint_coordinate h (by omega) _
    · exact map_zero _
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [discMatrix, hb]
  · simp

variable {N}

/-- The substitution keeps the level of a loop. -/
theorem isBounded_discLoop_iff (u : k⟦X⟧ˣ) {g : LoopGroup k H k} :
    ρ.IsBounded N (discLoop u g) ↔ ρ.IsBounded N g := by
  rw [MatrixRealisation.isBounded_iff, MatrixRealisation.isBounded_iff]
  refine forall_congr' fun j => and_congr ?_ ?_
  · exact forall₂_congr fun a b => discAut_mem_degreeGE_iff u (q := -(N : ℤ))
  · rw [← map_inv]
    exact forall₂_congr fun a b => discAut_mem_degreeGE_iff u (q := -(N : ℤ))

/-- **The matrix of the jet of a substitution carries the window of a loop to that of the
substituted loop.** -/
theorem window_discLoop {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (h : ArcGroup k (LaurentPolynomial k) k) (j : Fin ρ.count) :
    ρ.window N (discLoop (arcUnit h) g) j = (ρ.window N g j).map
      ((discMatrix ρ N j).map (ArcGroup.jetPoint h (2 * N))).vecMulLinear := by
  obtain ⟨D, hD⟩ := ρ.map_rightInverse N (discMatrix_rightInverse ρ N)
    (ArcGroup.jetPoint h (2 * N)) j
  have hD' := mul_eq_one_comm.1 hD
  have hw : ∀ (g : LoopGroup k H k) (y : Fin (ρ.size j) × Fin (2 * N) → k),
      (fun p : ρ.Slots j N => y p.down) ∈ ρ.window N g j ↔
        y ∈ Submodule.span k (Set.range (truncatedColumn N (ρ.matrix g j))) := fun g y => by
    have e : ρ.window N g j = (Submodule.span k (Set.range (truncatedColumn N (ρ.matrix g j)))).map
        (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [e]
    exact Submodule.mem_map_equiv _
  have hinv : ρ.matrix g j * ρ.matrix g⁻¹ j = 1 := by
    rw [← ρ.matrix_mul, mul_inv_cancel]
    exact HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  have hb := (ρ.isBounded_iff N).1 hg j
  ext w
  obtain ⟨y, rfl⟩ : ∃ y : Fin (ρ.size j) × Fin (2 * N) → k, (fun p : ρ.Slots j N => y p.down) ᵥ*
      (discMatrix ρ N j).map (ArcGroup.jetPoint h (2 * N)) = w :=
    ⟨fun p => (w ᵥ* D) ⟨p⟩, by
      change (w ᵥ* D) ᵥ* _ = w
      rw [Matrix.vecMul_vecMul, hD', Matrix.vecMul_one]⟩
  have h1 : _ ↔ _ := mem_span_truncatedColumn_discAut (arcUnit h) (N := N) (y := y) hinv
    (mul_eq_one_comm.1 hinv) hb.1 hb.2
  rw [show (ρ.matrix g j).map (discAut (arcUnit h)) = ρ.matrix (discLoop (arcUnit h) g) j from rfl,
    ← hw, ← hw, ← funext (vecMul_discMatrix ρ N h j y)] at h1
  refine Iff.trans h1 ⟨fun hy => ⟨_, hy, rfl⟩, ?_⟩
  rintro ⟨z, hz, hzy⟩
  have : z = fun p : ρ.Slots j N => y p.down := by
    have := congrArg (· ᵥ* D) hzy
    simpa [Matrix.vecMul_vecMul, hD] using this
  exact this ▸ hz

end Window

section Orbits

/-- The substitution keeps arcs. -/
theorem discLoop_toLoopGroup (u : k⟦X⟧ˣ) (a : ArcGroup k H k) :
    discLoop u (ArcGroup.toLoopGroup k H k a) = ArcGroup.toLoopGroup k H k
      (HopfAlgebra.pointsMap k H (powerSeriesDiscAut u).toAlgHom a) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => discAut_ofPowerSeries u _))

/-- The substitution changes `tˡ` by the arc `l(u)`. -/
theorem discLoop_tPow (h : ArcGroup k (LaurentPolynomial k) k) (c : H →ₐc[k] LaurentPolynomial k) :
    discLoop (arcUnit h) (AffineGrassmannian.tPow k H c) = AffineGrassmannian.tPow k H c *
      ArcGroup.toLoopGroup k H k (HopfAlgebra.Points.ofAlgHom k H
        (h.val.ofConv.comp (c : H →ₐ[k] LaurentPolynomial k))) := by
  let F : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k) :=
    toConv (LaurentPolynomial.toLaurentSeriesAlgHom k) *
      toConv ((ofPowerSeriesAlgHom k k).comp h.val.ofConv)
  have hF : (discAut (arcUnit h)).toAlgHom.comp (LaurentPolynomial.toLaurentSeriesAlgHom k) =
      F.ofConv := by
    refine AddMonoidAlgebra.algHom_ext (fun m => ?_) (Subsingleton.elim _ _)
    have h1 : LaurentPolynomial.toLaurentSeriesAlgHom k (AddMonoidAlgebra.single m 1) =
        HahnSeries.single m 1 := by
      rw [LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def,
        map_one, one_mul]
      rfl
    have h2 : Coalgebra.comul (R := k) (AddMonoidAlgebra.single m (1 : k)) =
        AddMonoidAlgebra.single m 1 ⊗ₜ[k] AddMonoidAlgebra.single m 1 := by
      simp
    rw [AlgHom.comp_apply, h1]
    refine (discAut_single (arcUnit h) m).trans ?_
    rw [arcUnit_zpow]
    change _ = F (AddMonoidAlgebra.single m 1)
    rw [AlgHom.convMul_apply, h2]
    refine (congrArg (· * _) h1.symm).trans ?_
    simp
  refine Units.ext (WithConv.ofConv_injective ?_)
  exact (congrArg (fun f : LaurentPolynomial k →ₐ[k] LaurentSeries k =>
    f.comp (c : H →ₐ[k] LaurentPolynomial k)) hF).trans
      (AlgHom.convMul_comp_bialgHom_distrib _ _ c)

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- **The substitution keeps the orbits of the arc group.** -/
theorem discLoop_mem_arcOrbit (u : k⟦X⟧ˣ) {l : X →+ ℤ} {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l) :
    loopQuotientPoint k H (CommAlgCat.of k k) (discLoop u g) ∈ P.arcOrbit l := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 ha
  obtain ⟨h, rfl⟩ := exists_arcUnit_eq u
  rw [eq_inv_mul_iff_mul_eq] at hc
  refine ⟨HopfAlgebra.pointsMap k H (powerSeriesDiscAut (arcUnit h)).toAlgHom a,
    loopQuotientPoint_ground_eq_iff.2 ⟨HopfAlgebra.Points.ofAlgHom k H
      (h.val.ofConv.comp (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)) *
        HopfAlgebra.pointsMap k H (powerSeriesDiscAut (arcUnit h)).toAlgHom c, ?_⟩⟩
  rw [← hc, map_mul, map_mul, map_mul, discLoop_toLoopGroup, discLoop_toLoopGroup,
    HopfAlgebra.BorelTorus.loopPoint, discLoop_tPow]
  group

end Orbits

end SatakeTheory.AutDisc

end
