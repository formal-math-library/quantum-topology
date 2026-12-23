/-
Independence of powers for an edge with one more column.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgePowerMaps
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ColumnEquations
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeReflection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeValue
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Split
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.SplitIndependence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing

/-!
# One more column

The algebra of two arrows from one vertex, to vertices of dimensions `1` and `M`, contains an edge
pair of size `N × (M + 1)`.  Its powers are those of the two arrows, the new row substituted by
`d^(ℓ) (1 + c ^ ℓ X ^ (ℓ) D ^ (ℓ))`, so they are independent if those of the two arrows are.

* `QuantumGroup.QuiverFrobenius.twoArrows`: the quiver.
* `QuantumGroup.QuiverFrobenius.columnSubst_injective`: the substitution is injective.
* `QuantumGroup.QuiverFrobenius.powersIndependent_column`: the step.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

/-- Two arrows out of one vertex. -/
abbrev twoArrows : SourceTargetQuiver := ⟨Fin 3, Fin 2, fun _ => 0, fun e => e.succ⟩

variable {k : Type*} [Field k] {N M ℓ : ℕ}

section Subst

variable (k N M) in
/-- The variables of the two arrows: those of `X`, `D`, then those of `x`, `d`. -/
abbrev ColumnPoly : Type _ := MvPolynomial (EdgeVar N M ⊕ EdgeVar N 1) k

/-- `1 + r X D` in the variables of the arrows. -/
def columnFactor (r : k) : Matrix (Fin N) (Fin N) (ColumnPoly k N M) :=
  1 + r •
    ((Matrix.of fun i (a : Fin M) => (MvPolynomial.X (.inl (.inl (i, a))) : ColumnPoly k N M)) *
      Matrix.of fun (a : Fin M) l => (MvPolynomial.X (.inl (.inr (a, l))) : ColumnPoly k N M))

variable (N M) in
/-- The first column is `x`, the first row is `d (1 + r X D)`. -/
def columnSubst (r : k) : MvPolynomial (EdgeVar N (M + 1)) k →ₐ[k] ColumnPoly k N M :=
  MvPolynomial.aeval (Sum.elim
    (fun p => Fin.cases (MvPolynomial.X (.inr (.inl (p.1, 0))))
      (fun a => MvPolynomial.X (.inl (.inl (p.1, a)))) p.2)
    fun p => Fin.cases (∑ i, MvPolynomial.X (.inr (.inr (0, i))) * columnFactor r i p.2)
      (fun a => MvPolynomial.X (.inl (.inr (a, p.2)))) p.1)

/-- **The substitution is injective.** -/
theorem columnSubst_injective (r : k) : Function.Injective (columnSubst N M r) := by
  let S := MvPolynomial (EdgeVar N (M + 1)) k
  let T₀ : Matrix (Fin N) (Fin N) S :=
    1 + r • ((Matrix.of fun i (a : Fin M) => (MvPolynomial.X (.inl (i, a.succ)) : S)) *
      Matrix.of fun (a : Fin M) l => (MvPolynomial.X (.inr (a.succ, l)) : S))
  let T : Matrix (Fin N) (Fin N) (FractionRing S) :=
    (IsScalarTower.toAlgHom k S (FractionRing S)).mapMatrix T₀
  have hT : IsUnit T.det := by
    rw [show T.det = algebraMap S (FractionRing S) T₀.det from
      ((IsScalarTower.toAlgHom k S (FractionRing S)).map_det T₀).symm, isUnit_iff_ne_zero,
      map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))]
    intro h
    have e := congrArg (MvPolynomial.aeval (R := k) fun _ : EdgeVar N (M + 1) => (0 : k)) h
    rw [AlgHom.map_det, map_zero] at e
    have h0 : (MvPolynomial.aeval (R := k) fun _ : EdgeVar N (M + 1) => (0 : k)).mapMatrix T₀ =
        1 := by
      ext i j
      simp [T₀, S, Matrix.one_apply, Matrix.mul_apply, apply_ite]
    rw [h0, Matrix.det_one] at e
    exact one_ne_zero e
  let row : Matrix (Fin 1) (Fin N) (FractionRing S) :=
    Matrix.of fun _ l => algebraMap S (FractionRing S) (MvPolynomial.X (.inr (0, l)))
  let back : ColumnPoly k N M →ₐ[k] FractionRing S := MvPolynomial.aeval (Sum.elim
    (fun v => algebraMap S (FractionRing S) (MvPolynomial.X
      (Sum.map (fun p => (p.1, p.2.succ)) (fun p => (p.1.succ, p.2)) v)))
    (Sum.elim (fun p => algebraMap S (FractionRing S) (MvPolynomial.X (.inl (p.1, 0))))
      fun p => (row * T⁻¹) 0 p.2))
  have hfac : back.mapMatrix (columnFactor r) = T := by
    simp only [columnFactor, T, T₀, map_add, map_one, map_smul, AlgHom.mapMatrix_apply,
      Matrix.map_mul]
    congr 3 <;> exact Matrix.ext fun _ _ => MvPolynomial.aeval_X _ _
  have key : back.comp (columnSubst N M r) = IsScalarTower.toAlgHom k S (FractionRing S) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, columnSubst, MvPolynomial.aeval_X]
    rcases x with ⟨i, a⟩ | ⟨a, l⟩
    · cases a using Fin.cases <;> simp [back, S]
    · cases a using Fin.cases with
      | succ a => simp [back, S]
      | zero =>
        have hb : ∀ i, back (columnFactor r i l) = T i l := fun i => by
          rw [← hfac]; rfl
        simp only [Sum.elim_inr, Fin.cases_zero, map_sum, map_mul, hb, back, MvPolynomial.aeval_X,
          ← Matrix.mul_apply, Matrix.nonsing_inv_mul_cancel_right _ _ hT]
        rfl
  intro u v huv
  refine IsFractionRing.injective S (FractionRing S) ?_
  have h := congrArg back huv
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, key] at h
  exact h

end Subst

variable {q : kˣ}

/-- The powers of two arrows out of one vertex are independent if those of each are. -/
theorem injective_twoArrow_powers (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (hne : ∀ e, twoArrows.s e ≠ twoArrows.t e)
    (h1 : PowersIndependent q oneArrow ![N, 1] ℓ) (hM : PowersIndependent q oneArrow ![N, M] ℓ)
    (φ : ColumnPoly k N M →ₐ[k] LocalizedQuantumQuiverAlgebra q twoArrows ![N, 1, M])
    (hX : ∀ i a, φ (MvPolynomial.X (.inl (.inl (i, a)))) =
      LocalizedQuantumQuiverAlgebra.gen q twoArrows ![N, 1, M] (.inl 1) i a ^ ℓ)
    (hD : ∀ a i, φ (MvPolynomial.X (.inl (.inr (a, i)))) =
      LocalizedQuantumQuiverAlgebra.gen q twoArrows ![N, 1, M] (.inr 1) a i ^ ℓ)
    (hx : ∀ i a, φ (MvPolynomial.X (.inr (.inl (i, a)))) =
      LocalizedQuantumQuiverAlgebra.gen q twoArrows ![N, 1, M] (.inl 0) i a ^ ℓ)
    (hd : ∀ a i, φ (MvPolynomial.X (.inr (.inr (a, i)))) =
      LocalizedQuantumQuiverAlgebra.gen q twoArrows ![N, 1, M] (.inr 0) a i ^ ℓ) :
    Function.Injective φ := by
  let p : twoArrows.I₁ → Prop := fun e => e ≠ (0 : Fin 2)
  let p' : twoArrows.I₁ → Prop := fun e => e = (0 : Fin 2)
  have hsplit : Function.Injective (splitMap q twoArrows ![N, 1, M] p p') :=
    splitMap_injective_of_lower (fun e => not_ne_iff.symm) fun e f (he : e = (0 : Fin 2))
      (hf : f ≠ (0 : Fin 2)) => he ▸ (Fin.pos_iff_ne_zero (a := f)).2 hf
  have : Subsingleton (subquiver twoArrows p).I₁ := ⟨fun a b => Subtype.ext (by
    have ha : (a.1 : Fin 2) ≠ 0 := a.2
    have hb : (b.1 : Fin 2) ≠ 0 := b.2
    exact (Fin.eq_one_of_ne_zero _ ha).trans (Fin.eq_one_of_ne_zero _ hb).symm)⟩
  have : Subsingleton (subquiver twoArrows p').I₁ :=
    ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let e₁ : (subquiver twoArrows p).I₁ := ⟨(1 : Fin 2), show (1 : Fin 2) ≠ 0 by decide⟩
  let e₀ : (subquiver twoArrows p').I₁ := ⟨(0 : Fin 2), rfl⟩
  obtain ⟨ψ₁, hψ₁⟩ := exists_powerMap (Q := subquiver twoArrows p) (d := ![N, 1, M]) hℓ hℓ1 hq
    fun e => hne e.1
  obtain ⟨ψ₀, hψ₀⟩ := exists_powerMap (Q := subquiver twoArrows p') (d := ![N, 1, M]) hℓ hℓ1 hq
    fun e => hne e.1
  have : Inhabited (subquiver twoArrows p).I₁ := ⟨e₁⟩
  have : Inhabited (subquiver twoArrows p').I₁ := ⟨e₀⟩
  have hB := (powersIndependent_of_oneArrow (Q := subquiver twoArrows p) (d := ![N, 1, M])
    (N := N) (M := M) (fun e => hne e.1) (fun e => rfl)
    (fun e => by rw [Subsingleton.elim e e₁]; rfl) hM ψ₁ hψ₁).nontrivial
  have hC := (powersIndependent_of_oneArrow (Q := subquiver twoArrows p') (d := ![N, 1, M])
    (N := N) (M := 1) (fun e => hne e.1) (fun e => rfl)
    (fun e => by rw [Subsingleton.elim e e₀]; rfl) h1 ψ₀ hψ₀).nontrivial
  have : Nontrivial (LocalizedQuantumQuiverAlgebra q twoArrows ![N, 1, M]) :=
    (hsplit.comp (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k)
      (A := LocalizedQuantumQuiverAlgebra q (subquiver twoArrows p) ![N, 1, M])
      (B := LocalizedQuantumQuiverAlgebra q (subquiver twoArrows p') ![N, 1, M])
      (RingHom.injective _))).nontrivial
  refine algHom_injective_of_split (subquiverMap q twoArrows ![N, 1, M] p)
    (subquiverMap q twoArrows ![N, 1, M] p') hsplit φ
    (Sum.elim (fun z => LocalizedQuantumQuiverAlgebra.gen q (subquiver twoArrows p) ![N, 1, M]
        (.inl e₁) z.1 z.2 ^ ℓ)
      fun z => LocalizedQuantumQuiverAlgebra.gen q (subquiver twoArrows p) ![N, 1, M]
        (.inr e₁) z.1 z.2 ^ ℓ)
    (Sum.elim (fun z => LocalizedQuantumQuiverAlgebra.gen q (subquiver twoArrows p') ![N, 1, M]
        (.inl e₀) z.1 z.2 ^ ℓ)
      fun z => LocalizedQuantumQuiverAlgebra.gen q (subquiver twoArrows p') ![N, 1, M]
        (.inr e₀) z.1 z.2 ^ ℓ)
    ?_ ?_ ?_ ?_
  · rintro (⟨i, a⟩ | ⟨a, i⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_pow, subquiverMap_gen]
    exacts [hX i a, hD a i]
  · rintro (⟨i, a⟩ | ⟨a, i⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_pow, subquiverMap_gen]
    exacts [hx i a, hd a i]
  · intro φ' hφ'
    exact injective_edge_powers (Q := subquiver twoArrows p) (d := ![N, 1, M])
      (fun e => hne e.1) e₁ hM φ' (fun i a => hφ' (.inl (i, a))) fun a i => hφ' (.inr (a, i))
  · intro φ' hφ'
    exact injective_edge_powers (Q := subquiver twoArrows p') (d := ![N, 1, M])
      (fun e => hne e.1) e₀ h1 φ' (fun i a => hφ' (.inl (i, a))) fun a i => hφ' (.inr (a, i))

/-- **Independence of powers for an edge with one more column.** -/
theorem powersIndependent_column (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (h1 : PowersIndependent q oneArrow ![N, 1] ℓ) (hM : PowersIndependent q oneArrow ![N, M] ℓ) :
    PowersIndependent q oneArrow ![N, M + 1] ℓ := by
  have hne : ∀ e, twoArrows.s e ≠ twoArrows.t e := fun e => (Fin.succ_ne_zero e).symm
  let G := LocalizedQuantumQuiverAlgebra.gen q twoArrows ![N, 1, M]
  have hG := isLocalizedFamily_gen (q := q) (Q := twoArrows) (d := ![N, 1, M])
  let x : Matrix (Fin N) (Fin 1) _ := G (.inl (0 : Fin 2))
  let d : Matrix (Fin 1) (Fin N) _ := G (.inr (0 : Fin 2))
  let X : Matrix (Fin N) (Fin M) _ := G (.inl (1 : Fin 2))
  let D : Matrix (Fin M) (Fin N) _ := G (.inr (1 : Fin 2))
  let c : k := (q : k) - ↑q⁻¹
  have hxd : IsEdgePair q x d := hG.edge (0 : Fin 2) (hne _)
  have hXD : IsEdgePair q X D := hG.edge (1 : Fin 2) (hne _)
  have hlt : (0 : Fin 2) < 1 := by decide
  have hxX := hG.braid (.inl (0 : Fin 2)) (.inl (1 : Fin 2)) hlt
  have hxD := hG.braid (.inl (0 : Fin 2)) (.inr (1 : Fin 2)) hlt
  have hdX := hG.braid (.inr (0 : Fin 2)) (.inl (1 : Fin 2)) hlt
  have hdD := hG.braid (.inr (0 : Fin 2)) (.inr (1 : Fin 2)) hlt
  simp only [IsBraidPair,
    Sum.elim_inl, Sum.elim_inr, vertexRMatrix_self, vertexRMatrix_ne _ _ (hne _),
    vertexRMatrix_ne _ _ (hne _).symm,
    vertexRMatrix_ne _ _ (show (Fin.succ (0 : Fin 2) : Fin 3) ≠ Fin.succ (1 : Fin 2) by decide),
    Matrix.one_mul, Matrix.mul_one] at hxX hxD hdX hdD
  simp only [← Matrix.mul_assoc] at hxX hxD hdX hdD
  set Y := 1 + c • (X * D) with hY
  have hcol : IsColumnPair q x (d * Y) X D := isColumnPair_of_crosses hY hxd hXD hxX hxD hdX hdD
    hXD.momentFactor_x hXD.momentFactor_d hXD.momentFactor_reflection
  let Y₀ : Matrix (Fin N) (Fin N) _ := genSourceInv q twoArrows ![N, 1, M] (0 : Fin 2)
  let Y₁ : Matrix (Fin N) (Fin N) _ := genSourceInv q twoArrows ![N, 1, M] (1 : Fin 2)
  have a₁ : (1 + c • (x * d)) * Y₀ = 1 := by
    have e := hG.source_mul (0 : Fin 2)
    simp only [sourceFactor, dif_neg (hne _)] at e
    exact e
  have a₂ : Y₀ * (1 + c • (x * d)) = 1 := by
    have e := hG.mul_source (0 : Fin 2)
    simp only [sourceFactor, dif_neg (hne _)] at e
    exact e
  have b₁ : Y * Y₁ = 1 := by
    have e := hG.source_mul (1 : Fin 2)
    simp only [sourceFactor, dif_neg (hne _)] at e
    exact e
  have b₂ : Y₁ * Y = 1 := by
    have e := hG.mul_source (1 : Fin 2)
    simp only [sourceFactor, dif_neg (hne _)] at e
    exact e
  have hprod : 1 + c • (colCons x X * rowCons (d * Y) D) = (1 + c • (x * d)) * Y := by
    have e : colCons x X * rowCons (d * Y) D = x * (d * Y) + X * D := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
    rw [e, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, hY]
    abel
  have hrow : IsEdgeRow q X D d := by
    have hX' : legTwo 1 X * legOne d M = legOne d N * rMat q N * legTwo N X := hdX
    have hD' : legTwo 1 D * legOne d N = legOne d M * legTwo N D * rMat q⁻¹ N := hdD
    have eX := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hX'
    have eD := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hD'

    refine ⟨isPlane_iff_exchange.2 hxd.dd, ?_, ?_⟩
    · simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] using eX
    · simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] using eD
  have hcen : ∀ e i j, G e i j ^ ℓ ∈ Subalgebra.center k
      (LocalizedQuantumQuiverAlgebra q twoArrows ![N, 1, M]) :=
    fun e i j => genPow_mem_center hℓ hℓ1 hq hne e i j
  let φ : ColumnPoly k N M →ₐ[k] LocalizedQuantumQuiverAlgebra q twoArrows ![N, 1, M] :=
    (Subalgebra.center k _).val.comp (MvPolynomial.aeval (Sum.elim
      (Sum.elim (fun z => ⟨_, hcen (.inl (1 : Fin 2)) z.1 z.2⟩)
        fun z => ⟨_, hcen (.inr (1 : Fin 2)) z.1 z.2⟩)
      (Sum.elim (fun z => ⟨_, hcen (.inl (0 : Fin 2)) z.1 z.2⟩)
        fun z => ⟨_, hcen (.inr (0 : Fin 2)) z.1 z.2⟩)))
  have hφ : Function.Injective φ := injective_twoArrow_powers hℓ hℓ1 hq hne h1 hM φ
    (fun i a => by simp [φ]; rfl) (fun a i => by simp [φ]; rfl) (fun i a => by simp [φ]; rfl)
    fun a i => by simp [φ]; rfl
  refine powersIndependent_of_model hcol.isEdgePair (Y := Y₁ * Y₀) ?_ ?_
    (φ.comp (columnSubst N M (c ^ ℓ))) (fun i a => ?_) (fun a l => ?_)
    (hφ.comp (columnSubst_injective _))
  · rw [hprod, Matrix.mul_assoc, ← Matrix.mul_assoc Y, b₁, Matrix.one_mul, a₁]
  · rw [hprod, Matrix.mul_assoc, ← Matrix.mul_assoc Y₀, a₂, Matrix.one_mul, b₂]
  · rw [AlgHom.comp_apply, columnSubst, MvPolynomial.aeval_X]
    cases a using Fin.cases <;> simp [φ, x, X]
  · rw [AlgHom.comp_apply, columnSubst, MvPolynomial.aeval_X]
    cases a using Fin.cases with
    | succ a => simp [φ, D]
    | zero =>
      rw [rowCons_zero, hrow.pow_momentFactor_eq_sum hXD hℓ hℓ1 hq l]
      simp [φ, columnFactor, c, d, X, D, Matrix.one_apply, Matrix.mul_apply, apply_ite]

end QuantumGroup.QuiverFrobenius

end
