/-
The maps of polynomials to the powers of the generators of quivers without loops.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.SingleEdge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LoopCentral

/-!
# Power maps

In a quiver without loops the `ℓ`-th powers of the generators are central, so there are maps of
polynomials onto them.  For one arrow their injectivity may be tested on the variables of the
entries of the arrow and of its reverse.

* `QuantumGroup.QuiverFrobenius.exists_powerMap`: the map.
* `QuantumGroup.QuiverFrobenius.edgeVarEquiv`: the variables of a single arrow.
* `QuantumGroup.QuiverFrobenius.injective_edge_powers`: the test.
* `QuantumGroup.QuiverFrobenius.powersIndependent_of_model`: independence from a model.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

/-- The variables of an `N × M` matrix and an `M × N` matrix. -/
abbrev EdgeVar (N M : ℕ) : Type := (Fin N × Fin M) ⊕ (Fin M × Fin N)

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ}
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- Without loops the powers of the generators are central. -/
theorem genPow_mem_center (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (hne : ∀ e, Q.s e ≠ Q.t e) (x : Q.I₁ ⊕ Q.I₁) (i j) :
    LocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ ∈
      Subalgebra.center k (LocalizedQuantumQuiverAlgebra q Q d) := by
  have hc : ((q : k) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero _ fun e => by
    refine (pow_two_ne_one hℓ h1 hq).1 ?_
    rw [sub_eq_zero] at e
    rw [pow_two]
    nth_rw 2 [e]
    exact q.mul_inv
  have h := frobMatrix_mem_center hℓ h1 hq
    (isLoopCentral_reflectionCoeff (Q := Q) (d := d) hq hℓ h1) x i j
  rcases x with e | e <;> simp only [frobMatrix, dif_neg (hne e), Matrix.of_apply] at h
  · rw [← inv_smul_smul₀ hc (LocalizedQuantumQuiverAlgebra.gen q Q d (Sum.inl e) i j ^ ℓ)]
    exact Subalgebra.smul_mem _ h _
  · exact h

/-- A map sending the variables to the powers of the generators. -/
theorem exists_powerMap (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (hne : ∀ e, Q.s e ≠ Q.t e) :
    ∃ φ : MvPolynomial (Q.Entry d) k →ₐ[k] LocalizedQuantumQuiverAlgebra q Q d,
      IsPowerMap q ℓ φ :=
  ⟨(Subalgebra.center k (LocalizedQuantumQuiverAlgebra q Q d)).val.comp
    (MvPolynomial.aeval fun z =>
      ⟨_, genPow_mem_center hℓ h1 hq hne z.1 z.2.1 z.2.2⟩), fun z => by simp⟩

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
variable (d) in
/-- The variables of the only arrow. -/
def edgeVarEquiv [Subsingleton Q.I₁] (e₀ : Q.I₁) :
    EdgeVar (d (Q.s e₀)) (d (Q.t e₀)) ≃ Q.Entry d where
  toFun := Sum.elim (fun p => ⟨.inl e₀, p⟩) fun p => ⟨.inr e₀, p⟩
  invFun z := match z with
    | ⟨.inl e, p⟩ => .inl (Subsingleton.elim e e₀ ▸ p)
    | ⟨.inr e, p⟩ => .inr (Subsingleton.elim e e₀ ▸ p)
  left_inv := by rintro (p | p) <;> rfl
  right_inv := by
    rintro ⟨e | e, p⟩ <;> obtain rfl := Subsingleton.elim e₀ e <;> rfl

/-- Maps onto the powers of a single arrow are injective if those for `oneArrow` are. -/
theorem injective_edge_powers [Subsingleton Q.I₁] (hne : ∀ e, Q.s e ≠ Q.t e) (e₀ : Q.I₁)
    (h : PowersIndependent q oneArrow ![d (Q.s e₀), d (Q.t e₀)] ℓ)
    (φ : MvPolynomial (EdgeVar (d (Q.s e₀)) (d (Q.t e₀))) k →ₐ[k]
      LocalizedQuantumQuiverAlgebra q Q d)
    (hX : ∀ i j, φ (MvPolynomial.X (.inl (i, j))) =
      LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e₀) i j ^ ℓ)
    (hD : ∀ i j, φ (MvPolynomial.X (.inr (i, j))) =
      LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e₀) i j ^ ℓ) :
    Function.Injective φ := by
  have : Inhabited Q.I₁ := ⟨e₀⟩
  let E := MvPolynomial.renameEquiv k (edgeVarEquiv d e₀)
  have h' := powersIndependent_of_oneArrow hne
    (fun e => by rw [Subsingleton.elim e e₀]) (fun e => by rw [Subsingleton.elim e e₀]) h
    (φ.comp E.symm.toAlgHom) fun z => by
      obtain ⟨x, rfl⟩ := (edgeVarEquiv d e₀).surjective z
      show φ (E.symm (MvPolynomial.X (edgeVarEquiv d e₀ x))) = _
      rw [show E.symm (MvPolynomial.X (edgeVarEquiv d e₀ x)) = MvPolynomial.X x from
        E.symm_apply_eq.2 (MvPolynomial.rename_X _ x).symm]
      rcases x with ⟨i, j⟩ | ⟨i, j⟩
      exacts [hX i j, hD i j]
  intro a b hab
  refine E.injective (h' ?_)
  show φ (E.symm (E a)) = φ (E.symm (E b))
  rw [E.symm_apply_apply, E.symm_apply_apply, hab]

/-- The powers are independent for `oneArrow` as soon as they are in one edge model. -/
theorem powersIndependent_of_model {N M : ℕ} {B : Type*} [Ring B] [Algebra k B]
    {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
    {Y : Matrix (Fin N) (Fin N) B} (h₁ : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * Y = 1)
    (h₂ : Y * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1)
    (ψ : MvPolynomial (EdgeVar N M) k →ₐ[k] B)
    (hX : ∀ i j, ψ (MvPolynomial.X (.inl (i, j))) = X i j ^ ℓ)
    (hD : ∀ i j, ψ (MvPolynomial.X (.inr (i, j))) = D i j ^ ℓ) (hψ : Function.Injective ψ) :
    PowersIndependent q oneArrow ![N, M] ℓ := by
  have hne : ∀ e : oneArrow.I₁, oneArrow.s e ≠ oneArrow.t e :=
    fun _ => show (0 : Fin 2) ≠ 1 by decide
  let G : oneArrow.MatrixFamily ![N, M] B
    | .inl _ => X
    | .inr _ => D
  let Ys : ∀ e, Matrix (Fin (![N, M] (oneArrow.s e))) (Fin (![N, M] (oneArrow.s e))) B := fun _ => Y
  let π := localizedLift G Ys _ (isLocalizedFamily_of_edge hne G Ys (fun _ => h)
    (fun e => by simp only [sourceFactor, dif_neg (hne e)]; exact h₁)
    (fun e => by simp only [sourceFactor, dif_neg (hne e)]; exact h₂))
  intro φ hφ
  let E := MvPolynomial.renameEquiv k (edgeVarEquiv (Q := oneArrow) ![N, M] 0)
  have key : (π.comp φ).comp E.toAlgHom = ψ := MvPolynomial.algHom_ext fun x => by
    show π (φ (MvPolynomial.rename _ (MvPolynomial.X x))) = _
    rw [MvPolynomial.rename_X, hφ, map_pow]
    rcases x with ⟨i, j⟩ | ⟨i, j⟩
    · exact (congrArg (· ^ ℓ) (localizedLift_gen G _ (.inl 0) i j)).trans (hX i j).symm
    · exact (congrArg (· ^ ℓ) (localizedLift_gen G _ (.inr 0) i j)).trans (hD i j).symm
  intro a b hab
  obtain ⟨a', rfl⟩ := E.surjective a
  obtain ⟨b', rfl⟩ := E.surjective b
  exact congrArg E (hψ (by rw [← key]; exact congrArg π hab))

end QuantumGroup.QuiverFrobenius

end
