import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ConjugatePair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.EndSheets
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.RileyArc
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Uniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.KnotPeripheralPair

/-!
# Peripheral pairs of the figure-eight complement

The figure-eight group has one cusp, with the lattice of the cusp shifts. So a peripheral pair of
a knot exterior that it uniformizes is, after an isometry, the translation by one and a
translation by an integer plus or minus the longitude: the meridian has to generate the group
normally, which only `±1` in the lattice does.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.isOneCuspGroup_figureEightGroup`
* `Canon.UpperHalfSpace3.FigureEight.exists_conj_of_isPeripheralPair`
-/

noncomputable section

open Set Matrix
open scoped MatrixGroups unitInterval

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The figure-eight group has one cusp, at infinity. -/
theorem isOneCuspGroup_figureEightGroup : IsOneCuspGroup figureEightGroup where
  isUniformizingGroup := isUniformizingGroup_figureEightGroup
  isTranslation γ p h h' := by
    obtain ⟨n, j, rfl⟩ := eq_cuspShift_of_height h h'
    exact ⟨_, toGroup_cuspShift_smul n j⟩
  height_smul_le := height_smul_le
  exists_isCompact H := by
    obtain ⟨K, hK, hKx⟩ := exists_compact_core (le_max_right H 0)
    refine ⟨K, hK, fun p => ?_⟩
    rcases hKx p with ⟨γ, h⟩ | ⟨γ, h⟩
    · exact ⟨γ, Or.inl h⟩
    · exact ⟨γ, Or.inr ((le_max_left H 0).trans_lt h)⟩

/-- A cusp shift is the translation by its point of the lattice. -/
theorem coe_toGroup_cuspShift (n j : ℤ) : (toGroup (cuspShift n j)).1 =
    toIsometryEquiv (translationMatrix (n + j * toComplex longitude)) :=
  IsometryEquiv.ext fun p => by
    rw [toIsometryEquiv_apply, ← mul_one (n : ℂ)]
    exact toGroup_cuspShift_smul n j p

/-- Cusp shifts by different points differ. -/
theorem cuspShift_inj {n j n' j' : ℤ}
    (h : toGroup (cuspShift n j) = toGroup (cuspShift n' j')) : n = n' ∧ j = j' := by
  have hb := congrArg (fun γ : figureEightGroup => (γ • (default : UpperHalfSpace3)).base) h
  simp only [toGroup_cuspShift_smul, translationMatrix_smul_base] at hb
  have h1 := congrArg Complex.re hb
  have h2 := congrArg Complex.im hb
  simp [toComplex_longitude] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The translations of the group are the cusp shifts. -/
theorem exists_cuspShift_of_isTranslation {γ : figureEightGroup} (hγ : IsTranslation γ) :
    ∃ n j : ℤ, γ = toGroup (cuspShift n j) :=
  eq_cuspShift_of_height (p := ⟨0, 2, two_pos⟩) one_lt_two
    (by rw [hγ.height_smul]; exact one_lt_two)

/-- The half turn about the vertical axis. -/
def halfTurn : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (dilationMatrix (Units.mk0 Complex.I Complex.I_ne_zero))

/-- The half turn reverses translations. -/
theorem halfTurn_conj_translation (w : ℂ) :
    halfTurn * toIsometryEquiv (translationMatrix w) * halfTurn⁻¹ =
      toIsometryEquiv (translationMatrix (-w)) := by
  rw [halfTurn, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [translationMatrix_coe, dilationMatrix_coe, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  all_goals (ring_nf; simp)

/-- The half turn inverts the lower unitriangular matrices. -/
theorem halfTurn_conj_lower (c : ℂ) :
    halfTurn * toIsometryEquiv (lowerMatrix c) * halfTurn⁻¹ =
      toIsometryEquiv (lowerMatrix (-c)) := by
  rw [halfTurn, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lowerMatrix_coe, dilationMatrix_coe, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  all_goals (ring_nf; simp)

/-- The half turn normalises the figure-eight group. -/
theorem halfTurn_conj_mem_iff (g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    halfTurn * g * halfTurn⁻¹ ∈ figureEightGroup ↔ g ∈ figureEightGroup := by
  have hle : ∀ x ∈ figureEightGroup, halfTurn * x * halfTurn⁻¹ ∈ figureEightGroup := by
    have : figureEightGroup ≤ figureEightGroup.comap (MulAut.conj halfTurn).toMonoidHom := by
      conv_lhs => rw [figureEightGroup_eq_closure]
      refine (Subgroup.closure_le _).2 ?_
      rintro x (rfl | rfl) <;> show halfTurn * _ * halfTurn⁻¹ ∈ figureEightGroup
      · rw [halfTurn_conj_translation, figureEightGroup_eq_closure,
          show translationMatrix (-1) = (translationMatrix 1)⁻¹ by
            ext a b; fin_cases a <;> fin_cases b <;>
              simp [translationMatrix_coe, Matrix.SpecialLinearGroup.coe_inv,
                Matrix.adjugate_fin_two],
          map_inv]
        exact inv_mem (Subgroup.subset_closure (Or.inl rfl))
      · rw [halfTurn_conj_lower, figureEightGroup_eq_closure,
          show lowerMatrix (- -omegaComplex) = (lowerMatrix (-omegaComplex))⁻¹ by
            ext a b; fin_cases a <;> fin_cases b <;>
              simp [lowerMatrix_coe, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two],
          map_inv]
        exact inv_mem (Subgroup.subset_closure (Or.inr rfl))
    exact fun x hx => this hx
  refine ⟨fun h => ?_, hle g⟩
  have h2 : halfTurn * halfTurn = 1 := by
    rw [halfTurn, ← map_mul, ← map_one toIsometryEquiv, ← toIsometryEquiv_neg (1 : SL(2, ℂ))]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dilationMatrix_coe, Matrix.SpecialLinearGroup.coe_mul]
  have := hle _ h
  rwa [show halfTurn * (halfTurn * g * halfTurn⁻¹) * halfTurn⁻¹ =
    halfTurn * halfTurn * g * (halfTurn * halfTurn)⁻¹ by group, h2, one_mul, inv_one,
    mul_one] at this

/-- A cusp shift that generates the group normally is the meridian or its inverse. -/
theorem isUnit_and_eq_zero_of_forall_hom {p q : ℤ}
    (h : ∀ (G : Type) [Group G] (ψ : figureEightGroup →* G),
      ψ (toGroup (cuspShift p q)) = 1 → ψ = 1) : IsUnit p ∧ q = 0 := by
  obtain ⟨χ, hχ⟩ := exists_abelianisation
  have hp : p.natAbs = 1 := by
    let c : Multiplicative ℤ →* Multiplicative (ZMod p.natAbs) :=
      AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p.natAbs))
    have h0 := DFunLike.congr_fun (h _ (c.comp χ) (by
      rw [MonoidHom.comp_apply, hχ]
      show Multiplicative.ofAdd ((p : ℤ) : ZMod p.natAbs) = 1
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd p _).2 Int.natAbs_dvd_self]
      rfl)) (toGroup (cuspShift 1 0))
    rw [MonoidHom.comp_apply, hχ] at h0
    have h1 : ((1 : ℤ) : ZMod p.natAbs) = 0 := Multiplicative.ofAdd.injective h0
    rw [Int.cast_one] at h1
    exact ZMod.one_eq_zero_iff.1 h1
  refine ⟨Int.isUnit_iff_natAbs_eq.2 hp, by_contra fun hq => ?_⟩
  have hpp : p = 1 ∨ p = -1 := by omega
  obtain ⟨f, hf, hne⟩ := exists_hom_kill (q := p * q) (by rcases hpp with rfl | rfl <;> simpa)
  refine hne ?_
  rw [h _ f ?_, MonoidHom.one_apply]
  have e : toGroup (cuspShift p q) = toGroup (cuspShift 1 (p * q)) ^ p := by
    rcases hpp with rfl | rfl
    · simp
    · rw [_root_.zpow_neg_one, eq_comm, inv_eq_iff_mul_eq_one, ← map_mul, ← cuspShift_add,
        show (1 : ℤ) + -1 = 0 by norm_num, show -1 * q + q = 0 by ring]
      refine (congrArg toGroup (?_ : cuspShift 0 0 = 1)).trans (map_one _)
      exact Subtype.ext (by decide +kernel)
  rw [e, map_zpow, hf, _root_.one_zpow]

variable {τ : SolidTorus → SphereThree} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A peripheral pair of a knot exterior that the figure-eight group uniformizes is, after an
isometry, the translation by one and a translation by an integer plus or minus the longitude. -/
theorem exists_conj_of_isPeripheralPair (hτ : IsTube τ)
    (h8 : IsUniformizingGroup figureEightGroup (manifoldInterior 3 ↥(knotExterior τ)))
    (hΓ : IsUniformizingGroup Γ (manifoldInterior 3 ↥(knotExterior τ)))
    {φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    {m l : Γ} (hp : IsPeripheralPair (fun _ : Unit => ⇑hτ.exteriorTorusMap) φ () m l) :
    ∃ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, (∀ g, g ∈ figureEightGroup ↔ e⁻¹ * g * e ∈ Γ) ∧
      e * m * e⁻¹ = toIsometryEquiv (translationMatrix 1) ∧
      ∃ n j : ℤ, IsUnit j ∧
        e * l * e⁻¹ = toIsometryEquiv (translationMatrix (n + j * toComplex longitude)) := by
  obtain ⟨i, g, hig⟩ := h8.exists_conj_riley (u := -omegaComplex)
    (by linear_combination omegaComplex_mul_self) figureEightGroup_eq_closure hΓ
  have hg : ∀ x, x ∈ figureEightGroup ↔ g⁻¹ * x * g ∈ Γ := fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have key : ∀ y z, y = g * z * g⁻¹ → g⁻¹ * y * g = z := fun y z h => by rw [h]; group
      rw [key _ _ (hig ⟨x, hx⟩)]
      exact (i ⟨x, hx⟩).2
    · have h := hig (i.symm ⟨_, hx⟩)
      rw [i.apply_symm_apply] at h
      rw [show x = (i.symm ⟨_, hx⟩ : figureEightGroup).1 by rw [h]; group]
      exact (i.symm _).2
  have := isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  obtain ⟨c, -, hc, hc0, -⟩ := hτ.exists_collar
  have hU := hτ.manifoldInterior_knotExterior
  have h1 := isOneCuspGroup_figureEightGroup
  obtain ⟨m₀, l₀, hp₀, hm₀, hl₀, hgen⟩ := h1.exists_isPeripheralPair
    (φ := φ.trans (orbitHomeomorph g hg)) (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU
  obtain ⟨γ, hγm, hγl⟩ := h1.exists_conj_of_isPeripheralPair hc hc0 hU hp₀ (hp.conjugate g hg)
  obtain ⟨p, q, rfl⟩ := exists_cuspShift_of_isTranslation hm₀
  obtain ⟨n, j, rfl⟩ := exists_cuspShift_of_isTranslation hl₀
  obtain ⟨hpu, rfl⟩ := isUnit_and_eq_zero_of_forall_hom fun G _ ψ hψ =>
    hτ.eq_one_of_isPeripheralPair h1.isUniformizingGroup hp₀ ψ hψ
  obtain ⟨a, b, hab⟩ := hgen _ ⟨_, toGroup_cuspShift_smul 0 1⟩
  have hj : IsUnit j := by
    have hz : ∀ k n' j' : ℤ,
        toGroup (cuspShift n' j') ^ k = toGroup (cuspShift (k * n') (k * j')) :=
      fun k n' j' => by
        have h := map_zpow (toGroup.comp cuspShiftHom) (Multiplicative.ofAdd (n', j')) k
        rw [← ofAdd_zsmul] at h
        simpa [cuspShiftHom] using h.symm
    have e : toGroup (cuspShift 0 1) = toGroup (cuspShift (a * p + b * n) (b * j)) := by
      rw [hab, hz, hz, mul_zero, ← map_mul, ← cuspShift_add, zero_add]
    exact isUnit_of_mul_isUnit_right (by rw [← (cuspShift_inj e).2]; exact isUnit_one)
  -- the isometry before fixing the sign
  set e₀ := γ.1⁻¹ * g with he₀
  have he₀mem : ∀ x, x ∈ figureEightGroup ↔ e₀⁻¹ * x * e₀ ∈ Γ := fun x => by
    rw [he₀, show (γ.1⁻¹ * g)⁻¹ * x * (γ.1⁻¹ * g) = g⁻¹ * (γ.1 * x * γ.1⁻¹) * g by group, ← hg]
    exact (Subgroup.mul_mem_cancel_right _ (inv_mem γ.2)).trans
      (Subgroup.mul_mem_cancel_left _ γ.2) |>.symm
  have hconj : ∀ (x : Γ) (y : figureEightGroup), conjugateElement g hg x = γ * y * γ⁻¹ →
      e₀ * x * e₀⁻¹ = y.1 := fun x y h => by
    have h' : g * x * g⁻¹ = γ.1 * y.1 * γ.1⁻¹ := congrArg Subtype.val h
    rw [he₀, show γ.1⁻¹ * g * x * (γ.1⁻¹ * g)⁻¹ = γ.1⁻¹ * (g * x * g⁻¹) * γ.1 by group, h']
    group
  have hm' := (hconj m _ hγm).trans (coe_toGroup_cuspShift _ _)
  have hl' := (hconj l _ hγl).trans (coe_toGroup_cuspShift _ _)
  rcases Int.isUnit_iff.1 hpu with rfl | rfl
  · exact ⟨e₀, he₀mem, by simpa using hm', n, j, hj, hl'⟩
  · refine ⟨halfTurn * e₀, fun x => ?_, ?_, -n, -j, hj.neg, ?_⟩
    · rw [show (halfTurn * e₀)⁻¹ * x * (halfTurn * e₀) =
        e₀⁻¹ * (halfTurn⁻¹ * x * halfTurn) * e₀ by group, ← he₀mem,
        ← halfTurn_conj_mem_iff (halfTurn⁻¹ * x * halfTurn),
        show halfTurn * (halfTurn⁻¹ * x * halfTurn) * halfTurn⁻¹ = x by group]
    · rw [show halfTurn * e₀ * m * (halfTurn * e₀)⁻¹ = halfTurn * (e₀ * m * e₀⁻¹) * halfTurn⁻¹ by
        group, hm', halfTurn_conj_translation]
      simp
    · rw [show halfTurn * e₀ * l * (halfTurn * e₀)⁻¹ = halfTurn * (e₀ * l * e₀⁻¹) * halfTurn⁻¹ by
        group, hl', halfTurn_conj_translation]
      simp [add_comm]

end Canon.UpperHalfSpace3.FigureEight

end
