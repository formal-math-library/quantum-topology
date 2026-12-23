import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable

open CategoryTheory PointedTop MatrixGroupSpectrum OnePoint Topology

noncomputable section

namespace Models.CirclePair

/-- The pairing `Sⁿ ∧ S¹ → S¹⁺ⁿ`, `u ∧ a ↦ (a, u)`. -/
noncomputable def circlePair (n : ℕ) :
    Pairing ((sphere ℝ).level n) ((sphere ℝ).level 1) ((sphere ℝ).level (1 + n)) :=
  ((sphere ℝ).σPairing 1 n (1 + n) rfl).swap

/-- The coordinate splitting `Fin 1 ⊕ Fin n ≃ Fin (1 + n)`. -/
noncomputable def split (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (1 + n) :=
  finSumFinEquiv.trans (finCongr (rfl : 1 + n = 1 + n))

/-- Off the wedge, the pairing concatenates coordinates. -/
theorem circlePair_coe (n : ℕ) (u : Fin n → ℝ) (a : Fin 1 → ℝ) :
    (circlePair n).toFun (u : OnePoint (Fin n → ℝ)) (a : OnePoint (Fin 1 → ℝ)) =
      ((Sum.elim a u ∘ (split n).symm : Fin (1 + n) → ℝ) : OnePoint (Fin (1 + n) → ℝ)) :=
  rfl

/-- The pairing is injective off the wedge. -/
theorem circlePair_coe_inj (n : ℕ) {u u' : Fin n → ℝ} {a a' : Fin 1 → ℝ}
    (h : (circlePair n).toFun (u : OnePoint (Fin n → ℝ)) (a : OnePoint (Fin 1 → ℝ)) =
      (circlePair n).toFun (u' : OnePoint (Fin n → ℝ)) (a' : OnePoint (Fin 1 → ℝ))) :
    u = u' ∧ a = a' := by
  rw [circlePair_coe, circlePair_coe] at h
  have h1 := OnePoint.coe_injective h
  have h2 : Sum.elim a u = Sum.elim a' u' := funext fun s => by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h1 (split n s)
  exact ⟨funext fun i => congrFun h2 (Sum.inr i), funext fun i => congrFun h2 (Sum.inl i)⟩

/-- The pairing is onto `S¹⁺ⁿ`. -/
theorem circlePair_surjective (n : ℕ) :
    Function.Surjective fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin 1 → ℝ) =>
      ((circlePair n).toFun p.1 p.2 : OnePoint (Fin (1 + n) → ℝ)) := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), (circlePair n).base_left _⟩
  | coe w =>
    refine ⟨(((w ∘ split n ∘ Sum.inr : Fin n → ℝ) : OnePoint (Fin n → ℝ)),
      ((w ∘ split n ∘ Sum.inl : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))), ?_⟩
    refine (circlePair_coe n _ _).trans (congrArg OnePoint.some (funext fun i => ?_))
    have : Sum.elim (w ∘ split n ∘ Sum.inl) (w ∘ split n ∘ Sum.inr) = w ∘ split n :=
      Sum.elim_comp_inl_inr (w ∘ split n)
    simp only [Function.comp_apply]
    rw [this]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- The pairing `Sⁿ ∧ S¹ → S¹⁺ⁿ` is universal: `S¹⁺ⁿ` is the smash product `Sⁿ ∧ S¹`. -/
theorem circlePair_isUniversal (n : ℕ) : (circlePair n).IsUniversal := by
  intro N ψ
  let F : OnePoint (Fin n → ℝ) × OnePoint (Fin 1 → ℝ) → OnePoint (Fin (1 + n) → ℝ) :=
    fun p => (circlePair n).toFun p.1 p.2
  have hc : Continuous F := (circlePair n).continuous_toFun
  have hs : Function.Surjective F := circlePair_surjective n
  have hq : IsQuotientMap F := hc.isClosedMap.isQuotientMap hc hs
  have wedge : ∀ p : OnePoint (Fin n → ℝ) × OnePoint (Fin 1 → ℝ), F p = ∞ →
      ψ.toFun p.1 p.2 = N.base := by
    rintro ⟨u, a⟩ h
    induction u using OnePoint.rec with
    | infty => exact ψ.base_left a
    | coe u =>
      induction a using OnePoint.rec with
      | infty => exact ψ.base_right _
      | coe a => exact absurd h (OnePoint.coe_ne_infty _)
  have fibre : ∀ p q, F p = F q → ψ.toFun p.1 p.2 = ψ.toFun q.1 q.2 := by
    rintro ⟨u, a⟩ ⟨u', a'⟩ h
    by_cases hp : F (u, a) = ∞
    · exact (wedge _ hp).trans (wedge _ (h ▸ hp)).symm
    · induction u using OnePoint.rec with
      | infty => exact absurd ((circlePair n).base_left a) hp
      | coe u =>
      induction a using OnePoint.rec with
      | infty => exact absurd ((circlePair n).base_right _) hp
      | coe a =>
      induction u' using OnePoint.rec with
      | infty => exact absurd (h.trans ((circlePair n).base_left _)) hp
      | coe u' =>
      induction a' using OnePoint.rec with
      | infty => exact absurd (h.trans ((circlePair n).base_right _)) hp
      | coe a' =>
      obtain ⟨rfl, rfl⟩ := circlePair_coe_inj n h
      rfl
  let g₀ : OnePoint (Fin (1 + n) → ℝ) → N := fun y =>
    ψ.toFun (Function.surjInv hs y).1 (Function.surjInv hs y).2
  have hg₀ : ∀ p, g₀ (F p) = ψ.toFun p.1 p.2 := fun p =>
    fibre _ _ (Function.surjInv_eq hs (F p))
  have hcont : Continuous g₀ := by
    rw [hq.continuous_iff]
    have : g₀ ∘ F = fun p => ψ.toFun p.1 p.2 := funext hg₀
    rw [this]
    exact ψ.continuous_toFun
  have hbase : g₀ ∞ = N.base := (hg₀ (∞, ∞)).trans (ψ.base_left _)
  refine ⟨⟨⟨g₀, hcont⟩, hbase⟩, fun u a => hg₀ (u, a), fun g' h' => ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun y => ?_)
  obtain ⟨p, rfl⟩ := hs y
  exact (h' p.1 p.2).trans (hg₀ p).symm

/-- The sequential spectrum `{S¹⁺ⁿ}`: level `n` is `S¹⁺ⁿ`, structure maps those of the sphere
spectrum, `S¹⁺ⁿ ∧ Sᵐ → S¹⁺ⁿ⁺ᵐ`, no group acting. -/
noncomputable def circleSpec : MatrixGroupSpectrum.{0} ℝ natGroup where
  X n := OnePoint (Fin (1 + n) → ℝ)
  base _ := ∞
  act _ _ x := x
  σ n m k h x v := (sphere ℝ).σ (1 + n) m (1 + k) (by omega) x v
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := (sphere ℝ).continuous_σ (1 + n) m (1 + k) (by omega)
  σ_base n m k h v := (sphere ℝ).σ_base (1 + n) m (1 + k) (by omega) v
  σ_infty n m k h x := (sphere ℝ).σ_infty (1 + n) m (1 + k) (by omega) x
  σ_zero n x := (sphere ℝ).σ_zero (1 + n) x
  σ_assoc n m p k l h₁ h₂ x a b :=
    (sphere ℝ).σ_assoc (1 + n) m p (1 + k) (1 + l) (by omega) (by omega) x a b
  σ_equivariant n m k h A B C hC x v := by
    have hB : (B : Matrix (Fin m) (Fin m) ℝ) = 1 := Submonoid.mem_bot.1 B.2
    rw [hB]
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v =>
      simp only [map_some, Matrix.one_mulVec]
      rfl

/-- Off the wedge, the sphere spectrum's structure map concatenates coordinates. -/
theorem sphere_σ_coe (n m : ℕ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (sphere ℝ).σ n m (n + m) rfl (u : OnePoint (Fin n → ℝ)) (v : OnePoint (Fin m → ℝ)) =
      ((Fin.append u v : Fin (n + m) → ℝ) : OnePoint (Fin (n + m) → ℝ)) := by
  refine congrArg OnePoint.some (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [finCongr_refl, Equiv.trans_refl, Function.comp_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
      Sum.elim_inr, Fin.append_left, Fin.append_right]

/-- The structure maps of `{S¹⁺ⁿ}` are those of `{Sⁿ ∧ S¹}`: `(u ∧ a) ∧ v ↦ (u ∧ v) ∧ a`. -/
theorem circleSpec_σ_smash (n m : ℕ) (u : (sphere ℝ).X n) (a : (sphere ℝ).level 1)
    (v : OnePoint (Fin m → ℝ)) :
    circleSpec.σ n m (n + m) rfl ((circlePair n).toFun u a) v =
      (circlePair (n + m)).toFun ((sphere ℝ).σ n m (n + m) rfl u v) a := by
  induction a using OnePoint.rec with
  | infty => rfl
  | coe a =>
  induction u using OnePoint.rec with
  | infty => rfl
  | coe u =>
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
  show (sphere ℝ).σ (1 + n) m (1 + (n + m)) (by omega)
      ((sphere ℝ).σ 1 n (1 + n) rfl (a : OnePoint (Fin 1 → ℝ)) (u : OnePoint (Fin n → ℝ)))
      (v : OnePoint (Fin m → ℝ)) =
    (sphere ℝ).σ 1 (n + m) (1 + (n + m)) rfl (a : OnePoint (Fin 1 → ℝ))
      ((sphere ℝ).σ n m (n + m) rfl (u : OnePoint (Fin n → ℝ)) (v : OnePoint (Fin m → ℝ)))
  exact ((sphere ℝ).σ_assoc 1 n m (1 + n) (1 + (n + m)) rfl (by omega)
    (a : OnePoint (Fin 1 → ℝ)) u v).trans (congrArg ((sphere ℝ).σ 1 (n + m) (1 + (n + m)) rfl
      (a : OnePoint (Fin 1 → ℝ))) (sphere_σ_coe n m u v).symm)

end Models.CirclePair
