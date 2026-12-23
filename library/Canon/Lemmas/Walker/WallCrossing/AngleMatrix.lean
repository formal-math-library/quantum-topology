/-
The derivative of a map of representations along the diagonal ones.
-/
import Canon.Lemmas.Walker.Meeting.Matrix
import Canon.Lemmas.Walker.WallCrossing.LetterVelocity
import Canon.Lemmas.Walker.WallCrossing.MeetCleanly

/-!
# The matrix of the angles

At an abelian representation the derivative of a smooth map of representations that commutes with
conjugation maps diagonal velocities to diagonal ones.  On the letters it is given by a real matrix.
This matrix does not change if the map is followed by a stratified isotopy.

## Main results

* `ComparisonTheorems.Walker.HasAngleMatrix.isotopy`
* `ComparisonTheorems.Walker.HasAngleMatrix.eq_zero`: transverse diagonal velocities.
-/

open Matrix SU2Rep Set Function
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ} {κ Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂]

variable {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A map with a smooth left inverse, followed by a stratified isotopy, has a smooth left
inverse. -/
theorem IsStratifiedIsotopy.exists_leftInverse (hΦ : IsStratifiedIsotopy Φ) (t : ℝ) {c : G}
    (hl : ∃ (k : ℕ) (δ : Fin k → Γ) (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ L ∧ ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ c).1 p q) :
    ∃ (k : ℕ) (δ : Fin k → Γ) (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (Φ t (f σ) (δ l)).1 p q) = fun p q => (σ c).1 p q := by
  obtain ⟨k, δ, L, hL, hLf⟩ := hl
  choose m ε E hE hEΦ using fun i => hΦ.smooth_symm (δ i)
  let e := Fintype.equivFin ((i : Fin k) × Fin (m i))
  let ε' : (i : Fin k) × Fin (m i) → Γ := fun s => ε s.1 s.2
  refine ⟨_, ε' ∘ e.symm, fun z => L fun i => E i (t, fun j => z (e ⟨i, j⟩)), ?_, fun σ => ?_⟩
  · exact hL.comp (contDiff_pi.2 fun i => (hE i).comp
      (contDiff_const.prodMk (contDiff_pi.2 fun j => contDiff_apply ℝ _ _)))
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [← hLf]
    refine congrArg L (funext fun i => (hEΦ i t (Φ t (f σ))).trans ?_)
    simp only [Equiv.symm_apply_apply]

/-- **A stratified isotopy does not change the matrix of the angles.** -/
theorem HasAngleMatrix.isotopy (hΦ : IsStratifiedIsotopy Φ) (t : ℝ)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ)) {y : κ → Γ}
    {x : FreeGroupBasis (Fin g) G} {α : G →* Circle} {χ : Γ →* Circle}
    (h : f (abelianRep α) = abelianRep χ) {D : Matrix κ (Fin g) ℝ}
    (hD : HasAngleMatrix y f x (abelianRep α) D) :
    HasAngleMatrix y (fun σ => Φ t (f σ)) x (abelianRep α) D := by
  intro θ
  obtain ⟨σ, Y, X, h0, hY, hX, hYθ, hXD⟩ := hD θ
  obtain ⟨N, hN, -⟩ := exists_normalMap_of_family (smoothFamily_const hf) (fun _ => hfc) x
  refine ⟨σ, Y, X, h0, hY, hasVelocity_of_reducible hΦ.smooth (fun ρ => hΦ.map_reducible t) hX
    (c := 0) (fun γ => ?_) (fun γ => ?_), hYθ, hXD⟩
  · rw [h0, h]
    simp [abelianRep, Gauge.coe_torusSU2]
  · have h1 : (fun i => Y (x i) 0 1) = 0 := funext fun i => by simp [hYθ, su2Mat]
    rw [hN 0 α σ Y X h0 hY hX γ, h1, map_zero, zero_mul]
    rfl

/-- The velocity of the image of a curve with diagonal velocity is given by the matrix of the
angles. -/
theorem HasAngleMatrix.im_apply
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    {y : κ → Γ} {x : FreeGroupBasis (Fin g) G} {α : G →* Circle} {D : Matrix κ (Fin g) ℝ}
    (hD : HasAngleMatrix y f x (abelianRep α) D) {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ}
    {Y : G → Matrix (Fin 2) (Fin 2) ℂ} {X : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : σ 0 = abelianRep α) (hY : HasVelocity σ Y) (hX : HasVelocity (fun s => f (σ s)) X)
    (hd : ∀ i, Y (x i) 0 1 = 0) (p : κ) :
    (X (y p) 0 0).im = (D *ᵥ fun i => (Y (x i) 0 0).im) p := by
  obtain ⟨M, hM, -⟩ := exists_velocityMap_basis (smoothFamily_const hf) x
  obtain ⟨σ', Y', X', h0', hY', hX', hYθ', hXD'⟩ := hD fun i => (Y (x i) 0 0).im
  have h1 : (fun i => Y' (x i)) = fun i => Y (x i) := funext fun i => by
    rw [hYθ', eq_su2Mat_of_mem (hY.mem_su2 (x i)), hd]
    simp [su2Mat]
  rw [← hXD', hX'.unique (hM 0 α σ' Y' h0' hY'), h1, hX.unique (hM 0 α σ Y h0 hY)]

variable {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Diagonal velocities with the same image vanish**, if the common matrix of the angles of two
maps is invertible. -/
theorem HasAngleMatrix.eq_zero
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    {y : Fin g × Fin 2 → Γ} {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    {α : G₁ →* Circle} {β : G₂ →* Circle} {D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ}
    (hD₁ : HasAngleMatrix y f x₁ (abelianRep α) (of fun p j => D p (sides g (Sum.inl j))))
    (hD₂ : HasAngleMatrix y h x₂ (abelianRep β) (of fun p j => -D p (sides g (Sum.inr j))))
    (hD : D.det ≠ 0) {σ : ℝ → G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    {τ : ℝ → G₂ →* specialUnitaryGroup (Fin 2) ℂ} {Y₁ : G₁ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y₂ : G₂ → Matrix (Fin 2) (Fin 2) ℂ} {X : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : σ 0 = abelianRep α) (hτ : τ 0 = abelianRep β) (hY₁ : HasVelocity σ Y₁)
    (hY₂ : HasVelocity τ Y₂) (hX₁ : HasVelocity (fun s => f (σ s)) X)
    (hX₂ : HasVelocity (fun s => h (τ s)) X) (hd₁ : ∀ i, Y₁ (x₁ i) 0 1 = 0)
    (hd₂ : ∀ i, Y₂ (x₂ i) 0 1 = 0) : (∀ i, Y₁ (x₁ i) = 0) ∧ ∀ i, Y₂ (x₂ i) = 0 := by
  let w : Fin g ⊕ Fin g → ℝ :=
    Sum.elim (fun i => (Y₁ (x₁ i) 0 0).im) fun i => (Y₂ (x₂ i) 0 0).im
  have h1 : D *ᵥ (w ∘ (sides g).symm) = 0 := funext fun p => by
    have h2 := hD₁.im_apply hf hσ hY₁ hX₁ hd₁ p
    have h3 := hD₂.im_apply hh hτ hY₂ hX₂ hd₂ p
    simp only [mulVec, dotProduct, of_apply, neg_mul, Finset.sum_neg_distrib] at h2 h3
    rw [mulVec, dotProduct, ← Equiv.sum_comp (sides g), Fintype.sum_sum_type]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, w, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply]
    linear_combination h3 - h2
  have h2 : w = 0 := funext fun s => by
    have h3 := congrFun (eq_zero_of_mulVec_eq_zero hD h1) (sides g s)
    simpa using h3
  constructor
  · intro i
    have h3 : (Y₁ (x₁ i) 0 0).im = 0 := congrFun h2 (Sum.inl i)
    rw [eq_su2Mat_of_mem (hY₁.mem_su2 (x₁ i)), h3, hd₁]
    exact su2Mat_eq_zero_iff.2 ⟨rfl, rfl, rfl⟩
  · intro i
    have h3 : (Y₂ (x₂ i) 0 0).im = 0 := congrFun h2 (Sum.inr i)
    rw [eq_su2Mat_of_mem (hY₂.mem_su2 (x₂ i)), h3, hd₂]
    exact su2Mat_eq_zero_iff.2 ⟨rfl, rfl, rfl⟩

end ComparisonTheorems.Walker
