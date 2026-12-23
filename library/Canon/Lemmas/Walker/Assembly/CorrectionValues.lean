/-
Walker's correction term of a Heegaard splitting on the surface minus a disc.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Walker.Frames.Inverse
import Canon.Lemmas.Walker.Perturbation.SmoothFamily
import Canon.Lemmas.Walker.Perturbation.TwistNormal
import Canon.Lemmas.Walker.Turning.Logarithm

/-!
# Correction terms on the surface minus a disc

The two handlebodies of a Heegaard splitting give sets of representations of the group `Γ` of the
surface.  Pulled back to the free group `F` of the surface minus a disc, they are the sets
`movedRestrictions`, and Walker's correction terms are those of these sets.

## Main results

* `ComparisonTheorems.Walker.mk_abelianRep_eq_iff`: a class of abelian representations has the characters
  `χ` and `χ⁻¹`.
* `ComparisonTheorems.Walker.mem_correctionValues_iff`: the correction terms on the two surfaces.
* `ComparisonTheorems.Walker.finsum_div_two_eq_sum_of_finite`: the sums over characters and over classes.
-/

open Function Matrix Set
open SU2Rep (RepSpace rotJ su2_normal_form)
open Casson.IsCassonOrientation

namespace ComparisonTheorems.Walker

open Casson

section Groups

variable {F Γ G : Type*} [Group F] [Group Γ] [Group G]

/-- The representations that extend along `j`. -/
def extendableReps (j : Γ →* G) : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  range fun ρ : G →* specialUnitaryGroup (Fin 2) ℂ => ρ.comp j

/-- The homomorphisms to the real numbers that extend along `j`. -/
def extendableClasses (j : Γ →* G) : Set (Additive Γ →+ ℝ) :=
  range fun u : Additive G →+ ℝ => u.comp j.toAdditive

/-- The integral of the Chern form, which is `8` times the intersection form, over the square with
the sides `v₁` and `-v₂` is `-8` times the intersection number of `v₁` and `v₂`. -/
theorem chernIntegral_eq {g : ℕ} (a b : Fin g → F) (v₁ v₂ : Additive F →+ ℝ) :
    8 * intersectionForm a b v₁ (-v₂) = -8 * intersectionForm a b v₁ v₂ := by
  have h : intersectionForm a b v₁ (-v₂) = -intersectionForm a b v₁ v₂ := by
    rw [intersectionForm, intersectionForm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [AddMonoidHom.neg_apply]; ring
  rw [h]
  ring

/-- The representations that extend along `j`, moved and pulled back. -/
theorem image_comp_image_extendableReps (p : F →* Γ) (j : Γ →* G)
    (φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (fun ρ => ρ.comp p) '' (φ '' extendableReps j) = movedRestrictions p j φ := by
  rw [extendableReps, ← range_comp, ← range_comp]
  rfl

/-- The representations that extend along `j`, pulled back. -/
theorem image_comp_extendableReps (p : F →* Γ) (j : Γ →* G) :
    (fun ρ => ρ.comp p) '' extendableReps j = movedRestrictions p j id :=
  (congrArg _ (image_id _).symm).trans (image_comp_image_extendableReps p j id)

/-- Two characters give conjugate abelian representations if and only if they are equal or inverse
to each other. -/
theorem mk_abelianRep_eq_iff {χ ψ : Γ →* Circle} :
    RepSpace.mk (abelianRep χ) = RepSpace.mk (abelianRep ψ) ↔ χ = ψ ∨ χ = ψ⁻¹ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, SU2Rep.conj k (abelianRep χ) = abelianRep ψ := Quotient.exact h
    have h1 (γ : Γ) : k.1 * (abelianRep χ γ).1 = (abelianRep ψ γ).1 * k.1 :=
      congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hk γ))
    have h00 (γ : Γ) : k.1 0 0 * χ γ = ψ γ * k.1 0 0 := by
      simpa [abelianRep, Gauge.coe_torusSU2, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (congrFun (h1 γ) 0) 0
    have h01 (γ : Γ) : k.1 0 1 * ((χ γ)⁻¹ : Circle) = ψ γ * k.1 0 1 := by
      simpa [abelianRep, Gauge.coe_torusSU2, Matrix.mul_apply, Fin.sum_univ_two] using
        congrFun (congrFun (h1 γ) 0) 1
    by_cases h0 : k.1 0 0 = 0
    · have h2 : k.1 0 1 ≠ 0 := fun h2 => by
        have := (su2_normal_form k).2.2
        simp [h0, h2] at this
      exact .inr (MonoidHom.ext fun γ => inv_eq_iff_eq_inv.1
        (Circle.ext (mul_left_cancel₀ h2 ((h01 γ).trans (mul_comm _ _)))))
    · exact .inl (MonoidHom.ext fun γ =>
        Circle.ext (mul_left_cancel₀ h0 ((h00 γ).trans (mul_comm _ _))))
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound ⟨rotJ, by rw [conj_rotJ_abelianRep, inv_inv]⟩

/-- A character of the surface minus a disc whose abelian representation comes from the surface is
the restriction of a character of the surface. -/
theorem exists_comp_eq_of_comp_eq_abelianRep {p : F →* Γ} (hp : Surjective p) {χ : F →* Circle}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : ρ.comp p = abelianRep χ) :
    ∃ χ' : Γ →* Circle, χ'.comp p = χ :=
  ⟨p.liftOfSurjective hp ⟨χ, fun γ hγ => Circle.ext (by
    have h1 : abelianRep χ γ = 1 := (DFunLike.congr_fun h γ).symm.trans
      ((congrArg ρ hγ).trans ρ.map_one)
    simpa [abelianRep, Gauge.coe_torusSU2] using
      congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) h1)⟩,
    p.liftOfRightInverse_comp _ _ _⟩

end Groups

section Values

variable {g : ℕ} {F Γ G G₁ G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₁] [Group G₂]
  {p : F →* Γ} {j : Γ →* G} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {c : FreeGroupBasis (Fin (2 * g)) F}
  {χ : Γ →* Circle} {r : ℝ}

/-- A homomorphism to the real numbers extends to a handlebody if the characters of all its
multiples do. -/
theorem exists_extendableClasses (x : FreeGroupBasis (Fin g) G) (hp : Surjective p)
    (hj : Surjective j) {v : Additive F →+ ℝ}
    (hv : ∀ s : ℝ, abelianRep (character (s • v)) ∈ movedRestrictions p j id) :
    ∃ w ∈ extendableClasses j, w.comp p.toAdditive = v := by
  obtain ⟨y, rfl⟩ := mem_range_basisLogarithm x (q := j.comp p) (hj.comp hp) hv
  exact ⟨_, ⟨(x.lift fun i => Multiplicative.ofAdd (y i)).toAdditiveLeft, rfl⟩, rfl⟩

/-- The abelian representations of a homomorphism that extends to a handlebody do so. -/
theorem abelianRep_character_mem {w : Additive Γ →+ ℝ} (hw : w ∈ extendableClasses j) (s : ℝ) :
    abelianRep (character (s • w.comp p.toAdditive)) ∈ movedRestrictions p j id := by
  obtain ⟨u, rfl⟩ := hw
  exact ⟨abelianRep (character (s • u)), rfl⟩

/-- With a representation its conjugates come from a handlebody. -/
theorem conj_mem_movedRestrictions
    {φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ k ρ, φ (SU2Rep.conj k ρ) = SU2Rep.conj k (φ ρ)) (k : specialUnitaryGroup (Fin 2) ℂ)
    {ρ : F →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ∈ movedRestrictions p j φ) :
    SU2Rep.conj k ρ ∈ movedRestrictions p j φ := by
  obtain ⟨σ, rfl⟩ := hρ
  exact ⟨SU2Rep.conj k σ, congrArg (·.comp p) (hφ k (σ.comp j))⟩

/-- The correction values of a class of representations of the surface: those of the characters
of the class that have logarithms on both handlebodies. -/
def correctionValues (c : FreeGroupBasis (Fin (2 * g)) F) (p : F →* Γ) (j₁ : Γ →* G₁)
    (j₂ : Γ →* G₂) (Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) (x : RepSpace Γ) :
    Set ℝ :=
  {r | ∃ v₁ ∈ extendableClasses j₁, ∃ v₂ ∈ extendableClasses j₂, character v₁ = character v₂ ∧
    RepSpace.mk (abelianRep (character v₁)) = x ∧
      IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id)
        ((character v₁).comp p) r}

/-- **The correction values** of the sets of representations that come from the handlebodies. -/
theorem mem_correctionValues_iff (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (h₁ : Surjective j₁) (h₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) :
    r ∈ correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) ↔
      IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id)
        (χ.comp p) r := by
  have h0 : movedRestrictions p j₁ (Φ 0) = movedRestrictions p j₁ id := by
    rw [hΦ.zero]
    rfl
  simp only [correctionValues, mem_ofPred_eq]
  constructor
  · rintro ⟨v₁, -, v₂, -, -, hx, h⟩
    obtain rfl | rfl := mk_abelianRep_eq_iff.1 hx.symm
    · exact h
    · exact h.inv (fun s k ρ hρ => conj_mem_movedRestrictions (hΦ.map_conj s) k hρ) fun k ρ hρ =>
        conj_mem_movedRestrictions (fun _ _ => rfl) k hρ
  · intro h
    have h' := h
    obtain ⟨w₁, w₂, N, hw₁, hχ₁, hw₂, hχ₂, -⟩ := h'
    obtain ⟨v₁, hv₁, rfl⟩ := exists_extendableClasses x₁ hp h₁ fun s => h0.le (hw₁ s)
    obtain ⟨v₂, hv₂, rfl⟩ := exists_extendableClasses x₂ hp h₂ hw₂
    obtain rfl : character v₁ = χ := (MonoidHom.cancel_right hp).1 hχ₁
    exact ⟨v₁, hv₁, v₂, hv₂, (MonoidHom.cancel_right hp).1 (hχ₁.trans hχ₂.symm), rfl, h⟩

/-- The correction term of a class is that of its characters. -/
theorem correctionValues_eq_singleton_iff (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (h₁ : Surjective j₁) (h₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) :
    correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) = {r} ↔
      ∀ r', IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id)
        (χ.comp p) r' ↔ r' = r :=
  Set.ext_iff.trans (forall_congr' fun _ =>
    iff_congr (mem_correctionValues_iff hΦ hp h₁ h₂ x₁ x₂) Iff.rfl)

/-- The correction terms of the common characters depend only on the classes of their abelian
representations. -/
theorem exists_forall_correctionValues_eq (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (h₁ : Surjective j₁) (h₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {A : Set (Γ →* Circle)} {I₀ : (F →* Circle) → ℝ}
    (hI₀ : ∀ χ ∈ A, ∀ r', IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s))
      (movedRestrictions p j₂ id) (χ.comp p) r' ↔ r' = I₀ (χ.comp p)) :
    ∃ I : RepSpace Γ → ℝ, ∀ χ ∈ A, I₀ (χ.comp p) = I (RepSpace.mk (abelianRep χ)) ∧
      correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) =
        {I (RepSpace.mk (abelianRep χ))} := by
  classical
  refine ⟨fun x => if h : ∃ r, correctionValues c p j₁ j₂ Φ x = {r} then
    h.choose else 0, fun χ hχ => ?_⟩
  have h0 := (correctionValues_eq_singleton_iff hΦ hp h₁ h₂ x₁ x₂).2 (hI₀ χ hχ)
  have h : ∃ r, correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) =
    {r} := ⟨_, h0⟩
  beta_reduce
  rw [dif_pos h]
  exact ⟨singleton_injective (h0.symm.trans h.choose_spec), h.choose_spec⟩

end Values

section Common

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂] {p : F →* Γ}
  {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- An abelian representation that `φ` fixes extends to a handlebody if and only if it comes from it
on the surface minus a disc. -/
theorem abelianRep_comp_mem_movedRestrictions_iff {G : Type*} [Group G] {j : Γ →* G}
    {φ : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hp : Surjective p) {χ : Γ →* Circle}
    (hφ : φ (abelianRep χ) = abelianRep χ) :
    abelianRep (χ.comp p) ∈ movedRestrictions p j φ ↔ abelianRep χ ∈ extendableReps j :=
  exists_congr fun _ => (MonoidHom.cancel_right (g₂ := abelianRep χ) hp).trans
    ⟨fun h => φ.injective (h.trans hφ.symm), fun h => (congrArg φ h).trans hφ⟩

/-- The common abelian representations of the two handlebodies, on the surface minus a disc. -/
theorem abelianRep_comp_mem_iff (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    {χ : Γ →* Circle} :
    abelianRep (χ.comp p) ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id ↔
      abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂ :=
  and_congr (abelianRep_comp_mem_movedRestrictions_iff hp
      (hΦ.map_reducible 1 (not_isIrreducible_abelianRep χ)))
    (abelianRep_comp_mem_movedRestrictions_iff (φ := 1) hp rfl)

/-- The characters of the common abelian representations on the surface minus a disc. -/
theorem setOf_abelianRep_mem_eq (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p) :
    {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id} =
      (fun χ : Γ →* Circle => χ.comp p) ''
        {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂} := by
  ext χ
  constructor
  · rintro ⟨h₁, σ, hσ⟩
    obtain ⟨χ', rfl⟩ := exists_comp_eq_of_comp_eq_abelianRep hp hσ
    exact ⟨χ', (abelianRep_comp_mem_iff hΦ hp).1 ⟨h₁, σ, hσ⟩, rfl⟩
  · rintro ⟨χ, h, rfl⟩
    exact (abelianRep_comp_mem_iff hΦ hp).2 h

open Classical in
/-- The sum over the abelian classes is half of the sum over their characters, if the function
vanishes at the central representations. -/
theorem sum_image_mk_abelianRep {Γ : Type*} [Group Γ] {B : Finset (Γ →* Circle)}
    (hB : ∀ χ ∈ B, χ⁻¹ ∈ B) {I : RepSpace Γ → ℝ}
    (hI : ∀ χ ∈ B, χ ^ 2 = 1 → I (RepSpace.mk (abelianRep χ)) = 0) :
    ∑ x ∈ B.image fun χ => RepSpace.mk (abelianRep χ), I x =
      (∑ χ ∈ B, I (RepSpace.mk (abelianRep χ))) / 2 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := B.image fun χ => RepSpace.mk (abelianRep χ))
    (fun χ hχ => Finset.mem_image_of_mem _ hχ), Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.1 hx
  have h : B.filter (fun ψ => RepSpace.mk (abelianRep ψ) = RepSpace.mk (abelianRep χ)) =
      {χ, χ⁻¹} := by
    ext ψ
    rw [Finset.mem_filter, mk_abelianRep_eq_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨And.right, fun h => ⟨h.elim (· ▸ hχ) (· ▸ hB χ hχ), h⟩⟩
  rw [h, Finset.sum_congr rfl fun ψ hψ => congrArg I (mk_abelianRep_eq_iff.2
    ((Finset.mem_insert.1 hψ).imp_right Finset.mem_singleton.1)), Finset.sum_const]
  by_cases h2 : χ ^ 2 = 1
  · rw [hI χ hχ h2, smul_zero, zero_div]
  · rw [Finset.card_pair fun h => h2 (by rw [pow_two]; nth_rw 2 [h]; rw [mul_inv_cancel]),
      nsmul_eq_mul, Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero]

/-- The sum over the common abelian classes is half of the sum over the common characters. -/
theorem finsum_div_two_eq_sum_of_finite (hΦ : IsStratifiedIsotopy Φ) (hp : Surjective p)
    (hB : {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂}.Finite)
    {X : Finset (RepSpace Γ)}
    (hX : ∀ x, x ∈ X ↔ ∃ χ, abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂ ∧
      RepSpace.mk (abelianRep χ) = x) {I₀ : (F →* Circle) → ℝ} {I : RepSpace Γ → ℝ}
    (hI : ∀ χ, abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂ →
      I₀ (χ.comp p) = I (RepSpace.mk (abelianRep χ)) ∧
        (χ ^ 2 = 1 → I (RepSpace.mk (abelianRep χ)) = 0)) :
    (∑ᶠ χ ∈ {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id}, I₀ χ) /
      2 = ∑ x ∈ X, I x := by
  classical
  have hX' : X = hB.toFinset.image fun χ => RepSpace.mk (abelianRep χ) := by
    ext x
    simp [hX]
  rw [setOf_abelianRep_mem_eq hΦ hp, finsum_mem_image fun _ _ _ _ h =>
      (MonoidHom.cancel_right hp).1 h, finsum_mem_eq_finite_toFinset_sum _ hB, hX',
    sum_image_mk_abelianRep (fun χ hχ => ?_) fun χ hχ => (hI χ (hB.mem_toFinset.1 hχ)).2]
  · exact congrArg (· / 2) (Finset.sum_congr rfl fun χ hχ => (hI χ (hB.mem_toFinset.1 hχ)).1)
  · rw [hB.mem_toFinset] at hχ ⊢
    obtain ⟨⟨σ, hσ⟩, τ, hτ⟩ := hχ
    exact ⟨⟨SU2Rep.conj rotJ σ, (congrArg (SU2Rep.conj rotJ) hσ).trans (conj_rotJ_abelianRep χ)⟩,
      SU2Rep.conj rotJ τ, (congrArg (SU2Rep.conj rotJ) hτ).trans (conj_rotJ_abelianRep χ)⟩

end Common

end ComparisonTheorems.Walker
