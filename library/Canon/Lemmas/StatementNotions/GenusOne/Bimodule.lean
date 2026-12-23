/-
Resolutions of bimodules over two algebras.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Resolution

/-!
# Resolutions of bimodules

Lemmas only: a bimodule over `B` and `A` is a module over the tensor product of `B` with the
opposite of `A`.

## Main results

* `StatementNotions.GenusOne.exists_bimodule_resolution`: **resolutions of bimodules**, to which the
  semilinear endomorphisms lift after a flat base change.
-/

universe u

open CategoryTheory LinearMap MulOpposite
open scoped TensorProduct

namespace StatementNotions.GenusOne

section RingHom

variable {R S B C : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C]

/-- Ring homomorphisms with commuting images that agree on `R` give a ring homomorphism on the
tensor product. -/
theorem exists_ringHom_tensor {T : Type*} [Ring T] (f : S →+* T) (hf : ∀ s t, Commute (f s) t)
    (g : B →+* T) (h : C →+* T) (hg : ∀ r, g (algebraMap R B r) = f (algebraMap R S r))
    (hh : ∀ r, h (algebraMap R C r) = f (algebraMap R S r)) (hgh : ∀ b c, Commute (g b) (h c)) :
    ∃ F : S ⊗[R] (B ⊗[R] C) →+* T, ∀ s b c, F (s ⊗ₜ (b ⊗ₜ c)) = f s * (g b * h c) := by
  let _ : Algebra S T := f.toAlgebra' fun s t => hf s t
  let _ : Algebra R T := (f.comp (algebraMap R S)).toAlgebra' fun r t => hf _ t
  have : IsScalarTower R S T := .of_algebraMap_eq fun r => rfl
  let g' : B →ₐ[R] T := { g with commutes' := hg }
  let h' : C →ₐ[R] T := { h with commutes' := hh }
  exact ⟨(Algebra.TensorProduct.lift (Algebra.ofId S T) (Algebra.TensorProduct.lift g' h' hgh)
    fun s x => hf s _).toRingHom, fun s b c => by simp; rfl⟩

variable (R S) in
/-- The extension of an algebra map. -/
def extendAlgHom (f : B →ₐ[R] C) : S ⊗[R] B →ₐ[S] S ⊗[R] C :=
  Algebra.TensorProduct.map (AlgHom.id S S) f

/-- Endomorphisms of the extensions of two algebras that agree on `S` give an endomorphism of the
extension of their tensor product. -/
theorem exists_ringHom_extend (ψ : S →+* S) (η : S ⊗[R] B →+* S ⊗[R] B)
    (θ : S ⊗[R] C →+* S ⊗[R] C) (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) :
    ∃ Θ : S ⊗[R] (B ⊗[R] C) →+* S ⊗[R] (B ⊗[R] C),
      (∀ b, Θ (extendAlgHom R S Algebra.TensorProduct.includeLeft b) =
        extendAlgHom R S Algebra.TensorProduct.includeLeft (η b)) ∧
      ∀ c, Θ (extendAlgHom R S Algebra.TensorProduct.includeRight c) =
        extendAlgHom R S Algebra.TensorProduct.includeRight (θ c) := by
  let i : S ⊗[R] B →ₐ[S] S ⊗[R] (B ⊗[R] C) := extendAlgHom R S Algebra.TensorProduct.includeLeft
  let j : S ⊗[R] C →ₐ[S] S ⊗[R] (B ⊗[R] C) := extendAlgHom R S Algebra.TensorProduct.includeRight
  have hi : ∀ s b, i (s ⊗ₜ b) = s ⊗ₜ (b ⊗ₜ 1) := fun _ _ => rfl
  have hj : ∀ s c, j (s ⊗ₜ c) = s ⊗ₜ (1 ⊗ₜ c) := fun _ _ => rfl
  have hij : ∀ b c, Commute (i b) (j c) := fun b c => by
    induction b with
    | zero => simp
    | add b b' hb hb' => simpa using hb.add_left hb'
    | tmul s b =>
      induction c with
      | zero => simp
      | add c c' hc hc' => simpa using hc.add_right hc'
      | tmul t c => simp [hi, hj, commute_iff_eq, mul_comm s]
  have h₁ : ∀ r, i (η (1 ⊗ₜ algebraMap R B r)) = ψ (algebraMap R S r) ⊗ₜ 1 := fun r => by
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hη, hi, Algebra.TensorProduct.one_def]
  have h₂ : ∀ r, j (θ (1 ⊗ₜ algebraMap R C r)) = ψ (algebraMap R S r) ⊗ₜ 1 := fun r => by
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, hθ, hj, Algebra.TensorProduct.one_def]
  obtain ⟨Θ, hΘ⟩ := exists_ringHom_tensor (R := R) ((algebraMap S (S ⊗[R] (B ⊗[R] C))).comp ψ)
    (fun s t => Algebra.commute_algebraMap_left (ψ s) t)
    ((i : S ⊗[R] B →+* _).comp (η.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toRingHom))
    ((j : S ⊗[R] C →+* _).comp (θ.comp
      (Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C).toRingHom))
    h₁ h₂ fun b c => hij _ _
  refine ⟨Θ, fun b => ?_, fun c => ?_⟩
  · induction b with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']
    | tmul s b =>
      have h₃ : η (s ⊗ₜ b) = ψ s ⊗ₜ 1 * η (1 ⊗ₜ b) := by simp [← hη, ← map_mul]
      rw [h₃, map_mul]
      refine (hΘ s b 1).trans (congrArg (_ * ·) ?_)
      rw [map_one, mul_one]
      rfl
  · induction c with
    | zero => simp
    | add c c' hc hc' => simp only [map_add, hc, hc']
    | tmul s c =>
      have h₃ : θ (s ⊗ₜ c) = ψ s ⊗ₜ 1 * θ (1 ⊗ₜ c) := by simp [← hθ, ← map_mul]
      rw [h₃, map_mul]
      refine (hΘ s 1 c).trans (congrArg (_ * ·) ?_)
      rw [map_one, one_mul]
      rfl

end RingHom

section Semilinear

variable {R S B C P Y : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B]
  [Ring C] [Algebra R C] [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]
  [Module C P] [IsScalarTower R C P] [AddCommGroup Y] [Module R Y] [Module B Y]
  [IsScalarTower R B Y] [Module C Y] [IsScalarTower R C Y]

theorem extendAlgHom_smul {f : B →ₐ[R] C} (hf : ∀ b (p : P), f b • p = b • p) (b : S ⊗[R] B)
    (x : Extend R S P) : extendAlgHom R S f b • x = b • x := by
  induction b with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, add_smul, hb, hb']
  | tmul s b =>
    induction x using Extend.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, hx, hy]
    | tmul t p =>
      refine (Extend.tmul_smul_tmul R s t (f b) p).trans ?_
      rw [hf, Extend.tmul_smul_tmul]

variable [Module (B ⊗[R] C) P] [IsScalarTower R (B ⊗[R] C) P] [Module (B ⊗[R] C) Y]
  [IsScalarTower R (B ⊗[R] C) Y]

omit [IsScalarTower R B Y] [IsScalarTower R C Y] [IsScalarTower R (B ⊗[R] C) Y] [Module R Y] in
theorem map_smul_of_tmul (hY : ∀ (b : B) (c : C) (y : Y), (b ⊗ₜ[R] c) • y = b • c • y)
    (w : Y →ₗ[B] Y) (hw : ∀ (c : C) y, w (c • y) = c • w y) (x : B ⊗[R] C) (y : Y) :
    w (x • y) = x • w y := by
  induction x with
  | zero => simp
  | add x x' h h' => simp only [add_smul, map_add, h, h']
  | tmul b c => rw [hY, map_smul, hw, hY]

/-- An endomorphism that is semilinear for two commuting actions lifts to a resolution over the
tensor product. -/
theorem HasLifts.exists_lift (hP : ∀ (b : B) (c : C) (p : P), (b ⊗ₜ[R] c) • p = b • c • p)
    (hY : ∀ (b : B) (c : C) (y : Y), (b ⊗ₜ[R] c) • y = b • c • y)
    {γ d : P →ₗ[B ⊗[R] C] P} {ε : P →ₗ[B ⊗[R] C] Y}
    (H : HasLifts (Extend.map R S γ) (Extend.map R S d) (Extend.map R S ε))
    (ψ : S →+* S) (η : S ⊗[R] B →+* S ⊗[R] B) (θ : S ⊗[R] C →+* S ⊗[R] C)
    (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1) (hθ : ∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (φ : Extend R S Y →ₛₗ[η] Extend R S Y) (hφ : ∀ (c : S ⊗[R] C) y, φ (c • y) = θ c • φ y) :
    ∃ σ : Extend R S P →ₛₗ[η] Extend R S P, (∀ (c : S ⊗[R] C) p, σ (c • p) = θ c • σ p) ∧
      (∀ p, Extend.map R S ε (σ p) = φ (Extend.map R S ε p)) ∧
      (∀ p, σ (Extend.map R S γ p) = Extend.map R S γ (σ p)) ∧
      ∀ p, σ (Extend.map R S d p) = Extend.map R S d (σ p) := by
  obtain ⟨Θ, hΘB, hΘC⟩ := exists_ringHom_extend ψ η θ hη hθ
  have hPB (b) (x : Extend R S P) :=
    extendAlgHom_smul (S := S) (f := (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C))
      (P := P) (fun b p => (hP b 1 p).trans (by rw [one_smul])) b x
  have hPC (c) (x : Extend R S P) :=
    extendAlgHom_smul (S := S) (f := (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C))
      (P := P) (fun c p => (hP 1 c p).trans (one_smul _ _)) c x
  have hYB (b) (x : Extend R S Y) :=
    extendAlgHom_smul (S := S) (f := (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] C))
      (P := Y) (fun b p => (hY b 1 p).trans (by rw [one_smul])) b x
  have hYC (c) (x : Extend R S Y) :=
    extendAlgHom_smul (S := S) (f := (Algebra.TensorProduct.includeRight : C →ₐ[R] B ⊗[R] C))
      (P := Y) (fun c p => (hY 1 c p).trans (one_smul _ _)) c x
  obtain ⟨σ, h₁, h₂, h₃⟩ := H Θ
    { toFun := φ
      map_add' := map_add φ
      map_smul' := fun x y => by
        induction x with
        | zero => simp
        | add x x' h h' => simp only [add_smul, map_add, h, h']
        | tmul s x =>
          induction x with
          | zero => simp
          | add x x' h h' => simp only [TensorProduct.tmul_add, add_smul, map_add, h, h']
          | tmul b c =>
            have h : s ⊗ₜ[R] (b ⊗ₜ[R] c) =
                extendAlgHom R S Algebra.TensorProduct.includeLeft (s ⊗ₜ b) *
                  extendAlgHom R S Algebra.TensorProduct.includeRight (1 ⊗ₜ c) := by
              simp [extendAlgHom]
            rw [h, mul_smul, hYB, hYC, map_smulₛₗ, hφ, map_mul, hΘB, hΘC, mul_smul, hYB, hYC] }
  refine ⟨{ toFun := σ, map_add' := map_add σ, map_smul' := fun b p => ?_ }, fun c p => ?_,
    h₁, h₂, h₃⟩
  · rw [← hPB, map_smulₛₗ, hΘB, hPB]
  · change σ _ = _ • σ _
    rw [← hPC, map_smulₛₗ, hΘC, hPC]

end Semilinear

section Resolution

variable {R A B : Type u} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **Resolutions of bimodules.** -/
theorem exists_bimodule_resolution (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    [IsNoetherianRing R] [Module.Finite R A] [Module.Projective R A] [Module.Finite R B]
    [Module.Projective R B] (m : ℕ) (Y : Type u) [AddCommGroup Y] [Module R Y] [Module.Finite R Y]
    [Module B Y] [IsScalarTower R B Y] [Module Aᵐᵒᵖ Y] [IsScalarTower R Aᵐᵒᵖ Y]
    [SMulCommClass B Aᵐᵒᵖ Y] (hY : HasProjectiveDimensionLT (ModuleCat.of R Y) (m + 1)) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (_ : Module B P) (_ : IsScalarTower R B P)
      (_ : Module Aᵐᵒᵖ P) (_ : IsScalarTower R Aᵐᵒᵖ P) (_ : SMulCommClass B Aᵐᵒᵖ P)
      (γ d : P →ₗ[B] P) (ε : P →ₗ[B] Y) (π : ℕ → P →ₗ[B] P) (n : ℕ), Module.Finite R P ∧
      Module.Projective R P ∧ IsTotalResolution γ d ε π n ∧
      (∀ (a : A) p, γ (op a • p) = op a • γ p) ∧ (∀ (a : A) p, d (op a • p) = op a • d p) ∧
      (∀ (a : A) p, ε (op a • p) = op a • ε p) ∧
      (∀ w : Y →ₗ[B] Y, (∀ (a : A) y, w (op a • y) = op a • w y) → ∃ u : P →ₗ[B] P,
        (∀ (a : A) p, u (op a • p) = op a • u p) ∧ (∀ p, ε (u p) = w (ε p)) ∧
        (∀ p, u (γ p) = γ (u p)) ∧ ∀ p, u (d p) = d (u p)) ∧
      ∀ (ψ : S →+* S) (θ : S ⊗[R] A →+* S ⊗[R] A) (η : S ⊗[R] B →+* S ⊗[R] B),
        (∀ s, θ (s ⊗ₜ 1) = ψ s ⊗ₜ 1) → (∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1) →
        ∀ φ : Extend R S Y →ₛₗ[η] Extend R S Y, (∀ a y, φ (op a • y) = op (θ a) • φ y) →
          ∃ σ : Extend R S P →ₛₗ[η] Extend R S P, (∀ a p, σ (op a • p) = op (θ a) • σ p) ∧
            (∀ p, Extend.map R S ε (σ p) = φ (Extend.map R S ε p)) ∧
            (∀ p, σ (Extend.map R S γ p) = Extend.map R S γ (σ p)) ∧
            ∀ p, σ (Extend.map R S d p) = Extend.map R S d (σ p) := by
  let _ : Module (B ⊗[R] Aᵐᵒᵖ) Y := TensorProduct.Algebra.module
  have : IsScalarTower R (B ⊗[R] Aᵐᵒᵖ) Y := ⟨fun r x y =>
    LinearMap.congr_fun (map_smul TensorProduct.Algebra.moduleAux r x) y⟩
  have : Module.Projective R Aᵐᵒᵖ := .of_equiv (opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ)
  obtain ⟨P, _, _, _, _, γ, d, ε, π, n, _, _, H, hl, hl'⟩ :=
    exists_isTotalResolution R S (Λ := B ⊗[R] Aᵐᵒᵖ) m Y hY
  let _ : Module B P :=
    .compHom P (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] Aᵐᵒᵖ).toRingHom
  let _ : Module Aᵐᵒᵖ P :=
    .compHom P (Algebra.TensorProduct.includeRight : Aᵐᵒᵖ →ₐ[R] B ⊗[R] Aᵐᵒᵖ).toRingHom
  have hP : ∀ (b : B) (a : Aᵐᵒᵖ) (p : P), (b ⊗ₜ[R] a) • p = b • a • p := fun b a p => by
    refine Eq.trans ?_ (mul_smul (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) ((1 : B) ⊗ₜ[R] a) p)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have : IsScalarTower R B P := ⟨fun r b p => smul_assoc r (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) p⟩
  have : IsScalarTower R Aᵐᵒᵖ P := ⟨fun r a p =>
    (congrArg (· • p) (TensorProduct.tmul_smul r (1 : B) a)).trans
      (smul_assoc r ((1 : B) ⊗ₜ[R] a) p)⟩
  have : SMulCommClass B Aᵐᵒᵖ P := ⟨fun b a p => by
    refine (hP b a p).symm.trans (Eq.trans ?_ (mul_smul ((1 : B) ⊗ₜ[R] a) (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) p))
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]⟩
  let f : (P →ₗ[B ⊗[R] Aᵐᵒᵖ] P) → P →ₗ[B] P := fun g =>
    { toFun := g, map_add' := map_add g, map_smul' := fun b p => map_smul g (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) p }
  have hf : ∀ g (a : A) p, f g (op a • p) = op a • f g p := fun g a p =>
    map_smul g ((1 : B) ⊗ₜ[R] op a) p
  let e : P →ₗ[B] Y :=
    { toFun := ε, map_add' := map_add ε, map_smul' := fun b p =>
        (map_smul ε (b ⊗ₜ[R] (1 : Aᵐᵒᵖ)) p).trans (congrArg (b • ·) (one_smul Aᵐᵒᵖ (ε p))) }
  refine ⟨P, _, _, _, ‹_›, _, ‹_›, ‹_›, f γ, f d, e, fun k => f (π k), n, ‹_›, ‹_›,
    ⟨H.1, H.2, H.3, H.4, H.5, H.6, H.7, H.8, H.9, H.10, H.11, H.12⟩, hf γ, hf d, fun a p => ?_,
    fun w hw => ?_, fun ψ θ η hθ hη φ hφ => ?_⟩
  · exact (map_smul ε ((1 : B) ⊗ₜ[R] op a) p).trans (one_smul B _)
  · obtain ⟨u, h₁, h₂, h₃⟩ := hl (.id _)
      { toFun := w
        map_add' := map_add w
        map_smul' := map_smul_of_tmul (fun _ _ _ => rfl) w fun a y => hw a.unop y }
    exact ⟨f u, hf u, h₁, h₂, h₃⟩
  · let q := Extend.opEquiv R S A
    let θ' : S ⊗[R] Aᵐᵒᵖ →+* S ⊗[R] Aᵐᵒᵖ :=
      (q : _ →+* S ⊗[R] Aᵐᵒᵖ).comp (θ.op.comp (q.symm : _ →+* (S ⊗[R] A)ᵐᵒᵖ))
    have hθ' : ∀ a, θ' (q (op a)) = q (op (θ a)) := fun a => by
      simp [θ']
    have hφ' : ∀ (c : S ⊗[R] Aᵐᵒᵖ) y, φ (c • y) = θ' c • φ y := fun c y => by
      obtain ⟨a, rfl⟩ := q.surjective c
      induction a using MulOpposite.rec' with | h a => ?_
      rw [hθ']
      exact hφ a y
    obtain ⟨σ, h₁, h₂⟩ := hl'.exists_lift hP (fun _ _ _ => rfl) ψ η θ' hη
      (fun s => (hθ' (s ⊗ₜ 1)).trans (congrArg (fun a => q (op a)) (hθ s))) φ hφ'
    exact ⟨σ, fun a p => (h₁ (q (op a)) p).trans (congrArg (· • σ p) (hθ' a)), h₂⟩

end Resolution

end StatementNotions.GenusOne
