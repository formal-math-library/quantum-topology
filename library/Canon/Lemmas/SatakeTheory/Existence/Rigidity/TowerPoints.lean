import Canon.Lemmas.SatakeTheory.Existence.Rigidity.WeilRestriction

/-!
# Points in a tower of nilpotent thickenings

Let `C 0 ← C 1 ← C 2 ← ⋯` be surjections of finite projective algebras whose kernels have square
zero. The compatible points of a smooth algebra in the algebras `R ⊗ C m` are the points in `R` of
an algebra `B`, in general not of finite type. By lifting along the thickenings, over the affine
line with prescribed values at `0` and `1`, `B` contracts to the Weil restriction along `C 0`.

## Main definitions

* `SatakeTheory.IsTowerPoint`
* `SatakeTheory.ContractsToSmooth`

## Main results

* `SatakeTheory.exists_towerPoints`
-/

universe u

open scoped TensorProduct Polynomial

namespace SatakeTheory

/-- `B` retracts to a smooth algebra along a homotopy over the affine line. -/
def ContractsToSmooth (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra A B') (j : B' →ₐ[A] B) (r : B →ₐ[A] B')
    (h : B →ₐ[A] B[X]), Algebra.Smooth A B' ∧ r.comp j = AlgHom.id A B' ∧
      ((Polynomial.aeval (1 : B)).restrictScalars A).comp h = AlgHom.id A B ∧
      ((Polynomial.aeval (0 : B)).restrictScalars A).comp h = j.comp r

variable {A : Type u} [CommRing A]

/-- A formally smooth algebra maps to an algebra with prescribed images in two others when its
elements have common lifts and the common kernel has square zero. -/
theorem exists_comp_eq_and_comp_eq {H E E₁ E₂ : Type u} [CommRing H] [Algebra A H]
    [Algebra.FormallySmooth A H] [CommRing E] [Algebra A E] [CommRing E₁] [Algebra A E₁]
    [CommRing E₂] [Algebra A E₂] (p : E →ₐ[A] E₁) (q : E →ₐ[A] E₂)
    (hn : ∀ z w, p z = 0 → q z = 0 → p w = 0 → q w = 0 → z * w = 0) (φ : H →ₐ[A] E₁)
    (β : H →ₐ[A] E₂) (hs : ∀ x, ∃ z, p z = φ x ∧ q z = β x) :
    ∃ ψ : H →ₐ[A] E, p.comp ψ = φ ∧ q.comp ψ = β := by
  let g := (p.prod q).rangeRestrict
  have hg : Function.Surjective g := (p.prod q).rangeRestrict_surjective
  have hk : IsNilpotent (RingHom.ker (g : E →+* (p.prod q).range)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    have h₀ (z : E) (hz : g z = 0) : p z = 0 ∧ q z = 0 :=
      ⟨congrArg (fun v : (p.prod q).range => v.1.1) hz,
        congrArg (fun v : (p.prod q).range => v.1.2) hz⟩
    exact fun z hz w hw => hn z w (h₀ z hz).1 (h₀ z hz).2 (h₀ w hw).1 (h₀ w hw).2
  let f : H →ₐ[A] (p.prod q).range := (φ.prod β).codRestrict _ fun x => by
    obtain ⟨z, h₁, h₂⟩ := hs x
    exact ⟨z, Prod.ext h₁ h₂⟩
  have h := Algebra.FormallySmooth.liftOfSurjective_apply f g hg hk
  refine ⟨Algebra.FormallySmooth.liftOfSurjective f g hg hk, AlgHom.ext fun x => ?_,
    AlgHom.ext fun x => ?_⟩
  · exact congrArg (fun z : (p.prod q).range => z.1.1) (h x)
  · exact congrArg (fun z : (p.prod q).range => z.1.2) (h x)

/-- Square zero kernels stay so under base change. -/
theorem mul_eq_zero_of_map_id_eq_zero {C C' : Type u} [CommRing C] [Algebra A C] [CommRing C']
    [Algebra A C'] {t : C' →ₐ[A] C} (ht : Function.Surjective t)
    (hn : ∀ c d, t c = 0 → t d = 0 → c * d = 0) {R : Type u} [CommRing R] [Algebra A R]
    {z w : R ⊗[A] C'} (hz : Algebra.TensorProduct.map (AlgHom.id A R) t z = 0)
    (hw : Algebra.TensorProduct.map (AlgHom.id A R) t w = 0) : z * w = 0 := by
  have hk : RingHom.ker t ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    exact fun c hc d hd => hn c d hc hd
  have h : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A R) t) ^ 2 = ⊥ := by
    rw [Algebra.TensorProduct.lTensor_ker _ ht, ← Ideal.map_pow, hk, Ideal.map_bot]
  rw [← Ideal.mem_bot, ← h, pow_two]
  exact Ideal.mul_mem_mul hz hw

/-- Dependent choice. -/
private theorem exists_forall_rel_succ {T : ℕ → Type*} (x : T 0) {r : ∀ m, T m → T (m + 1) → Prop}
    (h : ∀ m x, ∃ y, r m x y) : ∃ f : ∀ m, T m, f 0 = x ∧ ∀ m, r m (f m) (f (m + 1)) := by
  choose g hg using h
  exact ⟨fun m => Nat.rec x g m, rfl, fun m => hg _ _⟩

section Tower

variable (C : ℕ → Type u) [∀ m, CommRing (C m)] [∀ m, Algebra A (C m)]
  (t : ∀ m, C (m + 1) →ₐ[A] C m)

/-- Points of `H` in the algebras `R ⊗ C m` that agree along the maps `t`. -/
def IsTowerPoint {H R : Type u} [CommRing H] [Algebra A H] [CommRing R] [Algebra A R]
    (φ : ∀ m, H →ₐ[A] R ⊗[A] C m) : Prop :=
  ∀ m, (Algebra.TensorProduct.map (AlgHom.id A R) (t m)).comp (φ (m + 1)) = φ m

/-- The points of an algebra in a tower of finite projective algebras form an affine scheme. -/
theorem exists_isTowerPoint_forall_existsUnique (H : Type u) [CommRing H] [Algebra A H]
    [∀ m, Module.Finite A (C m)] [∀ m, Module.Projective A (C m)] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (υ : ∀ m, H →ₐ[A] B ⊗[A] C m),
      IsTowerPoint C t υ ∧ ∀ (R : Type u) [CommRing R] [Algebra A R] (φ : ∀ m, H →ₐ[A] R ⊗[A] C m),
        IsTowerPoint C t φ → ∃! ψ : B →ₐ[A] R,
          ∀ m, (Algebra.TensorProduct.map ψ (AlgHom.id A (C m))).comp (υ m) = φ m := by
  obtain ⟨P, _, _, y, -, hy⟩ := exists_forall_existsUnique_map_eq (A := A) fun e : ℕ × H => C e.1
  let Z := {e : Σ m, P ⊗[A] C m // ∀ (R : Type u) [CommRing R] [Algebra A R] (ψ : P →ₐ[A] R)
    (φ : ∀ m, H →ₐ[A] R ⊗[A] C m), IsTowerPoint C t φ →
      (∀ m x, Algebra.TensorProduct.map ψ (AlgHom.id A (C m)) (y (m, x)) = φ m x) →
        Algebra.TensorProduct.map ψ (AlgHom.id A (C e.1)) e.2 = 0}
  obtain ⟨I, -, hI⟩ :=
    exists_ideal_forall_map_eq_zero (A := A) (fun e : Z => C e.1.1) fun e => e.1.2
  let q : P →ₐ[A] P ⧸ I := Ideal.Quotient.mkₐ A I
  have hq (e : Z) : Algebra.TensorProduct.map q (AlgHom.id A (C e.1.1)) e.1.2 = 0 :=
    (hI _ q).2 (fun p => Ideal.Quotient.eq_zero_iff_mem.2) e
  let υ (m : ℕ) : H →ₐ[A] (P ⧸ I) ⊗[A] C m :=
    { toFun x := Algebra.TensorProduct.map q (AlgHom.id A (C m)) (y (m, x))
      map_one' := sub_eq_zero.1 <| by
        rw [← map_one (Algebra.TensorProduct.map q (AlgHom.id A (C m))), ← map_sub]
        exact hq ⟨⟨m, _⟩, fun R _ _ ψ φ _ h => by simp [h]⟩
      map_mul' x x' := sub_eq_zero.1 <| by
        rw [← map_mul, ← map_sub]
        exact hq ⟨⟨m, _⟩, fun R _ _ ψ φ _ h => by simp [h]⟩
      map_zero' := hq ⟨⟨m, _⟩, fun R _ _ ψ φ _ h => by simp [h]⟩
      map_add' x x' := sub_eq_zero.1 <| by
        rw [← map_add, ← map_sub]
        exact hq ⟨⟨m, _⟩, fun R _ _ ψ φ _ h => by simp [h]⟩
      commutes' a := sub_eq_zero.1 <| by
        rw [← AlgHom.commutes (Algebra.TensorProduct.map q (AlgHom.id A (C m))), ← map_sub]
        exact hq ⟨⟨m, _⟩, fun R _ _ ψ φ _ h => by simp [h]⟩ }
  refine ⟨P ⧸ I, inferInstance, inferInstance, υ, fun m => AlgHom.ext fun x => sub_eq_zero.1 ?_,
    fun R _ _ φ hφ => ?_⟩
  · change Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map q _ _) -
      Algebra.TensorProduct.map q _ _ = 0
    rw [← tensorMap_comm, ← map_sub]
    refine hq ⟨⟨m, _⟩, fun R _ _ ψ φ hφ h => ?_⟩
    rw [map_sub, tensorMap_comm, h, h, ← hφ m, AlgHom.comp_apply, sub_self]
  obtain ⟨ψ₀, h₀, hu⟩ := hy R fun e => φ e.1 e.2
  have h₂ : ∀ p ∈ I, ψ₀ p = 0 := (hI R ψ₀).1 fun e => e.2 R ψ₀ φ hφ fun m x => h₀ (m, x)
  refine ⟨Ideal.Quotient.liftₐ I ψ₀ h₂, fun m => AlgHom.ext fun x => ?_, fun ψ hψ => ?_⟩
  · exact (tensorMap_tensorMap q (Ideal.Quotient.liftₐ I ψ₀ h₂) _).trans (h₀ (m, x))
  · refine Ideal.Quotient.algHom_ext _ (.trans (hu (ψ.comp q) fun e => ?_) ?_)
    · rw [← tensorMap_tensorMap]
      exact AlgHom.congr_fun (hψ e.1) e.2
    · exact AlgHom.ext fun x => rfl

/-- Points of a formally smooth algebra lift along a tower of nilpotent thickenings, over the affine
line with prescribed values at `0` and `1`. -/
theorem exists_isTowerPoint_polynomial {H B : Type u} [CommRing H] [Algebra A H]
    [Algebra.FormallySmooth A H] [CommRing B] [Algebra A B]
    (ht : ∀ m, Function.Surjective (t m)) (hn : ∀ m c d, t m c = 0 → t m d = 0 → c * d = 0)
    {υ β : ∀ m, H →ₐ[A] B ⊗[A] C m} (hυ : IsTowerPoint C t υ) (hβ : IsTowerPoint C t β)
    (h₀ : υ 0 = β 0) : ∃ η : ∀ m, H →ₐ[A] B[X] ⊗[A] C m, IsTowerPoint C t η ∧
      (∀ m, (Algebra.TensorProduct.map ((Polynomial.aeval (1 : B)).restrictScalars A)
        (AlgHom.id A (C m))).comp (η m) = υ m) ∧
      ∀ m, (Algebra.TensorProduct.map ((Polynomial.aeval (0 : B)).restrictScalars A)
        (AlgHom.id A (C m))).comp (η m) = β m := by
  let ev (b : B) : B[X] →ₐ[A] B := (Polynomial.aeval b).restrictScalars A
  let e (b : B) (m : ℕ) : B[X] ⊗[A] C m →ₐ[A] B ⊗[A] C m :=
    Algebra.TensorProduct.map (ev b) (AlgHom.id A (C m))
  let T (m : ℕ) := {η : H →ₐ[A] B[X] ⊗[A] C m // (e 1 m).comp η = υ m ∧ (e 0 m).comp η = β m}
  let c : B →ₐ[A] B[X] := IsScalarTower.toAlgHom A B B[X]
  have hc (b : B) : (ev b).comp c = AlgHom.id A B := AlgHom.ext fun x => by simp [ev, c]
  have hec (b : B) (m : ℕ) (z : B ⊗[A] C m) :
      e b m (Algebra.TensorProduct.map c (AlgHom.id A (C m)) z) = z := by
    rw [tensorMap_tensorMap, hc, Algebra.TensorProduct.map_id, AlgHom.id_apply]
  have hX (b : B) (m : ℕ) : e b m ((.X : B[X]) ⊗ₜ 1) = b ⊗ₜ 1 := by simp [e, ev]
  have hts (m : ℕ) : Function.Surjective (Algebra.TensorProduct.map (AlgHom.id A B[X]) (t m)) :=
    TensorProduct.map_surjective Function.surjective_id (ht m)
  have hs (m : ℕ) (a : B[X] ⊗[A] C m) (b₁ b₀ : B ⊗[A] C (m + 1))
      (h₁ : e 1 m a = Algebra.TensorProduct.map (AlgHom.id A B) (t m) b₁)
      (h₀ : e 0 m a = Algebra.TensorProduct.map (AlgHom.id A B) (t m) b₀) :
      ∃ z, Algebra.TensorProduct.map (AlgHom.id A B[X]) (t m) z = a ∧ e 1 (m + 1) z = b₁ ∧
        e 0 (m + 1) z = b₀ := by
    obtain ⟨x, rfl⟩ := hts m a
    let i : B ⊗[A] C (m + 1) →ₐ[A] B[X] ⊗[A] C (m + 1) :=
      Algebra.TensorProduct.map c (AlgHom.id A _)
    have hi (b : B) (y : B ⊗[A] C (m + 1))
        (hb : e b m (Algebra.TensorProduct.map (AlgHom.id A B[X]) (t m) x) =
          Algebra.TensorProduct.map (AlgHom.id A B) (t m) y) :
        Algebra.TensorProduct.map (AlgHom.id A B[X]) (t m) (i (y - e b (m + 1) x)) = 0 := by
      rw [← tensorMap_comm, map_sub, ← hb, ← tensorMap_comm, sub_self, map_zero]
    refine ⟨x + (.X : B[X]) ⊗ₜ 1 * i (b₁ - e 1 (m + 1) x) +
      (1 - (.X : B[X]) ⊗ₜ 1) * i (b₀ - e 0 (m + 1) x), ?_, ?_, ?_⟩
    · rw [map_add, map_add, map_mul, map_mul, hi 1 b₁ h₁, hi 0 b₀ h₀, mul_zero, mul_zero, add_zero,
        add_zero]
    · simp only [map_add, map_mul, map_sub, map_one, hX, i, hec, ← Algebra.TensorProduct.one_def]
      ring
    · simp only [map_add, map_mul, map_sub, map_one, hX, i, hec, TensorProduct.zero_tmul]
      ring
  obtain ⟨f, hf₀, hf⟩ := exists_forall_rel_succ (T := T)
    (r := fun m η η' => (Algebra.TensorProduct.map (AlgHom.id A B[X]) (t m)).comp η'.1 = η.1)
    ⟨(Algebra.TensorProduct.map c (AlgHom.id A (C 0))).comp (υ 0), AlgHom.ext fun x => hec _ _ _,
      AlgHom.ext fun x => (hec _ _ _).trans (AlgHom.congr_fun h₀ x)⟩ fun m η => by
    obtain ⟨ψ, h₁, h₂⟩ := exists_comp_eq_and_comp_eq
      (Algebra.TensorProduct.map (AlgHom.id A B[X]) (t m)) ((e 1 (m + 1)).prod (e 0 (m + 1)))
      (fun z w hz _ hw _ => mul_eq_zero_of_map_id_eq_zero (ht m) (hn m) hz hw) η.1
      ((υ (m + 1)).prod (β (m + 1))) fun x => by
        obtain ⟨z, hz, hz₁, hz₀⟩ := hs m (η.1 x) (υ (m + 1) x) (β (m + 1) x)
          ((AlgHom.congr_fun η.2.1 x).trans (AlgHom.congr_fun (hυ m) x).symm)
          ((AlgHom.congr_fun η.2.2 x).trans (AlgHom.congr_fun (hβ m) x).symm)
        exact ⟨z, hz, Prod.ext hz₁ hz₀⟩
    exact ⟨⟨ψ, AlgHom.ext fun x => congrArg Prod.fst (AlgHom.congr_fun h₂ x),
      AlgHom.ext fun x => congrArg Prod.snd (AlgHom.congr_fun h₂ x)⟩, h₁⟩
  exact ⟨fun m => (f m).1, hf, fun m => (f m).2.1, fun m => (f m).2.2⟩

/-- Points of a formally smooth algebra lift along a tower of nilpotent thickenings. -/
theorem exists_isTowerPoint_eq {H R : Type u} [CommRing H] [Algebra A H]
    [Algebra.FormallySmooth A H] [CommRing R] [Algebra A R]
    (ht : ∀ m, Function.Surjective (t m)) (hn : ∀ m c d, t m c = 0 → t m d = 0 → c * d = 0)
    (φ : H →ₐ[A] R ⊗[A] C 0) : ∃ σ : ∀ m, H →ₐ[A] R ⊗[A] C m, σ 0 = φ ∧ IsTowerPoint C t σ := by
  refine exists_forall_rel_succ (T := fun m => H →ₐ[A] R ⊗[A] C m)
    (r := fun m η η' => (Algebra.TensorProduct.map (AlgHom.id A R) (t m)).comp η' = η) φ
    fun m η => ?_
  let p := Algebra.TensorProduct.map (AlgHom.id A R) (t m)
  have hp : Function.Surjective p := TensorProduct.map_surjective Function.surjective_id (ht m)
  obtain ⟨ψ, h, -⟩ := exists_comp_eq_and_comp_eq p p
    (fun z w hz _ hw _ => mul_eq_zero_of_map_id_eq_zero (ht m) (hn m) hz hw) η η
    fun x => (hp (η x)).imp fun _ hz => ⟨hz, hz⟩
  exact ⟨ψ, h⟩

/-- The points of a smooth algebra in a tower of nilpotent thickenings are the points of an algebra
that contracts to a smooth one. -/
theorem exists_towerPoints {H : Type u} [CommRing H] [Algebra A H] [Algebra.Smooth A H]
    [∀ m, Module.Finite A (C m)] [∀ m, Module.Projective A (C m)]
    (ht : ∀ m, Function.Surjective (t m)) (hn : ∀ m c d, t m c = 0 → t m d = 0 → c * d = 0) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (υ : ∀ m, H →ₐ[A] B ⊗[A] C m),
      IsTowerPoint C t υ ∧ (∀ (R : Type u) [CommRing R] [Algebra A R] (φ : ∀ m, H →ₐ[A] R ⊗[A] C m),
        IsTowerPoint C t φ → ∃! ψ : B →ₐ[A] R,
          ∀ m, (Algebra.TensorProduct.map ψ (AlgHom.id A (C m))).comp (υ m) = φ m) ∧
      ContractsToSmooth A B := by
  obtain ⟨B, _, _, υ, hυ, hB⟩ := exists_isTowerPoint_forall_existsUnique C t H
  obtain ⟨B', _, _, υ', _, hw⟩ := exists_isWeilRestriction (A := A) H (C 0)
  have := hw.formallySmooth
  obtain ⟨j, hj, -⟩ := hw B (υ 0)
  obtain ⟨σ, h₀, hσ⟩ := exists_isTowerPoint_eq C t ht hn υ'
  obtain ⟨r, hr, -⟩ := hB B' σ hσ
  have hcomp {P R S D : Type u} [CommRing P] [Algebra A P] [CommRing R] [Algebra A R] [CommRing S]
      [Algebra A S] [CommRing D] [Algebra A D] (q : P →ₐ[A] R) (ψ : R →ₐ[A] S)
      (φ : H →ₐ[A] P ⊗[A] D) : (Algebra.TensorProduct.map (ψ.comp q) (AlgHom.id A D)).comp φ =
        (Algebra.TensorProduct.map ψ (AlgHom.id A D)).comp
          ((Algebra.TensorProduct.map q (AlgHom.id A D)).comp φ) :=
    AlgHom.ext fun x => (tensorMap_tensorMap _ _ _).symm
  have hid {D R : Type u} [CommRing R] [Algebra A R] [CommRing D] [Algebra A D]
      (φ : H →ₐ[A] R ⊗[A] D) :
      (Algebra.TensorProduct.map (AlgHom.id A R) (AlgHom.id A D)).comp φ = φ := by
    rw [Algebra.TensorProduct.map_id, AlgHom.id_comp]
  have hβ : IsTowerPoint C t fun m =>
      (Algebra.TensorProduct.map (j.comp r) (AlgHom.id A (C m))).comp (υ m) := fun m =>
    AlgHom.ext fun x => (tensorMap_comm _ _ _).symm.trans <|
      congrArg (Algebra.TensorProduct.map (j.comp r) (AlgHom.id A (C m)))
        (AlgHom.congr_fun (hυ m) x)
  obtain ⟨η, hη, h₁, h₂⟩ := exists_isTowerPoint_polynomial C t ht hn hυ hβ
    (by rw [hcomp, hr, h₀, hj])
  obtain ⟨h, hh, -⟩ := hB B[X] η hη
  refine ⟨B, _, _, υ, hυ, hB, B', _, _, j, r, h, ⟨inferInstance, inferInstance⟩, ?_, ?_, ?_⟩
  · exact (hw B' υ').unique (by rw [hcomp, hj, hr, h₀]) (hid υ')
  · exact (hB B υ hυ).unique (fun m => by rw [hcomp, hh, h₁]) fun m => hid (υ m)
  · exact (hB B _ hβ).unique (fun m => by rw [hcomp, hh, h₂]) fun m => rfl

end Tower

end SatakeTheory
