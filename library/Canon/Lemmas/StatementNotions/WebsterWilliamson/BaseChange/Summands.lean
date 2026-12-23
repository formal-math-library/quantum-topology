import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion

/-!
# Direct summands up to powers of a number

Let `X` and `Y` be objects of a category that is linear over the ring of integers of a finite
extension of the field of `ℓ`-adic numbers. If `X` is a direct summand of `Y` over the algebraic
closure, then a power of `ℓ` is a sum of endomorphisms of `X` that factor through `Y`.

## Main definitions

* `WebsterWilliamson.IsSummandUpTo ℓ X Y`: a power of `ℓ` is a sum of such endomorphisms.

## Main results

* `WebsterWilliamson.ScalarExtension.isSummandUpTo_of_retract`
-/

open CategoryTheory Limits Idempotents TensorProduct

namespace WebsterWilliamson

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] {ℓ : ℕ}

/-- Every group of endomorphisms of `X` that contains those that factor through `Y` contains a power
of `ℓ`. -/
def IsSummandUpTo (ℓ : ℕ) (X Y : C) : Prop :=
  ∀ N : AddSubgroup (X ⟶ X), (∀ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g ∈ N) → ∃ m : ℕ, ℓ ^ m • 𝟙 X ∈ N

namespace IsSummandUpTo

variable {X Y : C}

theorem map (h : IsSummandUpTo ℓ X Y) (G : C ⥤ D) [G.Additive] :
    IsSummandUpTo ℓ (G.obj X) (G.obj Y) := fun N hN ↦ by
  obtain ⟨m, hm⟩ := h (N.comap G.mapAddHom) fun f g ↦ by simpa using hN (G.map f) (G.map g)
  exact ⟨m, by simpa using hm⟩

theorem of_map (G : C ⥤ D) [G.Additive] [G.Full] [G.Faithful]
    (h : IsSummandUpTo ℓ (G.obj X) (G.obj Y)) : IsSummandUpTo ℓ X Y := fun N hN ↦ by
  obtain ⟨m, f, hf, h⟩ := h (N.map G.mapAddHom) fun f g ↦
    ⟨_, hN (G.preimage f) (G.preimage g), by simp⟩
  exact ⟨m, by
    rwa [← G.map_injective (a₁ := f) (a₂ := ℓ ^ m • 𝟙 X) (by simpa using h)]⟩

theorem of_iso (h : IsSummandUpTo ℓ X Y) {X' Y' : C} (e : X ≅ X') (e' : Y ≅ Y') :
    IsSummandUpTo ℓ X' Y' := fun N hN ↦ by
  obtain ⟨m, hm⟩ := h (N.comap ((Preadditive.leftComp X' e.inv).comp
    (Preadditive.rightComp X e.hom))) fun f g ↦ by
      simpa [Preadditive.leftComp, Preadditive.rightComp] using
        hN (e.inv ≫ f ≫ e'.hom) (e'.inv ≫ g ≫ e.hom)
  exact ⟨m, by simpa [Preadditive.leftComp, Preadditive.rightComp] using hm⟩

theorem of_smul_eq_zero {m : ℕ} (h : ℓ ^ m • 𝟙 X = 0) : IsSummandUpTo ℓ X Y :=
  fun N _ ↦ ⟨m, h ▸ zero_mem N⟩

/-- A summand of a zero object is torsion. -/
theorem exists_smul_eq_zero (h : IsSummandUpTo ℓ X Y) (hY : IsZero Y) :
    ∃ m : ℕ, ℓ ^ m • 𝟙 X = 0 :=
  h ⊥ fun f _ ↦ by rw [hY.eq_of_tgt f 0, zero_comp]; exact zero_mem _

end IsSummandUpTo

end WebsterWilliamson

namespace WebsterWilliamson.ScalarExtension

/-- Direct summands over the algebraic closure. -/
theorem isSummandUpTo_of_retract {ℓ : ℕ} [Fact ℓ.Prime]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {C : Type*}
    [Category* C] [Preadditive C] [Linear (IntegerRing E) C] {X Y : C}
    (r : Retract ((of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C ⋙ toKaroubi _).obj X)
      ((of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C ⋙ toKaroubi _).obj Y)) :
    IsSummandUpTo ℓ X Y := fun N hN ↦ by
  let N' : Submodule (IntegerRing E) (X ⟶ X) :=
    { carrier := {f | ∀ c : IntegerRing E, c • f ∈ N}
      add_mem' hf hg c := by
        rw [smul_add]
        exact add_mem (hf c) (hg c)
      zero_mem' c := by
        rw [smul_zero]
        exact zero_mem N
      smul_mem' a f hf c := by
        rw [smul_smul]
        exact hf _ }
  have hN' (f : X ⟶ Y) (g : Y ⟶ X) : f ≫ g ∈ N' := fun c ↦ Linear.smul_comp _ _ _ c f g ▸ hN _ g
  let π := N'.mkQ.baseChange (AlgebraicClosure ℚ_[ℓ])
  have key (u : (of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C).obj X ⟶ (of _ _ C).obj Y)
      (v : (of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) C).obj Y ⟶ (of _ _ C).obj X) :
      π (u ≫ v) = 0 := by
    induction u using hom_induction with
    | add u u' hu hu' =>
      exact (congrArg π (Preadditive.add_comp _ _ _ u u' v)).trans ((map_add π _ _).trans
        (by rw [hu, hu', add_zero]))
    | homMk a f =>
      induction v using hom_induction with
      | add v v' hv hv' =>
        exact (congrArg π (Preadditive.comp_add _ _ _ (homMk a f) v v')).trans
          ((map_add π _ _).trans (by rw [hv, hv', add_zero]))
      | homMk b g =>
        exact (congrArg ((a * b) ⊗ₜ ·) ((Submodule.Quotient.mk_eq_zero N').2 (hN' f g))).trans
          (tmul_zero _ _)
  obtain ⟨m, hm⟩ := exists_smul_eq_zero_iff.1 (one_tmul_eq_zero_iff_of_faithfulSMul.1
    ((congrArg π congr(Karoubi.Hom.f $r.retract).symm).trans (key r.i.f r.r.f)))
  have := (Submodule.Quotient.mk_eq_zero N').1 ((map_nsmul N'.mkQ _ _).trans hm) 1
  exact ⟨m, by rwa [one_smul] at this⟩

end WebsterWilliamson.ScalarExtension
