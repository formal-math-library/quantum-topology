/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Published3.Seifert.BorderedGroup

/-!
# Two presentations of the group of a Seifert fibre space with boundary

## Main result

* `Published3.Seifert.exists_borderedGroup_mulEquiv`: the standard presentation gives the same group
  as the one in which the proofs on geometrisation are written, with the same regular fibre and the
  same boundary circles.
-/

namespace Published3.Seifert

open NormalSurfaces LowDimensionalTopology

/-- The generators of the two presentations. -/
private def generatorEquiv (g m : ℕ) : (ε : Bool) → SeifertClass.Gen ε g m ≃ Generator g m ε
  | true =>
    { toFun := Sum.elim .a fun x => cond x.2 (.v x.1) (.u x.1)
      invFun := fun x => match x with
        | .a i => .inl i
        | .u j => .inr (j, false)
        | .v j => .inr (j, true)
      left_inv := by rintro (i | ⟨j, _ | _⟩) <;> rfl
      right_inv := by rintro (i | j | j) <;> rfl }
  | false =>
    { toFun := Sum.elim .a fun x => .v x.1
      invFun := fun x => match x with
        | .a i => .inl i
        | .v j => .inr (j, ())
      left_inv := by rintro (i | ⟨j, _⟩) <;> rfl
      right_inv := by rintro (i | j) <;> rfl }

variable {ε : Bool} {g m n r : ℕ}

private theorem generatorEquiv_cone (i : Fin m) :
    generatorEquiv g m ε (SeifertClass.cone i) = .a i := by
  cases ε <;> rfl

private theorem sign_generatorEquiv (x : SeifertClass.Gen ε g m) :
    (generatorEquiv g m ε x).sign = SeifertClass.baseSign x := by
  cases ε
  · rcases x with i | ⟨j, _⟩ <;> rfl
  · rcases x with i | ⟨j, _ | _⟩ <;> rfl

private theorem map_baseWord : FreeGroup.map (generatorEquiv g m ε) (SeifertClass.baseWord ε g m) =
    orbifoldWord g m ε := by
  cases ε <;>
    simp [SeifertClass.baseWord, SeifertClass.surfaceWord, orbifoldWord, map_list_prod,
      List.ofFn_eq_map, Function.comp_def, generatorEquiv_cone] <;> rfl

/-- An element that conjugates `h` to `h ^ s`, for a sign `s`, does so on the other side too. -/
private theorem conj_eq_of_conj_eq {G : Type*} [Group G] {x h : G} {s : ℤˣ}
    (e : x * h * x⁻¹ * h ^ (-(s : ℤ)) = 1) : x⁻¹ * h * x * h ^ (-(s : ℤ)) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, neg_neg, zpow_neg, zpow_one, mul_inv_eq_one] at e ⊢
  · nth_rw 1 [← e]
    group
  · rw [mul_eq_one_iff_eq_inv] at e ⊢
    have e' : (x * h * x⁻¹)⁻¹ = h := by rw [e, inv_inv]
    nth_rw 1 [← e']
    group

/-- The standard presentation of the group of a Seifert fibre space with boundary gives the group in
which the proofs on geometrisation are written, with the same fibre and boundary circles. -/
theorem exists_borderedGroup_mulEquiv (ε : Bool) (g n : ℕ) (p : Fin r → ℕ × ℤ) :
    ∃ E : SeifertBordered.BorderedGroup ε g n (fun i => (p i).1) (fun i => (p i).2) ≃*
        BorderedGroup ε g n p,
      E SeifertBordered.fibre = BorderedGroup.fibre ∧
        ∀ j, E (SeifertBordered.periph j) = BorderedGroup.boundaryLoop j := by
  let e := generatorEquiv g (r + n) ε
  have hf : ∀ W ∈ SeifertBordered.borderedRels ε g n (fun i => (p i).1) (fun i => (p i).2),
      FreeGroup.lift (fun x => (PresentedGroup.of (x.map e) : BorderedGroup ε g n p)) W = 1 := by
    have hb : ∀ W, FreeGroup.lift (fun x => (PresentedGroup.of (x.map e) : BorderedGroup ε g n p))
        (SeifertClass.liftWord W) = PresentedGroup.mk _ (FreeGroup.map some (FreeGroup.map e W)) :=
      fun W => DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift _).comp SeifertClass.liftWord)
        ((PresentedGroup.mk _).comp ((FreeGroup.map some).comp (FreeGroup.map e))) fun a => by
          simp [SeifertClass.liftWord, PresentedGroup.of]) W
    rintro _ (⟨x, rfl⟩ | rfl | ⟨i, rfl⟩)
    · have h := PresentedGroup.one_of_mem (rels := borderedRelators ε g n p)
        (.inr (.inl ⟨e x, rfl⟩))
      have h1 := conj_eq_of_conj_eq
        (x := (PresentedGroup.of (some (e x)) : BorderedGroup ε g n p)⁻¹)
        (h := PresentedGroup.of none) (s := (e x).sign) (by simpa [PresentedGroup.of] using h)
      simpa [SeifertClass.fibreGen, ← sign_generatorEquiv] using h1
    · rw [hb, map_baseWord]
      exact PresentedGroup.one_of_mem (.inl rfl)
    · have h := PresentedGroup.one_of_mem (rels := borderedRelators ε g n p)
        (.inr (.inr ⟨i, rfl⟩))
      simpa [SeifertClass.fibreGen, PresentedGroup.of, e, generatorEquiv_cone] using h
  have hk : ∀ W ∈ borderedRelators ε g n p,
      FreeGroup.lift (fun x => (PresentedGroup.of (x.map e.symm) :
        SeifertBordered.BorderedGroup ε g n (fun i => (p i).1) (fun i => (p i).2))) W = 1 := by
    have hb : ∀ W, FreeGroup.lift (fun x => (PresentedGroup.of (x.map e.symm) :
        SeifertBordered.BorderedGroup ε g n (fun i => (p i).1) (fun i => (p i).2)))
        (FreeGroup.map some (FreeGroup.map e W)) = PresentedGroup.mk _ (SeifertClass.liftWord W) :=
      fun W => DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift _).comp
        ((FreeGroup.map some).comp (FreeGroup.map e)))
        ((PresentedGroup.mk _).comp SeifertClass.liftWord) fun a => by
          simp [SeifertClass.liftWord, PresentedGroup.of]) W
    rintro _ (rfl | ⟨x, rfl⟩ | ⟨i, rfl⟩)
    · rw [← map_baseWord, hb]
      exact PresentedGroup.one_of_mem (.inr (.inl rfl))
    · obtain ⟨x, rfl⟩ := e.surjective x
      have h := PresentedGroup.one_of_mem (rels := SeifertBordered.borderedRels ε g n
        (fun i => (p i).1) (fun i => (p i).2)) (.inl ⟨x, rfl⟩)
      have h1 := conj_eq_of_conj_eq (x := (PresentedGroup.of (some x) :
        SeifertBordered.BorderedGroup ε g n (fun i => (p i).1) (fun i => (p i).2)))
        (h := PresentedGroup.of none) (s := SeifertClass.baseSign x)
        (by simpa [PresentedGroup.of, SeifertClass.fibreGen] using h)
      simpa [sign_generatorEquiv, e] using h1
    · have h := PresentedGroup.one_of_mem (rels := SeifertBordered.borderedRels ε g n
        (fun i => (p i).1) (fun i => (p i).2)) (.inr (.inr ⟨i, rfl⟩))
      have h1 : e.symm (.a (Fin.castAdd n i)) = SeifertClass.cone (Fin.castAdd n i) :=
        e.symm_apply_eq.2 (generatorEquiv_cone _).symm
      simpa [SeifertClass.fibreGen, PresentedGroup.of, h1] using h
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hf) (PresentedGroup.toGroup hk)
    (PresentedGroup.ext fun x => by simp) (PresentedGroup.ext fun x => by simp),
    PresentedGroup.toGroup.of hf, fun j => (PresentedGroup.toGroup.of hf).trans ?_⟩
  rw [Option.map_some]
  exact congrArg (fun x => PresentedGroup.of (some x)) (generatorEquiv_cone _)

end Published3.Seifert
