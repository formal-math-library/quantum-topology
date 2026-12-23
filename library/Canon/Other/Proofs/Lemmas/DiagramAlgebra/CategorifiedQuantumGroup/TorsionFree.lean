import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Finiteness
import Canon.Other.Proofs.Lemmas.Category.Split.K0TorsionFree
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup

/-!
# The Grothendieck groups of the categorified quantum group are torsion-free

Over a field and for a finite index set the spaces of 2-morphisms are finite dimensional in each
degree and vanish in sufficiently negative degrees. So the completion is a Krull–Schmidt category
with no object isomorphic to a proper shift of itself, and its split Grothendieck group has no
torsion over Laurent polynomials.

## Main results

* `Canon.CategorifiedQuantumGroup.finiteDimensional_twoHom`,
  `Canon.CategorifiedQuantumGroup.exists_twoHom_eq_zero`.
* `Canon.CategorifiedQuantumGroup.eq_zero_of_smul_eq_zero`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation

variable [Finite I] (R P) [P.IsCyclic] {lam mu : X}

/-- The spaces of 2-morphisms are finite dimensional in each degree. -/
theorem finiteDimensional_twoHom (lam : X) (x y : SignedSequence I) (n : ℤ) :
    FiniteDimensional k ((presentation R P).TwoHom lam x y n) := by
  obtain ⟨S, hS, hle⟩ := (finitelySpanned R P lam x y).2 n
  set N := (presentation R P).relations lam x y with hN
  let f : (presentation R P).TwoHom lam x y n →ₗ[k]
      ((presentation R P).quiver.DiagramAlgebra k) ⧸ N :=
    Submodule.mapQ _ N ((quiver R).homogeneousDiagrams k lam x y n).subtype fun _ h => h
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    induction a using Submodule.Quotient.induction_on with
    | H a =>
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((Submodule.Quotient.mk_eq_zero N).1 (LinearMap.mem_ker.1 ha))
  have : FiniteDimensional k (Submodule.span k (N.mkQ '' S)) :=
    FiniteDimensional.span_of_finite k (hS.image _)
  refine FiniteDimensional.of_injective (f.codRestrict (Submodule.span k (N.mkQ '' S)) fun a => ?_)
    fun a b h => hf (congrArg Subtype.val h)
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨b, hb, r, hr, e⟩ := Submodule.mem_sup.1 (hle a.2)
    rw [Submodule.span_image]
    refine ⟨b, hb, ?_⟩
    show N.mkQ b = N.mkQ (a : (quiver R).DiagramAlgebra k)
    have hr0 : N.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero N).2 hr
    rw [← e, map_add, hr0, add_zero]

/-- There are no 2-morphisms of sufficiently negative degree. -/
theorem exists_twoHom_eq_zero (lam : X) (x y : SignedSequence I) :
    ∃ N : ℤ, ∀ n < N, ∀ a : (presentation R P).TwoHom lam x y n, a = 0 := by
  obtain ⟨N, hN⟩ := (finitelySpanned R P lam x y).1
  refine ⟨N, fun n hn a => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | H a => exact (Submodule.Quotient.mk_eq_zero _).2 (hN n hn a.2)

attribute [local instance] CategoryTheory.Mat_.linear karoubiLinear

/-- The completion has finite dimensional spaces of morphisms. -/
lemma finiteDimensional_completion_hom
    (F G : TwoPresentation.Completion (presentation R P) lam mu) :
    FiniteDimensional k (F ⟶ G) := by
  have h : ∀ (i : F.X.ι) (j : G.X.ι), FiniteDimensional k (F.X.X i ⟶ G.X.X j) := fun i j =>
    finiteDimensional_twoHom R P lam _ _ _
  have : FiniteDimensional k (∀ (i : F.X.ι) (j : G.X.ι), F.X.X i ⟶ G.X.X j) := inferInstance
  refine FiniteDimensional.of_injective
    ({ toFun := fun f i j => f.f i j
       map_add' := fun f g => rfl
       map_smul' := fun c f => rfl } :
      (F ⟶ G) →ₗ[k] ∀ (i : F.X.ι) (j : G.X.ι), F.X.X i ⟶ G.X.X j)
    fun f g h => Karoubi.hom_ext _ _ (by funext i j; exact congrFun (congrFun h i) j)

omit [Finite I] [P.IsCyclic] in
/-- The summands of an iterated shift. -/
private lemma iterate_shift_summand (F : TwoPresentation.Completion (presentation R P) lam mu)
    (m : ℕ) :
    ∀ j : (((Completion.shiftEquivalence (S := presentation R P) (1 : ℤ)).functor.obj)^[m] F).X.ι,
      ∃ i : F.X.ι,
        ((((Completion.shiftEquivalence (1 : ℤ)).functor.obj)^[m] F).X.X j).path =
            (F.X.X i).path ∧
          ((((Completion.shiftEquivalence (1 : ℤ)).functor.obj)^[m] F).X.X j).shift =
            (F.X.X i).shift + m := by
  induction m with
  | zero => exact fun j => ⟨j, rfl, by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro j
    obtain ⟨i, h₁, h₂⟩ := ih j
    refine ⟨i, h₁, ?_⟩
    show _ + (1 : ℤ) = _
    rw [h₂]
    push_cast
    ring

/-- No nonzero object of the completion is isomorphic to a positive shift of itself. -/
private lemma isEmpty_iso_iterate_shift (F : TwoPresentation.Completion (presentation R P) lam mu)
    (hF : 𝟙 F ≠ 0) {m : ℕ} (hm : 0 < m) :
    IsEmpty (((Completion.shiftEquivalence (1 : ℤ)).functor.obj)^[m] F ≅ F) := by
  refine ⟨fun e => ?_⟩
  set sh := (Completion.shiftEquivalence (S := presentation R P) (lam := lam) (mu := mu) (1 : ℤ))
  have hiter : ∀ t : ℕ, Nonempty ((sh.functor.obj)^[t * m] F ≅ F) := fun t => by
    induction t with
    | zero => exact ⟨by rw [zero_mul]; exact Iso.refl _⟩
    | succ t ih =>
      obtain ⟨f⟩ := ih
      have hmap : ∀ (i : ℕ) {A B : TwoPresentation.Completion (presentation R P) lam mu},
          Nonempty (A ≅ B) → Nonempty ((sh.functor.obj)^[i] A ≅ (sh.functor.obj)^[i] B) := by
        intro i
        induction i with
        | zero => exact fun h => h
        | succ i ih =>
          intro A B h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (ih h).map fun g => sh.functor.mapIso g
      obtain ⟨g⟩ := hmap m ⟨f⟩
      exact ⟨eqToIso (by rw [← Function.iterate_add_apply, Nat.succ_mul, Nat.add_comm]) ≪≫
        g ≪≫ e⟩
  choose N hN using fun p : F.X.ι × F.X.ι =>
    exists_twoHom_eq_zero R P lam (F.X.X p.1).path (F.X.X p.2).path
  obtain ⟨T, hT⟩ : ∃ T, ∑ p : F.X.ι × F.X.ι,
    ((F.X.X p.1).shift - (F.X.X p.2).shift - N p).natAbs < T := ⟨_, Nat.lt_succ_self _⟩
  obtain ⟨g⟩ := hiter T
  have h0 : g.inv = 0 := by
    refine Karoubi.hom_ext _ _ ?_
    funext i j
    obtain ⟨i', h₁, h₂⟩ := iterate_shift_summand R P F (T * m) j
    have h₃ := Finset.single_le_sum
      (f := fun p : F.X.ι × F.X.ι => ((F.X.X p.1).shift - (F.X.X p.2).shift - N p).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, i'))
    have h₄ : T ≤ T * m := Nat.le_mul_of_pos_right T hm
    have key : ∀ a : (presentation R P).TwoHom lam (F.X.X i).path
        ((((sh.functor.obj)^[T * m] F)).X.X j).path
        ((F.X.X i).shift - ((((sh.functor.obj)^[T * m] F)).X.X j).shift), a = 0 := by
      rw [h₁, h₂]
      refine hN (i, i') _ ?_
      have h₅ : (T : ℤ) ≤ ((T * m : ℕ) : ℤ) := Int.ofNat_le.2 h₄
      simp only at h₃
      omega
    exact key _
  exact hF (by rw [← g.inv_hom_id, h0, Limits.zero_comp])

/-- The Grothendieck groups of the categorified quantum group are torsion-free over Laurent
polynomials. -/
theorem eq_zero_of_smul_eq_zero (lam mu : X) {c : LaurentPolynomial ℤ}
    {x : TwoPresentation.K0 (presentation R P) lam mu} (hc : c ≠ 0) (hx : c • x = 0) : x = 0 := by
  have := fun F G : TwoPresentation.Completion (presentation R P) lam mu =>
    finiteDimensional_completion_hom R P F G
  exact SplitK0.eq_zero_of_laurentAction_eq_zero k
    (Completion.shiftEquivalence (S := presentation R P) (1 : ℤ))
    (fun F hF m hm => isEmpty_iso_iterate_shift R P F hF hm) hc hx

end CategorifiedQuantumGroup

end Canon
