import Canon.Lemmas.NgDGA.Transport
import Mathlib.Data.Fintype.EquivFin

/-!
# Stable equivalence of differential free algebras

Two differential free algebras are chain equivalent when a bijection of generators followed by a
tame map commutes with the differentials, and stably equivalent when they are so after each is
stabilised by finitely many pairs of generators. Both are equivalence relations.
-/

namespace NgDGA

variable {R : Type*} [CommRing R] {X Y W P Q : Type*}
  {deg : X → ℕ} {d : X → FreeAlgebra R X} {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y}
  {deg'' : W → ℕ} {d'' : W → FreeAlgebra R W}

/-- A bijection of generators that keeps degrees, followed by a tame map, is a chain map from the
second algebra to the first. -/
def ChainEquiv (deg : X → ℕ) (d : X → FreeAlgebra R X) (deg' : Y → ℕ)
    (d' : Y → FreeAlgebra R Y) : Prop :=
  ∃ e : X ≃ Y, (∀ x, deg' (e x) = deg x) ∧ ∃ F ∈ tame R deg,
    ∀ y, signedDer deg d (F (rename R e.symm (FreeAlgebra.ι R y))) = F (rename R e.symm (d' y))

/-- A bijection that carries one differential to the other gives a chain equivalence. -/
theorem ChainEquiv.of_equiv (e : X ≃ Y) (he : ∀ x, deg' (e x) = deg x)
    (hd : ∀ x, d' (e x) = rename R e (d x)) : ChainEquiv deg d deg' d' := by
  refine ⟨e, he, 1, one_mem _, fun y => ?_⟩
  simp only [AlgHom.one_apply, rename_ι, signedDer_ι]
  rw [show d' y = rename R e (d (e.symm y)) by rw [← hd, e.apply_symm_apply], rename_symm_rename]

/-- A tame chain map gives a chain equivalence. -/
theorem ChainEquiv.of_tame {d₁ d₂ : X → FreeAlgebra R X} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hF : F ∈ tame R deg) (h : ∀ x, signedDer deg d₁ (F x) = F (signedDer deg d₂ x)) :
    ChainEquiv deg d₁ deg d₂ :=
  ⟨Equiv.refl X, fun _ => rfl, F, hF, fun y => by simpa using h (FreeAlgebra.ι R y)⟩

/-- Chain equivalence is reflexive. -/
theorem ChainEquiv.refl (deg : X → ℕ) (d : X → FreeAlgebra R X) : ChainEquiv deg d deg d :=
  ChainEquiv.of_tame (one_mem _) fun _ => rfl

/-- The chain map of a chain equivalence commutes with the differentials everywhere. -/
theorem chainEquiv_apply {e : X ≃ Y} (he : ∀ x, deg' (e x) = deg x)
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (hF : F ∈ tame R deg)
    (h : ∀ y, signedDer deg d (F (rename R e.symm (FreeAlgebra.ι R y))) =
      F (rename R e.symm (d' y))) (p : FreeAlgebra R Y) :
    signedDer deg d (F (rename R e.symm p)) = F (rename R e.symm (signedDer deg' d' p)) :=
  intertwine (F := F.comp (rename R e.symm))
    (fun y => map_mem_homog (tame_mem_homog hF) (rename_mem_homog
      (fun y => by rw [← he, e.apply_symm_apply]) (ι_mem_homog deg' y))) h p

/-- Chain equivalence is symmetric. -/
theorem ChainEquiv.symm (h : ChainEquiv deg d deg' d') : ChainEquiv deg' d' deg d := by
  obtain ⟨e, he, F, hF, hd⟩ := h
  obtain ⟨G, hG, hFG, hGF⟩ := exists_tame_inverse hF
  refine ⟨e.symm, fun y => by rw [← he, e.apply_symm_apply],
    ((rename R e).comp G).comp (rename R e.symm), rename_conj_mem_tame e he hG, fun x => ?_⟩
  have key := chainEquiv_apply he hF hd (rename R e (G (FreeAlgebra.ι R x)))
  rw [rename_symm_rename, ← AlgHom.mul_apply, hFG, AlgHom.one_apply, signedDer_ι] at key
  simp only [Equiv.symm_symm, AlgHom.comp_apply, rename_symm_rename]
  rw [key, ← AlgHom.mul_apply, hGF, AlgHom.one_apply]
  simp

/-- Chain equivalence is transitive. -/
theorem ChainEquiv.trans (h : ChainEquiv deg d deg' d') (h' : ChainEquiv deg' d' deg'' d'') :
    ChainEquiv deg d deg'' d'' := by
  obtain ⟨e, he, F, hF, hd⟩ := h
  obtain ⟨e', he', F', hF', hd'⟩ := h'
  refine ⟨e.trans e', fun x => by simp [he', he],
    F * ((rename R e.symm).comp F').comp (rename R e),
    mul_mem hF (rename_conj_mem_tame e.symm (fun y => by rw [← he, e.apply_symm_apply]) hF'),
    fun z => ?_⟩
  have hee : ∀ p, rename R e (rename R (e.trans e').symm p) = rename R e'.symm p := fun p => by
    rw [rename_rename]
    congr 2
    ext y
    simp
  simp only [AlgHom.mul_apply, AlgHom.comp_apply, hee]
  rw [chainEquiv_apply he hF hd, hd']

/-- Stabilising both sides of a chain equivalence by the same pairs. -/
theorem ChainEquiv.stab (h : ChainEquiv deg d deg' d') (k : Q → ℕ) :
    ChainEquiv (stabDeg deg k) (stabGen d) (stabDeg deg' k) (stabGen d') := by
  obtain ⟨e, he, F, hF, hd⟩ := h
  obtain ⟨E, hE, hEl, hEr⟩ := exists_tame_extension (P := Q) (k := k) hF
  refine ⟨Equiv.sumCongr e (Equiv.refl _), ?_, E, hE, ?_⟩
  · rintro (x | i) <;> simp [stabDeg, he]
  have key : ∀ p, E (stabIncl R X Q p) = stabIncl R X Q (F p) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simpa [stabIncl] using hEl z
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hren : ∀ p : FreeAlgebra R Y,
      rename R (Equiv.sumCongr e (Equiv.refl (Q ⊕ Q))).symm (stabIncl R Y Q p) =
        stabIncl R X Q (rename R e.symm p) := by
    intro p
    induction p using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 z => simp [stabIncl]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  rintro (y | i | i)
  · have h1 := hren (FreeAlgebra.ι R y)
    simp only [stabIncl, FreeAlgebra.lift_ι_apply] at h1
    rw [h1]
    change signedDer _ _ (E (stabIncl R X Q _)) = E (rename R _ (stabIncl R Y Q (d' y)))
    rw [key, hren, key]
    refine (intertwine (F := stabIncl R X Q) (d := d) (fun x => ?_) (fun x => ?_) _).trans
      (congrArg _ (hd y))
    · exact stabIncl_mem_homog (ι_mem_homog deg x)
    · simp [stabIncl, stabGen]
  · simp [hEr, stabGen]
  · simp [hEr, stabGen]

/-- Pairs of pairs are pairs. -/
theorem chainEquiv_stab_stab (k : P → ℕ) (l : Q → ℕ) :
    ChainEquiv (stabDeg (stabDeg deg k) l) (stabGen (stabGen d))
      (stabDeg deg (Sum.elim k l)) (stabGen d) := by
  let e : (X ⊕ (P ⊕ P)) ⊕ (Q ⊕ Q) ≃ X ⊕ ((P ⊕ Q) ⊕ (P ⊕ Q)) :=
    (Equiv.sumAssoc X (P ⊕ P) (Q ⊕ Q)).trans
      (Equiv.sumCongr (Equiv.refl X) (Equiv.sumSumSumComm P P Q Q))
  refine ChainEquiv.of_equiv e (fun x => ?_) (fun x => ?_)
  · rcases x with (x | i | i) | i | i <;> rfl
  · have he : ∀ p, rename R e (stabIncl R (X ⊕ (P ⊕ P)) Q (stabIncl R X P p)) =
        stabIncl R X (P ⊕ Q) p := by
      intro p
      induction p using FreeAlgebra.induction with
      | grade0 r => simp
      | grade1 z => simp [stabIncl, e]
      | mul a b ha hb => simp [ha, hb]
      | add a b ha hb => simp [ha, hb]
    rcases x with (x | i | i) | i | i
    · exact (he _).symm
    all_goals simp [stabGen, stabIncl, e]

/-- Renumbering the pairs of a stabilisation. -/
theorem chainEquiv_stab_congr (f : P ≃ Q) (k : P → ℕ) :
    ChainEquiv (stabDeg deg k) (stabGen d) (stabDeg deg (k ∘ f.symm)) (stabGen d) := by
  let e : X ⊕ (P ⊕ P) ≃ X ⊕ (Q ⊕ Q) := Equiv.sumCongr (Equiv.refl X) (Equiv.sumCongr f f)
  refine ChainEquiv.of_equiv e (fun x => ?_) (fun x => ?_)
  · rcases x with x | i | i <;> simp [stabDeg, e]
  · have he : ∀ p, rename R e (stabIncl R X P p) = stabIncl R X Q p := by
      intro p
      induction p using FreeAlgebra.induction with
      | grade0 r => simp
      | grade1 z => simp [stabIncl, e]
      | mul a b ha hb => simp [ha, hb]
      | add a b ha hb => simp [ha, hb]
    rcases x with x | i | i
    · exact (he _).symm
    all_goals simp [stabGen, e]

/-- Two differential free algebras are stably equivalent when they are chain equivalent after
stabilising each by finitely many pairs. -/
def StableEquiv (deg : X → ℕ) (d : X → FreeAlgebra R X) (deg' : Y → ℕ)
    (d' : Y → FreeAlgebra R Y) : Prop :=
  ∃ (m m' : ℕ) (k : Fin m → ℕ) (k' : Fin m' → ℕ),
    ChainEquiv (stabDeg deg k) (stabGen d) (stabDeg deg' k') (stabGen d')

/-- Chain equivalent algebras are stably equivalent. -/
theorem ChainEquiv.stableEquiv (h : ChainEquiv deg d deg' d') : StableEquiv deg d deg' d' :=
  ⟨0, 0, Fin.elim0, Fin.elim0, h.stab _⟩

/-- An algebra chain equivalent to a stabilisation of another is stably equivalent to it. -/
theorem StableEquiv.of_chainEquiv_stab [Finite P] {k : P → ℕ}
    (h : ChainEquiv deg d (stabDeg deg' k) (stabGen d')) : StableEquiv deg d deg' d' := by
  have : Fintype P := Fintype.ofFinite P
  exact ⟨0, _, Fin.elim0, _, (h.stab (Fin.elim0 : Fin 0 → ℕ)).trans ((chainEquiv_stab_stab _ _).trans
    (chainEquiv_stab_congr (Fintype.equivFin (P ⊕ Fin 0)) _))⟩

/-- Stable equivalence is symmetric. -/
theorem StableEquiv.symm (h : StableEquiv deg d deg' d') : StableEquiv deg' d' deg d := by
  obtain ⟨m, m', k, k', h⟩ := h
  exact ⟨m', m, k', k, h.symm⟩

/-- Stable equivalence is transitive. -/
theorem StableEquiv.trans (h : StableEquiv deg d deg' d') (h' : StableEquiv deg' d' deg'' d'') :
    StableEquiv deg d deg'' d'' := by
  obtain ⟨m, m', k, k', h⟩ := h
  obtain ⟨l, l', j, j', h'⟩ := h'
  have fin : ∀ {a b : ℕ} (u : Fin a → ℕ) (v : Fin b → ℕ),
      Sum.elim u v ∘ finSumFinEquiv.symm = Fin.addCases u v := by
    intro a b u v
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have swap : ∀ {a b : ℕ} (u : Fin a → ℕ) (v : Fin b → ℕ),
      ChainEquiv (stabDeg deg' (Sum.elim u v)) (stabGen d') (stabDeg deg' (Sum.elim v u))
        (stabGen d') := by
    intro a b u v
    have := chainEquiv_stab_congr (deg := deg') (d := d') (Equiv.sumComm (Fin a) (Fin b))
      (Sum.elim u v)
    rwa [show Sum.elim u v ∘ (Equiv.sumComm (Fin a) (Fin b)).symm = Sum.elim v u by
      ext (i | i) <;> rfl] at this
  refine ⟨_, _, Fin.addCases k j, Fin.addCases j' k', ?_⟩
  rw [← fin, ← fin]
  exact (chainEquiv_stab_congr _ _).symm.trans ((chainEquiv_stab_stab k j).symm.trans
    ((h.stab j).trans ((chainEquiv_stab_stab k' j).trans ((swap k' j).trans
      ((chainEquiv_stab_stab j k').symm.trans ((h'.stab k').trans
        ((chainEquiv_stab_stab j' k').trans (chainEquiv_stab_congr _ _))))))))

end NgDGA
