import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelComplex

/-!
# Sums of complexes of webs

If the modules of one family are sums of copies of those of another, compatible with the maps of the
letters, then the homology of the one complex is a sum of copies of the homology of the other, in
shifted internal degrees.

## Main results

* `WebsterWilliamson.nonempty_levelHomology_pi`: the homology of a sum.
* `WebsterWilliamson.nonempty_levelHomology_equiv`: isomorphic families have the same homology.
* `WebsterWilliamson.finrank_levelHomology_eq_sum`: the dimension of the homology of a sum.
-/

noncomputable section

/-- A subquotient of a product is the product of the subquotients. -/
theorem Submodule.nonempty_quotient_submoduleOf_pi {R M M' E : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (φ : (E → M) ≃ₗ[R] M') {Z B : E → Submodule R M}
    {Z' B' : Submodule R M'} (hZ : ∀ y, φ y ∈ Z' ↔ ∀ e, y e ∈ Z e)
    (hB : ∀ y, φ y ∈ B' ↔ ∀ e, y e ∈ B e) :
    Nonempty ((Z' ⧸ B'.submoduleOf Z') ≃ₗ[R] ∀ e, Z e ⧸ (B e).submoduleOf (Z e)) := by
  have hs (z : Z') (e : E) : φ.symm z e ∈ Z e := (hZ _).1 (by simp) e
  let F : Z' →ₗ[R] ∀ e, Z e ⧸ (B e).submoduleOf (Z e) := LinearMap.pi fun e ↦
    ((B e).submoduleOf (Z e)).mkQ ∘ₗ
      (LinearMap.proj e ∘ₗ φ.symm.toLinearMap ∘ₗ Z'.subtype).codRestrict (Z e) fun z ↦ hs z e
  have hF : LinearMap.ker F = B'.submoduleOf Z' := by
    ext z
    have h := hB (φ.symm z)
    rw [φ.apply_symm_apply] at h
    rw [LinearMap.mem_ker, funext_iff]
    exact (forall_congr' fun e ↦ Submodule.Quotient.mk_eq_zero _).trans h.symm
  have hF' : Function.Surjective F := fun q ↦ by
    choose z hz using fun e ↦ Submodule.mkQ_surjective _ (q e)
    refine ⟨⟨φ fun e ↦ z e, (hZ _).2 fun e ↦ (z e).2⟩, funext fun e ↦ ?_⟩
    rw [← hz e]
    exact congrArg (Submodule.mkQ _) (Subtype.ext (congrFun (φ.symm_apply_apply _) e))
  exact ⟨(Submodule.quotEquivOfEq _ _ hF.symm).trans (F.quotKerEquivOfSurjective hF')⟩

namespace WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {R : Type*} [CommRing R]
  {X X' : Levels μ w → Type*} [∀ I, AddCommGroup (X I)] [∀ I, Module R (X I)]
  [∀ I, AddCommGroup (X' I)] [∀ I, Module R (X' I)]
  {f : Fin w.length → ∀ I J, X I →ₗ[R] X J} {f' : Fin w.length → ∀ I J, X' I →ₗ[R] X' J}
  {P : ∀ I, ℤ → Submodule R (X I)} {P' : ∀ I, ℤ → Submodule R (X' I)} {E : Type*} {deg : E → ℤ}

/-- The homology of a sum of copies of a complex, in shifted internal degrees. -/
theorem nonempty_levelHomology_pi (φ : ∀ I, (E → X I) ≃ₗ[R] X' I)
    (hf : ∀ t I J y, f' t I J (φ I y) = φ J fun e ↦ f t I J (y e))
    (hP : ∀ I p y, φ I y ∈ P' I p ↔ ∀ e, y e ∈ P I (p - deg e)) (p b : ℤ) :
    Nonempty (levelHomology f' P' p b ≃ₗ[R] ∀ e, levelHomology f P (p - deg e) b) := by
  let Φ : (E → ∀ I, X I) ≃ₗ[R] ∀ I, X' I :=
    { toFun y I := φ I fun e ↦ y e I
      invFun z e I := (φ I).symm (z I) e
      map_add' y z := funext fun I ↦ map_add (φ I) (fun e ↦ y e I) fun e ↦ z e I
      map_smul' r y := funext fun I ↦ map_smul (φ I) r fun e ↦ y e I
      left_inv y := by simp
      right_inv z := by simp }
  have hd (y) : levelDiff f' (Φ y) = Φ fun e ↦ levelDiff f (y e) := by
    funext J
    have h : (fun e ↦ levelDiff f (y e) J) = ∑ I, ∑ t,
        (-1 : R) ^ (∑ s ∈ Finset.Iio t, (I s : ℕ)) • fun e ↦ f t I J (y e I) := by
      funext e
      simp [levelDiff, Finset.sum_apply]
    change _ = φ J fun e ↦ levelDiff f (y e) J
    rw [h]
    simp [levelDiff, hf, Φ]
  have hp (b : ℤ) (y) : Φ y ∈ levelPiece P' p b ↔ ∀ e, y e ∈ levelPiece P (p - deg e) b := by
    have h (I : Levels μ w) : Φ y I ∈ (if I.degree = b then P' I (p - I.shift) else ⊥) ↔
        ∀ e, y e I ∈ (if I.degree = b then P I (p - deg e - I.shift) else ⊥) := by
      split_ifs
      · exact (hP I _ _).trans (forall_congr' fun e ↦ by rw [sub_right_comm])
      · simp [Φ, funext_iff]
    simp only [levelPiece, Submodule.mem_pi, Set.mem_univ, true_imp_iff, h]
    exact forall_comm
  refine Submodule.nonempty_quotient_submoduleOf_pi Φ (fun y ↦ ?_) fun y ↦ ?_
  · simp [levelCycles, hp, hd, forall_and, funext_iff]
  · refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨x, hx, h⟩ e
      obtain ⟨x, rfl⟩ := Φ.surjective x
      exact ⟨x e, (hp _ x).1 hx e, congrFun (Φ.injective ((hd x).symm.trans h)) e⟩
    · choose x hx h using h
      exact ⟨Φ x, (hp _ x).2 hx, (hd x).trans (congrArg Φ (funext h))⟩

/-- Isomorphic families have the same homology, up to a shift of the internal degree. -/
theorem nonempty_levelHomology_equiv (φ : ∀ I, X I ≃ₗ[R] X' I) (c : ℤ)
    (hf : ∀ t I J x, f' t I J (φ I x) = φ J (f t I J x))
    (hP : ∀ I p x, φ I x ∈ P' I p ↔ x ∈ P I (p - c)) (p b : ℤ) :
    Nonempty (levelHomology f' P' p b ≃ₗ[R] levelHomology f P (p - c) b) :=
  (nonempty_levelHomology_pi (E := Unit) (deg := fun _ ↦ c)
    (fun I ↦ (LinearEquiv.funUnique Unit R (X I)).trans (φ I)) (fun t I J y ↦ hf t I J (y ()))
    (fun I p y ↦ (hP I p (y ())).trans ⟨fun h _ ↦ h, fun h ↦ h ()⟩) p b).map
      (·.trans (LinearEquiv.funUnique Unit R _))

/-- The homology vanishes where the parts of the modules do. -/
theorem subsingleton_levelHomology {p b : ℤ} (h : ∀ I : Levels μ w, P I (p - I.shift) = ⊥) :
    Subsingleton (levelHomology f P p b) := by
  have h₁ : levelPiece P p b = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ funext fun I ↦ ?_
    have := hx I trivial
    simpa [h] using this
  have : Subsingleton (levelCycles f P p b) :=
    (Submodule.subsingleton_iff_eq_bot).2 (eq_bot_mono inf_le_left h₁)
  infer_instance

/-- The homology is finite if the parts of all degrees are. -/
theorem finite_levelHomology [IsNoetherianRing R] [∀ I p, Module.Finite R (P I p)] (p b : ℤ) :
    Module.Finite R (levelHomology f P p b) := by
  have h : (levelPiece P p b).FG := Submodule.fg_pi fun I ↦ by
    split_ifs
    · exact Module.Finite.iff_fg.1 inferInstance
    · exact Submodule.fg_bot
  have := isNoetherian_of_fg_of_noetherian _ h
  have : Module.Finite R (levelCycles f P p b) :=
    Module.Finite.iff_fg.2 (Submodule.FG.of_le_of_isNoetherian inf_le_left)
  infer_instance

/-- The dimension of the homology of a sum of copies of a complex. -/
theorem finrank_levelHomology_eq_sum {K : Type*} [Field K] [∀ I, Module K (X I)]
    [∀ I, Module K (X' I)] {f : Fin w.length → ∀ I J, X I →ₗ[K] X J}
    {f' : Fin w.length → ∀ I J, X' I →ₗ[K] X' J} {P : ∀ I, ℤ → Submodule K (X I)}
    {P' : ∀ I, ℤ → Submodule K (X' I)} [Fintype E] [∀ I p, Module.Finite K (P I p)]
    (φ : ∀ I, (E → X I) ≃ₗ[K] X' I) (hf : ∀ t I J y, f' t I J (φ I y) = φ J fun e ↦ f t I J (y e))
    (hP : ∀ I p y, φ I y ∈ P' I p ↔ ∀ e, y e ∈ P I (p - deg e)) (p b : ℤ) :
    Module.finrank K (levelHomology f' P' p b) =
      ∑ e, Module.finrank K (levelHomology f P (p - deg e) b) := by
  have (e : E) := finite_levelHomology (f := f) (P := P) (p - deg e) b
  have (e : E) : Module.Free K (levelHomology f P (p - deg e) b) := Module.Free.of_divisionRing K _
  exact (nonempty_levelHomology_pi φ hf hP p b).some.finrank_eq.trans (Module.finrank_pi_fintype K)

end WebsterWilliamson
