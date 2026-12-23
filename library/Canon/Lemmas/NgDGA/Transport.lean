import Canon.Lemmas.NgDGA.Cancellation

/-!
# Renaming generators

A bijection of generators carries tame maps to tame maps and differentials to differentials. In
particular the cancellation of pairs applies to an algebra whose generators are split into a
kept part and pairs by a bijection.
-/

namespace NgDGA

variable {R : Type*} [CommRing R] {X Y W : Type*}

/-- The map of free algebras induced by a map of generators. -/
noncomputable def rename (R : Type*) [CommRing R] (f : X → Y) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R Y :=
  FreeAlgebra.lift R (FreeAlgebra.ι R ∘ f)

/-- Renaming a generator. -/
@[simp]
theorem rename_ι (f : X → Y) (x : X) :
    rename R f (FreeAlgebra.ι R x) = FreeAlgebra.ι R (f x) := by
  simp [rename]

/-- Renamings compose. -/
@[simp]
theorem rename_rename (f : X → Y) (g : Y → W) (p : FreeAlgebra R X) :
    rename R g (rename R f p) = rename R (g ∘ f) p := by
  have : (rename R g).comp (rename R f) = rename R (g ∘ f) := by
    ext x
    simp
  exact DFunLike.congr_fun this p

/-- Renaming by the identity. -/
@[simp]
theorem rename_id (p : FreeAlgebra R X) : rename R (id : X → X) p = p := by
  have : rename R (id : X → X) = AlgHom.id R _ := by
    ext x
    simp
  exact DFunLike.congr_fun this p

/-- Renaming back. -/
@[simp]
theorem rename_symm_rename (e : X ≃ Y) (p : FreeAlgebra R X) :
    rename R e.symm (rename R e p) = p := by
  simp

/-- Renaming respects degrees. -/
theorem rename_mem_homog {deg : X → ℕ} {deg' : Y → ℕ} {f : X → Y}
    (hf : ∀ x, deg' (f x) = deg x) {m : ℕ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg m) :
    rename R f p ∈ homog R deg' m :=
  map_mem_homog (fun x => by simpa [hf] using ι_mem_homog (R := R) deg' (f x)) hp

/-- Renaming carries generated subalgebras to generated subalgebras. -/
theorem rename_mem_adjoin {f : X → Y} {s : Set X} {t : Set Y} (hst : ∀ x ∈ s, f x ∈ t)
    {p : FreeAlgebra R X} (hp : p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' s)) :
    rename R f p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' t) := by
  have : Algebra.adjoin R (FreeAlgebra.ι R '' s) ≤
      (Algebra.adjoin R (FreeAlgebra.ι R '' t)).comap (rename R f) :=
    Algebra.adjoin_le (by
      rintro _ ⟨x, hx, rfl⟩
      exact Algebra.subset_adjoin ⟨f x, hst x hx, by simp⟩)
  exact this hp

/-- Renaming commutes with the differentials of generators renamed alike. -/
theorem signedDer_rename {deg : X → ℕ} {deg' : Y → ℕ} {f : X → Y} (hf : ∀ x, deg' (f x) = deg x)
    {d : X → FreeAlgebra R X} {d' : Y → FreeAlgebra R Y}
    (hd : ∀ x, d' (f x) = rename R f (d x)) (p : FreeAlgebra R X) :
    signedDer deg' d' (rename R f p) = rename R f (signedDer deg d p) :=
  intertwine (fun x => rename_mem_homog hf (ι_mem_homog deg x)) (fun x => by simp [hd]) p

/-- A bijection of generators carries a tame map to a tame map. -/
theorem rename_conj_mem_tame {deg : X → ℕ} {deg' : Y → ℕ} (e : X ≃ Y)
    (he : ∀ x, deg' (e x) = deg x) {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (hF : F ∈ tame R deg) :
    ((rename R e).comp F).comp (rename R e.symm) ∈ tame R deg' := by
  induction hF using Submonoid.closure_induction with
  | mem F hF =>
    rcases hF with ⟨g, u, v, hv, hv', hk, hl⟩ | ⟨π, hπ, hx⟩
    · refine IsElem.mem_tame ⟨e g, u, rename R e v, ?_, ?_, ?_, ?_⟩
      · rw [he]; exact rename_mem_homog he hv
      · exact rename_mem_adjoin (fun x hx => by simpa using hx) hv'
      · simp [hk]
      · intro l hl'
        have : e.symm l ≠ g := fun h => hl' (by simp [← h])
        simp [hl _ this]
    · refine IsPermMap.mem_tame ⟨(e.symm.trans π).trans e, fun y => ?_, fun y => by simp [hx]⟩
      rw [Equiv.trans_apply, Equiv.trans_apply, he, hπ, ← he, Equiv.apply_symm_apply]
  | one =>
    have : ((rename R e).comp 1).comp (rename R e.symm) = 1 := by
      ext y
      simp
    rw [this]
    exact one_mem _
  | mul F G _ _ hF hG =>
    have : ((rename R e).comp (F * G)).comp (rename R e.symm) =
        (((rename R e).comp F).comp (rename R e.symm)) *
          (((rename R e).comp G).comp (rename R e.symm)) := by
      ext y
      simp
    rw [this]
    exact mul_mem hF hG


/-- Cancellation of pairs along a bijection of the generators with `Z ⊕ (P ⊕ P)`: if each
`x p` has differential a unit times `y p` plus terms of lower rank, and a chain map to an algebra
on `Z` kills the `x p` and is the renaming on the kept generators, the algebra is tame isomorphic
to the stabilisation. -/
theorem exists_tame_chain_of_cancellation_equiv {Z P : Type*} [Finite Z] [Finite P]
    (e : Z ⊕ (P ⊕ P) ≃ X) {deg : X → ℕ} {degZ : Z → ℕ} {k : P → ℕ}
    (he : ∀ x, deg (e x) = stabDeg degZ k x)
    {d : X → FreeAlgebra R X} (hd : ∀ x, d x ∈ homog R deg (deg x - 1))
    (hd2 : ∀ x, signedDer deg d (d x) = 0) (hd0 : ∀ x, deg x = 0 → d x = 0)
    {dZ : Z → FreeAlgebra R Z} (hdZ : ∀ z, dZ z ∈ homog R degZ (degZ z - 1))
    (hdZ2 : ∀ z, signedDer degZ dZ (dZ z) = 0) (hdZ0 : ∀ z, degZ z = 0 → dZ z = 0)
    (π : FreeAlgebra R X →ₐ[R] FreeAlgebra R Z)
    (hπ : ∀ x, π (FreeAlgebra.ι R x) ∈ homog R degZ (deg x))
    (hπd : ∀ x, π (d x) = signedDer degZ dZ (π (FreeAlgebra.ι R x)))
    (hπx : ∀ p, π (FreeAlgebra.ι R (e (Sum.inr (Sum.inl p)))) = 0)
    (hπz : ∀ z, π (FreeAlgebra.ι R (e (Sum.inl z))) = FreeAlgebra.ι R z)
    (rank : X → ℕ) (u : P → Rˣ)
    (hv : ∀ p, d (e (Sum.inr (Sum.inl p))) -
        (u p : R) • FreeAlgebra.ι R (e (Sum.inr (Sum.inr p))) ∈
      below R rank (rank (e (Sum.inr (Sum.inr p))))) :
    ∃ F ∈ tame R (stabDeg degZ k),
      ∀ x, signedDer (stabDeg degZ k) (fun x => rename R e.symm (d (e x))) (F x) =
        F (signedDer (stabDeg degZ k) (stabGen dZ) x) := by
  have hes : ∀ x, stabDeg degZ k (e.symm x) = deg x := fun x => by
    rw [← he, Equiv.apply_symm_apply]
  have hren : ∀ x, rename R e.symm (d (e (e.symm x))) = rename R e.symm (d x) := fun x => by
    rw [Equiv.apply_symm_apply]
  refine exists_tame_chain_of_cancellation (fun x => ?_) (fun x => ?_) (fun x hx => ?_) hdZ hdZ2
    hdZ0 (π.comp (rename R e)) (fun x => ?_) (fun x => ?_) (fun p => by simp [hπx]) 1
    (one_mem _) (fun z => by simp [hπz]) (fun p => rank (e (Sum.inr (Sum.inr p)))) u fun p => ?_
  · rw [← he]; exact rename_mem_homog hes (hd _)
  · rw [signedDer_rename hes (d := d) hren, hd2, map_zero]
  · rw [hd0 _ (by rw [he]; exact hx), map_zero]
  · simpa [he] using hπ (e x)
  · simpa using hπd (e x)
  · have := rename_mem_adjoin (f := e.symm)
      (t := {x | ∀ r, x = Sum.inr (Sum.inr r) →
        rank (e (Sum.inr (Sum.inr r))) < rank (e (Sum.inr (Sum.inr p)))})
      (fun x hx r hr => by rw [← hr, Equiv.apply_symm_apply]; exact hx) (hv p)
    simpa using this

end NgDGA
