import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.OpenWeb
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordWeb

/-!
# The cohomology of an open web is its ring

A symmetric polynomial in the variables of the strands has a class in the cohomology of a web. For
an open web, this is an isomorphism from the ring of the web. It is compatible with the inverse
images for maps of webs. A natural endomorphism of the cohomology is a scalar.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.symmetricClass`: the classes.
* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.ringEquiv`: the isomorphism.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.pull_map_symmetricClass`: inverse images.
* `WebsterWilliamson.QuotientStack.FlagTheory.UnitClass.apply_eq_smul`: endomorphisms.
-/

open CategoryTheory MvPolynomial Soergel

noncomputable section

universe w

namespace WebsterWilliamson

variable {N : ℕ}

theorem isOpen_openWeb {m : ℕ} (K : Fin m → Set ℕ) : (openWeb (N := N) K).IsOpen where
  injective_right := Fin.succ_injective m
  exists_lt := ⟨fun x : Fin (m + 1) ↦ x, fun a : Fin m ↦ Nat.lt_succ_self a⟩

namespace Web.Hom

variable {W W' : Web N} (f : W'.Hom W)

/-- The map of the webs in which all strands have the colour one. -/
def flags : W'.flags.Hom W.flags where
  vertex := f.vertex
  edge := f.edge
  left_vertex := f.left_vertex
  right_vertex := f.right_vertex
  vertex_eq := f.vertex_eq
  edge_eq _ _ _ := id

theorem fromFlags_comp_flags : W.fromFlags.comp f.flags = f.comp W'.fromFlags := rfl

variable {R : Type} [CommRing R]

theorem rename_mem_symmetricPolynomials [IsDomain R] [Fintype W.Edge]
    {p : MvPolynomial (W.Edge × Fin N) R} (hp : p ∈ W.symmetricPolynomials R) :
    rename f.onVariables p ∈ W'.symmetricPolynomials R := by
  obtain ⟨φ, hφ⟩ := W.exists_comp_edgePolynomial_eq R fun x ↦ (W'.edgePolynomial R (f.edge x)).comp
    (Subalgebra.inclusion (blockInvariants_mono (f.edge_eq x)))
  have h := W.symmetricPolynomials_hom_ext (φ := (Subalgebra.val _).comp φ)
    (ψ := (rename f.onVariables).comp (Subalgebra.val _)) fun x ↦ by
      rw [AlgHom.comp_assoc, hφ]
      exact AlgHom.ext fun g ↦ (rename_rename (Prod.mk x) f.onVariables g.1).symm
  exact (DFunLike.congr_fun h ⟨p, hp⟩).symm ▸ (φ ⟨p, hp⟩).2

end Web.Hom

namespace QuotientStack.FlagTheory.UnitClass

variable {k R : Type} [CommRing k] [CommRing R] [IsDomain R] {T : FlagTheory.{w} k R}
  (u : T.UnitClass) (W : Web N) [Finite W.Vertex] [Fintype W.Edge]

/-- The class of a symmetric polynomial. -/
def symmetricClass : W.symmetricPolynomials R →ₗ[R] T.H (W.stack k) :=
  (LinearEquiv.ofInjective _ (T.injective_pull W.isFlag_fromFlags)).symm.toLinearMap.comp
    (LinearMap.codRestrict _ ((LinearMap.applyₗ (u.one _)).comp
      ((T.eval W.isFlag_fromFlags.coordinate).toLinearMap.comp (Subalgebra.val _).toLinearMap))
        fun p ↦ u.exists_pull_eq_eval p.2)

theorem pull_symmetricClass (p : W.symmetricPolynomials R) :
    T.pull W.isFlag_fromFlags.isSmooth (u.symmetricClass W p) =
      T.eval W.isFlag_fromFlags.coordinate p.1 (u.one _) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _
    (T.injective_pull (W.isFlag_fromFlags))).apply_symm_apply _)

variable {W}

/-- The inverse images of the classes of symmetric polynomials. -/
theorem pull_map_symmetricClass {W' : Web N} [Finite W'.Vertex] [Fintype W'.Edge] (f : W'.Hom W)
    (h : Function.Injective f.vertex) (h' : ∀ a p q,
      W.vertex a p = W.vertex a q → W'.vertex (f.vertex a) p = W'.vertex (f.vertex a) q)
    (p : W.symmetricPolynomials R) :
    T.pull (f.isSmooth_map k h h') (u.symmetricClass W p) =
      u.symmetricClass W' ⟨rename f.onVariables p, f.rename_mem_symmetricPolynomials p.2⟩ := by
  refine T.injective_pull W'.isFlag_fromFlags ?_
  rw [pull_symmetricClass, T.pull_pull]
  refine (T.pull_pull W.isFlag_fromFlags.isSmooth (f.flags.isSmooth_map k h h') _).symm.trans ?_
  rw [pull_symmetricClass, T.pull_eval _ (χ := W'.isFlag_fromFlags.coordinate)
    (σ := f.onVariables) fun _ _ _ _ _ ↦ rfl, u.pull_one]

theorem surjective_symmetricClass (hW : W.IsOpen) : Function.Surjective (u.symmetricClass W) := by
  intro y
  obtain ⟨p, hp, h⟩ := u.exists_eval_eq_pull hW y
  exact ⟨⟨p, hp⟩, T.injective_pull W.isFlag_fromFlags ((u.pull_symmetricClass W _).trans h)⟩

theorem symmetricClass_eq_zero_iff (hW : W.IsOpen) {p : W.symmetricPolynomials R} :
    u.symmetricClass W p = 0 ↔ p.1 ∈ W.relations R := by
  rw [← map_eq_zero_iff _ (T.injective_pull W.isFlag_fromFlags), pull_symmetricClass]
  exact ⟨(u.isPresented hW).2 _, u.eval_eq_zero W⟩

/-- The class of a strand of colour one acts by its variable. -/
theorem mul_symmetricClass {x : W.Edge} {i : Fin N} (hi : ∀ j, W.edge x j = W.edge x i → j = i)
    {p q : W.symmetricPolynomials R} (h : q.1 = X (x, i) * p.1) :
    T.mul (W.strandCharacter k x i hi) (u.symmetricClass W p) = u.symmetricClass W q := by
  refine T.injective_pull W.isFlag_fromFlags ?_
  rw [pull_symmetricClass, h, map_mul, Module.End.mul_apply, ← pull_symmetricClass, eval_X]
  exact T.pull_mul _ (fun _ _ _ _ ↦ rfl) _

/-- **The cohomology of an open web is its ring.** -/
def ringEquiv (hW : W.IsOpen) : W.ring R ≃ₗ[R] T.H (W.stack k) :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm.trans
    ((Submodule.quotEquivOfEq _ _ (Submodule.ext fun _ ↦
      (u.symmetricClass_eq_zero_iff hW).symm)).trans
        ((u.symmetricClass W).quotKerEquivOfSurjective (u.surjective_symmetricClass hW)))

@[simp]
theorem ringEquiv_mk (hW : W.IsOpen) (p : W.symmetricPolynomials R) :
    u.ringEquiv hW (Ideal.Quotient.mk _ p) = u.symmetricClass W p := rfl

/-- An endomorphism that commutes with inverse images and with the classes of characters is a
scalar on the cohomology of open webs. -/
theorem apply_eq_smul {φ : ∀ S : QuotientStack k, Module.End R (T.H S)} {r : R}
    (h₁ : ∀ {S S' : QuotientStack k} {f : Map S S'} (hf : f.IsSmooth) (x : T.H S'),
      φ S (T.pull hf x) = T.pull hf (φ S' x))
    (h₂ : ∀ {S : QuotientStack k} (χ : Character S), Commute (φ S) (T.mul χ))
    (h₃ : ∀ S, φ S (u.one S) = r • u.one S) (hW : W.IsOpen) (x : T.H (W.stack k)) :
    φ _ x = r • x := by
  obtain ⟨p, -, hp⟩ := u.exists_eval_eq_pull hW x
  have key (p : MvPolynomial (W.Edge × Fin N) R) :
      Commute (φ _) (T.eval W.isFlag_fromFlags.coordinate p) := by
    induction p using MvPolynomial.induction_on with
    | C r => exact (AlgHom.commutes (T.eval _) r).symm ▸ (Algebra.commutes r (φ _)).symm
    | add p q hp hq => exact (map_add (T.eval _) p q).symm ▸ hp.add_right hq
    | mul_X p i hp =>
      rw [map_mul, eval_X]
      exact hp.mul_right (h₂ _)
  refine T.injective_pull W.isFlag_fromFlags ?_
  rw [← h₁, ← hp, map_smul, ← hp, ← map_smul, ← h₃]
  exact LinearMap.congr_fun (key p) _

end QuotientStack.FlagTheory.UnitClass

end WebsterWilliamson
