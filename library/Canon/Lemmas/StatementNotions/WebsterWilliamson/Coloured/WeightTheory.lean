import Canon.Lemmas.Soergel.PartialTrace
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Grading
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebClasses
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Weights on the cohomology of quotient stacks

The Frobenius automorphism is an endomorphism of the cohomology of quotient stacks. It commutes with
inverse images and with the products with the classes of characters. So after an extension of the
scalars, the generalised eigenspaces for some of the eigenvalues form a theory of the same kind.

## Main definitions

* `WebsterWilliamson.QuotientStack.FlagTheory.baseChange`: the extension of the scalars.
* `WebsterWilliamson.QuotientStack.FlagTheory.Endomorphism`: endomorphisms of a theory.
* `WebsterWilliamson.QuotientStack.FlagTheory.Endomorphism.part`: the generalised eigenspaces for
  the eigenvalues in a set.

## Main results

* `WebsterWilliamson.QuotientStack.FlagTheory.Endomorphism.subsingleton_part`: if the eigenvalue on
  the classifying stacks of tori is not in the set, then the theory vanishes on open webs.
-/

open CategoryTheory MvPolynomial Soergel TensorProduct

noncomputable section

universe w

namespace WebsterWilliamson

section LinearAlgebra

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The sum of the generalised eigenspaces for the eigenvalues in a set. -/
def eigenvaluePart (φ : Module.End K V) (A : Set K) : Submodule K V :=
  ⨆ α ∈ A, φ.maxGenEigenspace α

variable {φ : Module.End K V} {ψ : Module.End K W} {A : Set K}

theorem apply_mem_eigenvaluePart {f : V →ₗ[K] W} (h : ∀ x, f (φ x) = ψ (f x)) {x : V}
    (hx : x ∈ eigenvaluePart φ A) : f x ∈ eigenvaluePart ψ A := by
  suffices eigenvaluePart φ A ≤ (eigenvaluePart ψ A).comap f from this hx
  refine iSup₂_le fun α hα x hx ↦ Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have key := Module.End.commute_pow_left_of_commute (f := f) (g := φ - α • 1) (g₂ := ψ - α • 1)
    (LinearMap.ext fun x ↦ by simp [h]) n
  exact ⟨n, congr($key x).trans ((congrArg f hn).trans (map_zero f))⟩

theorem mem_eigenvaluePart_of_apply_mem {f : V →ₗ[K] W} (hf : Function.Bijective f)
    (h : ∀ x, f (φ x) = ψ (f x)) {x : V} (hx : f x ∈ eigenvaluePart ψ A) :
    x ∈ eigenvaluePart φ A := by
  let e := LinearEquiv.ofBijective f hf
  have := apply_mem_eigenvaluePart (f := e.symm.toLinearMap) (ψ := φ)
    (fun y ↦ e.symm_apply_eq.2 ((congrArg ψ (e.apply_symm_apply y).symm).trans (h _).symm)) hx
  exact (e.symm_apply_apply x) ▸ this

theorem coe_pow_restrict {p : Submodule K V} (h : ∀ x ∈ p, φ x ∈ p) (n : ℕ) (x : p) :
    ((φ.restrict h ^ n) x : V) = (φ ^ n) x := by
  rw [Module.End.pow_restrict, LinearMap.restrict_apply]

theorem bijective_of_coe_eq {n : ℕ} {f : (Fin n → V) →ₗ[K] W} (hf : Function.Bijective f)
    (h : ∀ y, f (φ.compLeft (Fin n) y) = ψ (f y))
    {g : (Fin n → eigenvaluePart φ A) → eigenvaluePart ψ A} (hg : ∀ y, g y = f fun i ↦ y i) :
    Function.Bijective g := by
  refine ⟨fun y z hyz ↦ ?_, fun z ↦ ?_⟩
  · have := hf.1 ((hg y).symm.trans (congr(($hyz).1).trans (hg z)))
    exact funext fun i ↦ Subtype.ext (congrFun this i)
  · obtain ⟨y, hy⟩ := hf.2 z.1
    have hy' := mem_eigenvaluePart_of_apply_mem hf h (hy ▸ z.2)
    have key (i : Fin n) : y i ∈ eigenvaluePart φ A :=
      apply_mem_eigenvaluePart (f := LinearMap.proj (φ := fun _ ↦ V) i) (fun _ ↦ rfl) hy'
    exact ⟨fun i ↦ ⟨y i, key i⟩, Subtype.ext ((hg _).trans hy)⟩

theorem baseChange_apply_mem {L : Type*} [CommRing L] [Algebra K L] {p : Submodule K V}
    {q : Submodule K W} {f : V →ₗ[K] W} (h : ∀ x ∈ p, f x ∈ q) {x : L ⊗[K] V}
    (hx : x ∈ p.baseChange L) : f.baseChange L x ∈ q.baseChange L := by
  obtain ⟨y, rfl⟩ := hx
  induction y with
  | zero => simp
  | add y z hy hz => simpa using add_mem hy hz
  | tmul a x => exact Submodule.tmul_mem_baseChange_of_mem a (h x.1 x.2)

end LinearAlgebra

namespace QuotientStack.FlagTheory

variable {k R : Type} [CommRing k] [CommRing R] (T : FlagTheory.{w} k R)

theorem bijective_powerSum_of_isSplit {N : ℕ} {W W' : Web N} [Finite W.Vertex] [Finite W.Edge]
    {f : W'.Hom W} {x : W.Edge} {p : Fin N} (h : f.IsSplit x p) :
    Function.Bijective (T.powerSum (S' := W.stack k) h.isSmooth h.character
      (Finset.univ.filter fun q ↦ W.edge x q = W.edge x p).card) :=
  funext (T.powerSum_apply _ _) ▸ T.bijective_split h

section BaseChange

variable (K : Type) [CommRing K] [Algebra R K]

theorem baseChange_powerSum {S S' : QuotientStack k} {φ : Map S S'} (hφ : φ.IsSmooth)
    (χ : Character S) (n : ℕ) (y : K ⊗[R] (Fin n → T.H S')) :
    (T.powerSum hφ χ n).baseChange K y = ∑ i : Fin n, ((T.mul χ).baseChange K ^ (i : ℕ))
      ((T.pull hφ).baseChange K (piRight R K K (fun _ ↦ T.H S') y i)) := by
  induction y with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, Pi.add_apply, Finset.sum_add_distrib]
  | tmul a y => simp [powerSum_apply, tmul_sum, ← LinearMap.baseChange_pow]

/-- The extension of the scalars of a theory. -/
def baseChange : FlagTheory.{w} k K where
  H S := K ⊗[R] T.H S
  pull hφ := (T.pull hφ).baseChange K
  mul χ := (T.mul χ).baseChange K
  commute χ χ' := (T.commute χ χ').map (Module.End.baseChangeHom R K _)
  pull_pull hφ hθ x := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact congr((LinearMap.baseChange K $(LinearMap.ext (T.pull_pull hφ hθ))) x)
  pull_mul hφ χ χ' h x := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    exact congr((LinearMap.baseChange K $(LinearMap.ext (T.pull_mul hφ h))) x)
  pull_eq h hφ hφ' := congrArg (LinearMap.baseChange K) (T.pull_eq h hφ hφ')
  bijective_pull h :=
    ((LinearEquiv.ofBijective _ (T.bijective_pull h)).baseChange R K _ _).bijective
  bijective_split h := by
    convert ((piRight R K K _).symm.trans ((LinearEquiv.ofBijective _
      (T.bijective_powerSum_of_isSplit h)).baseChange R K _ _)).bijective with y
    exact .trans (by simp) (T.baseChange_powerSum K h.isSmooth h.character _ _).symm

theorem baseChange_eval {S : QuotientStack k} {κ : Type} (χ : κ → Character S)
    (p : MvPolynomial κ R) : (T.eval χ p).baseChange K =
      (T.baseChange K).eval χ (map (algebraMap R K) p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [map_C, ← algebraMap_eq, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact ((Module.End.baseChangeHom R K (T.H S)).commutes r).trans
      (IsScalarTower.algebraMap_apply R K (Module.End K (K ⊗[R] T.H S)) r)
  | add p q hp hq => rw [map_add, LinearMap.baseChange_add, hp, hq, map_add, map_add]; rfl
  | mul_X p i hp =>
    rw [map_mul, LinearMap.baseChange_mul, hp, eval_X, map_mul, map_X, map_mul, eval_X]
    rfl

/-- The image of an element in the extension of the scalars. -/
def toBaseChange {S : QuotientStack k} (x : T.H S) : (T.baseChange K).H S := (1 : K) ⊗ₜ[R] x

theorem eval_toBaseChange {S : QuotientStack k} {κ : Type} (χ : κ → Character S) (x : T.H S)
    (y : K ⊗[R] MvPolynomial κ R) :
    (T.baseChange K).eval χ (algebraTensorAlgEquiv R K y) (T.toBaseChange K x) =
      ((LinearMap.applyₗ x).comp (T.eval χ).toLinearMap).baseChange K y := by
  induction y with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | add y z hy hz => rw [map_add, map_add, map_add, ← hy, ← hz]; rfl
  | tmul a p =>
    rw [algebraTensorAlgEquiv_tmul, map_smul, ← baseChange_eval]
    exact (smul_tmul' a (1 : K) (T.eval χ p x)).trans (by rw [smul_eq_mul, mul_one]; rfl)

variable {T} in
/-- The classes of one of the extension of the scalars. -/
def UnitClass.baseChange (u : T.UnitClass) : (T.baseChange K).UnitClass where
  one S := T.toBaseChange K (u.one S)
  pull_one hφ := congrArg (T.toBaseChange K) (u.pull_one hφ)
  bijective_eval W _ _ := by
    have h : Function.Bijective ((LinearMap.applyₗ (u.one _)).comp
      (T.eval W.isFlag_fromFlags.coordinate).toLinearMap) := u.bijective_eval W
    refine (Function.Bijective.of_comp_iff _ (algebraTensorAlgEquiv R K).bijective).1 ?_
    refine (congrArg _ (funext (T.eval_toBaseChange K _ _))).mpr ?_
    exact ((LinearEquiv.ofBijective _ h).baseChange R K _ _).bijective

end BaseChange

/-- An endomorphism of all modules of a theory that commutes with inverse images and with the
products with the classes of characters. -/
structure Endomorphism where
  /-- The endomorphism of the module of a quotient stack. -/
  app (S : QuotientStack k) : Module.End R (T.H S)
  app_pull {S S' : QuotientStack k} {φ : Map S S'} (hφ : φ.IsSmooth) (x : T.H S') :
    app S (T.pull hφ x) = T.pull hφ (app S' x)
  commute {S : QuotientStack k} (χ : Character S) : Commute (app S) (T.mul χ)

namespace Endomorphism

variable {T} (φ : T.Endomorphism)

theorem app_powerSum {S S' : QuotientStack k} {f : Map S S'} (hf : f.IsSmooth) (χ : Character S)
    (n : ℕ) (y : Fin n → T.H S') :
    T.powerSum hf χ n ((φ.app S').compLeft (Fin n) y) = φ.app S (T.powerSum hf χ n y) := by
  rw [powerSum_apply, powerSum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ .trans (congrArg _ (φ.app_pull hf (y i)).symm)
    congr($(((φ.commute χ).pow_right i).eq.symm) _)

/-- The extension of the scalars of an endomorphism. -/
def baseChange (K : Type) [CommRing K] [Algebra R K] : (T.baseChange K).Endomorphism where
  app S := (φ.app S).baseChange K
  app_pull hφ x := by
    change (LinearMap.baseChange K _ ∘ₗ LinearMap.baseChange K _) x =
      (LinearMap.baseChange K _ ∘ₗ LinearMap.baseChange K _) x
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congr((LinearMap.baseChange K $(LinearMap.ext (φ.app_pull hφ))) x)
  commute χ := (φ.commute χ).map (Module.End.baseChangeHom R K _)

theorem baseChange_app_one {u : T.UnitClass} {r : R} (h : ∀ S, φ.app S (u.one S) = r • u.one S)
    (K : Type) [CommRing K] [Algebra R K] (S : QuotientStack k) :
    (φ.baseChange K).app S ((u.baseChange K).one S) =
      algebraMap R K r • (u.baseChange K).one S := by
  refine (congrArg ((1 : K) ⊗ₜ[R] ·) (h S)).trans ?_
  exact (tmul_smul r (1 : K) (u.one S)).trans (algebraMap_smul K r ((1 : K) ⊗ₜ[R] u.one S)).symm

/-- The sums of the generalised eigenspaces for the eigenvalues in a set. -/
def part (A : Set R) : FlagTheory.{w} k R where
  H S := eigenvaluePart (φ.app S) A
  pull hφ := (T.pull hφ).restrict fun _ ↦ apply_mem_eigenvaluePart fun x ↦ (φ.app_pull hφ x).symm
  mul χ := (T.mul χ).restrict fun _ ↦ apply_mem_eigenvaluePart fun x ↦
    congr($((φ.commute χ).symm.eq) x)
  commute χ χ' := LinearMap.ext fun x ↦ Subtype.ext congr($((T.commute χ χ').eq) x.1)
  pull_pull hφ hθ x := Subtype.ext (T.pull_pull hφ hθ x.1)
  pull_mul hφ χ χ' h x := Subtype.ext (T.pull_mul hφ h x.1)
  pull_eq h hφ hφ' := LinearMap.ext fun x ↦ Subtype.ext congr($(T.pull_eq h hφ hφ') x.1)
  bijective_pull h := by
    refine ⟨fun x y hxy ↦ Subtype.ext ((T.bijective_pull h).1 congr(($hxy).1)), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (T.bijective_pull h).2 y.1
    exact ⟨⟨x, mem_eigenvaluePart_of_apply_mem (T.bijective_pull h)
      (fun x ↦ (φ.app_pull _ x).symm) (hx ▸ y.2)⟩, Subtype.ext hx⟩
  bijective_split h := by
    refine bijective_of_coe_eq (T.bijective_powerSum_of_isSplit h) (φ.app_powerSum _ _ _) fun y ↦ ?_
    refine (Submodule.coe_sum ..).trans (.trans ?_ (T.powerSum_apply ..).symm)
    exact Finset.sum_congr rfl fun i _ ↦ coe_pow_restrict ..

theorem coe_eval_part {A : Set R} {S : QuotientStack k} {κ : Type} (χ : κ → Character S)
    (p : MvPolynomial κ R) (x : (φ.part A).H S) :
    ((φ.part A).eval χ p x).1 = T.eval χ p x.1 := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C r => rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]; rfl
  | add p q hp hq => rw [map_add, map_add]; exact congrArg₂ (· + ·) (hp x) (hq x)
  | mul_X p i hp => rw [map_mul, map_mul, eval_X, eval_X]; exact hp _

variable {φ} in
/-- The classes of one belong to the generalised eigenspace for their eigenvalue. -/
def unitClass {u : T.UnitClass} {r : R} (h : ∀ S, φ.app S (u.one S) = r • u.one S) {A : Set R}
    (hr : r ∈ A) : (φ.part A).UnitClass where
  one S := ⟨u.one S, Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem hr
    (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (h S))))⟩
  pull_one hφ := Subtype.ext (u.pull_one hφ)
  bijective_eval W _ _ := by
    refine ⟨fun p q hpq ↦ (u.bijective_eval W).1 ?_, fun y ↦ ?_⟩
    · exact (φ.coe_eval_part ..).symm.trans (congr(($hpq).1).trans (φ.coe_eval_part ..))
    · obtain ⟨p, hp⟩ := (u.bijective_eval W).2 y.1
      exact ⟨p, Subtype.ext ((φ.coe_eval_part ..).trans hp)⟩

/-- If the eigenvalue of the classes of one is not in the set, then the theory vanishes on open
webs. -/
theorem subsingleton_part {K : Type} [Field K] {T : FlagTheory.{w} k K} {φ : T.Endomorphism}
    {u : T.UnitClass} {r : K} (h : ∀ S, φ.app S (u.one S) = r • u.one S) {A : Set K} (hr : r ∉ A)
    {N : ℕ} {W : Web N} [Finite W.Vertex] [Fintype W.Edge] (hW : W.IsOpen) :
    Subsingleton ((φ.part A).H (W.stack k)) := by
  have hφ : φ.app (W.stack k) = r • 1 :=
    LinearMap.ext (u.apply_eq_smul φ.app_pull φ.commute h hW)
  refine (Submodule.subsingleton_iff_eq_bot).2 (iSup₂_eq_bot.2 fun α hα ↦ ?_)
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
  rw [hφ, ← sub_smul, smul_pow, one_pow] at hn
  exact (smul_eq_zero.1 hn).resolve_left (pow_ne_zero n (sub_ne_zero.2 fun h ↦ hr (h ▸ hα)))

end Endomorphism

namespace Grading

variable {T} (G : T.Grading)

/-- The grading of the extension of the scalars. -/
def baseChange (K : Type) [CommRing K] [Algebra R K] : (T.baseChange K).Grading where
  piece S p := (G.piece S p).baseChange K
  isInternal S := DirectSum.IsInternal.baseChange (S := K) (G.piece S) (G.isInternal S)
  pull_mem hφ _ _ hx := baseChange_apply_mem (fun _ ↦ G.pull_mem hφ) hx
  mul_mem χ _ _ hx := baseChange_apply_mem (fun _ ↦ G.mul_mem χ) hx

/-- The grading of the sums of generalised eigenspaces of an endomorphism of degree zero. -/
def part {φ : T.Endomorphism} (h : ∀ S p, ∀ x ∈ G.piece S p, φ.app S x ∈ G.piece S p) (A : Set R) :
    (φ.part A).Grading where
  piece S p := (G.piece S p).comap (eigenvaluePart (φ.app S) A).subtype
  isInternal S := Internal.isInternal_comap_subtype _ (G.isInternal S) _ fun p _ ↦
    apply_mem_eigenvaluePart (Internal.proj_comm _ (G.isInternal S) _ (h S) p)
  pull_mem hφ _ _ hx := G.pull_mem hφ hx
  mul_mem χ _ _ hx := G.mul_mem χ hx

end Grading

end QuotientStack.FlagTheory

end WebsterWilliamson
