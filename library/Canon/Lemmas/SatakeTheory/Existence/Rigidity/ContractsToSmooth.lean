import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TowerPoints
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Smooth.Pi

/-!
# Algebras that contract to smooth ones

The algebras that contract to smooth ones contain the smooth ones and are closed under tensor
products and finite products.  So finite families of compatible points of a smooth algebra in a
tower of nilpotent thickenings are the points of such an algebra.

## Main results

* `SatakeTheory.ContractsToSmooth.tensorProduct`: tensor products;
* `SatakeTheory.ContractsToSmooth.pi`: finite products;
* `SatakeTheory.ContractsToSmooth.of_smooth_base`: another base;
* `SatakeTheory.exists_towerFamilies`: families of points in a tower.
-/

universe u

open scoped TensorProduct Polynomial

namespace SatakeTheory

variable {A : Type u} [CommRing A]

/-- Evaluation of polynomials is natural in the algebra. -/
theorem aeval_comp_mapAlgHom {B D : Type u} [CommRing B] [Algebra A B] [CommRing D] [Algebra A D]
    (f : B →ₐ[A] D) {b : B} {d : D} (hd : f b = d) :
    ((Polynomial.aeval d).restrictScalars A).comp (Polynomial.mapAlgHom f) =
      f.comp ((Polynomial.aeval b).restrictScalars A) := by
  subst hd
  refine AlgHom.ext fun p => ?_
  simpa [Polynomial.eval_map] using Polynomial.eval₂_hom (p := p) (f : B →+* D) b

namespace ContractsToSmooth

/-- Smooth algebras contract to themselves. -/
theorem of_smooth (B : Type u) [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    ContractsToSmooth A B :=
  ⟨B, _, _, AlgHom.id A B, AlgHom.id A B, IsScalarTower.toAlgHom A B B[X], inferInstance, rfl,
    AlgHom.ext fun b => by simp, AlgHom.ext fun b => by simp⟩

variable {B C : Type u} [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]

/-- **Tensor products.** -/
theorem tensorProduct (hB : ContractsToSmooth A B) (hC : ContractsToSmooth A C) :
    ContractsToSmooth A (B ⊗[A] C) := by
  obtain ⟨B', _, _, j, r, h, hs, hr, h₁, h₀⟩ := hB
  obtain ⟨C', _, _, j', r', h', hs', hr', h₁', h₀'⟩ := hC
  let i : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let i' : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  let H : B ⊗[A] C →ₐ[A] (B ⊗[A] C)[X] := Algebra.TensorProduct.productMap
    ((Polynomial.mapAlgHom i).comp h) ((Polynomial.mapAlgHom i').comp h')
  have key {g : B →ₐ[A] B} {g' : C →ₐ[A] C} {b : B} {c : C} {d : B ⊗[A] C} (hb : i b = d)
      (hc : i' c = d) (hg : ((Polynomial.aeval b).restrictScalars A).comp h = g)
      (hg' : ((Polynomial.aeval c).restrictScalars A).comp h' = g') :
      ((Polynomial.aeval d).restrictScalars A).comp H = Algebra.TensorProduct.map g g' := by
    subst hg hg'
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
    · simpa [H, i] using AlgHom.congr_fun (aeval_comp_mapAlgHom i hb) (h x)
    · simpa [H, i'] using AlgHom.congr_fun (aeval_comp_mapAlgHom i' hc) (h' x)
  refine ⟨B' ⊗[A] C', inferInstance, inferInstance, Algebra.TensorProduct.map j j',
    Algebra.TensorProduct.map r r', H, Algebra.Smooth.comp A B' _, ?_,
    (key (map_one i) (map_one i') h₁ h₁').trans Algebra.TensorProduct.map_id,
    (key (map_zero i) (map_zero i') h₀ h₀').trans (Algebra.TensorProduct.map_comp _ _ _ _)⟩
  rw [← Algebra.TensorProduct.map_comp, hr, hr', Algebra.TensorProduct.map_id]

/-- **Finite products.** -/
theorem pi {ι : Type} [Finite ι] {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (hB : ∀ i, ContractsToSmooth A (B i)) : ContractsToSmooth A (∀ i, B i) := by
  choose B' _ _ j r h hs hr h₁ h₀ using hB
  let e : (∀ i, B i)[X] ≃ₐ[A] ∀ i, (B i)[X] := AlgEquiv.ofRingEquiv (f := Polynomial.piEquiv B)
    fun a => funext fun i =>
      (Polynomial.map_C (Pi.evalRingHom B i) : (Polynomial.C (algebraMap A _ a)).map _ = _)
  let H : (∀ i, B i) →ₐ[A] (∀ i, B i)[X] :=
    (e.symm : _ →ₐ[A] _).comp (AlgHom.pi fun i => (h i).comp (Pi.evalAlgHom A B i))
  have he (b : ∀ i, B i) (i : ι) : Polynomial.mapAlgHom (Pi.evalAlgHom A B i) (H b) = h i (b i) :=
    congrFun (e.apply_symm_apply _) i
  have key (b b' : ∀ i, B i) (i : ι) : Polynomial.aeval b (H b') i =
      Polynomial.aeval (b i) (h i (b' i)) := by
    rw [← he]
    exact (AlgHom.congr_fun (aeval_comp_mapAlgHom (Pi.evalAlgHom A B i) rfl) (H b')).symm
  refine ⟨∀ i, B' i, inferInstance, inferInstance,
    AlgHom.pi fun i => (j i).comp (Pi.evalAlgHom A B' i),
    AlgHom.pi fun i => (r i).comp (Pi.evalAlgHom A B i), H,
    ⟨(Algebra.FormallySmooth.pi_iff B').2 fun i => inferInstance, inferInstance⟩, ?_, ?_, ?_⟩
  · exact AlgHom.ext fun b => funext fun i => AlgHom.congr_fun (hr i) (b i)
  · exact AlgHom.ext fun b => funext fun i => (key 1 b i).trans (AlgHom.congr_fun (h₁ i) (b i))
  · exact AlgHom.ext fun b => funext fun i => (key 0 b i).trans (AlgHom.congr_fun (h₀ i) (b i))

/-- **Another base.** -/
theorem of_smooth_base {A' : Type u} [CommRing A'] [Algebra A A'] [Algebra.Smooth A A']
    [Algebra A' B] [IsScalarTower A A' B] (hB : ContractsToSmooth A' B) :
    ContractsToSmooth A B := by
  obtain ⟨B', _, _, j, r, h, hs, hr, h₁, h₀⟩ := hB
  let : Algebra A B' := ((algebraMap A' B').comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  exact ⟨B', _, _, j.restrictScalars A, r.restrictScalars A, h.restrictScalars A,
    Algebra.Smooth.comp A A' B', AlgHom.ext fun b => AlgHom.congr_fun hr b,
    AlgHom.ext fun b => AlgHom.congr_fun h₁ b, AlgHom.ext fun b => AlgHom.congr_fun h₀ b⟩

end ContractsToSmooth

section Tower

variable (C : ℕ → Type u) [∀ m, CommRing (C m)] [∀ m, Algebra A (C m)]
  (t : ∀ m, C (m + 1) →ₐ[A] C m) {H : Type u} [CommRing H] [Algebra A H]

variable {C t} in
/-- Points in a tower are natural in the algebra. -/
theorem IsTowerPoint.map {R S : Type u} [CommRing R] [Algebra A R] [CommRing S] [Algebra A S]
    {φ : ∀ m, H →ₐ[A] R ⊗[A] C m} (hφ : IsTowerPoint C t φ) (q : R →ₐ[A] S) :
    IsTowerPoint C t fun m =>
      (Algebra.TensorProduct.map q (AlgHom.id A (C m))).comp (φ m) := fun m =>
  AlgHom.ext fun x => (tensorMap_comm _ _ _).symm.trans
    (congrArg (Algebra.TensorProduct.map q (AlgHom.id A (C m))) (AlgHom.congr_fun (hφ m) x))

/-- **Finite families of points of a smooth algebra in a tower of nilpotent thickenings** are the
points of an algebra that contracts to a smooth one. -/
theorem exists_towerFamilies [Algebra.Smooth A H] [∀ m, Module.Finite A (C m)]
    [∀ m, Module.Projective A (C m)] (ht : ∀ m, Function.Surjective (t m))
    (hn : ∀ m c d, t m c = 0 → t m d = 0 → c * d = 0) (ι : Type) [Finite ι] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (υ : ι → ∀ m, H →ₐ[A] B ⊗[A] C m),
      (∀ i, IsTowerPoint C t (υ i)) ∧
      (∀ (R : Type u) [CommRing R] [Algebra A R] (φ : ι → ∀ m, H →ₐ[A] R ⊗[A] C m),
        (∀ i, IsTowerPoint C t (φ i)) → ∃! ψ : B →ₐ[A] R,
          ∀ i m, (Algebra.TensorProduct.map ψ (AlgHom.id A (C m))).comp (υ i m) = φ i m) ∧
      ContractsToSmooth A B := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨B, _, _, υ, hυ, hB, hc⟩ := h
    refine ⟨B, _, _, fun i => υ (e.symm i), fun i => hυ _, fun R _ _ φ hφ => ?_, hc⟩
    obtain ⟨ψ, h₁, h₂⟩ := hB R (fun i => φ (e i)) fun i => hφ _
    refine ⟨ψ, fun i => by simpa using h₁ (e.symm i), fun ψ' h' => h₂ ψ' fun i m => ?_⟩
    simpa using h' (e i) m
  | h_empty =>
    exact ⟨A, _, _, PEmpty.elim, fun i => i.elim, fun R _ _ φ _ => ⟨Algebra.ofId A R,
      fun i => i.elim, fun ψ _ => Subsingleton.elim _ _⟩,
      have : Algebra.Smooth A A := ⟨inferInstance, inferInstance⟩
      .of_smooth A⟩
  | h_option h =>
    obtain ⟨B, _, _, υ, hυ, hB, hc⟩ := h
    obtain ⟨B₁, _, _, υ₁, hυ₁, hB₁, hc₁⟩ := exists_towerPoints (H := H) C t ht hn
    let l : B₁ →ₐ[A] B₁ ⊗[A] B := Algebra.TensorProduct.includeLeft
    let r : B →ₐ[A] B₁ ⊗[A] B := Algebra.TensorProduct.includeRight
    refine ⟨B₁ ⊗[A] B, _, _, fun i m => i.elim
        ((Algebra.TensorProduct.map l (AlgHom.id A (C m))).comp (υ₁ m))
        fun i => (Algebra.TensorProduct.map r (AlgHom.id A (C m))).comp (υ i m),
      fun i => ?_, fun R _ _ φ hφ => ?_, hc₁.tensorProduct hc⟩
    · cases i with
      | none => exact hυ₁.map l
      | some i => exact (hυ i).map r
    obtain ⟨ψ₁, h₁, hu₁⟩ := hB₁ R (φ none) (hφ none)
    obtain ⟨ψ, h, hu⟩ := hB R (fun i => φ (some i)) fun i => hφ _
    have hcomp {P D : Type u} [CommRing P] [Algebra A P] [CommRing D] [Algebra A D]
        (q : P →ₐ[A] B₁ ⊗[A] B) (p : B₁ ⊗[A] B →ₐ[A] R) (x : H →ₐ[A] P ⊗[A] D) :
        (Algebra.TensorProduct.map p (AlgHom.id A D)).comp
          ((Algebra.TensorProduct.map q (AlgHom.id A D)).comp x) =
        (Algebra.TensorProduct.map (p.comp q) (AlgHom.id A D)).comp x :=
      AlgHom.ext fun x => tensorMap_tensorMap _ _ _
    refine ⟨Algebra.TensorProduct.productMap ψ₁ ψ, fun i m => ?_, fun p hp => ?_⟩
    · cases i with
      | none => exact (hcomp _ _ _).trans (by rw [Algebra.TensorProduct.productMap_left, h₁])
      | some i => exact (hcomp _ _ _).trans (by rw [Algebra.TensorProduct.productMap_right, h])
    · exact Algebra.TensorProduct.ext
        ((hu₁ _ fun m => (hcomp l p _).symm.trans (hp none m)).trans
          (Algebra.TensorProduct.productMap_left ψ₁ ψ).symm)
        ((hu _ fun i m => (hcomp r p _).symm.trans (hp (some i) m)).trans
          (Algebra.TensorProduct.productMap_right ψ₁ ψ).symm)

end Tower

end SatakeTheory
