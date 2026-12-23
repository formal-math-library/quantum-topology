/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# A finite group that detects separating curves

The Heisenberg group of the first homology modulo `g` and the intersection form receives the
group of the closed surface of genus `g`, the relator going to the central element `g = 0`. A
separating curve of genus `h` goes to the central element `h`. This does not depend on the
coordinates: every automorphism of the surface group multiplies the intersection form by a unit,
as the relator goes to a trivial element in all the Heisenberg groups of bilinear forms.

## Main results

* `Surface.FiniteOrderSimple.exists_separating_detector`: a finite group with a character of a
  central subgroup that detects the genus of a separating curve.
-/

noncomputable section

namespace Surface.FiniteOrderSimple

open Matrix

variable {g n : ℕ}

/-- The surface group of genus `g` by its standard presentation. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- The commutator of the handle `i`. -/
def handleComm (i : Fin g) : SurfaceGroup g :=
  PresentedGroup.of (Sum.inl i) * PresentedGroup.of (Sum.inr i) *
    (PresentedGroup.of (Sum.inl i))⁻¹ * (PresentedGroup.of (Sum.inr i))⁻¹

/-- The product of the commutators of the first `h` handles: the standard separating curve of
genus `h`. -/
def sepWord {h : ℕ} (hh : h ≤ g) : SurfaceGroup g :=
  (List.ofFn fun i : Fin h => handleComm (Fin.castLE hh i)).prod

/-- The product of all the commutators is trivial. -/
theorem prod_handleComm : (List.ofFn (handleComm (g := g))).prod = 1 := by
  have h : (List.ofFn (handleComm (g := g))).prod =
      PresentedGroup.mk {surfaceRelator g} (surfaceRelator g) := by
    conv_rhs => arg 2; rw [surfaceRelator]
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp [handleComm, PresentedGroup.of]
  exact h.trans (PresentedGroup.one_of_mem (Set.mem_singleton _))

/-- The homology class modulo `n` of an element of the surface group. -/
def homologyClass (g n : ℕ) : SurfaceGroup g →* Multiplicative (Fin g ⊕ Fin g → ZMod n) :=
  PresentedGroup.toGroup (f := fun i => Multiplicative.ofAdd (Pi.single i 1)) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, surfaceRelator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp

/-- The homology class of a generator. -/
@[simp]
theorem homologyClass_of (i : Fin g ⊕ Fin g) :
    homologyClass g n (PresentedGroup.of i) = Multiplicative.ofAdd (Pi.single i 1) :=
  PresentedGroup.toGroup.of _

/-- The homology class as a vector. -/
def classVec (n : ℕ) (x : SurfaceGroup g) : Fin g ⊕ Fin g → ZMod n :=
  Multiplicative.toAdd (homologyClass g n x)

/-- The class of a product. -/
theorem classVec_mul (x y : SurfaceGroup g) :
    classVec n (x * y) = classVec n x + classVec n y := by
  simp [classVec]

/-- The class of an inverse. -/
theorem classVec_inv (x : SurfaceGroup g) : classVec n x⁻¹ = -classVec n x := by
  simp [classVec]

/-- The element `(v, t)` of the Heisenberg group of the bilinear form with matrix `B`, as a
permutation of vectors paired with scalars. -/
def heis (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n)) (v : Fin g ⊕ Fin g → ZMod n)
    (t : ZMod n) : Equiv.Perm ((Fin g ⊕ Fin g → ZMod n) × ZMod n) where
  toFun q := (v + q.1, t + q.2 + v ⬝ᵥ B *ᵥ q.1)
  invFun q := (q.1 - v, q.2 - t - v ⬝ᵥ B *ᵥ (q.1 - v))
  left_inv q := by
    ext <;> simp
    ring
  right_inv q := by
    ext <;> simp
    ring

variable {B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n)}

/-- The law of the Heisenberg group. -/
theorem heis_mul (v w : Fin g ⊕ Fin g → ZMod n) (s t : ZMod n) :
    heis B v s * heis B w t = heis B (v + w) (s + t + v ⬝ᵥ B *ᵥ w) := by
  ext q <;> simp [heis, Matrix.mulVec_add, dotProduct_add, add_dotProduct] <;> abel

/-- The neutral element of the Heisenberg group. -/
@[simp]
theorem heis_zero : heis B 0 0 = 1 := by
  ext q <;> simp [heis]

/-- An element of the Heisenberg group determines its coordinates. -/
theorem heis_inj {v w : Fin g ⊕ Fin g → ZMod n} {s t : ZMod n}
    (h : heis B v s = heis B w t) : v = w ∧ s = t := by
  have := congrArg (fun e : Equiv.Perm _ => e (0, 0)) h
  simpa [heis] using this

/-- The inverse in the Heisenberg group. -/
theorem heis_inv (v : Fin g ⊕ Fin g → ZMod n) (t : ZMod n) :
    (heis B v t)⁻¹ = heis B (-v) (v ⬝ᵥ B *ᵥ v - t) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [heis_mul, add_neg_cancel, Matrix.mulVec_neg, dotProduct_neg]
  simp

/-- The commutator in the Heisenberg group is central, with the alternation of the form. -/
theorem heis_commutator (v w : Fin g ⊕ Fin g → ZMod n) (s t : ZMod n) :
    heis B v s * heis B w t * (heis B v s)⁻¹ * (heis B w t)⁻¹ =
      heis B 0 (v ⬝ᵥ B *ᵥ w - w ⬝ᵥ B *ᵥ v) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, heis_mul, heis_mul, heis_mul]
  congr 1 <;> simp [add_comm v w]
  abel

/-- A product of central elements of the Heisenberg group. -/
theorem heis_prod_central {m : ℕ} (s : Fin m → ZMod n) :
    (List.ofFn fun i => heis B 0 (s i)).prod = heis B 0 (∑ i, s i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, heis_mul, Fin.sum_univ_succ]
    simp

/-- The alternated value of the form at the handle `i`. -/
def handleValue (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n)) (i : Fin g) : ZMod n :=
  B (Sum.inl i) (Sum.inr i) - B (Sum.inr i) (Sum.inl i)

/-- The homomorphism of the surface group to the Heisenberg group of a form whose alternation
vanishes on the relator. -/
def heisHom (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n))
    (hB : ∑ i, handleValue B i = 0) :
    SurfaceGroup g →* Equiv.Perm ((Fin g ⊕ Fin g → ZMod n) × ZMod n) :=
  PresentedGroup.toGroup (f := fun i => heis B (Pi.single i 1) 0) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, surfaceRelator, map_list_prod, List.map_ofFn]
    trans (List.ofFn fun i => heis B 0 (handleValue B i)).prod
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp [heis_commutator, handleValue]
    · rw [heis_prod_central, hB, heis_zero]

/-- The image of an element lies over its homology class. -/
theorem exists_heisHom_eq (hB : ∑ i, handleValue B i = 0) (x : SurfaceGroup g) :
    ∃ t, heisHom B hB x = heis B (classVec n x) t := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ x
  induction z using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp [classVec]⟩
  | of a =>
    refine ⟨0, ?_⟩
    show heisHom B hB (PresentedGroup.of a) = _
    rw [heisHom, PresentedGroup.toGroup.of]
    rw [classVec, show homologyClass g n (PresentedGroup.mk _ (FreeGroup.of a)) = _ from
      homologyClass_of a]
    rfl
  | inv_of a h =>
    obtain ⟨t, ht⟩ := h
    exact ⟨_, by rw [map_inv, map_inv, ht, heis_inv, classVec_inv]⟩
  | mul y z hy hz =>
    obtain ⟨s, hs⟩ := hy
    obtain ⟨t, ht⟩ := hz
    exact ⟨_, by rw [map_mul, map_mul, hs, ht, heis_mul, classVec_mul]⟩

/-- The matrix of the action of an automorphism on the homology classes modulo `n`: its column `b`
is the class of the image of the generator `b`. -/
def actionMatrix (n : ℕ) (α : SurfaceGroup g ≃* SurfaceGroup g) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n) :=
  Matrix.of fun a b => classVec n (α (PresentedGroup.of b)) a

/-- The standard intersection form. -/
def interForm (g n : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n) :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The class of the image of an element is the image of its class. -/
theorem classVec_map (α : SurfaceGroup g ≃* SurfaceGroup g) (x : SurfaceGroup g) :
    classVec n (α x) = actionMatrix n α *ᵥ classVec n x := by
  have h : (homologyClass g n).comp α.toMonoidHom =
      (AddMonoidHom.toMultiplicative (actionMatrix n α).mulVecLin.toAddMonoidHom).comp
        (homologyClass g n) := PresentedGroup.ext fun i => by
    apply Multiplicative.toAdd.injective
    funext a
    simp [actionMatrix, classVec]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- The matrices of inverse automorphisms are inverse. -/
theorem actionMatrix_symm_mul (α : SurfaceGroup g ≃* SurfaceGroup g) :
    actionMatrix n α.symm * actionMatrix n α = 1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have h := classVec_map (n := n) α.symm (α (PresentedGroup.of i))
  rw [α.symm_apply_apply, classVec_map (n := n) α] at h
  have e : classVec n (PresentedGroup.of i) = Pi.single i 1 := by simp [classVec]
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← e]
  exact h.symm

/-- The alternated value of a form at the images of the handle `i` under an automorphism. -/
def imageValue (α : SurfaceGroup g ≃* SurfaceGroup g)
    (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n)) (i : Fin g) : ZMod n :=
  classVec n (α (PresentedGroup.of (Sum.inl i))) ⬝ᵥ
      B *ᵥ classVec n (α (PresentedGroup.of (Sum.inr i))) -
    classVec n (α (PresentedGroup.of (Sum.inr i))) ⬝ᵥ
      B *ᵥ classVec n (α (PresentedGroup.of (Sum.inl i)))

/-- The image of the commutator of a handle in a Heisenberg group. -/
theorem heisHom_map_handleComm (hB : ∑ i, handleValue B i = 0)
    (α : SurfaceGroup g ≃* SurfaceGroup g) (i : Fin g) :
    heisHom B hB (α (handleComm i)) = heis B 0 (imageValue α B i) := by
  obtain ⟨s, hs⟩ := exists_heisHom_eq hB (α (PresentedGroup.of (Sum.inl i)))
  obtain ⟨t, ht⟩ := exists_heisHom_eq hB (α (PresentedGroup.of (Sum.inr i)))
  simp only [handleComm, map_mul, map_inv, hs, ht, heis_commutator, imageValue]

/-- An automorphism carries the relator to zero in every Heisenberg group. -/
theorem sum_imageValue_eq_zero (α : SurfaceGroup g ≃* SurfaceGroup g)
    (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n)) (hB : ∑ i, handleValue B i = 0) :
    ∑ i, imageValue α B i = 0 := by
  have h1 := congrArg (fun x => heisHom B hB (α x)) (prod_handleComm (g := g))
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, heisHom_map_handleComm hB α,
    heis_prod_central, map_one] at h1
  exact (heis_inj (h1.trans heis_zero.symm)).2

/-- The summed values at the images of the handles pair the form with the image of the
intersection form. -/
theorem sum_imageValue_eq (α : SurfaceGroup g ≃* SurfaceGroup g)
    (B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n)) :
    ∑ i, imageValue α B i =
      ∑ a, ∑ b, B a b * (actionMatrix n α * interForm g n * (actionMatrix n α)ᵀ) a b := by
  have e : ∀ v w : Fin g ⊕ Fin g → ZMod n, v ⬝ᵥ B *ᵥ w = ∑ a, ∑ b, B a b * (v a * w b) :=
    fun v w => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [imageValue, e, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp [Matrix.mul_apply, interForm, Fintype.sum_sum_type, actionMatrix, Matrix.one_apply,
    Finset.sum_sub_distrib]
  abel

/-- The alternation of an elementary form at the relator is the intersection number. -/
theorem sum_handleValue_single (a b : Fin g ⊕ Fin g) :
    ∑ i, handleValue (Matrix.single a b (1 : ZMod n)) i = interForm g n a b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [handleValue, interForm, Matrix.single, Matrix.one_apply, ite_and]
  all_goals exact if_congr eq_comm rfl rfl

/-- **An automorphism multiplies the intersection form by a unit.** -/
theorem exists_unit_actionMatrix (hg : 1 ≤ g) (α : SurfaceGroup g ≃* SurfaceGroup g) :
    ∃ c : (ZMod n)ˣ, (actionMatrix n α)ᵀ * interForm g n * actionMatrix n α =
      (c : ZMod n) • interForm g n := by
  have key : ∀ β : SurfaceGroup g ≃* SurfaceGroup g, ∃ c : ZMod n,
      actionMatrix n β * interForm g n * (actionMatrix n β)ᵀ = c • interForm g n := by
    intro β
    let i₀ : Fin g := ⟨0, hg⟩
    set K := actionMatrix n β * interForm g n * (actionMatrix n β)ᵀ with hK
    refine ⟨K (Sum.inl i₀) (Sum.inr i₀), Matrix.ext fun a b => ?_⟩
    let B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n) :=
      Matrix.single a b 1 - interForm g n a b • Matrix.single (Sum.inl i₀) (Sum.inr i₀) 1
    have hB : ∑ i, handleValue B i = 0 := by
      have : ∀ i, handleValue B i = handleValue (Matrix.single a b (1 : ZMod n)) i -
          interForm g n a b *
            handleValue (Matrix.single (Sum.inl i₀) (Sum.inr i₀) (1 : ZMod n)) i := fun i => by
        simp [handleValue, B, Matrix.single]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_handleValue_single, sum_handleValue_single]
      simp [interForm]
    have h := (sum_imageValue_eq β B).symm.trans (sum_imageValue_eq_zero β B hB)
    simp [B, sub_mul, Finset.sum_sub_distrib, Matrix.single, ite_and, ← hK] at h
    rw [sub_eq_zero] at h
    rw [h, Matrix.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨c, hc⟩ := key α
  obtain ⟨c', hc'⟩ := key α.symm
  set M := actionMatrix n α
  set M' := actionMatrix n α.symm
  set J := interForm g n
  have hM'M : M' * M = 1 := actionMatrix_symm_mul α
  have hJ : J * J = -1 := by simp [J, interForm, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  have hcc : c * c' = 1 := by
    have h1 : M' * (M * J * Mᵀ) * M'ᵀ = J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM'M, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hM'M, Matrix.transpose_one, Matrix.mul_one]
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, hc', smul_smul] at h1
    have := congrFun (congrFun h1 (Sum.inl ⟨0, hg⟩)) (Sum.inr ⟨0, hg⟩)
    simpa [J, interForm] using this
  refine ⟨⟨c, c', hcc, (mul_comm c' c).trans hcc⟩, ?_⟩
  show Mᵀ * J * M = c • J
  have h3 : M * J * Mᵀ * J = -(c • (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod n))) := by
    rw [hc, Matrix.smul_mul, hJ, smul_neg]
  have h4 : J * Mᵀ * J = -(c • M') := by
    calc J * Mᵀ * J = M' * M * (J * Mᵀ * J) := by rw [hM'M, Matrix.one_mul]
      _ = M' * (M * J * Mᵀ * J) := by simp only [Matrix.mul_assoc]
      _ = -(c • M') := by rw [h3, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one]
  calc Mᵀ * J * M = -(J * J) * (Mᵀ * J * M) := by rw [hJ, neg_neg, Matrix.one_mul]
    _ = -(J * (J * Mᵀ * J) * M) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = c • J := by
      rw [h4, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hM'M, Matrix.mul_one]

/-- **The separating detector.** A finite group with a character of a central subgroup such that
every conjugate of the image under an automorphism of a standard separating curve of genus
`0 < h < g`, or of its inverse, is central with a value of which no power prime to `g` is
trivial. -/
theorem exists_separating_detector (hg : 1 ≤ g) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : SurfaceGroup g →* G) (Z : Subgroup G)
      (χ : Z →* ℂˣ), Z ≤ Subgroup.center G ∧
      ∀ (α : SurfaceGroup g ≃* SurfaceGroup g) (w : SurfaceGroup g) (h : ℕ) (hh : h ≤ g),
        0 < h → h < g → ∀ x ∈ ({w * α (sepWord hh) * w⁻¹, (w * α (sepWord hh) * w⁻¹)⁻¹} :
          Set (SurfaceGroup g)),
          ∃ hm : φ x ∈ Z, ∀ N : ℕ, N.Coprime g → χ ⟨φ x, hm⟩ ^ N ≠ 1 := by
  classical
  have : NeZero g := ⟨by omega⟩
  let B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod g) := Matrix.fromBlocks 0 1 0 0
  have hB : ∑ i, handleValue B i = 0 := by simp [handleValue, B]
  let G : Subgroup (Equiv.Perm ((Fin g ⊕ Fin g → ZMod g) × ZMod g)) :=
    { carrier := {e | ∃ v t, heis B v t = e}
      mul_mem' := by
        rintro _ _ ⟨v, s, rfl⟩ ⟨w, t, rfl⟩
        exact ⟨_, _, (heis_mul v w s t).symm⟩
      one_mem' := ⟨0, 0, heis_zero⟩
      inv_mem' := by
        rintro _ ⟨v, t, rfl⟩
        exact ⟨_, _, (heis_inv v t).symm⟩ }
  let φ : SurfaceGroup g →* G :=
    (heisHom B hB).codRestrict G fun x =>
      let ⟨t, ht⟩ := exists_heisHom_eq hB x
      ⟨_, t, ht.symm⟩
  let Z : Subgroup G :=
    { carrier := {e | ∃ t, heis B 0 t = (e : Equiv.Perm _)}
      mul_mem' := by
        rintro a b ⟨s, hs⟩ ⟨t, ht⟩
        exact ⟨s + t, by rw [Subgroup.coe_mul, ← hs, ← ht, heis_mul]; simp⟩
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by
        rintro a ⟨t, ht⟩
        exact ⟨-t, by rw [Subgroup.coe_inv, ← ht, heis_inv]; simp⟩ }
  have hZ : Z ≤ Subgroup.center G := by
    rintro a ⟨t, ht⟩
    refine Subgroup.mem_center_iff.2 ?_
    rintro ⟨_, v, s, rfl⟩
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← ht, heis_mul, heis_mul]
    simp [add_comm]
  let coord : Z → ZMod g := fun z =>
    (((z : G) : Equiv.Perm ((Fin g ⊕ Fin g → ZMod g) × ZMod g)) (0, 0)).2
  have hcoord : ∀ (z : Z) (t : ZMod g), heis B 0 t = ((z : G) : Equiv.Perm _) → coord z = t :=
    fun z t h => by simp [coord, ← h, heis]
  let χ₀ : Z →* ℂ :=
    { toFun := fun z => ZMod.stdAddChar (coord z)
      map_one' := by
        rw [hcoord 1 0 (by simp)]
        exact AddChar.map_zero_eq_one _
      map_mul' := fun z z' => by
        obtain ⟨s, hs⟩ := z.2
        obtain ⟨t, ht⟩ := z'.2
        rw [hcoord z s hs, hcoord z' t ht, hcoord (z * z') (s + t) (by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hs, ← ht, heis_mul]; simp)]
        exact AddChar.map_add_eq_mul _ s t }
  let χ : Z →* ℂˣ := χ₀.toHomUnits
  refine ⟨G, inferInstance, inferInstance, φ, Z, χ, hZ, fun α w h hh h0 hlt x hx => ?_⟩
  obtain ⟨c, hc⟩ := exists_unit_actionMatrix (n := g) hg α
  have hval : ∀ i, imageValue α B i = (c : ZMod g) := fun i => by
    have := congrFun (congrFun hc (Sum.inl i)) (Sum.inr i)
    rw [Matrix.smul_apply, smul_eq_mul, show interForm g g (Sum.inl i) (Sum.inr i) = 1 by
      simp [interForm], mul_one] at this
    rw [← this]
    simp only [imageValue, actionMatrix, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Matrix.mulVec, Fintype.sum_sum_type]
    simp [B, interForm, Matrix.one_apply]
    simp [sub_eq_add_neg, mul_comm, add_comm]
  have hsep : heisHom B hB (α (sepWord hh)) = heis B 0 ((h : ZMod g) * c) := by
    simp only [sepWord, map_list_prod, List.map_ofFn, Function.comp_def,
      heisHom_map_handleComm hB α, heis_prod_central, hval]
    simp
  have hconj : heisHom B hB (w * α (sepWord hh) * w⁻¹) = heis B 0 ((h : ZMod g) * c) := by
    obtain ⟨t, ht⟩ := exists_heisHom_eq hB w
    rw [map_mul, map_mul, map_inv, hsep, ht, mul_inv_eq_iff_eq_mul, heis_mul, heis_mul]
    simp [add_comm]
  obtain ⟨u, hu, hux⟩ : ∃ u : ZMod g, IsUnit u ∧ heisHom B hB x = heis B 0 ((h : ZMod g) * u) := by
    rcases hx with rfl | rfl
    · exact ⟨c, c.isUnit, hconj⟩
    · exact ⟨-c, c.isUnit.neg, by rw [map_inv, hconj, heis_inv]; simp⟩
  have hm : φ x ∈ Z := ⟨_, hux.symm⟩
  refine ⟨hm, fun N hN hχ => ?_⟩
  have h1 : ((ZMod.stdAddChar ((h : ZMod g) * u) : ℂ)) ^ N = 1 := by
    have := congrArg Units.val hχ
    rw [Units.val_pow_eq_pow_val, Units.val_one] at this
    rwa [show (χ ⟨φ x, hm⟩ : ℂ) = ZMod.stdAddChar (coord ⟨φ x, hm⟩) from rfl,
      hcoord _ _ hux.symm] at this
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_zero_eq_one (ψ := ZMod.stdAddChar (N := g))] at h1
  have h2 := ZMod.injective_stdAddChar h1
  rw [nsmul_eq_mul, ← mul_assoc, hu.mul_left_eq_zero, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd h0 ((Nat.Coprime.dvd_of_dvd_mul_left hN.symm h2))) (by omega)

end Surface.FiniteOrderSimple
