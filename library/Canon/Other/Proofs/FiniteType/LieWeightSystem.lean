import Canon.Other.Proofs.FiniteType.ChordDiagram
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Contraction

/-!
# Weight systems from Lie algebras and Lie superalgebras

A Lie superalgebra with an invariant form and a finite-dimensional representation gives functions
on chord diagrams on the circle: put the Casimir tensor on every chord and multiply along the circle
in the representation, then take the supertrace, or the scalar when the product is one.
-/

namespace Canon.FiniteType

open Module

variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {g : LieSuperalgebra K L} {G : SuperGrading K V}

namespace LieSuperalgebra.Representation

/-- A linear functional applied to the product of the images of `m` elements, as a multilinear
form. -/
noncomputable def coefficientForm (ρ : g.Representation G) (φ : Module.End K V →ₗ[K] K) (m : ℕ) :
    MultilinearMap K (fun _ : Fin m => L) K :=
  φ.compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin K m (Module.End K V)).compLinearMap fun _ => ρ.toLinearMap)

omit [FiniteDimensional K V] in
theorem coefficientForm_apply (ρ : g.Representation G) (φ : Module.End K V →ₗ[K] K) {m : ℕ}
    (x : Fin m → L) :
    ρ.coefficientForm φ m x = φ (List.ofFn fun k => ρ.toLinearMap (x k)).prod :=
  rfl

/-- The supertrace of the product of the images of `m` elements, as a multilinear form. -/
noncomputable def supertraceForm (ρ : g.Representation G) (m : ℕ) :
    MultilinearMap K (fun _ : Fin m => L) K :=
  ρ.coefficientForm G.supertrace m

theorem supertraceForm_apply (ρ : g.Representation G) {m : ℕ} (x : Fin m → L) :
    ρ.supertraceForm m x = G.supertrace (List.ofFn fun k => ρ.toLinearMap (x k)).prod :=
  rfl

theorem supertraceForm_rotate (ρ : g.Representation G) {m : ℕ} {a : ZMod 2}
    (x : Fin (m + 1) → L) (hx : x 0 ∈ g.part a) :
    ρ.supertraceForm (m + 1) (x ∘ finRotate (m + 1)) =
      koszulSign K a a * ρ.supertraceForm (m + 1) x := by
  rw [supertraceForm_apply, supertraceForm_apply, List.ofFn_succ' , List.ofFn_succ]
  simp only [Function.comp_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.last_add_one,
    List.concat_eq_append, List.prod_append, List.prod_nil, mul_one, List.prod_cons]
  rw [G.supertrace_mul_comm (ρ.map_mem _ hx), ← mul_assoc, koszulSign_mul_self, one_mul]

end LieSuperalgebra.Representation

variable [FiniteDimensional K L] {α : Type*} [DecidableEq α]

/-- The value of a Lie superalgebra weight system on a word of chord ends read from a base point:
the contraction of the supertrace of the product along the word. -/
noncomputable def lieWordValue (B : LinearMap.BilinForm K L) (ρ : g.Representation G)
    (l : List α) : K :=
  contract g.toSuperGrading B l.get (ρ.supertraceForm l.length)

theorem lieWordValue_eq (B : LinearMap.BilinForm K L) (ρ : g.Representation G) {l : List α}
    {m : ℕ} {w : Fin m → α} (h : l = List.ofFn w) :
    lieWordValue B ρ l = contract g.toSuperGrading B w (ρ.supertraceForm m) := by
  obtain rfl : l.length = m := by simp [h]
  rw [lieWordValue, List.ofFn_injective ((List.ofFn_get l).trans h)]

theorem lieWordValue_map {β : Type*} [DecidableEq β] (B : LinearMap.BilinForm K L)
    (ρ : g.Representation G) {f : α → β} (hf : Function.Injective f) (l : List α) :
    lieWordValue B ρ (l.map f) = lieWordValue B ρ l := by
  rw [lieWordValue_eq B ρ (w := f ∘ l.get) (by rw [← List.map_ofFn, List.ofFn_get]), contract,
    contractInBasis_comp _ _ _ hf]
  rfl

theorem lieWordValue_rotate_one {B : LinearMap.BilinForm K L} (hB : g.IsMetric B)
    (ρ : g.Representation G) {l : List α} (hl : ∀ a ∈ l, l.count a = 2) :
    lieWordValue B ρ (l.rotate 1) = lieWordValue B ρ l := by
  cases l with
  | nil => rfl
  | cons x t =>
    have key : ∀ w : Fin (t.length + 1) → α, IsChordWord w →
        contract g.toSuperGrading B (w ∘ finRotate (t.length + 1))
            (ρ.supertraceForm (t.length + 1)) =
          contract g.toSuperGrading B w (ρ.supertraceForm (t.length + 1)) := fun w hw =>
      contractInBasis_rotate g.toSuperGrading.isHomogeneousBasis_homogeneousBasis
        hB.nondegenerate hB.even hB.supersymm hw _ _
        fun i => ρ.supertraceForm_rotate (g.toSuperGrading.homogeneousBasis ∘ i)
          (g.toSuperGrading.isHomogeneousBasis_homogeneousBasis (i 0))
    have h : (x :: t).rotate 1 =
        List.ofFn ((x :: t).get ∘ finRotate (t.length + 1) : Fin (t.length + 1) → α) := by
      rw [List.ofFn_succ']
      simp [Fin.coeSucc_eq_succ]
    rw [lieWordValue_eq B ρ h,
      lieWordValue_eq B ρ (w := ((x :: t).get : Fin (t.length + 1) → α)) (List.ofFn_get _).symm]
    exact key _ (isChordWord_get hl)

theorem lieWordValue_isRotated {B : LinearMap.BilinForm K L} (hB : g.IsMetric B)
    (ρ : g.Representation G) {l l' : List α} (h : l ~r l') (hl : ∀ a ∈ l, l.count a = 2) :
    lieWordValue B ρ l = lieWordValue B ρ l' := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [← List.rotate_rotate l n 1, lieWordValue_rotate_one hB ρ fun a ha => by
      rw [(l.rotate_perm n).count_eq]
      exact hl a (List.mem_rotate.1 ha)]
    exact ih

/-- The weight system of a representation of a metrised Lie superalgebra, on chord diagrams with
`n` chords on the circle. The circle is read along its orientation from any point, the Casimir
tensor of the form is inserted at each chord, the factors are multiplied in the representation with
a sign for every crossing of two odd chords, and the supertrace is taken.


-/
noncomputable def lieWeightSystem {B : LinearMap.BilinForm K L} (hB : g.IsMetric B)
    (ρ : g.Representation G) (n : ℕ) : ChordDiagram Skeleton.circle n → K :=
  Quotient.lift (fun w => lieWordValue B ρ (w.word (.inl 0))) fun w w' h => by
    obtain ⟨e, he⟩ := h
    rw [← lieWordValue_map B ρ e.injective]
    refine lieWordValue_isRotated hB ρ (he (.inl 0)) fun a ha => ?_
    simpa [Fintype.sum_sum_type] using (w.relabel e).count_eq_two a

/-- `W` is the scalar weight system of a representation of a metrised Lie superalgebra on a non-zero
space: on every chord diagram, read from any point, the product along the circle with the Casimir
tensor at each chord is `W` times the identity. The scalar is there also when the superdimension,
and with it the supertrace, is zero.


-/
def LieSuperalgebra.Representation.IsScalarWeightSystem (ρ : g.Representation G)
    (B : LinearMap.BilinForm K L) {n : ℕ} (W : ChordDiagram Skeleton.circle n → K) : Prop :=
  g.IsMetric B ∧ Nontrivial V ∧
    ∀ (w : ChordWord Skeleton.circle (Fin n)) (φ : Module.End K V →ₗ[K] K),
      contract g.toSuperGrading B (w.word (.inl 0)).get (ρ.coefficientForm φ _) =
        W (ChordDiagram.mk w) * φ 1

end Canon.FiniteType
