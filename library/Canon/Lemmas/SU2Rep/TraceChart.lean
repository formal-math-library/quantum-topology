/-
Local charts of the irreducible locus of the representation space of a surface group, by trace
functions.
-/
import Canon.Lemmas.SU2Rep.GaugeSlice
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Mathlib.SetTheory.Cardinal.Free

/-!
# Charts of the irreducible locus of a surface group by trace functions

Let `Γ` be a group with standard generators `a`, `b`: the fundamental group of a closed oriented
surface of genus `g`.

* `SU2Rep.IsStandardGenerators.exists_hom`, `SU2Rep.IsStandardGenerators.hom_ext`: the
  homomorphisms from `Γ` are the tuples that satisfy the relation.
* `SU2Rep.IsStandardGenerators.exists_not_commute`: an irreducible representation sends two
  generators to matrices that do not commute.
* `SU2Rep.IsStandardGenerators.exists_traceChart`: through every irreducible representation
  there is a smooth family of irreducible representations, with parameter in an open subset of
  `ℝ^(6g-6)`, on which `6g - 6` trace functions are the coordinates of the parameter and whose
  classes form an open subset of the representation space.
-/

open Matrix Topology
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-! ### Homomorphisms from a group with standard generators -/

/-- The image of the relator under the homomorphism of the presentation is `1`. -/
theorem IsStandardGenerators.lift_relator (hab : IsStandardGenerators a b) :
    FreeGroup.lift (Sum.elim a b) (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 := by
  have h : commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g ∈ (FreeGroup.lift (Sum.elim a b)).ker := by
    rw [hab.2]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  exact MonoidHom.mem_ker.1 h

/-- The universal property of a group with standard generators: a tuple of elements of a group
`H` that satisfies the relation is the tuple of the images of the generators under a
homomorphism. -/
theorem IsStandardGenerators.exists_hom {H : Type*} [Group H] (hab : IsStandardGenerators a b)
    (B : Fin g ⊕ Fin g → H)
    (hB : FreeGroup.lift B (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) :
    ∃ φ : Γ →* H, ∀ w, φ (FreeGroup.lift (Sum.elim a b) w) = FreeGroup.lift B w := by
  have hker : (FreeGroup.lift (Sum.elim a b)).ker ≤ (FreeGroup.lift B).ker := by
    rw [hab.2]
    exact Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (MonoidHom.mem_ker.2 hB))
  exact ⟨(FreeGroup.lift (Sum.elim a b)).liftOfSurjective hab.1 ⟨FreeGroup.lift B, hker⟩,
    fun w => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w⟩

/-- Two homomorphisms from a group with standard generators that agree on the generators are
equal. -/
theorem IsStandardGenerators.hom_ext {H : Type*} [Group H] (hab : IsStandardGenerators a b)
    {φ ψ : Γ →* H} (h : ∀ k, φ (Sum.elim a b k) = ψ (Sum.elim a b k)) : φ = ψ := by
  have h1 : φ.comp (FreeGroup.lift (Sum.elim a b)) = ψ.comp (FreeGroup.lift (Sum.elim a b)) := by
    apply FreeGroup.ext_hom
    intro k
    simpa using h k
  ext γ
  obtain ⟨w, rfl⟩ := hab.1 γ
  exact DFunLike.congr_fun h1 w

/-- A group with standard generators is countable. -/
theorem IsStandardGenerators.countable (hab : IsStandardGenerators a b) : Countable Γ :=
  hab.1.countable

open Classical in
/-- The homomorphism from a group with standard generators that sends the generators to the
entries of a tuple satisfying the relation; the trivial homomorphism for the other tuples. -/
noncomputable def IsStandardGenerators.homOfTuple {H : Type*} [Group H]
    (hab : IsStandardGenerators a b) (B : Fin g ⊕ Fin g → H) : Γ →* H :=
  if h : FreeGroup.lift B (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 then (hab.exists_hom B h).choose else 1

/-- The representation of `Γ` made from a tuple `B` that satisfies the surface relation sends the
standard generators to the entries of `B`. -/
theorem IsStandardGenerators.homOfTuple_apply {H : Type*} [Group H]
    (hab : IsStandardGenerators a b) {B : Fin g ⊕ Fin g → H}
    (h : FreeGroup.lift B (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1) (w : FreeGroup (Fin g ⊕ Fin g)) :
    hab.homOfTuple B (FreeGroup.lift (Sum.elim a b) w) = FreeGroup.lift B w := by
  rw [IsStandardGenerators.homOfTuple, dif_pos h]
  exact (hab.exists_hom B h).choose_spec w

/-- An irreducible representation of a group with standard generators sends two of the
generators to matrices that do not commute. -/
theorem IsStandardGenerators.exists_not_commute (hab : IsStandardGenerators a b)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : IsIrreducible ρ) :
    ∃ k l : Fin g ⊕ Fin g, ρ (Sum.elim a b k) * ρ (Sum.elim a b l) ≠
      ρ (Sum.elim a b l) * ρ (Sum.elim a b k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 h
  obtain ⟨v, rfl⟩ := hab.1 γ
  obtain ⟨w, rfl⟩ := hab.1 δ
  apply hne
  have h1 : ∀ (u : FreeGroup (Fin g ⊕ Fin g)) (k : Fin g ⊕ Fin g),
      (ρ.comp (FreeGroup.lift (Sum.elim a b))) (FreeGroup.of k) *
        (ρ.comp (FreeGroup.lift (Sum.elim a b))) u =
      (ρ.comp (FreeGroup.lift (Sum.elim a b))) u *
        (ρ.comp (FreeGroup.lift (Sum.elim a b))) (FreeGroup.of k) := by
    intro u k
    refine commute_map_freeGroup (ρ.comp (FreeGroup.lift (Sum.elim a b))) _ (fun l => ?_) u
    simpa using hcon k l
  exact commute_map_freeGroup (ρ.comp (FreeGroup.lift (Sum.elim a b))) _
    (fun k => (h1 v k).symm) w

/-! ### The trace chart -/

attribute [local instance] homTopology

/-- **Charts by trace functions.**  Let `Γ` have standard generators `a`, `b` and let `ρ₀` be an
irreducible representation of `Γ` in `SU(2)`.  There are an open subset `V` of `ℝ^(6g-6)`, a
family `σ` of representations of `Γ` and elements `γ j` of `Γ` such that the matrix entries of
`σ` are smooth on `V`, the representations `σ y` for `y` in `V` are irreducible, the traces of
`σ y` on the `γ j` are the coordinates of `y`, the classes of the `σ y` for `y` in `V` form an
open subset of the representation space, and `σ y = ρ₀` for some `y` in `V`. -/
theorem IsStandardGenerators.exists_traceChart (hab : IsStandardGenerators a b)
    {ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h₀ : IsIrreducible ρ₀) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
      (σ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (γ : Fin (6 * g - 6) → Γ),
      IsOpen V ∧
      (∀ (δ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun y => (σ y δ).1 p q) V) ∧
      (∀ y ∈ V, IsIrreducible (σ y)) ∧
      (∀ y ∈ V, ∀ j, ((σ y (γ j)).1.trace).re = y j) ∧
      IsOpen {c : RepSpace Γ | ∃ y ∈ V, c = RepSpace.mk (σ y)} ∧
      ∃ y ∈ V, σ y = ρ₀ := by
  set π : FreeGroup (Fin g ⊕ Fin g) →* Γ := FreeGroup.lift (Sum.elim a b) with hπ
  set ρF : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ := ρ₀.comp π with hρF
  have hR : ρF (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 := by
    rw [hρF, MonoidHom.comp_apply, hπ, hab.lift_relator, map_one]
  obtain ⟨k, l, hkl⟩ := hab.exists_not_commute h₀
  have hkl' : ρF (FreeGroup.of k) * ρF (FreeGroup.of l) ≠
      ρF (FreeGroup.of l) * ρF (FreeGroup.of k) := by
    simpa [ρF, π] using hkl
  obtain ⟨w, V', z, O, hV', hy₀, hz0, hz, hrel, htr, hnc, hO, hgenO, hconj⟩ :=
    exists_sliceChart ρF hR hkl'
  set A : Fin g ⊕ Fin g → specialUnitaryGroup (Fin 2) ℂ := fun k => ρF (FreeGroup.of k) with hA
  have hAρ : ∀ k, A k = ρ₀ (Sum.elim a b k) := fun k => by simp [A, ρF, π]
  set ι := EuclideanSpace.equiv (Fin (6 * g - 6)) ℝ with hι
  set σ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun y => hab.homOfTuple (genFamily A (z (ι y))) with hσ
  have hσπ : ∀ y, ι y ∈ V' → ∀ v, σ y (π v) = wordFamily A (z (ι y)) v := fun y hy v =>
    hab.homOfTuple_apply (hrel (ι y) hy) v
  have hσgen : ∀ y, ι y ∈ V' → ∀ k, σ y (Sum.elim a b k) = genFamily A (z (ι y)) k := by
    intro y hy k
    have h := hσπ y hy (FreeGroup.of k)
    simpa [π, wordFamily] using h
  refine ⟨ι ⁻¹' V', σ, fun j => π (w j), hV'.preimage ι.continuous, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ p q
    obtain ⟨v, rfl⟩ := hab.1 δ
    have h1 : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (6 * g - 6)) =>
        (wordFamily A (z (ι y)) v).1 p q) (ι ⁻¹' V') :=
      (contDiff_wordFamily A v p q).comp_contDiffOn
        (hz.comp ι.contDiff.contDiffOn fun y hy => hy)
    refine h1.congr fun y hy => ?_
    rw [← hσπ y hy]
  · intro y hy
    refine (forall_invariant_iff_exists_not_commute _).2
      ⟨π (FreeGroup.of k), π (FreeGroup.of l), ?_⟩
    rw [hσπ y hy, hσπ y hy]
    exact hnc (ι y) hy
  · intro y hy j
    rw [hσπ y hy, htr (ι y) hy]
    rfl
  · set U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
      (fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => fun k => ρ (Sum.elim a b k)) ⁻¹' O with hU
    have hUo : IsOpen U := hO.preimage (continuous_pi fun k => continuous_hom_apply _)
    have hN : {c : RepSpace Γ | ∃ y ∈ ι ⁻¹' V', c = RepSpace.mk (σ y)} = RepSpace.mk '' U := by
      ext c
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨σ y, ?_, rfl⟩
        change (fun k => σ y (Sum.elim a b k)) ∈ O
        have h : (fun k => σ y (Sum.elim a b k)) = genFamily A (z (ι y)) := funext (hσgen y hy)
        rw [h]
        exact hgenO (ι y) hy
      · rintro ⟨ρ, hρ, rfl⟩
        have hρO : (fun k => ρ (Sum.elim a b k)) ∈ O := hρ
        have hlift : FreeGroup.lift (fun k => ρ (Sum.elim a b k)) = ρ.comp π := by
          apply FreeGroup.ext_hom
          intro k
          simp [π]
        obtain ⟨y', hy', h, hh⟩ := hconj _ hρO
          (by rw [hlift, MonoidHom.comp_apply, hπ, hab.lift_relator, map_one])
        have hy'' : ι (ι.symm y') ∈ V' := by simpa using hy'
        refine ⟨ι.symm y', hy'', ?_⟩
        refine (Quotient.sound (s := conjSetoid Γ) ⟨h, ?_⟩).symm
        refine hab.hom_ext fun k => ?_
        change h * σ (ι.symm y') (Sum.elim a b k) * h⁻¹ = ρ (Sum.elim a b k)
        rw [hσgen _ hy'', hh k]
        simp
    rw [hN]
    exact isOpenMap_repSpaceMk U hUo
  · have hy₀' : ι (ι.symm (fun j => ((ρF (w j)).1.trace).re)) ∈ V' := by simpa using hy₀
    refine ⟨ι.symm (fun j => ((ρF (w j)).1.trace).re), hy₀', ?_⟩
    refine hab.hom_ext fun k => ?_
    rw [hσgen _ hy₀', ContinuousLinearEquiv.apply_symm_apply, hz0, genFamily_zero, hAρ]

end SU2Rep
