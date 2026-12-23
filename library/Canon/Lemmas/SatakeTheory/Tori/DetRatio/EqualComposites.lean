import Canon.Lemmas.LanglandsTheory.RootedMorphisms.PushIdentity
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.EqualLattices

/-!
# Composites with the relative determinant of a lattice and itself

The relative determinant of a lattice and itself is the ring, by the scalar.  An element of it
relates every product of vectors to its multiple by the scalar, so composing with it multiplies
relative determinants by the scalar.

## Main results

* `SatakeTheory.Tori.relates_equalScalar_smul`
* `SatakeTheory.Tori.eq_smul_of_isComposite_left`, `SatakeTheory.Tori.eq_smul_of_isComposite_right`
-/

noncomputable section

universe u

open LanglandsStatement LanglandsStatement.RankedDet
open scoped ExteriorAlgebra

namespace SatakeTheory.Tori

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N N₁ : Type u} [AddCommGroup N]
  [Module A N] [Module R N] [IsScalarTower R A N] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N × N)} (hΓ : ∀ p, p ∈ Γ ↔ p.1 = p.2)

include hΓ

/-- Every vector agrees with itself only. -/
theorem isFull_of_diagonal : IsFull Γ :=
  ⟨top_unique fun v _ => ⟨(v, v), (hΓ _).2 rfl, rfl⟩,
    top_unique fun v _ => ⟨(v, v), (hΓ _).2 rfl, rfl⟩⟩

/-- The sublattices of a set of such pairs are equal. -/
theorem map_fst_eq_map_snd {K : Submodule A (N × N)} (hK : K ≤ Γ) :
    K.map (LinearMap.fst A N N) = K.map (LinearMap.snd A N N) :=
  le_antisymm (fun _ ⟨p, hp, h⟩ => ⟨p, hp, ((hΓ p).1 (hK hp)).symm.trans h⟩)
    fun _ ⟨p, hp, h⟩ => ⟨p, hp, ((hΓ p).1 (hK hp)).trans h⟩

variable (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)

/-- The family that multiplies by a scalar relates each product to its multiple. -/
theorem exists_relates_smul (a : R) : ∃ ζ : rankedDetLine R J Γ,
    ∀ (s : Stage R J Γ) (x : ⋀[R]^s.1.2 N), Relates ζ.1 s x (a • x) := by
  let θ (t : Stage R J Γ) : (N ⧸ t.1.1.map (LinearMap.fst A N N)) →ₗ[R]
      N ⧸ t.1.1.map (LinearMap.snd A N N) :=
    (Submodule.quotEquivOfEq _ _ (map_fst_eq_map_snd hΓ t.2.1)).toLinearMap.restrictScalars R
  let ζ : Family R J Γ := fun t => a • exteriorPower.map t.1.2 (θ t)
  have hζ (t : Stage R J Γ) (x : ⋀[R]^t.1.2 N) : Relates ζ t x (a • x) := by
    have e := LinearMap.congr_fun (exteriorPower.map_comp (n := t.1.2)
      ((t.1.1.map (LinearMap.fst A N N)).mkQ.restrictScalars R) (θ t)) x
    rw [Relates, map_smul]
    exact congrArg (fun y : ⋀[R]^t.1.2 (N ⧸ t.1.1.map (LinearMap.snd A N N)) => a • y) e.symm
  have hζ' : IsCompatible ζ := fun t m K h hK w hw x => by
    have e : (fun i => (w i).2) = fun i => (w i).1 :=
      funext fun i => ((hΓ (w i)).1 (t.2.1 (hw i))).symm
    refine ⟨a • x, hζ t x, ?_⟩
    rw [e, map_smul]
    exact hζ _ _
  exact ⟨⟨ζ, hζ'⟩, hζ⟩

include hdir in
/-- **An element relates every product to its multiple by the scalar.** -/
theorem relates_equalScalar_smul (η : rankedDetLine R J Γ) (s : Stage R J Γ)
    (x : ⋀[R]^s.1.2 N) :
    Relates η.1 s x (equalScalar (isFull_of_diagonal hΓ) η.1 • x) := by
  have hfull := isFull_of_diagonal hΓ
  obtain ⟨ζ, hζ⟩ := exists_relates_smul (J := J) hΓ (equalScalar hfull η.1)
  have h₁ : equalScalar hfull η.1 = equalScalar hfull ζ.1 := by
    have e := LinearEquiv.apply_symm_apply (exteriorPower.zeroEquiv R N) 1
    have h := (relates_stage_iff hfull ζ.1 _ _).1
      (hζ (hfull.stage R J) ((exteriorPower.zeroEquiv R N).symm 1))
    exact (eq_of_ratio e h (LinearEquiv.map_smul (exteriorPower.zeroEquiv R N) _ _)).symm
  have h₂ := bijective_equalScalar hfull
    (fun p hp h => Prod.ext h (((hΓ p).1 hp).symm.trans h))
    (fun p hp h => Prod.ext (((hΓ p).1 hp).trans h) h) hdir
  have h₃ : η = ζ := h₂.1 h₁
  subst h₃
  exact hζ s x

/-- The pairs of equal vectors of a sublattice of a stage form one. -/
theorem isStage_diagonal {L : Submodule A N} {n : ℕ}
    (hL : Module.Finite R (N ⧸ L) ∧ Module.Projective R (N ⧸ L) ∧
      ∀ p, Module.rankAtStalk (R := R) (N ⧸ L) p = n)
    (hJ : ∃ e : ℕ, (J ^ e • ⊤ : Submodule A N) ≤ L) :
    ∃ K : Submodule A (N × N), IsStage R J Γ K n ∧ K.map (LinearMap.fst A N N) = L ∧
      K.map (LinearMap.snd A N N) = L := by
  let K := L.map (LinearMap.prod LinearMap.id LinearMap.id)
  have h₁ : K.map (LinearMap.fst A N N) = L := by
    rw [← Submodule.map_comp, LinearMap.fst_prod, Submodule.map_id]
  have h₂ : K.map (LinearMap.snd A N N) = L := by
    rw [← Submodule.map_comp, LinearMap.snd_prod, Submodule.map_id]
  refine ⟨K, ⟨?_, ?_, ?_, ?_⟩, h₁, h₂⟩
  · rintro _ ⟨v, -, rfl⟩
    exact (hΓ _).2 rfl
  · rw [h₁]
    exact hL
  · rw [h₂]
    exact hL
  · obtain ⟨e, he⟩ := hJ
    exact ⟨e, he.trans h₁.ge, he.trans h₂.ge⟩

omit hΓ in
/-- Every product is related to one. -/
theorem exists_relates {Γ' : Submodule A (N × N₁)} (ω : Family R J Γ') (s : Stage R J Γ')
    (x : ⋀[R]^s.1.2 N) : ∃ z : ⋀[R]^s.1.2 N₁, Relates ω s x z :=
  (exteriorPower.map_surjective (n := s.1.2)
    (f := (s.1.1.map (LinearMap.snd A N N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω s (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N N₁)).mkQ.restrictScalars R) x))).imp fun _ h => h.symm

omit hΓ in
/-- Families are equal when each product is related to the same by both. -/
theorem family_ext {Γ' : Submodule A (N × N₁)} {ω ω' : Family R J Γ'}
    (h : ∀ (s : Stage R J Γ') (x : ⋀[R]^s.1.2 N), ∃ z : ⋀[R]^s.1.2 N₁,
      Relates ω s x z ∧ Relates ω' s x z) : ω' = ω := by
  refine funext fun s => LinearMap.ext fun x' => ?_
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective (n := s.1.2)
    (f := (s.1.1.map (LinearMap.fst A N N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) x'
  obtain ⟨z, hz, hz'⟩ := h s x
  exact hz'.trans hz.symm

omit hΓ in
/-- An extension along identities is the element. -/
theorem eq_of_isExtensionOf_id {Γ' : Submodule A (N × N₁)} {π₀ : N →ₗ[R] N} {π₁ : N₁ →ₗ[R] N₁}
    (h₀ : ∀ v, π₀ v = v) (h₁ : ∀ v, π₁ v = v) {ω ω' : Family R J Γ'}
    (h : IsExtensionOf π₀ π₁ ω ω') : ω = ω' := family_ext fun s x => by
  obtain ⟨z, hz⟩ := exists_relates ω' s x
  obtain rfl : π₀ = LinearMap.id := LinearMap.ext h₀
  obtain rfl : π₁ = LinearMap.id := LinearMap.ext h₁
  have hz' := h s 0 s.1.1 s.2 (fun _ hp => hp) Fin.elim0 (fun i => i.elim0) x z
    (by rwa [exteriorPower.map_id, exteriorPower.map_id])
  rw [show wedgeRight s.1.2 (fun i => (Fin.elim0 i : N × N₁).1) x = x from
      Subtype.ext (LanglandsTheory.wedgeRight_no_vectors _ x),
    show wedgeRight s.1.2 (fun i => (Fin.elim0 i : N × N₁).2) z = z from
      Subtype.ext (LanglandsTheory.wedgeRight_no_vectors _ z)] at hz'
  exact ⟨z, hz, hz'⟩

omit hΓ in
/-- A multiple of a family relates what the family relates for a multiple of the product. -/
theorem relates_smul_iff {Γ' : Submodule A (N × N₁)} {ω : Family R J Γ'} {s : Stage R J Γ'} {a : R}
    {x : ⋀[R]^s.1.2 N} {z : ⋀[R]^s.1.2 N₁} : Relates (a • ω) s x z ↔ Relates ω s (a • x) z := by
  rw [Relates, Relates, LinearMap.map_smul, LinearMap.map_smul]
  rfl

omit hΓ in
theorem relates_smul {Γ' : Submodule A (N × N₁)} {ω : Family R J Γ'} {s : Stage R J Γ'}
    {x : ⋀[R]^s.1.2 N} {z : ⋀[R]^s.1.2 N₁} (h : Relates ω s x z) (a : R) :
    Relates ω s (a • x) (a • z) := by
  rw [Relates, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
  exact congrArg (a • ·) h

include hdir

/-- **Composing with an element of the relative determinant of one lattice** multiplies by the
scalar, on the left. -/
theorem eq_smul_of_isComposite_left {Γ' : Submodule A (N × N₁)} (η : rankedDetLine R J Γ)
    {ω ω' : Family R J Γ'} (h : IsComposite η.1 ω ω') :
    ω' = equalScalar (isFull_of_diagonal hΓ) η.1 • ω := family_ext fun s x => by
  obtain ⟨K, hK, h₁, h₂⟩ := isStage_diagonal (J := J) hΓ s.2.2.1
    (s.2.2.2.2.imp fun _ h => h.1)
  obtain ⟨z, hz⟩ := exists_relates ω s (equalScalar (isFull_of_diagonal hΓ) η.1 • x)
  exact ⟨z, relates_smul_iff.2 hz, h s.1.2 K s.1.1 s.1.1 hK s.2 s.2 h₁ h₂ rfl x _ z
    (relates_equalScalar_smul hΓ hdir η ⟨(K, s.1.2), hK⟩ x) hz⟩

/-- **Composing with an element of the relative determinant of one lattice** multiplies by the
scalar, on the right. -/
theorem eq_smul_of_isComposite_right {Γ' : Submodule A (N₁ × N)} (η : rankedDetLine R J Γ)
    {ω ω' : Family R J Γ'} (h : IsComposite ω η.1 ω') :
    ω' = equalScalar (isFull_of_diagonal hΓ) η.1 • ω := family_ext fun s x => by
  obtain ⟨K, hK, h₁, h₂⟩ := isStage_diagonal (J := J) hΓ s.2.2.2.1
    (s.2.2.2.2.imp fun _ h => h.2)
  obtain ⟨z, hz⟩ := exists_relates ω s x
  exact ⟨_, relates_smul_iff.2 (relates_smul hz _), h s.1.2 s.1.1 K s.1.1 s.2 hK s.2 rfl h₁.symm h₂
    x z _ hz (relates_equalScalar_smul hΓ hdir η ⟨(K, s.1.2), hK⟩ z)⟩

end SatakeTheory.Tori

end
