/-
The corrected intersection number does not depend on the isotopy.
-/
import Canon.Lemmas.Walker.Assembly.WordValue
import Canon.Lemmas.Walker.Exchange.Isotopies
import Canon.Lemmas.Walker.Turning.Conjugate
import Canon.Lemmas.Walker.Turning.Handlebody

/-!
# The corrected intersection number does not depend on the isotopy

The corrected intersection number of the representations of two handlebodies is the value for a
stratified isotopy that moves the first ones to a transverse position.  Two such isotopies are the
ends of a family of them, with the times of both as parameters.  Along this family the intersection
number and the correction terms jump by the same amounts.

## Main results

* `ComparisonTheorems.Walker.IsCorrectedIntersection.unique`
* `ComparisonTheorems.Walker.WordPair.IsValue.unique`
-/

open Function Matrix Module Set
open SU2Rep hiding IsIrreducible
open scoped ContDiff Manifold Real

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- Two orientations of the irreducible locus agree if at every class some map to the euclidean
space preserves both. -/
theorem orientation_eq_of_preservesAt {n : ℕ} [HasTraceCharts Γ n]
    {o o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (h : ∀ x, ∃ u : irreducibleLocus Γ → EuclideanSpace ℝ (Fin n),
      o.PreservesAt (Manifold.Orientation.euclidean n) u x ∧
        o'.PreservesAt (Manifold.Orientation.euclidean n) u x) : o = o' := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨u, ⟨A, hA, h1⟩, A', hA', h2⟩ := h x
  obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  exact (_root_.Orientation.map _ A).injective
    ((_root_.Orientation.reindex ℝ _ _).injective (h1.trans h2.symm))

/-- A presentation induces at most one orientation. -/
theorem eq_of_isPresentationOrientation {m k n : ℕ} [HasTraceCharts Γ n]
    {c : FreeGroupBasis (Fin m) F} {r : Fin k → F} {p : F →* Γ}
    {o o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (h : IsPresentationOrientation c r p o) (h' : IsPresentationOrientation c r p o') : o = o' :=
  orientation_eq_of_preservesAt fun ⟨x, hx⟩ => by
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨γ, hγ⟩ := (h.2.2 ρ hx).1
    exact ⟨_, (h.2.2 ρ hx).2 γ hγ, (h'.2.2 ρ hx).2 γ hγ⟩

/-- There is at most one symplectic orientation. -/
theorem eq_of_isSymplecticOrientation {n : ℕ} [HasTraceCharts Γ n] {a b : Fin g → Γ}
    {o o' : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ)}
    (h : IsSymplecticOrientation a b o) (h' : IsSymplecticOrientation a b o') : o = o' :=
  orientation_eq_of_preservesAt fun ⟨x, hx⟩ => by
    obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨_, h⟩ := h
    obtain ⟨_, h'⟩ := h'
    obtain ⟨γ, hγ⟩ := (h ρ hx).1
    exact ⟨_, (h ρ hx).2 γ hγ, (h' ρ hx).2 γ hγ⟩

/-- A character whose abelian representation comes from a free group has a logarithm that comes from
it. -/
theorem exists_character_basisLogarithm_eq {ι G : Type*} [Group G]
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {p : F →* Γ} (hp : Surjective p) {j : Γ →* G} (hj : Surjective j) (x : FreeGroupBasis ι G)
    {s : ℝ} {χ : F →* Circle} (hχ : abelianRep χ ∈ movedRestrictions p j (Φ s)) :
    ∃ y, character (basisLogarithm x (j.comp p) y) = χ := by
  obtain ⟨w, rfl⟩ := exists_logarithm hΦ hp hj x hχ
  exact ⟨_, congrArg character (basisLogarithm_eq_comp x (j.comp p) w)⟩

/-- **The correction term in three parts**, for the restrictions of the representations of two free
groups, the first ones moved by a stratified isotopy. -/
theorem IsCorrectionTerm.eq_sub_of_movedRestrictions
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} (hp : Surjective p)
    (hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1) {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂) {x₁ : FreeGroupBasis (Fin g) G₁}
    {x₂ : FreeGroupBasis (Fin g) G₂} {χ : F →* Circle} {r : ℝ}
    (h : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ r)
    {T₁ : unitInterval × (Fin g → ℝ) → ℝ} {T₂ : (Fin g → ℝ) → ℝ}
    (hT₁ : IsArgument (evenTerms c) (oddTerms c)
      (fun s : unitInterval × (Fin g → ℝ) => basisLogarithm x₁ (j₁.comp p) s.2)
      (fun s => normalVectors (movedRestrictions p j₁ (Φ s.1))
        (character (basisLogarithm x₁ (j₁.comp p) s.2))) T₁)
    (hT₂ : IsArgument (evenTerms c) (oddTerms c) (basisLogarithm x₂ (j₂.comp p))
      (fun y => normalVectors (movedRestrictions p j₂ id)
        (character (basisLogarithm x₂ (j₂.comp p) y))) T₂) {y₁ y₂ : Fin g → ℝ}
    (hy₁ : character (basisLogarithm x₁ (j₁.comp p) y₁) = χ)
    (hy₂ : character (basisLogarithm x₂ (j₂.comp p) y₂) = χ) :
    r = T₁ (1, y₁) - T₁ (0, 0) +
        logarithmForm (evenTerms c) (oddTerms c) (basisLogarithm x₁ (j₁.comp p) y₁) -
      (T₂ y₂ - T₂ 0 +
        logarithmForm (evenTerms c) (oddTerms c) (basisLogarithm x₂ (j₂.comp p) y₂)) -
      (meetingAngle (evenTerms c) (oddTerms c) (basisLogarithm x₁ (j₁.comp p) y₁)
          (normalVectors (movedRestrictions p j₁ (Φ 1)) χ)
          (normalVectors (movedRestrictions p j₂ id) χ) -
        meetingAngle (evenTerms c) (oddTerms c) 0 (normalVectors (movedRestrictions p j₁ id) 1)
          (normalVectors (movedRestrictions p j₂ id) 1)) := by
  have h0 : movedRestrictions p j₁ (Φ 0) = movedRestrictions p j₁ id := by
    rw [hΦ.zero]
    rfl
  rw [← h0]
  refine IsCorrectionTerm.eq_sub rfl rfl h ?_ ?_ ?_ ?_
    (fun v hv => mem_range_basisLogarithm x₁ (q := j₁.comp p) (hj₁.comp hp) fun r => ?_)
    (fun v hv => mem_range_basisLogarithm x₂ (q := j₂.comp p) (hj₂.comp hp) hv)
    (intersectionForm_basisLogarithm x₁ ?_) (intersectionForm_basisLogarithm x₂ ?_) hT₁ hT₂ hy₁ hy₂
  · rintro s _ ⟨σ, rfl⟩
    change Φ s (σ.comp j₁) (p _) = 1
    rw [hR, map_one]
  · rintro _ ⟨σ, rfl⟩
    change σ (j₂ (p _)) = 1
    rw [hR, map_one, map_one]
  · rintro s k _ ⟨σ, rfl⟩
    refine ⟨SU2Rep.conj k σ, ?_⟩
    change (Φ s (SU2Rep.conj k (σ.comp j₁))).comp p = _
    rw [hΦ.map_conj]
    rfl
  · rintro k _ ⟨σ, rfl⟩
    exact ⟨SU2Rep.conj k σ, rfl⟩
  · have h1 := hv r
    simp only [h0] at h1
    exact h1
  · rw [MonoidHom.comp_apply, hR, map_one]
  · rw [MonoidHom.comp_apply, hR, map_one]

/-- For a transverse position with clean abelian meetings the intersection number does not depend on
a further isotopy. -/
theorem IsMovedRestriction.compactIntersectionNumber_eq [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {s : ℝ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hr₁ : IsMovedRestriction j₁ (Φ s) r₁) (hr₂ : IsMovedRestriction j₂ id r₂)
    (hΦ : IsStratifiedIsotopy Φ) (c : FreeGroupBasis (Fin (2 * g)) F) {p : F →* Γ}
    (hp : Surjective p) (hj₁ : Surjective j₁) (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂)
    (hdet : (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det ≠ 0)
    (hA : ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    compactIntersectionNumber o₁ o₂ oS r₁ r₂ = Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  have := t2Space_repSpace (Γ := Γ)
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have h1 := hr₁.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) hΦ hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  have h2 := IsMovedRestriction.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6)
    (s := 0) hr₂ IsStratifiedIsotopy.one hj₂ (hasTangentCharts_of_freeGroupBasis x₂)
  refine Walker.compactIntersectionNumber_eq ?_ h1.1 h2.1 h1.2 h2.2
    (isCompact_meetings_of_meetCleanly hΦ c x₁ x₂ hp hj₁ hj₂ (fun f₁ f₂ hf =>
      eq_zero_of_det_homologyMatrix_ne_zero hdet fun γ => hf (p γ)) hA hr₁ hr₂) ht
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  omega

/-- **The corrected intersection number does not depend on the isotopy**, if the determinant of the
map of the first homology groups is positive. -/
theorem IsCorrectedIntersection.unique [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    (hpc : IsStandardGenerators (fun i => p (evenTerms c i)) fun i => p (oddTerms c i))
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hdet : 0 < (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det)
    {Φ Φ' : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    (hΦ' : IsStratifiedIsotopy Φ') {w w' : ℝ} (h : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w)
    (h' : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ' w') : w = w' := by
  obtain ⟨hp, -⟩ := surjective_and_ker_eq_of_isStandardGenerators c p hpc
  have hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1 := by
    rw [← hpc.commutatorProd_eq_one, map_commutatorProd]
  obtain ⟨o₁, o₂, oS, r₁, r₂, I, ho₁, ho₂, hoS, hr₁, hr₂, ht, hI, rfl⟩ := h
  obtain ⟨o₁', o₂', oS', r₁', r₂', I', ho₁', ho₂', hoS', hr₁', hr₂', ht', hI', rfl⟩ := h'
  obtain rfl := eq_of_isPresentationOrientation ho₁ ho₁'
  obtain rfl := eq_of_isPresentationOrientation ho₂ ho₂'
  obtain rfl := eq_of_isSymplecticOrientation hoS hoS'
  obtain rfl := hr₂.eq hr₂'
  -- the common characters
  have hA := finite_setOf_abelianRep_mem hΦ 1 hp hj₁ hj₂ hdet.ne'
  set A : Set (F →* Circle) :=
    {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id}
  have hA' : {χ : F →* Circle | abelianRep χ ∈ movedRestrictions p j₁ (Φ' 1) ∩
      movedRestrictions p j₂ id} = A := by
    ext χ
    have h1 := abelianRep_mem_movedRestrictions_mul_iff (j := j₁) (Φ := 1) hp
      (fun ρ => hΦ.map_reducible 1 (ρ := ρ)) χ
    have h2 := abelianRep_mem_movedRestrictions_mul_iff (j := j₁) (Φ := 1) hp
      (fun ρ => hΦ'.map_reducible 1 (ρ := ρ)) χ
    rw [mul_one] at h1 h2
    exact and_congr (h2.trans h1.symm) Iff.rfl
  have := hA.to_subtype
  have := Fintype.ofFinite A
  rw [hA', finsum_mem_eq_finite_toFinset_sum _ hA, finsum_mem_eq_finite_toFinset_sum _ hA]
  choose y₁ hy₁ using fun k : A => exists_character_basisLogarithm_eq hΦ hp hj₁ x₁ k.2.1
  choose y₂ hy₂ using fun k : A =>
    exists_character_basisLogarithm_eq (Φ := fun _ => 1) (s := 0) .one hp hj₂ x₂ k.2.2
  -- the movement, with the two isotopies and the twists
  obtain ⟨m, T, hT⟩ := exists_handleCurve_detecting hpc
  let φ : ℝ × ℝ × (Fin m → ℝ) → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) := fun z =>
    twistProd T z.2.2 * (Φ' z.1 * Φ z.2.1)
  have hφ : IsStratifiedFamily φ :=
    ((isStratifiedFamily_twistProd T).reparam (contDiff_snd.comp contDiff_snd)).mul
      ((hΦ'.isStratifiedFamily.reparam contDiff_fst).mul
        (hΦ.isStratifiedFamily.reparam (contDiff_fst.comp contDiff_snd)))
  have hT0 : twistProd T (0 : Fin m → ℝ) = 1 := (congrArg (twistProd T)
    (funext fun _ => (zero_mul _).symm)).trans (isStratifiedIsotopy_twistProd T 0).zero
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms c
  obtain ⟨V, hV⟩ := hφ.exists_hasMatrix ha hb hp hR hj₁ x₁
    (S := (ℝ × ℝ × (Fin m → ℝ)) × (Fin g → ℝ)) continuous_fst
    (w := fun s => basisLogarithm x₁ (MonoidHom.id G₁) s.2)
    (fun i => (continuous_basisLogarithm _ _ _).comp continuous_snd)
    (v := fun s => basisLogarithm x₁ (j₁.comp p) s.2) fun _ _ => rfl
  obtain ⟨𝒯, h𝒯⟩ := exists_isArgument hV
  -- the correction terms
  obtain ⟨T₂, hT₂⟩ := exists_isArgument_movedRestrictions (Φ := fun _ => 1) .one c hp hR hj₂ x₂
    (τ := fun _ => 0) (y := id) continuous_const continuous_id
  have e := fun k : A => (hI k k.2).2.eq_sub_of_movedRestrictions hΦ hp hR hj₁ hj₂
    (h𝒯.comp (f := fun q : unitInterval × (Fin g → ℝ) => ((0, (q.1 : ℝ), 0), q.2)) (by fun_prop)
      (fun _ => rfl) fun q => by
        change normalVectors (movedRestrictions p j₁
          (twistProd T 0 * (Φ' 0 * Φ q.1))) _ = _
        rw [hT0, hΦ'.zero, one_mul, one_mul]) hT₂ (hy₁ k) (hy₂ k)
  have e' := fun k : A => (hI' k (hA'.ge k.2)).2.eq_sub_of_movedRestrictions hΦ' hp hR hj₁ hj₂
    (h𝒯.comp (f := fun q : unitInterval × (Fin g → ℝ) => (((q.1 : ℝ), 0, 0), q.2)) (by fun_prop)
      (fun _ => rfl) fun q => by
        change normalVectors (movedRestrictions p j₁
          (twistProd T 0 * (Φ' q.1 * Φ 0))) _ = _
        rw [hT0, hΦ.zero, one_mul, mul_one]) hT₂ (hy₁ k) (hy₂ k)
  -- the exchange
  choose β hβ using fun k : A => exists_comp_eq_of_abelianRep_mem hp hj₂ k.2.2
  have hW : ∀ k : A, ∃ W : unitaryGroup (Fin g) ℂ, HasMatrix (evenTerms c) (oddTerms c)
      (basisLogarithm x₁ (j₁.comp p) (y₁ k)) W.1 (normalVectors (movedRestrictions p j₂ id)
        (character (basisLogarithm x₁ (j₁.comp p) (y₁ k)))) := fun k => by
    obtain ⟨W₂, h2, -⟩ := hT₂.2 (y₂ k)
    simp only [id_eq, Equiv.Perm.coe_one, hy₂] at h2
    rw [← hy₁] at h2
    obtain ⟨W, hW⟩ := h2.of_sq_eq (congrArg (· ^ 2) ((hy₂ k).trans (hy₁ k).symm))
    refine ⟨⟨W, hW.mem_unitaryGroup (fun z hz => isCrossed_of_mem_normalVectors hz) fun z hz =>
      hermitianForm_self_eq_zero ?_ hz⟩, hW⟩
    rintro _ ⟨σ, rfl⟩
    change σ (j₂ (p _)) = 1
    rw [hR, map_one, map_one]
  choose W hW using hW
  have ex := sub_sum_meetingAngle_eq ha hb hp hpc hj₁ hj₂ hdet ho₁ ho₂ hoS hΦ hΦ' hT.1 hT.2
    (χ := fun k : A => (β k).comp j₂) (fun k l hkl => Subtype.ext
      ((hβ k).trans ((congrArg (·.comp p) hkl).trans (hβ l).symm)))
    (α := fun k => x₁.lift fun i => Circle.exp (2 * π * y₁ k i))
    (fun k => (MonoidHom.cancel_right hp).1
      ((character_basisLogarithm x₁ _ _).symm.trans ((hy₁ k).trans (hβ k)))) (fun k => rfl)
    (fun η σ τ hσ hτ => ⟨⟨η.comp p, ⟨σ, congrArg (·.comp p) ((congrArg (Φ 1) hσ).trans
      (hΦ.map_reducible 1 (not_isIrreducible_abelianRep η)))⟩, τ, congrArg (·.comp p) hτ⟩,
        (MonoidHom.cancel_right hp).1 (hβ _).symm⟩)
    (v := fun k => basisLogarithm x₁ (j₁.comp p) (y₁ k)) (fun k => (hβ k).symm.trans (hy₁ k).symm)
    (V := fun k => ⟨fun q => V ((q.1, 1 - q.1, q.2), y₁ k), by fun_prop⟩)
    (fun k q => hV ((q.1, 1 - q.1, q.2), y₁ k)) hW
    (A := fun k => ⟨fun q => 𝒯 ((q.1, 1 - q.1, q.2), y₁ k), by have := h𝒯.1; fun_prop⟩)
    (fun k q => Circle.ext ((h𝒯.det_eq (hV _)).trans (by rw [Circle.coe_exp]; push_cast; rfl)))
    hr₁ hr₁' hr₂ (fun k => by rw [hy₁]; exact (hI k k.2).1)
    fun k => by rw [hy₁]; exact (hI' k (hA'.ge k.2)).1
  rw [hr₁.compactIntersectionNumber_eq hr₂ hΦ c hp hj₁ hj₂ x₁ x₂ hdet.ne' (fun χ hχ => (hI χ hχ).1)
      ht, hr₁'.compactIntersectionNumber_eq hr₂ hΦ' c hp hj₁ hj₂ x₁ x₂ hdet.ne'
        (fun χ hχ => (hI' χ hχ).1) ht'] at ex
  rw [Finset.sum_subtype _ (fun χ => hA.mem_toFinset) I,
    Finset.sum_subtype _ (fun χ => hA.mem_toFinset) I']
  simp only [ContinuousMap.coe_mk, sub_zero, sub_self, hy₁, Finset.sum_sub_distrib] at ex
  simp only [e, e', Function.comp_apply, Set.Icc.coe_one, Set.Icc.coe_zero, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  linear_combination -ex

/-- **The corrected intersection number of a pair of families of words is unique**, if the
determinant of the map of the first homology groups is positive. -/
theorem WordPair.IsValue.unique {W : WordPair g} {w w' : ℝ} (hW : 0 < W.det) (h : W.IsValue w)
    (h' : W.IsValue w') : w = w' := by
  have hu : Surjective (wordHom W.u W.hu) := fun y =>
    let ⟨x, hx⟩ := W.su y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hv : Surjective (wordHom W.v W.hv) := fun y =>
    let ⟨x, hx⟩ := W.sv y
    ⟨PresentedGroup.mk _ x, hx⟩
  obtain ⟨Φ, hΦ, h⟩ := h
  obtain ⟨Φ', hΦ', h'⟩ := h'
  exact IsCorrectedIntersection.unique (c := FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
    (p := PresentedGroup.mk {boundaryWord g}) (isStandardGenerators_surfaceGroup g) hu hv hW hΦ hΦ'
    h h'

end ComparisonTheorems.Walker

end
