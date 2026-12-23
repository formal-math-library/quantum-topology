/-
The corrected count of two words of a splitting, one of them read through a central character.
-/
import Canon.Lemmas.Walker.CorrectionSum.Common
import Canon.Lemmas.Walker.Triangle.Proofs.EndValue
import Canon.Lemmas.Walker.Turning.Handlebody

/-!
# The corrected count at an end of the sweep, for words

At an end of the sweep the second side of a splitting has one of the standard slopes, and its
representations are moved by a central character that comes from the first side.  The intersection
number at this end and the correction terms of the twists of the first side then give a value of the
corrected count for the words of the splitting.

## Main results

* `ComparisonTheorems.Walker.WordPair.eq_zero_of_det_ne_zero`: the curves of standard slopes determine
  the real homomorphisms of the first side.
* `ComparisonTheorems.Walker.WordPair.exists_isValue_centralMul`: the value of the corrected count.
-/

open Casson.IsCassonOrientation Function Set SU2Rep
open Matrix (specialUnitaryGroup)
open scoped Real Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- If the words of a splitting have a nonzero determinant, then a real homomorphism of the first
side is determined by its values on the curves of the slopes of the second one.  Here the slopes are
`(1, 0)` and `(0, 1)`. -/
theorem WordPair.eq_zero_of_det_ne_zero (U : WordPair g) {s : Fin g → ℤ × ℤ}
    (hs : ∀ i, s i = (1, 0) ∨ s i = (0, 1)) (hs' : ∀ i, IsCoprime (s i).1 (s i).2)
    (h : (U.withSlopes s hs').det ≠ 0) {f : Additive (FreeGroup (Fin g)) →+ ℝ}
    (h₁ : ∀ i, s i = (1, 0) → f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) = 0)
    (h₂ : ∀ i, s i = (0, 1) → f (.ofMul (FreeGroup.lift U.u (evenTerms FreeGroup.of i))) = 0) :
    f = 0 := by
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
  have ha' (i : Fin g) : evenTerms FreeGroup.of i = B (.inl i) := congrFun ha i
  have hb' (i : Fin g) : oddTerms FreeGroup.of i = B (.inr i) := congrFun hb i
  let f₂ : Additive (FreeGroup (Fin g)) →+ ℝ :=
    basisLogarithm (FreeGroupBasis.ofFreeGroup (Fin g)) (MonoidHom.id _) fun i =>
      if s i = (1, 0) then f (.ofMul (FreeGroup.lift U.u (evenTerms FreeGroup.of i)))
      else -f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i)))
  have hf₂ (i : Fin g) (n : ℤ) : f₂ (.ofMul (FreeGroup.of i ^ n)) = n *
      if s i = (1, 0) then f (.ofMul (FreeGroup.lift U.u (evenTerms FreeGroup.of i)))
      else -f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) := by
    have h3 : f₂ (.ofMul (FreeGroupBasis.ofFreeGroup (Fin g) i)) =
        if s i = (1, 0) then f (.ofMul (FreeGroup.lift U.u (evenTerms FreeGroup.of i)))
        else -f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) := by
      simp [f₂, basisLogarithm, -FreeGroupBasis.ofFreeGroup_apply]
    rw [ofMul_zpow, map_zsmul, zsmul_eq_mul, ← h3, FreeGroupBasis.ofFreeGroup_apply]
  have key : f.comp (FreeGroup.lift U.u).toAdditive =
      f₂.comp (FreeGroup.lift (slopeWord s)).toAdditive := by
    refine addMonoidHom_ext B fun k => ?_
    rcases k with i | i
    · rw [← ha']
      change f (.ofMul (FreeGroup.lift U.u (evenTerms FreeGroup.of i))) =
        f₂ (.ofMul (FreeGroup.lift (slopeWord s) (evenTerms FreeGroup.of i)))
      have h3 : FreeGroup.lift (slopeWord s) (evenTerms FreeGroup.of i) =
          FreeGroup.of i ^ (s i).1 := by
        rw [← evenTerms_slopeWord]
        simp [evenTerms]
      rw [h3, hf₂]
      rcases hs i with h4 | h4
      · simp [h4]
      · simp [h4, h₂ i h4]
    · rw [← hb']
      change f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) =
        f₂ (.ofMul (FreeGroup.lift (slopeWord s) (oddTerms FreeGroup.of i)))
      have h3 : FreeGroup.lift (slopeWord s) (oddTerms FreeGroup.of i) =
          FreeGroup.of i ^ (-(s i).2) := by
        rw [← oddTerms_slopeWord]
        simp [oddTerms]
      rw [h3, hf₂]
      rcases hs i with h4 | h4
      · simp [h4, h₁ i h4]
      · simp [h4]
  exact eq_zero_of_det_homologyMatrix_ne_zero h (f₂ := f₂) fun γ =>
    DFunLike.congr_fun key (.ofMul γ)

/-- The correction terms of a character and of its inverse agree, for a handlebody that is moved by
an isotopy and multiplied by a central character `ε`. -/
theorem IsCorrectionTerm.eq_of_inv {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ}
    (hp : Surjective p) (hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    {j₁ : Γ →* G₁} (hj₁ : Surjective j₁) {j₂ : Γ →* G₂} (hj₂ : Surjective j₂)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {η₁ : G₁ →* Circle} (hη₁ : η₁ ^ 2 = 1) (hε' : (η₁.comp j₁).comp p ^ 2 = 1) {χ : F →* Circle}
    {r r' : ℝ} (h : IsCorrectionTerm c
      (fun s => centralMul hε' '' movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ r)
    (h' : IsCorrectionTerm c (fun s => centralMul hε' '' movedRestrictions p j₁ (Φ s))
      (movedRestrictions p j₂ id) χ⁻¹ r') : r' = r := by
  have hε : η₁.comp j₁ ^ 2 = 1 := MonoidHom.ext fun γ => DFunLike.congr_fun hη₁ (j₁ γ)
  have hΨ := hΦ.centralTwist hε
  have hmoved (s : ℝ) : movedRestrictions p j₁ (centralTwist hε * Φ s * centralTwist hε :
      Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
        centralMul hε' '' movedRestrictions p j₁ (Φ s) :=
    movedRestrictions_centralMul p j₁ hη₁ hε hε' (Φ s)
  simp only [← hmoved] at h h'
  refine h'.unique hΨ hp hR hj₁ hj₂ x₁ x₂ (h.inv ?_ ?_)
  · rintro s k _ ⟨σ, rfl⟩
    exact ⟨SU2Rep.conj k σ, congrArg (·.comp p) (hΨ.map_conj s k (σ.comp j₁))⟩
  · rintro k _ ⟨σ, rfl⟩
    exact ⟨SU2Rep.conj k σ, rfl⟩

/-- The representations of a handlebody, multiplied by central characters, give a map of irreducible
classes. -/
theorem exists_classMap_centralMul {Γ G : Type*} [Group Γ] [Group G] {j : Γ →* G}
    (hj : Surjective j) {ε : Γ →* Circle} (hε : ε ^ 2 = 1) {η : G →* Circle} (hη : η ^ 2 = 1)
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ τ, f τ = centralMul hε ((centralMul hη τ).comp j)) :
    ∃ v : irreducibleLocus G → irreducibleLocus Γ, ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G),
      (v ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (f τ) := by
  obtain ⟨v, hv⟩ := exists_classFamily (f := fun _ => f)
    (fun _ k σ => by
      rw [hf, hf, centralMul_conj]
      exact centralMul_conj hε k ((centralMul hη σ).comp j))
    fun _ σ hσ => by
      rw [hf, isIrreducible_centralMul_iff]
      exact isIrreducible_comp_of_surjective ((isIrreducible_centralMul_iff hη).2 hσ) hj
  exact ⟨fun q => v (0, q), hv 0⟩

/-- The characters of given slopes are closed under inverses. -/
theorem inv_mem_slopeCharacters {u : Fin (2 * g) → FreeGroup (Fin g)} {s : Fin g → ℤ × ℤ}
    {χ : FreeGroup (Fin (2 * g)) →* Circle} (h : χ ∈ slopeCharacters u s) :
    χ⁻¹ ∈ slopeCharacters u s := by
  obtain ⟨⟨ψ, rfl⟩, h⟩ := h
  exact ⟨⟨ψ⁻¹, rfl⟩, fun i => by rw [map_inv, h, inv_one]⟩

/-- **The value at an end of the sweep, for words.**  The first side of the splitting is moved by
the twists `T`, for the times `t`.  The second side has the slopes `s`, and its representations are
multiplied by a central character `ψ` of the first side and by one of the second.  If the two sides
then meet cleanly, their irreducible classes meet in a compact set, and half the sum of the
correction terms of the twists, less the intersection number, is a value of the words. -/
theorem WordPair.exists_isValue_centralMul (U : WordPair g) {s : Fin g → ℤ × ℤ}
    (hs : ∀ i, IsCoprime (s i).1 (s i).2) (h : 0 < (U.withSlopes s hs).det) {m : ℕ}
    {T : Fin m → HandleCurve (SurfaceGroup g) g} {t : Fin m → ℝ}
    {ψ η : FreeGroup (Fin g) →* Circle} (hψ : ψ ^ 2 = 1) (hη : η ^ 2 = 1)
    (hψ' : (ψ.comp (wordHom U.u U.hu)) ^ 2 = 1) {ε : FreeGroup (Fin (2 * g)) →* Circle}
    (hψε : ψ.comp (FreeGroup.lift U.u) = ε) (hε : ε ^ 2 = 1)
    {f : (FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ) →
      SurfaceGroup g →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ τ, f τ = centralMul hψ' ((centralMul hη τ).comp
      (wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv)))
    (hclean : ∀ χ : SurfaceGroup g →* Circle, abelianRep χ ∈ range (fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu)) → abelianRep χ ∈ range f →
      MeetCleanly (twistProd T t '' range fun σ : FreeGroup (Fin g) →*
        specialUnitaryGroup (Fin 2) ℂ => σ.comp (wordHom U.u U.hu)) (range f) χ)
    {o₁ o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus (FreeGroup (Fin g)))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus (SurfaceGroup g))}
    (ho₁ : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin g)) (fun i : Fin 0 => i.elim0)
      (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin g)) (fun i : Fin 0 => i.elim0)
      (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation
      (fun i => PresentedGroup.mk {boundaryWord g} (evenTerms FreeGroup.of i))
      (fun i => PresentedGroup.mk {boundaryWord g} (oddTerms FreeGroup.of i)) oS)
    {r : irreducibleLocus (FreeGroup (Fin g)) → irreducibleLocus (SurfaceGroup g)}
    (hr : IsMovedRestriction (wordHom U.u U.hu) (twistProd T t) r) :
    ∃ v : irreducibleLocus (FreeGroup (Fin g)) → irreducibleLocus (SurfaceGroup g),
      (∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus (FreeGroup (Fin g))),
        (v ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (f τ)) ∧
      IsCompact {q : irreducibleLocus (FreeGroup (Fin g)) × irreducibleLocus (FreeGroup (Fin g)) |
        r q.1 = v q.2} ∧ ∃ I : (FreeGroup (Fin (2 * g)) →* Circle) → ℝ,
        (∀ χ ∈ slopeCharacters U.u s, I χ⁻¹ = I χ ∧
          IsCorrectionTerm (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
            (fun q => centralMul hε '' movedRestrictions (PresentedGroup.mk {boundaryWord g})
              (wordHom U.u U.hu) (twistProd T (q • t)))
            (movedRestrictions (PresentedGroup.mk {boundaryWord g})
              (wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv) id) χ (I χ)) ∧
        (U.withSlopes s hs).IsValue ((∑ᶠ χ ∈ slopeCharacters U.u s, I χ) / 2 -
          compactIntersectionNumber o₁ o₂ oS r v) := by
  subst hψε
  have hp := PresentedGroup.mk_surjective {boundaryWord g}
  have hpc := isStandardGenerators_surfaceGroup g
  have hu : Surjective (wordHom U.u U.hu) := fun y =>
    let ⟨x, hx⟩ := U.su y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hw : Surjective (wordHom (U.withSlopes s hs).v (U.withSlopes s hs).hv) := fun y =>
    let ⟨x, hx⟩ := (U.withSlopes s hs).sv y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hΦ : IsStratifiedIsotopy fun q : ℝ => twistProd T (q • t) :=
    isStratifiedIsotopy_twistProd T t
  have h1 : twistProd T ((1 : ℝ) • t) = twistProd T t := by rw [one_smul]
  have hR : PresentedGroup.mk {boundaryWord g} (commutatorProd
      (evenTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g))))
      (oddTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))) g) = 1 := by
    rw [map_commutatorProd]
    exact hpc.commutatorProd_eq_one
  obtain ⟨v, hv⟩ := exists_classMap_centralMul hw hψ' hη hf
  refine ⟨v, hv, ?_⟩
  obtain ⟨hc, hval⟩ := exists_isCorrectedIntersection_centralMul
    (c := FreeGroupBasis.ofFreeGroup (Fin (2 * g))) hp hu hw
    (fun f₁ f₂ hf => eq_zero_of_det_homologyMatrix_ne_zero h.ne' (f₂ := f₂) fun γ =>
      hf (PresentedGroup.mk _ γ)) ho₁ ho₂ hoS hΦ hψ hη hψ' hε hf (by simpa only [h1] using hclean)
      (by simpa only [h1] using hr) hv
  have hχ := U.setOf_abelianRep_mem_eq hs
  choose! I hI using fun χ (hχ' : χ ∈ slopeCharacters U.u s) =>
    exists_isCorrectionTerm_centralMul (c := FreeGroupBasis.ofFreeGroup (Fin (2 * g))) hp hR hu hw
      (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroupBasis.ofFreeGroup (Fin g)) hΦ hψ hε
        (χ := χ) (hχ.symm.subset hχ')
  refine ⟨hc, I, fun χ hχ => ⟨?_, hI χ hχ⟩, ?_⟩
  · exact (hI χ hχ).eq_of_inv hp hR hu hw (FreeGroupBasis.ofFreeGroup (Fin g))
      (FreeGroupBasis.ofFreeGroup (Fin g)) hΦ hψ hε (hI χ⁻¹ (inv_mem_slopeCharacters hχ))
  · have h2 := hval I fun χ hχ' => hI χ (hχ.subset hχ')
    rw [hχ] at h2
    exact h2

end ComparisonTheorems.Walker
