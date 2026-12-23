/-
The triangle relation for the corrected intersection numbers of three slopes on one handle.
-/
import Canon.Lemmas.Walker.Sweep.EndSlope
import Canon.Lemmas.Walker.Sweep.GoodPosition
import Canon.Lemmas.Walker.Sweep.Proofs.End
import Canon.Lemmas.Walker.Sweep.StandardSlide
import Canon.Lemmas.Walker.Triangle.BendNumber
import Canon.Lemmas.Walker.Triangle.Proofs.CentralValue
import Canon.Lemmas.Walker.Triangle.Standard
import Canon.Lemmas.Walker.Triangle.SweepWords

/-!
# The triangle relation for the corrected intersection numbers

Keep the first handlebody of a Heegaard splitting and the slopes on all handles but one, and let the
slope on this handle be `a`, `b` or `a + b`, where `a` and `b` have the intersection number `1`.
The corrected intersection number for `a + b` is the sum of those for `a` and `b`, up to a multiple
of the difference of the two determinants.

A change of the generators leads to the slopes `(1, 0)`, `(0, 1)` and `(1, 1)`.  For these, the
second handlebody of slope `(1, 1)` is bent until it is close to the union of the other two.  On the
way, irreducible representations that both handlebodies have in common appear and disappear at the
common abelian representations.  Their number is found from the correction terms.

## Main result

* `ComparisonTheorems.Walker.exists_isValue_triangle`
-/

open Casson.IsCassonOrientation Function Set Filter Topology SU2Rep
open Matrix (specialUnitaryGroup)
open scoped Real Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {s : Fin g → ℤ × ℤ} {j : Fin g}

/-! ### The determinants -/

/-- The determinant of the words is that of the classes of the curves, up to the sign. -/
theorem WordPair.abs_slopeDet (U : WordPair g) (hs : ∀ i, IsCoprime (s i).1 (s i).2)
    (h : 0 < (U.withSlopes s hs).det) : |(slopeDet U.u s : ℝ)| = (U.withSlopes s hs).det := by
  obtain ⟨ν, hν⟩ := U.exists_det_withSlopes
  have h1 : (0 : ℝ) < (U.withSlopes s hs).det := by exact_mod_cast h
  rw [← abs_of_pos h1, hν, Int.cast_mul, abs_mul]
  rcases Int.units_eq_one_or ν with rfl | rfl <;> simp [slopeDet]

/-- The determinants of the classes of the curves have the same sign. -/
theorem WordPair.slopeDet_mul_pos (U : WordPair g) {s' : Fin g → ℤ × ℤ}
    (hs : ∀ i, IsCoprime (s i).1 (s i).2) (hs' : ∀ i, IsCoprime (s' i).1 (s' i).2)
    (h : 0 < (U.withSlopes s hs).det) (h' : 0 < (U.withSlopes s' hs').det) :
    0 < slopeDet U.u s * slopeDet U.u s' := by
  obtain ⟨ν, hν⟩ := U.exists_det_withSlopes
  have h1 := mul_pos h h'
  rw [hν, hν] at h1
  rcases Int.units_eq_one_or ν with rfl | rfl <;> simpa [slopeDet] using h1

/-- The characters of given slopes are finite in number. -/
theorem WordPair.finite_slopeCharacters (U : WordPair g) (hs : ∀ i, IsCoprime (s i).1 (s i).2)
    (h : 0 < (U.withSlopes s hs).det) : (slopeCharacters U.u s).Finite := by
  have h1 : slopeDet U.u s ≠ 0 := fun h1 => by
    have h2 := U.abs_slopeDet hs h
    rw [h1, Int.cast_zero, abs_zero] at h2
    exact h.ne (by exact_mod_cast h2)
  exact Nat.finite_of_card_ne_zero (by rwa [natCard_slopeCharacters U.su h1, Int.natAbs_ne_zero])

/-! ### The three handlebodies -/

/-- The map of irreducible classes given by a restriction followed by twists. -/
theorem exists_isMovedRestriction_twistProd {Γ G : Type*} [Group Γ] [Group G] {j : Γ →* G}
    (hj : Surjective j) {m : ℕ} (T : Fin m → HandleCurve Γ g) (t : Fin m → ℝ) :
    ∃ R, IsMovedRestriction j (twistProd T t) R := by
  have h := isStratifiedIsotopy_twistProd T t
  obtain ⟨R, hR⟩ := exists_classFamily (f := fun q (σ : G →* specialUnitaryGroup (Fin 2) ℂ) =>
    twistProd T (q • t) (σ.comp j)) (fun q k σ => h.map_conj q k (σ.comp j)) fun q σ hσ =>
      (h.isIrreducible_iff q).2 (isIrreducible_comp_of_surjective hσ hj)
  exact ⟨fun x => R (1, x), fun σ hσ => (hR 1 σ hσ).trans (by rw [one_smul])⟩

/-- A character of a quotient whose restriction has values `1` and `-1` has values `1` and `-1`. -/
theorem sq_eq_one_of_comp {F G : Type*} [Group F] [Group G] {h : F →* G} (hh : Surjective h)
    {ψ : G →* Circle} {ε : F →* Circle} (hψ : ψ.comp h = ε) (hε : ε ^ 2 = 1) : ψ ^ 2 = 1 := by
  subst hψ
  exact (MonoidHom.cancel_right hh).1 hε

/-- The index for a line with only a first component. -/
theorem IsSidePoint.lineIndex_fst {F : Type*} [Group F] {a b : Fin g → F} {w : Additive F →+ ℝ}
    {L : Set (F → ℂ)} {A x y X : ℝ} (h : IsSidePoint x y X 0) :
    lineIndex a b j w L A X 0 = lineIndex a b j w L A 1 0 := by
  have h1 := lineIndex_smul (a := a) (b := b) (j := j) (v := w) (L := L) (A := A)
    (h.fst_nonneg.lt_of_ne' (h.ne_zero.resolve_right (by simp))) 1 0
  rwa [mul_one, mul_zero] at h1

/-- The index for a line with only a second component. -/
theorem IsSidePoint.lineIndex_snd {F : Type*} [Group F] {a b : Fin g → F} {w : Additive F →+ ℝ}
    {L : Set (F → ℂ)} {A x y Y : ℝ} (h : IsSidePoint x y 0 Y) :
    lineIndex a b j w L A 0 Y = lineIndex a b j w L A 0 (-1) := by
  have h1 := lineIndex_smul (a := a) (b := b) (j := j) (v := w) (L := L) (A := A)
    (neg_pos.2 (h.snd_nonpos.lt_of_ne (h.ne_zero.resolve_left (by simp)))) 0 (-1)
  rwa [mul_zero, neg_mul_neg, mul_one] at h1

/-- The components of the lines at the end of the sweep, in terms of the angles. -/
theorem Sweep.bendCoefficient_one_eq_zero_of_exp {δ e θ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) (hx : Sweep.bendAngle δ e 1 (2 * π * θ) / (2 * π) = x)
    (h : (Circle.exp (2 * π * x) : ℂ) = -e) :
    Sweep.bendCoefficient δ e 1 (Gauge.torusSU2 (Circle.exp (2 * π * θ))) = 0 := by
  refine Sweep.bendCoefficient_one_eq_zero hδ hδ' he ?_
  have h1 := congrArg Complex.re h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.ofReal_re] at h1
  rw [(div_eq_iff Real.two_pi_pos.ne').1 hx, mul_comm x, h1, mul_neg, ← sq, ← sq_abs, he, one_pow,
    add_neg_cancel]

/-! ### The standard slopes -/

/-- **The triangle relation** for the slopes `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
theorem exists_isValue_triangle_standard (U : WordPair g) (hs : ∀ i, s i = (1, 0))
    (ha : ∀ i, IsCoprime (update s j (1, 0) i).1 (update s j (1, 0) i).2)
    (hb : ∀ i, IsCoprime (update s j (0, 1) i).1 (update s j (0, 1) i).2)
    (hc : ∀ i, IsCoprime (update s j (1, 1) i).1 (update s j (1, 1) i).2)
    (pa : 0 < (U.withSlopes _ ha).det) (pb : 0 < (U.withSlopes _ hb).det) :
    ∃ wa wb wc : ℝ, (U.withSlopes _ ha).IsValue wa ∧ (U.withSlopes _ hb).IsValue wb ∧
      (U.withSlopes _ hc).IsValue wc ∧
      wc = wa + wb + ((U.withSlopes _ ha).det - (U.withSlopes _ hb).det) / 6 := by
  have hp := PresentedGroup.mk_surjective {boundaryWord g}
  have hab := isStandardGenerators_surfaceGroup g
  have hu : Surjective (wordHom U.u U.hu) := fun y =>
    let ⟨x, hx⟩ := U.su y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hw : Surjective (wordHom (U.withSlopes _ hc).v (U.withSlopes _ hc).hv) := fun y =>
    let ⟨x, hx⟩ := (U.withSlopes _ hc).sv y
    ⟨PresentedGroup.mk _ x, hx⟩
  -- the determinants
  have pc : 0 < (U.withSlopes _ hc).det :=
    (add_pos pa pb).trans_eq (U.det_withSlopes_add (a := (1, 0)) (b := (0, 1)) ha hb hc).symm
  have hD := U.slopeDet_mul_pos ha hb pa pb
  have hfin := U.finite_slopeCharacters hc pc
  have hdet (f : Additive (FreeGroup (Fin g)) →+ ℝ)
      (hf : ∀ i, f (.ofMul (FreeGroup.lift U.u (oddTerms FreeGroup.of i))) = 0) : f = 0 := by
    refine U.eq_zero_of_det_ne_zero (fun i => .inl ?_) ha pa.ne' (fun i _ => hf i) fun i hi => ?_
    all_goals rcases eq_or_ne i j with rfl | h
    all_goals simp_all
  have hdet' (w : FreeGroup (Fin g) →* Multiplicative ℝ)
      (h : ∀ i, w (wordHom U.u U.hu (PresentedGroup.mk _ (oddTerms FreeGroup.of i))) = 1) : w = 1 :=
    MonoidHom.toAdditiveLeft.injective (hdet _ fun i => congrArg Multiplicative.toAdd (h i))
  have hdet'' (w : FreeGroup (Fin g) →* Multiplicative ℝ)
      (h₁ : w (wordHom U.u U.hu (PresentedGroup.mk _ (evenTerms FreeGroup.of j))) = 1)
      (h₂ : ∀ i ≠ j, w (wordHom U.u U.hu (PresentedGroup.mk _ (oddTerms FreeGroup.of i))) = 1) :
      w = 1 := by
    refine MonoidHom.toAdditiveLeft.injective (U.eq_zero_of_det_ne_zero (fun i => ?_) hb pb.ne'
      (fun i hi => congrArg Multiplicative.toAdd (h₂ i ?_)) fun i hi => ?_)
    · rcases eq_or_ne i j with rfl | h <;> simp_all
    · rintro rfl
      simp at hi
    · rcases eq_or_ne i j with rfl | h
      · exact congrArg Multiplicative.toAdd h₁
      · simp [h, hs] at hi
  -- the characters that lead to the slopes `(1, 0)` and `(0, 1)`
  obtain ⟨e, he, ε₁, hε₁, ε₂, hε₂, hε₁2, hε₂2, hε₁b, hε₂a, hsum⟩ :=
    exists_finsum_slopeCharacters_eq U.su (s := s) (j := j)
      (by simpa [boundaryWord, ← Casson.map_commutatorWord] using U.hu)
      (fun i => by rw [hs]; exact isCoprime_one_left) hD
  have he' : |(-e)| = 1 := by rwa [abs_neg]
  -- general position
  obtain ⟨m, T, t₁, hT, hTd, hcl₁, hcl₂, hquad⟩ := Sweep.exists_twistProd_goodPosition hab j he hu
    (FreeGroupBasis.ofFreeGroup (Fin g)) hdet' hdet''
  obtain ⟨t₀, ht₀⟩ := hTd.exists_forall_meetCleanly (FreeGroupBasis.ofFreeGroup (Fin g))
    (FreeGroupBasis.ofFreeGroup (Fin g)) hu
    (j₂ := wordHom (U.withSlopes _ hc).v (U.withSlopes _ hc).hv) hw
    (fun f₁ f₂ hf => eq_zero_of_det_homologyMatrix_ne_zero pc.ne' (f₂ := f₂) fun γ =>
      hf (PresentedGroup.mk _ γ)) (by
    refine (hfin.preimage (f := fun χ => χ.comp (PresentedGroup.mk {boundaryWord g}))
      fun χ _ χ' _ h => (MonoidHom.cancel_right hp).1 h).subset ?_
    rintro χ ⟨⟨σ, hσ⟩, σ', hσ'⟩
    exact (U.setOf_abelianRep_mem_eq hc).subset
      ⟨⟨σ, congrArg (·.comp (PresentedGroup.mk {boundaryWord g})) hσ⟩, σ',
        congrArg (·.comp (PresentedGroup.mk {boundaryWord g})) hσ'⟩)
  -- the orientations and the maps of irreducible classes
  obtain ⟨o, ho⟩ := Casson.exists_isPresentationOrientation (FreeGroupBasis.ofFreeGroup (Fin g))
  obtain ⟨oS, hoS⟩ := Casson.exists_isSymplecticOrientation hab
  obtain ⟨R, hR⟩ := exists_isMovedRestriction_twistProd hu T t₀
  obtain ⟨R', hR'⟩ := exists_isMovedRestriction_twistProd hu T t₁
  -- the value for the slope `(1, 1)`
  obtain ⟨v₀, hv₀, hc₀, I₀, hI₀, hw₀⟩ := U.exists_isValue_centralMul hc pc (ψ := 1) (η := 1)
    (one_pow 2) (one_pow 2) (one_pow 2) rfl (one_pow 2)
    (f := fun τ => τ.comp (wordHom (U.withSlopes _ hc).v (U.withSlopes _ hc).hv))
    (fun τ => by rw [centralMul_one, centralMul_one]) ht₀ ho ho hoS hR
  -- the value for the slope `(1, 0)`
  obtain ⟨⟨ψ₁, hψ₁⟩, hε₁'⟩ := mem_handleCharacters.1 hε₁
  have hψ₁2 := sq_eq_one_of_comp U.su hψ₁ hε₁2
  have hψ₁' : ψ₁.comp (wordHom U.u U.hu) ^ 2 = 1 :=
    MonoidHom.ext fun γ => DFunLike.congr_fun hψ₁2 (wordHom U.u U.hu γ)
  have hψ₁m (γ) : ψ₁.comp (wordHom U.u U.hu) (PresentedGroup.mk _ γ) = ε₁ γ :=
    DFunLike.congr_fun hψ₁ γ
  obtain ⟨η₁, hη₁, hf₁⟩ := Sweep.exists_sideRep_fst_eq_centralMul
    (j := wordHom (U.withSlopes _ ha).v (U.withSlopes _ ha).hv) hab (i := j) he
    (FreeGroupBasis.ofFreeGroup (Fin g)) (fun k => by
      rw [(U.wordHom_withSlopes ha k).1]
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [hk, hs]) (fun k => by
      rw [(U.wordHom_withSlopes ha k).2]
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [hk, hs]) hψ₁' (by rw [hψ₁m]; exact hε₁b) fun k hk => by
        have h := hε₁' k hk
        rw [slopeValue_apply, hs] at h
        simpa [hψ₁m] using h
  obtain ⟨v₁, hv₁, hc₁, I₁, hI₁, hw₁⟩ := U.exists_isValue_centralMul ha pa hψ₁2 hη₁ hψ₁' hψ₁ hε₁2
    hf₁ (by rw [Sweep.range_sideRep_comp]; exact hcl₁) ho ho hoS hR'
  -- the value for the slope `(0, 1)`
  obtain ⟨⟨ψ₂, hψ₂⟩, hε₂'⟩ := mem_handleCharacters.1 hε₂
  have hψ₂2 := sq_eq_one_of_comp U.su hψ₂ hε₂2
  have hψ₂' : ψ₂.comp (wordHom U.u U.hu) ^ 2 = 1 :=
    MonoidHom.ext fun γ => DFunLike.congr_fun hψ₂2 (wordHom U.u U.hu γ)
  have hψ₂m (γ) : ψ₂.comp (wordHom U.u U.hu) (PresentedGroup.mk _ γ) = ε₂ γ :=
    DFunLike.congr_fun hψ₂ γ
  obtain ⟨η₂, hη₂, hf₂⟩ := Sweep.exists_sideRep_snd_eq_centralMul
    (j := wordHom (U.withSlopes _ hb).v (U.withSlopes _ hb).hv) hab (i := j) he
    (FreeGroupBasis.ofFreeGroup (Fin g)) (by rw [(U.wordHom_withSlopes hb j).1]; simp)
    (by rw [(U.wordHom_withSlopes hb j).2]; simp)
    (fun k hk => by rw [(U.wordHom_withSlopes hb k).1]; simp [hk, hs])
    (fun k hk => by rw [(U.wordHom_withSlopes hb k).2]; simp [hk, hs]) hψ₂'
    (by rw [hψ₂m]; exact hε₂a) fun k hk => by
      have h := hε₂' k hk
      rw [slopeValue_apply, hs] at h
      simpa [hψ₂m] using h
  obtain ⟨v₂, hv₂, hc₂, I₂, hI₂, hw₂⟩ := U.exists_isValue_centralMul hb pb hψ₂2 hη₂ hψ₂' hψ₂ hε₂2
    hf₂ (by rw [Sweep.range_sideRep_comp]; exact hcl₂) ho ho hoS hR'
  -- the logarithms and the arguments of the normal vectors
  obtain ⟨B, hBa, hBb⟩ := exists_basis_evenTerms_oddTerms (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
  choose! v hv using fun χ (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) =>
    exists_standardLogarithm hs hχ
  choose! A hA using fun χ (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) =>
    let ⟨ψ, hψ⟩ := hχ.1
    let ⟨y, hy⟩ := exists_character_eq (FreeGroupBasis.ofFreeGroup (Fin g)) ψ
    exists_isArgument_line (a := evenTerms FreeGroup.of) (b := oddTerms FreeGroup.of) hBa hBb hp (by
        rw [map_commutatorProd]
        exact hab.commutatorProd_eq_one) hu (FreeGroupBasis.ofFreeGroup (Fin g)) T (y₀ := y)
      (y₁ := integralClass (MonoidHom.id _) ((slopeMatrix (classMatrix (evenTerms U.u))
        (classMatrix (oddTerms U.u)) s).adjugate j)) (v := v χ) (ℓ := handleLine U.u s j)
      (by subst hy; exact hψ.trans (hv χ hχ).1.symm) rfl
  -- the bend
  have hΦ : IsStratifiedIsotopy fun q : ℝ => twistProd T (q • t₁) :=
    isStratifiedIsotopy_twistProd T t₁
  obtain ⟨δ₁, hδ₁, hend⟩ := Sweep.exists_forall_compactIntersectionNumber_bend_eq_add hab he hΦ hu
    (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroupBasis.ofFreeGroup (Fin g)) hdet'
    (by simpa only [one_smul] using hquad) (r := R') (by simpa only [one_smul] using hR') hv₁ hv₂
    hc₁ hc₂ o o oS
  obtain ⟨δ₂, hδ₂, hclean⟩ := Sweep.exists_forall_meetCleanly_bend hab (i := j) he hΦ 1 hu
    (FreeGroupBasis.ofFreeGroup (Fin g)) hdet' (by simpa only [one_smul] using hquad)
    (by simpa only [one_smul] using hcl₁) (by simpa only [one_smul] using hcl₂)
  obtain ⟨r, hr, hr0⟩ := (((eventually_all_finite hfin).2 fun χ hχ =>
    U.eventually_lineIndex_corner hs hdet hD he hquad hχ (hv χ hχ) (hA χ hχ)).and
      self_mem_nhdsWithin).exists
  obtain ⟨δ, hslide, hδ, hδ'⟩ := ((eventually_slide_standard (s := s) (j := j) U.su hD he hr0).and
    (Ioo_mem_nhdsGT (lt_min (lt_min hδ₁ hδ₂) one_pos))).exists
  have hδ1 : δ ≤ 1 := hδ'.le.trans (min_le_right _ _)
  obtain ⟨η, Θ, hη, hΘ, hΘ'⟩ := exists_slide_standard U.hu U.su hs hD he hδ hδ1
  obtain ⟨S, hS⟩ := exists_classFamily
    (f := fun t (τ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ) => Sweep.sideRep hab j
      (Sweep.bendBy δ e t) (fun A => (Sweep.bendBy δ (-e) t A)⁻¹) (τ ∘ FreeGroup.of))
    (fun t k τ => Sweep.bentSide_conj hab hδ hδ1 he t k τ)
    fun t τ hτ => Sweep.isIrreducible_sideRep hab (Sweep.isCommutingPair_bendBy hδ hδ1 he t)
      (by rw [FreeGroup.lift_of_eq_id]; exact surjective_id) hτ
  have hz : (fun τ : FreeGroup (Fin g) →* specialUnitaryGroup (Fin 2) ℂ =>
      Sweep.sideRep hab j (Sweep.bendBy δ e 0) (fun A => (Sweep.bendBy δ (-e) 0 A)⁻¹)
        (τ ∘ FreeGroup.of)) =
      fun τ => τ.comp (wordHom (U.withSlopes _ hc).v (U.withSlopes _ hc).hv) := funext fun τ =>
    Sweep.bentSide_zero hab (fun k => by
      rw [(U.wordHom_withSlopes hc k).1]
      rcases eq_or_ne k j with rfl | hk
      · simp
      · simp [hk, hs]) (fun k hk => by rw [(U.wordHom_withSlopes hc k).2]; simp [hk, hs])
      (by rw [(U.wordHom_withSlopes hc j).2]; simp) δ e τ
  -- the numbers of irreducible meetings
  let L (χ : FreeGroup (Fin (2 * g)) →* Circle) (θ X Y : ℝ) : ℝ :=
    lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j (v χ + θ • handleLine U.u s j)
      (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom U.u U.hu)
        (twistProd T t₁)) (character (v χ + θ • handleLine U.u s j))) (A χ (θ, t₁)) X Y
  let L₀ (χ : FreeGroup (Fin (2 * g)) →* Circle) : ℝ :=
    lineIndex (evenTerms FreeGroup.of) (oddTerms FreeGroup.of) j (v χ)
      (normalVectors (movedRestrictions (PresentedGroup.mk {boundaryWord g}) (wordHom U.u U.hu)
        (twistProd T t₀)) χ) (A χ (0, t₀)) 1 (-1)
  let X (χ : FreeGroup (Fin (2 * g)) →* Circle) : ℝ :=
    Sweep.bendCoefficient δ e 1 (Gauge.torusSU2 (Circle.exp (2 * π * η χ 1)))
  let Y (χ : FreeGroup (Fin (2 * g)) →* Circle) : ℝ :=
    -Sweep.bendCoefficient δ (-e) 1 (Gauge.torusSU2 (Circle.exp (2 * π * η χ 1)))
  have hN : (compactIntersectionNumber o o oS R' (fun q => S (1, q)) : ℝ) =
      compactIntersectionNumber o o oS R v₀ + (∑ᶠ χ ∈ slopeCharacters U.u (update s j (1, 1)),
        (L χ (Θ χ 1) (X χ) (Y χ) - L₀ χ)) / 2 :=
    compactIntersectionNumber_bend_eq U hs ha hb pa pb hT hTd he hδ hδ1 hη hΘ hΘ' hv hA
      (by rw [hz]; exact ht₀) (by
        have h1 := hclean δ hδ (hδ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        rw [← Sweep.range_sideRep_comp hab (FreeGroupBasis.ofFreeGroup (Fin g)), one_smul] at h1
        exact h1) ho ho hoS hR hR' (fun τ hτ => (hv₀ τ hτ).trans (by rw [← congrFun hz τ])) (hS 1)
  rw [hend δ hδ (hδ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))) _ (hS 1),
    Int.cast_add] at hN
  -- the correction terms
  have hI₀' (χ) (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) :=
    (hI₀ χ hχ).2
  simp only [centralMul_one, image_id'] at hI₀'
  have hk₁ {χ} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) {x y θ : ℝ}
      (hx : x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)))
      (hy : y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)))
      (h₁ : |x| ≤ 1 / 2) (h₂ : |y| ≤ 1 / 2) (h₃ : x * y ≤ 0)
      (h₄ : (Circle.exp (2 * π * y) : ℂ) = e) :
      I₁ (ε₁ * (χ * character (θ • handleLine U.u s j))) = I₀ χ + L χ θ 1 0 - L₀ χ -
        4 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) - 2 * |y| * (1 - 2 * |x|) := by
    have h := U.correctionTerm_mul_eq hs hdet hD hc (σ := (1, 0)) (.inl rfl) ha hψ₁ hε₁2 hε₁ hI₀'
      (fun χ hχ => (hI₁ χ hχ).2) hχ (hv χ hχ) (hA χ hχ) hx hy h₁ h₂ h₃ he
      (by rw [slopeValue_one_zero]; exact hε₁b) (by simpa using h₄)
    simpa only [Int.cast_one, Int.cast_zero, neg_zero, one_mul, zero_mul, add_zero] using h
  have hk₂ {χ} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) {x y θ : ℝ}
      (hx : x = turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (0, 1)))
      (hy : y = -turn (χ (evenTerms FreeGroup.of j)) + θ * slopeDet U.u (update s j (1, 0)))
      (h₁ : |x| ≤ 1 / 2) (h₂ : |y| ≤ 1 / 2) (h₃ : x * y ≤ 0)
      (h₄ : (Circle.exp (2 * π * x) : ℂ) = -e) :
      I₂ (ε₂ * (χ * character (θ • handleLine U.u s j))) = I₀ χ + L χ θ 0 (-1) - L₀ χ -
        4 * turn (χ (evenTerms FreeGroup.of j)) * (x + y) + 2 * |x| * (1 - 2 * |y|) := by
    have h := U.correctionTerm_mul_eq hs hdet hD hc (σ := (0, 1)) (.inr rfl) hb hψ₂ hε₂2 hε₂ hI₀'
      (fun χ hχ => (hI₂ χ hχ).2) hχ (hv χ hχ) (hA χ hχ) hx hy h₁ h₂ h₃ he'
      (by rw [slopeValue_zero_one]; simpa using hε₂a) (by simpa using h₄)
    simpa only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero] using h
  have hside {χ} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) :
      IsSidePoint (turn (χ (evenTerms FreeGroup.of j)) + Θ χ 1 * slopeDet U.u (update s j (0, 1)))
        (-turn (χ (evenTerms FreeGroup.of j)) + Θ χ 1 * slopeDet U.u (update s j (1, 0)))
        (X χ) (Y χ) := by
    rw [← (hη χ hχ 1).2.1, ← (hη χ hχ 1).2.2]
    exact Sweep.isSidePoint_bend hδ hδ1 he 1 (hη χ hχ 1).1
  have hθ {χ} (hχ : χ ∈ slopeCharacters U.u (update s j (1, 1))) :=
    hslide χ hχ (η χ 1) (hη χ hχ 1).1 (Θ χ 1) (hη χ hχ 1).2.1 (hη χ hχ 1).2.2
  have key := hsum (fun χ => I₀ χ + (L χ (Θ χ 1) (X χ) (Y χ) - L₀ χ)) I₁ I₂
    (fun χ hχ => (hI₁ χ hχ).1) (fun χ hχ => (hI₂ χ hχ).1)
    (fun χ hχ x y θ hx hy h₁ h₂ h₃ h₄ h₅ => by
      obtain rfl := (hθ hχ x y θ hx hy h₁ h₂ h₃).1 h₄ h₅
      have hY : Y χ = 0 := neg_eq_zero.2 (Sweep.bendCoefficient_one_eq_zero_of_exp hδ hδ1 he'
        (neg_eq_iff_eq_neg.1 ((hη χ hχ 1).2.2.trans hy.symm)) (by
          rw [mul_neg, Circle.exp_neg, Circle.coe_inv, h₄, Complex.ofReal_neg, neg_neg]
          rcases eq_or_eq_neg_of_abs_eq he with h | h <;> simp [h]))
      have h : L χ (Θ χ 1) (X χ) (Y χ) = L χ (Θ χ 1) 1 0 := by
        have h := hside hχ
        rw [hY] at h ⊢
        exact h.lineIndex_fst
      linear_combination hk₁ hχ hx hy h₁ h₂ h₃ h₄ - h)
    (fun χ hχ x y θ hx hy h₁ h₂ h₃ h₄ h₅ => by
      obtain rfl := (hθ hχ x y θ hx hy h₁ h₂ h₃).2.1 h₄ h₅
      have hX : X χ = 0 := Sweep.bendCoefficient_one_eq_zero_of_exp hδ hδ1 he
        ((hη χ hχ 1).2.1.trans hx.symm) h₄
      have h : L χ (Θ χ 1) (X χ) (Y χ) = L χ (Θ χ 1) 0 (-1) := by
        have h := hside hχ
        rw [hX] at h ⊢
        exact h.lineIndex_snd
      linear_combination hk₂ hχ hx hy h₁ h₂ h₃ h₄ - h)
    (fun χ hχ x y θ hx hy h₁ h₂ h₃ h₄ => by
      have h₅ : x * y ≤ 0 := by
        rcases eq_or_eq_neg_of_abs_eq he with h | h
        · rw [h, Complex.ofReal_one, coe_exp_eq_one_iff h₂] at h₄
          rw [h₄, mul_zero]
        · rw [h, Complex.ofReal_neg, Complex.ofReal_one, neg_neg, coe_exp_eq_one_iff h₁] at h₃
          rw [h₃, zero_mul]
      obtain ⟨h6, h7⟩ := (hθ hχ x y θ hx hy h₁ h₂ h₅).2.2 h₃ h₄
      have h8 := hr χ hχ x y θ hx hy h₁ h₂ h₃ h₄ (Θ χ 1) h6 h7 _ _ (hside hχ)
      linear_combination hk₁ hχ hx hy h₁ h₂ h₅ h₄ + hk₂ hχ hx hy h₁ h₂ h₅ h₃ - h8)
  rw [finsum_mem_add_distrib hfin, U.abs_slopeDet ha pa, U.abs_slopeDet hb pb] at key
  exact ⟨_, _, _, hw₁, hw₂, hw₀, by linear_combination hN - key / 2⟩

/-! ### All slopes -/

/-- **The triangle relation for the corrected intersection numbers** of three slopes on one
handle. -/
theorem exists_isValue_triangle (U : WordPair g) {a b : ℤ × ℤ} (hab : a.1 * b.2 - a.2 * b.1 = 1)
    (ha : ∀ i, IsCoprime (update s j a i).1 (update s j a i).2)
    (hb : ∀ i, IsCoprime (update s j b i).1 (update s j b i).2)
    (hc : ∀ i, IsCoprime (update s j (a + b) i).1 (update s j (a + b) i).2)
    (pa : 0 < (U.withSlopes _ ha).det) (pb : 0 < (U.withSlopes _ hb).det) :
    ∃ wa wb wc : ℝ, (U.withSlopes _ ha).IsValue wa ∧ (U.withSlopes _ hb).IsValue wb ∧
      (U.withSlopes _ hc).IsValue wc ∧
      wc = wa + wb + ((U.withSlopes _ ha).det - (U.withSlopes _ hb).det) / 6 := by
  obtain ⟨U', h⟩ := U.exists_withSlopes_update (s := s) (j := j) (a := a) (b := b)
    (fun i hi => by simpa [hi] using ha i) hab
  have h0 (c : ℤ × ℤ) (hc : IsCoprime c.1 c.2) :=
    isCoprime_update (s := fun _ : Fin g => ((1 : ℤ), (0 : ℤ))) (fun _ => isCoprime_one_left) j hc
  have ea : (1 : ℤ) • a + (0 : ℤ) • b = a := by simp
  have eb : (0 : ℤ) • a + (1 : ℤ) • b = b := by simp
  have ec : (1 : ℤ) • a + (1 : ℤ) • b = a + b := by simp
  obtain ⟨a1, a2⟩ := h 1 0 (by rwa [ea]) (h0 (1, 0) isCoprime_one_left)
  obtain ⟨b1, b2⟩ := h 0 1 (by rwa [eb]) (h0 (0, 1) isCoprime_one_right)
  obtain ⟨c1, c2⟩ := h 1 1 (by rwa [ec]) (h0 (1, 1) isCoprime_one_left)
  simp only [ea, eb, ec] at a1 a2 b1 b2 c1 c2
  have pc : 0 < (U.withSlopes _ hc).det := by
    rw [U.det_withSlopes_add ha hb hc]
    exact add_pos pa pb
  obtain ⟨wa, wb, wc, va, vb, vc, e⟩ :=
    exists_isValue_triangle_standard U' (fun _ => rfl) _ _ _ (a1 ▸ pa) (b1 ▸ pb)
  exact ⟨wa, wb, wc, a2 pa _ va, b2 pb _ vb, c2 pc _ vc, by rw [e, a1, b1]⟩

end ComparisonTheorems.Walker
