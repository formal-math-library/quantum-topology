/-
The image of the leading cycle of the wound family.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.GeneratorImage
import Canon.Lemmas.RefinedNotions.OpenBookClass.HatEntries
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensPoints
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundDegrees
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundUnit
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundGenerators
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundTriangles
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LensClass

/-!
# The image of the leading cycle of the wound family

Let the lens between the two generators of the wound family over the least generator of the cores
have one disc.  Then the differentials of the class of these generators for the basepoints before
and after the last turn of the returning longitude are a stepped pair, and a map that counts
triangles sends the leading cycle to a multiple of the least generator of the cores by a unit, up to
boundaries, as soon as low degrees are exact or that generator is a boundary.

## Main results

* `RefinedNotions.exists_woundDegrees`: the generators of the class and their degrees.
* `RefinedNotions.IsTurnFamily.exists_image`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis Finsupp
open FloerAnalysis.Degeneration FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FurtherProofs.OpenBook FurtherProofs.ContactClass RefinedNotions.OpenBookClass
open FloerAnalysis.DiscLevels (weightCount)

noncomputable section

namespace RefinedNotions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {F : WindingFrame S d} {n : ℕ} {i₀ : Fin d} {A₀ : C(S, Circle)} {c : Fin d → Circle} {X : Type*}
  {s : ℤ} {P : S → ℤ} {M : SymmetricProductSpace S d → ℤ} {σ : X → Fin d → Circle} {k : X → ℕ}
  {b : X → Bool} {deg : X → ℤ} {p q : X}

/-- **The generators of a class and their degrees.** -/
theorem exists_woundDegrees {π : X → Gen F.lower (F.wound (bumpShift n))} (hn : 3 ≤ n) (hd : d < n)
    (hA₀ : IsFrameAngle F i₀ A₀) (hc : IsLeastTuple F A₀ c)
    (hH : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ)
    (hP : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.wound (bumpShift n))) {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0)
    (hθ : IsTorsionGenerator (range ∘ F.wound (bumpShift n)) (range ∘ F.core) (F.bumpPoint n 1)
      ⟨_, F.woundTheta_mem (bumpShift n)⟩)
    (hM : ∀ (v v' : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v v') (μ m : ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) (F.bumpPoint n 1) φ m →
          M v - M v' = μ - 2 * m)
    {p₀ : Gen F.lower (F.wound (bumpShift n))}
    (hp₀ : p₀.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hπ : Injective π) (hX : ∀ x, Nonempty (Cls F.lower (F.wound (bumpShift n)) p₀ (π x)))
    (hloop : ∀ x, HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n 1) F.μ (-s)
      (π x).1) :
    ∃ (σ : X → Fin d → Circle) (k : X → ℕ) (b : X → Bool) (deg : X → ℤ), IsTurnFamily π σ k b ∧
      IsStepDegree π b s deg ∧ ∀ x, b x = false → ∀ (v : SymmetricProductSpace S d)
        (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
          (torus (range ∘ F.core)) (π x).1 (F.woundTheta (bumpShift n)) v) (m : ℤ),
          HasShiftedIndex (F.bumpPoint n 1) ψ 0 →
            IsTriangleMultiplicity (F.bumpPoint n (n - 2)) ψ m →
              IsTriangleMultiplicity (F.bumpPoint n (n - 1)) ψ m → M v = deg x := by
  obtain ⟨-, ha, hb, -, hab, -⟩ := id hH.isPointed
  obtain ⟨σ, k, b, hT⟩ := exists_isTurnFamily hd hA₀ hc hπ fun x => hp₀ ▸ hX x
  obtain ⟨deg, hdeg⟩ := exists_isStepDegree (π := π) (b := b) hn hH hP hne hloop (fun x x' => by
    obtain ⟨⟨φ⟩, ⟨φ'⟩⟩ := hX x, hX x'
    obtain ⟨ψ, -⟩ := exists_reversed_class ha.isCurveFamily hb.isCurveFamily hab.crosses
      p₀.2 (π x).2 φ
    exact ⟨juxtapose ψ φ'⟩) hθ hM
  exact ⟨σ, k, b, deg, hT, hdeg⟩

/-- Classes of discs change the degrees by their index, less twice their multiplicity, up to
multiples of `s`. -/
theorem IsStepDegree.modEq {π : X → Gen F.lower (F.wound (bumpShift n))}
    (h : IsStepDegree π b s deg) (hn : 3 ≤ n) {x x' : X}
    {φ : Cls F.lower (F.wound (bumpShift n)) (π x) (π x')} {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ μ)
    (hm : IsClassMultiplicity (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (F.bumpPoint n 1)
      φ m) : deg x' ≡ deg x - μ + 2 * m [ZMOD s] := by
  obtain ⟨g, hg⟩ := exists_isDomain φ
  obtain ⟨N, hN⟩ : ∃ N : ℤ, g (F.bumpPoint n (n - 2)) - g (F.bumpPoint n (n - 1)) =
    N + (b x).toNat - (b x').toNat :=
      ⟨_ - (b x).toNat + (b x').toNat, by
        rw [sub_add_eq_add_sub, sub_add_cancel, add_sub_cancel_right]⟩
  have h2 := h x x' φ μ g N hμ hg hN
  rw [← (hg _ (fun h => F.bumpPoint_notMem (by omega) (Or.inl h)) m).1 hm] at h2
  exact Int.modEq_iff_dvd.2 ⟨N, by linear_combination h2⟩

variable {R : Type*} [CommRing R] [Nontrivial R]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {w : ∀ x y, Disc F.lower (F.wound (bumpShift n)) J x y → R}
  {φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → R} {Y Z : Type*} [Finite X]
  [Finite Y] [Finite Z] {ζ : Z → Gen F.lower (F.wound (bumpShift n))} {ρ : Y → Gen F.lower F.core}
  {i : X → Z} {A' : (Z →₀ R) →ₗ[R] (Z →₀ R)} {Φ : (Z →₀ R) →ₗ[R] (Y →₀ R)}
  {D : (Y →₀ R) →ₗ[R] (Y →₀ R)} {A B : (X →₀ R) →ₗ[R] (X →₀ R)}

/-- **The stepped pair of the wound family and the image of its leading cycle.** -/
theorem IsTurnFamily.exists_image (hn : 3 ≤ n) (hd : d < n) (hfar : F.HasFarData)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) (hA₀ : IsFrameAngle F i₀ A₀)
    (hc : IsLeastTuple F A₀ c)
    -- the triple of families
    (hH : IsHandleTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) F.μ)
    (hP : IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.wound (bumpShift n))) {F.bumpPoint n 1} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0)
    (hs : 3 ≤ s) (hs' : Even s)
    -- the generators and their degrees
    (hT : IsTurnFamily (fun x => ζ (i x)) σ k b) (hdeg : IsStepDegree (fun x => ζ (i x)) b s deg)
    (hdegM : ∀ x, b x = false → ∀ (v : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n)))
        (torus (range ∘ F.core)) (ζ (i x)).1 (F.woundTheta (bumpShift n)) v) (m : ℤ),
        HasShiftedIndex (F.bumpPoint n 1) ψ 0 → IsTriangleMultiplicity (F.bumpPoint n (n - 2)) ψ m →
          IsTriangleMultiplicity (F.bumpPoint n (n - 1)) ψ m → M v = deg x)
    -- the class of the lens
    (hp₀ : (ζ (i p)).1 = SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (hq₀ : (ζ (i q)).1 = SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (F.returnTuple n c 0 j))
    {φ₀ : Cls F.lower (F.wound (bumpShift n)) (ζ (i p)) (ζ (i q))}
    (hμ₀ : IsMaslovIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ₀ 1)
    (hℓ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) φ₀
      (lensMultiplicity F n (F.s₀ - 2 * Real.pi * F.turnsAt (c F.μ) 0)))
    (hone : (⋃ (ψ : Cls F.lower (F.wound (bumpShift n)) (ζ (i p)) (ζ (i q)))
      (_ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ
        (lensMultiplicity F n (F.s₀ - 2 * Real.pi * F.turnsAt (c F.μ) 0))),
        Orbits F.lower (F.wound (bumpShift n)) J ψ).ncard = 1)
    -- the complexes
    (hf : AreDiscClasses fun x y (t : Disc F.lower (F.wound (bumpShift n)) J x y) => t.1.1)
    (hw : ∀ x y t, IsUnit (w x y t)) (hζ : Bijective ζ) (hρ : Bijective ρ) (hi : Injective i)
    (hX : ∀ z, z ∈ range i ↔ Nonempty (Cls F.lower (F.wound (bumpShift n)) (ζ (i p)) (ζ z)))
    (hA' : ∀ z z', A' (single z 1) z' =
      weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 1) (ζ z) (ζ z') 0)
    (hA : ∀ x x', A (single x 1) x' = A' (single (i x) 1) (i x'))
    (hB : ∀ x x', B (single x 1) x' =
      weightCount (fun _ _ t => t.1.1) w (F.bumpPoint n 0) (ζ (i x)) (ζ (i x')) 0)
    (hsq : ∀ v, A (A v) = 0) (hsq' : ∀ v, B (B v) = 0) (hex : ∀ v, B v = 0 → ∃ b, B b = v)
    -- the triangles
    (hφ : IsTriangleCount F n φ) (hΦ : ∀ z y, Φ (single z 1) y = φ (ζ z) (ρ y))
    (hcomm : ∀ v, Φ (A' v) = D (Φ v)) (hD : ∀ y y', D (single y 1) y' ≠ 0 →
      M (ρ y').1 = M (ρ y).1 - 1) {v₀ : Y}
    (hv₀ : (ρ v₀).1 = SymmetricProductSpace.mk fun j => F.core j (c j))
    (hlow : D (single v₀ 1) = 0 → (∀ b, D b ≠ single v₀ 1) → ∀ (v : Y →₀ R) (e : ℤ),
      e < M (ρ v₀).1 → e ≡ M (ρ v₀).1 [ZMOD s] → D v = 0 → (∀ y, v y ≠ 0 → M (ρ y).1 = e ∧
        Nonempty (Cls F.lower F.core (ρ v₀) (ρ y))) → ∃ b, D b = v) :
    IsStepped A B deg s p q ∧ D (single v₀ 1) = 0 ∧
      ∃ η : Rˣ, ∀ x, A x = 0 → IsLed deg s p x →
        ∃ b, Φ (x.mapDomain i) = single v₀ (η : R) + D b := by
  obtain ⟨hS, ha, hb, hcc, hab, hac, -⟩ := id hH.isPointed
  have hcross := hc.isCrossingTuple
  have hjoin := fun x => (hX (i x)).1 (mem_range_self x)
  have hp : k p = 0 ∧ b p = false := (hT.eq_of_apply_eq hcross (k' := 0) (b' := false) (by omega)
    hp₀).2
  have hq : k q = 0 ∧ b q = true := (hT.eq_of_apply_eq hcross (k' := 0) (b' := true) (by omega)
    hq₀).2
  -- the stepped pair
  have hpos : ∀ x ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), 0 ≤
      lensMultiplicity F n (F.s₀ - 2 * Real.pi * F.turnsAt (c F.μ) 0) x := fun x _ =>
    Int.natCast_nonneg _
  obtain ⟨e, he⟩ := id hcross
  have hv : F.turnsAt (c F.μ) 0 ∈ Ioo (0 : ℝ) 1 := by
    have := F.turnsAt_mem (he F.μ) 0
    simpa using this
  have h0 := lensMultiplicity_bumpPoint (F := F) hv (m := 0) (n := n) (by omega)
  have h1 := lensMultiplicity_bumpPoint (F := F) hv (m := 1) (n := n) (by omega)
  have hst : IsStepped A B deg s p q := hT.isStepped (w := w) hn hdeg hf (by omega) hs'
    (fun x x' => by rw [hA, hA']) hB hsq hex hp hq (by
      rw [hB]
      exact hT.isUnit_weightCount hn hdeg hp hq hμ₀ hℓ hpos h0 h1 (by omega) hH hP hne hf hone
        (hw _ _))
    (hT.degree_of_lens hn hdeg hp hq hμ₀ hℓ hpos h0 h1)
  -- the map on the chains of the class
  have hη := hφ.isUnit c hcross 0 (by omega) _ _ hp₀ hv₀
  have hΦi : ∀ x y, (Φ ∘ₗ lmapDomain R R i) (single x 1) y = φ (ζ (i x)) (ρ y) := fun x y => by
    rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, hΦ]
  have hkill : ∀ x ∈ {x | b x = true}, (Φ ∘ₗ lmapDomain R R i) (single x 1) = 0 := fun x hx =>
    Finsupp.ext fun y => by
      rw [hΦi]
      exact hφ.eq_zero_of_returnTuple hn (hT.isCrossingTuple x) (hT.lt x) (by
        rw [hT.apply_eq x, show b x = true from hx]
        rfl)
  have hclass : ∀ {z z'}, A' (single z 1) z' ≠ 0 → (z ∈ range i ↔ z' ∈ range i) :=
    fun {z z'} h => by
      rw [hA'] at h
      obtain ⟨t, -⟩ := DiscLevels.nonempty_of_weightCount_ne_zero h
      rw [hX, hX]
      refine ⟨fun ⟨φ⟩ => ⟨juxtapose φ t.1.1⟩, fun ⟨φ⟩ => ?_⟩
      obtain ⟨ψ, -⟩ := exists_reversed_class ha.isCurveFamily hb.isCurveFamily hab.crosses
        (ζ z).2 (ζ z').2 t.1.1
      exact ⟨juxtapose φ ψ⟩
  have hlin : ∀ v, (A v).mapDomain i = A' (v.mapDomain i) := mapDomain_apply_of_closed hi hA
    fun x z hz => by_contra fun h => hz ((hclass h).1 (mem_range_self x))
  have hdegΦ : ∀ x y, (Φ ∘ₗ lmapDomain R R i) (single x 1) y ≠ 0 → M (ρ y).1 = deg x :=
    fun x y h => by
      have hb : b x = false := by
        by_contra hb
        exact h (by rw [hkill x (by simpa using hb), Finsupp.zero_apply])
      rw [hΦi] at h
      obtain ⟨ψ, m, h1, h2, h3, h4⟩ := hφ.exists_multiplicity hn (hT.isCrossingTuple x)
        (Nat.lt_of_succ_lt (hT.lt x)) (by rw [hT.apply_eq x, hb]; rfl) h
      exact hdegM x hb _ ψ m ⟨0, 0, h1, h2, rfl⟩ h3 h4
  have hΦp : (Φ ∘ₗ lmapDomain R R i) (single p 1) = single v₀ (hη.unit : R) :=
    Finsupp.ext fun y => by
      rw [hΦi, IsUnit.unit_spec]
      rcases eq_or_ne y v₀ with rfl | hy
      · rw [single_eq_same]
      · rw [single_eq_of_ne hy]
        exact by_contra fun h => hy (hρ.injective (Subtype.ext
          ((hφ.eq_of_zero hn hA₀ hc hp₀ h).trans hv₀.symm)))
  have hΦA : ∀ v, (Φ ∘ₗ lmapDomain R R i) (A v) = D ((Φ ∘ₗ lmapDomain R R i) v) := fun v =>
    (congrArg Φ (hlin v)).trans (hcomm _)
  -- the first generator leads to the returning longitude only, so the least one is a cycle
  have hDv : D (single v₀ 1) = 0 := by
    have h : D (single v₀ (hη.unit : R)) = 0 := by
      rw [← hΦp, ← hΦA]
      refine Finsupp.ext fun y => apply_eq_zero fun x hx => ?_
      have hd := hst.degree_first hx
      rw [hA, hA'] at hx
      rcases hT.degree_of_weightCount_ne_zero hn hdeg hf hx with h | ⟨-, -, h⟩
      · omega
      · rw [hkill x h, Finsupp.zero_apply]
    rw [← mul_one (hη.unit : R), ← smul_eq_mul, ← smul_single, map_smul] at h
    exact (hη.unit.isUnit.smul_eq_zero).1 h
  refine ⟨hst, hDv, hη.unit, fun x hx hxp => ?_⟩
  refine hst.exists_apply_eq (Φ := Φ ∘ₗ lmapDomain R R i) (deg' := fun y => M (ρ y).1)
    (T := {x | b x = true}) (by omega) hsq' hx hxp hΦA hdegΦ hΦp hDv hD hkill hq.2
    (fun y z h h0 => ?_) (fun t ht => ?_) fun h v e he hes hv hve => ?_
  · rw [hA, hA'] at h0
    rcases hT.degree_of_weightCount_ne_zero hn hdeg hf h0 with h1 | ⟨-, h2, h3⟩
    · exact h1
    · rcases h with h | h
      exacts [absurd (h2.symm.trans h) (by simp), absurd h3 h]
  · -- the first generator as a boundary
    obtain ⟨Hb, H, hW⟩ := F.isWindingData
    obtain ⟨L, hL⟩ := exists_bandLifts hW
    choose τ hτ hτρ using fun y => show ∃ τ, IsCrossingTuple (range ∘ F.lower) F.core τ ∧
      (ρ y).1 = SymmetricProductSpace.mk fun j => F.core j (τ j) from
        ⟨torusParam F.core (ρ y).1, mk_mem_torus_iff.1 (by
          rw [mk_torusParam (ρ y).2.2]
          exact (ρ y).2.1), (mk_torusParam (ρ y).2.2).symm⟩
    have hk := fun y => (Nat.succ_le_of_lt (hA₀.levelTurns_lt hL hc (hτ y)).1).trans_lt hd
    choose f hfz using fun y => show ∃ z, (ζ z).1 = SymmetricProductSpace.mk fun j =>
      F.wound (bumpShift n) j (F.fallTuple n (τ y) (levelTurns F Hb c (τ y)) j) from by
        obtain ⟨z, hz⟩ := hζ.surjective
          ⟨_, mk_turns_mem (hτ y) (Nat.lt_of_succ_lt (hk y)) (Or.inl rfl)⟩
        exact ⟨z, congrArg Subtype.val hz⟩
    have hmk := (isClosedEmbedding_mk_curves
      (F.isCurveFamily_wound (isShift_bumpShift n))).injective
    have hcore := (isClosedEmbedding_mk_curves F.isCurveFamily_core).injective
    have hτv : τ v₀ = c := hcore ((hτρ v₀).symm.trans hv₀)
    have hfp : f v₀ = i p := hζ.injective (Subtype.ext (by
      rw [hfz, hp₀, hτv, (hA₀.levelTurns_eq_zero_iff hL hc hcross).2 rfl]))
    have hfi : Injective f := fun y y' h => hρ.injective (Subtype.ext (by
      have := hmk ((hfz y).symm.trans ((congrArg (fun z => (ζ z).1) h).trans (hfz y')))
      rw [hτρ, hτρ, (F.fallTuple_inj (hτ y) (hτ y') (Nat.lt_of_succ_lt (hk y))
        (Nat.lt_of_succ_lt (hk y')) this).1]))
    obtain ⟨t', ht', htA⟩ := exists_forall_notMem_eq (T := {z | ∃ σ k,
        IsCrossingTuple (range ∘ F.lower) F.core σ ∧ k + 1 < n ∧ (ζ z).1 =
          SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j)})
      (η := hη.unit) hfi hcomm
      (fun z ⟨σ', k', h1, h2, h3⟩ => Finsupp.ext fun y => by
        rw [hΦ]
        exact hφ.eq_zero_of_returnTuple hn h1 h2 h3)
      (fun y z hz h0 => by
        rw [hA'] at h0
        obtain ⟨t, -⟩ := DiscLevels.nonempty_of_weightCount_ne_zero h0
        have φ : WhitneyClass _ _ (ζ (f y)).1 (ζ z).1 := t.1.1
        rw [hfz] at φ
        obtain ⟨σ', hσ', τ', hτ', hz'⟩ := hA₀.exists_levelTurns_of_whitneyClass hL hc (hτ y)
          hd.le (Or.inl rfl) (ζ z).2 φ
        have hk' := (Nat.succ_le_of_lt (hA₀.levelTurns_lt hL hc hσ').1).trans_lt hd
        rcases hτ' with rfl | rfl
        · obtain ⟨y', hy'⟩ := hρ.surjective ⟨_, mk_mem_torus_iff.2 hσ', mk_mem_torus _ _⟩
          refine ⟨y', hζ.injective (Subtype.ext ?_)⟩
          rw [hfz, ← hz', hcore ((hτρ y').symm.trans (congrArg Subtype.val hy'))]
        · exact absurd ⟨σ', _, hσ', hk', hz'.symm⟩ hz)
      (hφ.bijective hn hfar hadm hρ.injective (f := ζ ∘ f)
        (fun y => ⟨τ y, hτ y, _, hk y, hfz y, hτρ y⟩) fun y y' => by
          rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, hΦ]
          rfl)
      (by
        rw [hfp, ← hΦp, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]) ht
    refine ⟨t'.comapDomain i hi.injOn, fun x hx => ?_, fun x hx => ?_⟩
    · rw [comapDomain_apply]
      refine ht' _ fun ⟨y, hy⟩ => ?_
      have := (hT.eq_of_apply_eq (hτ y) (b' := false) (Nat.lt_of_succ_lt (hk y)) (x := x)
        ((congrArg (fun z => (ζ z).1) hy).symm.trans (hfz y))).2.2
      exact absurd (this.symm.trans hx) (by simp)
    · have h1 : A (t'.comapDomain i hi.injOn) x = A' t' (i x) := by
        rw [← mapDomain_apply hi (A _) x]
        refine (DFunLike.congr_fun (hlin (t'.comapDomain i hi.injOn)) (i x)).trans
          (apply_congr (T := A') (T' := A') fun z => ?_)
        by_cases hz : z ∈ range i
        · obtain ⟨x', rfl⟩ := hz
          rw [mapDomain_apply hi, comapDomain_apply]
        · rw [by_contra fun h => hz ((hclass h).2 (mem_range_self x)), mul_zero, mul_zero]
      rw [h1, htA (i x) ?_, hfp, single_apply_left hi]
      rintro ⟨σ', k', h2, h3, h4⟩
      exact hx (hT.eq_of_apply_eq h2 (b' := true) (by omega) h4).2.2
  · have hMv : M (ρ v₀).1 = deg p := hdegΦ p v₀ (by
      rw [hΦp, single_eq_same]
      exact hη.unit.ne_zero)
    rw [← hMv] at he hes
    refine hlow hDv h v e he hes hv fun y hy => ⟨(hve y hy).1, ?_⟩
    obtain ⟨-, x', hx'⟩ := hve y hy
    rw [hΦi] at hx'
    obtain ⟨ψ, -⟩ := hφ.exists_class _ _ hx'
    obtain ⟨ψ₀, -⟩ := hφ.exists_class _ _ hη.ne_zero
    obtain ⟨χ⟩ := hjoin x'
    exact hH.nonempty_whitneyClass ψ₀ (spliceFirst χ ψ)

end RefinedNotions

end
