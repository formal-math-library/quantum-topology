import Canon.Lemmas.CategoryTheory.StableSystem.MapSystems
import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.Realisations.PartModules

/-!
# The Satake category does not depend on the matrix realisation

The objects of the Satake category of a matrix realisation at a level are those of a part of it at
this level, lifted to its ambient. The lifts commute with the inclusions of the levels, and each
object of the Satake category of the part comes from modules with lifts, from some level on. So the
two categories are equivalent. As two realisations are parts of one, the Satake category is the same
for all of them.

## Main definitions

* `SatakeTheory.partLift`: the lifts.

## Main results

* `SatakeTheory.exists_equivalence_part`: a realisation and a part.
* `SatakeTheory.exists_equivalence_satakeCategory`: **any two realisations**.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake LanglandsStatement LanglandsStatement.MatrixRealisation
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

section Levels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The inclusion of the levels takes the points of the loops of a level to those of the next. -/
theorem preimage_levelOpen_le {ρ τ : MatrixRealisation k H} {N : ℕ}
    (h : ∀ g : LoopGroup k H k, τ.IsBounded N g → ρ.IsBounded N g) :
    (ρ.ambientInclusion N k).left ⁻¹ᵁ levelOpen ρ τ (N + 1) ≤ levelOpen ρ τ N := by
  intro x hx (hx' : x ∈ closure (ρ.loopClosedPoint N '' {g | τ.IsBounded N g}))
  refine hx (closure_mono ?_ (image_closure_subset_closure_image
    (ρ.ambientInclusion N k).left.continuous ⟨x, hx', rfl⟩))
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact ⟨g, hg.mono N.le_succ, (ρ.ambientInclusion_loopClosedPoint N (h g hg)).symm⟩

/-- The inclusion of a level in the next. -/
abbrev inclusionHom (ρ : MatrixRealisation k H) (N : ℕ) :
    ambientVariety ρ N ⟶ ambientVariety ρ (N + 1) :=
  ObjectProperty.homMk (ρ.ambientInclusion N k)

variable [CharZero k] {τ : MatrixRealisation k H} {m n : ℕ} {ε : Fin m ⊕ Fin n ≃ Fin τ.count}
  (h₁ : τ.Generates (ε ∘ Sum.inl)) (N : ℕ)

/-- The lifts to the ambient of a realisation of modules on that of a part: the part of the inverse
image supported on the points of the loops of the level. -/
abbrev partLift [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    SheafOfModules.{u} (differentialOperatorSheaf ((part h₁).latticeAmbient N k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (τ.latticeAmbient N k)) :=
  supportedLift (partHom h₁ N) (levelOpen τ τ N)

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} (h₂ : τ.Generates (ε ∘ Sum.inr))
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- The direct image in the next level of an object of the Satake category of the part supported on
the points of the loops of the level is one for the next level. -/
theorem isPartModule_pushforward
    {M : SheafOfModules.{u} (differentialOperatorSheaf ((part h₁).latticeAmbient N k))}
    (hM : IsPartModule P (part h₁) τ N M) : IsPartModule P (part h₁) τ (N + 1)
      ((pushforwardDModule ((part h₁).ambientInclusion N k)).obj M) := by
  have := (part h₁).isClosedImmersion_ambientInclusion N k
  exact ⟨isSatakeModule_pushforward (part h₁) hG hM.1, (isZeroOn_pushforwardDModule_iff _ M).2
    fun V hV => hM.2 V (hV.trans (preimage_levelOpen_le fun g hg j => hg _))⟩

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include h₂

/-- **The lifts of modules commute with the direct images** along the inclusions of the levels. -/
theorem nonempty_partLift_pushforward_iso :
    Nonempty ((IsPartModule P (part h₁) τ N).ι ⋙ partLift h₁ N ⋙
        pushforwardDModule (τ.ambientInclusion N k) ≅
      (IsPartModule P (part h₁) τ N).ι ⋙ pushforwardDModule ((part h₁).ambientInclusion N k) ⋙
        partLift h₁ (N + 1)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{w} (k := k))
  have : IsClosedImmersion (toSchemeHom (inclusionHom τ N)) :=
    τ.isClosedImmersion_ambientInclusion N k
  have : IsClosedImmersion (toSchemeHom (inclusionHom (part h₁) N)) :=
    (part h₁).isClosedImmersion_ambientInclusion N k
  exact (exchangesModules P I h₁ h₂ N hG).nonempty_lift_pushforward_iso (a := inclusionHom τ N)
    (b := inclusionHom (part h₁) N) (exchangesModules P I h₁ h₂ (N + 1) hG)
    (ObjectProperty.hom_ext _ (ambientInclusion_partProjection h₁ N k))
    (preimage_levelOpen_le fun g hg => hg) fun M hM => isPartModule_pushforward h₁ N hG hM

end Levels

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}

/-- From some level on the members of an object of the Satake category are supported on the Schubert
varieties of the same finitely many cocharacters. -/
theorem exists_finset_eventually_isZeroOn {ρ : MatrixRealisation k H}
    {A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)}
    (hA : ρ.IsSatakeSystem P A) :
    ∃ (S : Finset (X →+ ℤ)) (m : ℕ), ∀ n, m ≤ n → ∀ V : (ρ.latticeAmbient n k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient n k).left) (⋃ l ∈ S, ρ.schubertVariety P n l) →
        IsZeroOn (StableSystem.obj A n) V := by
  obtain ⟨m, hm⟩ := hA
  let a := max m (StableSystem.start A)
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hm a (le_max_left _ _)
  refine ⟨S, a, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact hS
  | succ n hn ih =>
    intro V hV
    have := ρ.isClosedImmersion_ambientInclusion n k
    refine IsZeroOn.of_iso (StableSystem.iso A n ((le_max_right _ _).trans hn))
      ((isZeroOn_pushforwardDModule_iff _ _).2 (ih _ (Set.disjoint_left.2 fun x hx hxS => ?_)))
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hxS
    exact Set.disjoint_left.1 hV hx
      (Set.mem_biUnion hl (image_schubertVariety_subset ρ P l ⟨x, hxl, rfl⟩))

variable {τ : MatrixRealisation k H} {m n : ℕ} {ε : Fin m ⊕ Fin n ≃ Fin τ.count}
  (h₁ : τ.Generates (ε ∘ Sum.inl))

/-- The members of an object of the Satake category of a part are from some level on supported on
the points of the loops of the level for the realisation. -/
theorem eventually_isPartModule_eq :
    StableSystemCat.eventually k _ (fun n => IsPartModule P (part h₁) τ n) =
      (part h₁).IsSatakeSystem P := by
  ext A
  refine ⟨fun ⟨m, h⟩ => ⟨m, fun n hn => (h n hn).1⟩, fun hA => ?_⟩
  obtain ⟨S, a, hS⟩ := exists_finset_eventually_isZeroOn hA
  obtain ⟨b, hb⟩ := hA
  choose c hc using fun l : X →+ ℤ => exists_isBounded τ (P.loopPoint l)
  refine ⟨a + b + S.sup c, fun n hn => ⟨hb n (by omega), hS n (by omega) _ ?_⟩⟩
  refine Set.disjoint_iUnion₂_right.2 fun l hl => Set.disjoint_left.2 fun x hx hxl => hx ?_
  refine closure_mono ?_ hxl
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, isBounded_of_mem_arcOrbit ((hc l).mono ((Finset.le_sup hl).trans (by omega))) hg.2, rfl⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG

/-- The closure of the orbit of `m` contains the point `t^l` only for `l ≤ m`. -/
theorem dominanceLE_of_loopClosedPoint_mem {ρ : MatrixRealisation k H} {N : ℕ} {l m : X →+ ℤ}
    (hl : P.IsDominant l) (hm : P.IsDominant m) (hbl : ρ.IsBounded N (P.loopPoint l))
    (hbm : ρ.IsBounded N (P.loopPoint m))
    (h : ρ.loopClosedPoint N (P.loopPoint l) ∈ closure (ρ.schubertCell P N m)) :
    P.DominanceLE l m := by
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hG P hm
    ((ρ.schubertPoints_nonempty_iff P).2 hbm)
  obtain ⟨ν, hν, hxν⟩ :=
    Set.mem_iUnion₂.1 (hcov.subset ((ρ.closure_schubertCell hG P hm).subset h))
  obtain ⟨hνd, hνm⟩ := (hs ν).1 hν
  have hx := ((ρ.schubertCell_inter_closedPoints hG P hl).superset
    ⟨_, ⟨hbl, 1, by simp⟩, rfl⟩).1
  by_contra hlm
  exact Set.disjoint_left.1
    (ρ.disjoint_schubertCell hG P hl hνd fun e => hlm (e.symm ▸ hνm)) hx hxν

section Lift

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (h₂ : τ.Generates (ε ∘ Sum.inr)) {N : ℕ}

include h₂

/-- If the lift of `IC_m` is `IC_l`, then `l ≤ m`. -/
theorem dominanceLE_of_partLift
    {M : SheafOfModules.{u} (differentialOperatorSheaf ((part h₁).latticeAmbient N k))}
    (hM : IsPartModule P (part h₁) τ N M) {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (h : (part h₁).IsIntersectionCohomology P N m M)
    (h' : τ.IsIntersectionCohomology P N l ((partLift h₁ N).obj M)) : P.DominanceLE l m := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{w} (k := k))
  have : (τ.IsSatakeModule P N).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩
  refine dominanceLE_of_loopClosedPoint_mem (ρ := part h₁) hG hl hm (fun j => h'.1 _) h.1 ?_
  have hx := ((τ.schubertCell_inter_closedPoints hG P hl).superset
    ⟨_, ⟨h'.1, 1, by simp⟩, rfl⟩).1
  have hp := h'.2.subset_of_isZeroOn (τ.isLocallyClosed_schubertCell P l)
    (τ.isIrreducible_schubertCell hG P hl h'.1)
    (isClosed_closure.preimage (partProjection h₁ N k).left.continuous)
    ((exchangesModules P I h₁ h₂ N hG).isZeroOn_lift hM h.2.2.1) hx
  rwa [← partHom_loopClosedPoint h₁ N]

end Lift

omit [ConnectedSpace (PrimeSpectrum H)] hG in
/-- An object isomorphic to `IC_m` is `IC_m`. -/
theorem isIntersectionCohomologySystem_of_iso {ρ : MatrixRealisation k H} {m : X →+ ℤ}
    {A B : ρ.SatakeCategory P} (e : A ≅ B) (h : ρ.IsIntersectionCohomologySystem P m A) :
    ρ.IsIntersectionCohomologySystem P m B := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := StableSystemCat.exists_iso_of_iso ((ObjectProperty.ι _).mapIso e)
  exact ⟨a + b, fun n hn =>
    ⟨(ha n (by omega)).1, (ha n (by omega)).2.of_iso (hb n (by omega)).some⟩⟩

variable (P) in
/-- The Satake categories of a realisation and of a part of it are equivalent, `IC_m` going to
`IC_m`. -/
theorem exists_equivalence_part (h₂ : τ.Generates (ε ∘ Sum.inr)) :
    ∃ (E : (part h₁).SatakeCategory P ≌ τ.SatakeCategory P) (_ : E.functor.Additive)
      (_ : E.functor.Linear k), ∀ m A, P.IsDominant m →
        (part h₁).IsIntersectionCohomologySystem P m A →
          τ.IsIntersectionCohomologySystem P m (E.functor.obj A) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun Y => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have hI (n : ℕ) := exchangesModules P I h₁ h₂ n hG
  have (n : ℕ) : Smooth (toSchemeHom (partHom h₁ n)) := (hI n).smooth
  have (n : ℕ) : (partLift h₁ n).Additive := additive_supportedLift _ _
  have (n : ℕ) : (partLift h₁ n).Linear k := linear_supportedLift (partHom h₁ n) _
  have (n : ℕ) := (hI n).full_and_faithful.1
  have (n : ℕ) := (hI n).full_and_faithful.2
  have (n : ℕ) : (τ.IsSatakeModule P n).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩
  have (n : ℕ) : Nonempty (SheafOfModules.{u}
      (differentialOperatorSheaf ((part h₁).latticeAmbient n k))) := ⟨structureModule _⟩
  have h := StableSystemCat.exists_equivalence_eventually (R := k) (fun n => partLift h₁ n)
    (fun n => (nonempty_partLift_pushforward_iso (P := P) h₁ n h₂ hG).some)
    (Q' := fun n => τ.IsSatakeModule P n)
    (fun n M hM => isPartModule_pushforward h₁ n hG hM)
    (fun n M hM => (hI n).lift_mem hM) fun n M hM => (hI n).exists_lift_iso hM
  rw [eventually_isPartModule_eq h₁, show StableSystemCat.eventually k _
    (fun n => τ.IsSatakeModule P n) = τ.IsSatakeSystem P from rfl] at h
  obtain ⟨E, hE, hE', hobj⟩ := h
  refine ⟨E, hE, hE', fun m A hm hA => ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_twoRho P hG hm
  induction d using Nat.strong_induction_on generalizing m A with
  | _ d ih =>
    have := simple_intersectionCohomologySystem hG P (part h₁) hm hA
    have := simple_obj E.functor A
    obtain ⟨l, hl, hl'⟩ :=
      exists_isIntersectionCohomologySystem_of_simple hG P τ (E.functor.obj A)
    have hlm : P.DominanceLE l m := by
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hl'
      obtain ⟨c, hc⟩ := (eventually_isPartModule_eq h₁).ge _ A.property
      exact dominanceLE_of_partLift h₁ hG h₂ (hc (a + b + c) (by omega)) hl hm
        (ha _ (by omega)) (hobj A _ ▸ hb _ (by omega))
    by_cases h : l = m
    · exact h ▸ hl'
    obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hG hlm
    obtain ⟨c, hc⟩ := exists_nat_twoRho P hG hl
    obtain ⟨B, hB⟩ := exists_isIntersectionCohomologySystem hG P (part h₁) hl
    rw [AddMonoidHom.sub_apply] at hn
    have hne : n ≠ 0 := fun h0 => h (sub_eq_zero.1 (hn' h0)).symm
    obtain ⟨e⟩ := (nonempty_iso_intersectionCohomologySystem_iff hG P τ hl hl
      (ih c (by omega) l B hl hB hc) hl').2 rfl
    exact absurd ((nonempty_iso_intersectionCohomologySystem_iff hG P (part h₁) hl hm hB hA).1
      ⟨E.functor.preimageIso e⟩) h

variable (P) in
/-- **The Satake category does not depend on the matrix realisation**: those of two realisations of
a connected reductive group are equivalent, `IC_m` going to `IC_m`. -/
theorem exists_equivalence_satakeCategory (ρ σ : MatrixRealisation k H) :
    ∃ (E : ρ.SatakeCategory P ≌ σ.SatakeCategory P) (_ : E.functor.Additive)
      (_ : E.functor.Linear k), ∀ m A, P.IsDominant m → ρ.IsIntersectionCohomologySystem P m A →
        σ.IsIntersectionCohomologySystem P m (E.functor.obj A) := by
  obtain ⟨τ, _, _, ε, h₁, h₂, rfl, rfl⟩ := exists_parts ρ σ
  obtain ⟨E, _, _, hE⟩ := exists_equivalence_part P h₁ hG h₂
  obtain ⟨F, _, _, hF⟩ := exists_equivalence_part P (ε := (Equiv.sumComm _ _).trans ε) h₂ hG h₁
  refine ⟨E.trans F.symm, inferInstanceAs (E.functor ⋙ F.inverse).Additive,
    inferInstanceAs ((E.functor ⋙ F.inverse).Linear k), fun m A hm hA => ?_⟩
  obtain ⟨B, hB⟩ := exists_isIntersectionCohomologySystem hG P (part h₂) hm
  obtain ⟨e⟩ := (nonempty_iso_intersectionCohomologySystem_iff hG P τ hm hm (hF m B hm hB)
    (hE m A hm hA)).2 rfl
  exact isIntersectionCohomologySystem_of_iso (F.unitIso.app B ≪≫ F.inverse.mapIso e) hB

end SatakeTheory

end
