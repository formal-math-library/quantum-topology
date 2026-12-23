import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts
import Canon.Lemmas.MainEquivalence.MovingDivisors.AwayPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.CellSystems
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DensePart
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedFunctions
import Canon.Lemmas.MainEquivalence.MovingDivisors.TriplePoints
import Canon.Lemmas.MainEquivalence.Push.PushFromParts
import Canon.Lemmas.MainEquivalence.Reducible.UniversalScaling

/-!
# Reductions with a push, from functions of the position

Let `F` be a bundle for a Borel subgroup `P`, and `E` a bundle for the group that is induced from
`F` where a section `s` of a line is invertible. The position of a frame of `E` against a frame of
`F` is then a point of the group. Let its representative functions, times powers of `s`, extend over
the zeros of `s`, and let the first rows of the extended matrices have no common zeros. Then near
each triple of frames the positions are products `b λ (s) h`, with `b` in `P` and `h` in the group.
So `E` comes from a bundle for `P` with the push `F` along `s`.

## Main results

* `MainEquivalence.IsCellSystem.exists_factors`
* `MainEquivalence.IsCellSystem.exists_pushMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Regular

variable {k : Type u} [Field k] [IsAlgClosed k] {X P G : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj G]
  {A₀ S A : CommAlgCat.{u} k} {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))}
  {s : SectionOfLine ℓ} {m : ℕ} (hs : s.HasDegree m)

include hs

/-- The section is regular on flat families of triples. -/
theorem SectionOfLine.HasDegree.mem_nonZeroDivisors {R : CommAlgCat.{u} k}
    {i : (algSpec (.of k)).obj (op R) ⟶ (tripleFrames F ℓ g f E).tot} [Flat i.left] {a : R}
    (ha : lineFunction a = i ≫ tripleLine F ℓ g f E ≫ s.toFun) : a ∈ nonZeroDivisors R := by
  refine mem_nonZeroDivisors_iff_right.2 fun r hr => ?_
  have := (tripleFrames F ℓ g f E).flat
  have : IsAffine (lineMonoid k).left := inferInstanceAs (IsAffine (Spec _))
  have : Flat (i ≫ (tripleFrames F ℓ g f E).proj).left :=
    inferInstanceAs (Flat (i.left ≫ (tripleFrames F ℓ g f E).proj.left))
  have h : lineFunction r = lineFunction 0 :=
    hs.hom_ext f (q := i ≫ (tripleFrames F ℓ g f E).proj) fun {V} z x h => by
      obtain ⟨u, hu⟩ := exists_triple_units (s := s) (t := z ≫ i) (a := x)
        (h.symm.trans (Category.assoc _ _ _).symm)
      have hz : z ≫ lineFunction a = u ≫ lineUnitsInclusion k := by
        rw [ha, ← hu, Category.assoc]
      refine eq_of_mul_lineUnitsInclusion u ?_
      rw [← hz, ← MonObj.comp_mul, ← MonObj.comp_mul, ← lineFunction_mul, ← lineFunction_mul, hr,
        zero_mul]
  have h' := congrArg (lineMonoidEquiv (k := k) (A := R)) h
  rwa [lineMonoidEquiv_lineFunction, lineMonoidEquiv_lineFunction] at h'

end Regular

section Borel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A₀ S A : CommAlgCat.{u} k}
  {F : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
  {s : SectionOfLine ℓ}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op)
    (E.pullback (s.partMap f)) (inducedAlong P.borelInclusion F)}

omit [IsSmoothProjectiveCurve X.hom] in
/-- The values of functions of the position on the part where the section is invertible. -/
theorem IsPositionFunction.algebraMap_eq {R : CommAlgCat.{u} k}
    {i : (algSpec (.of k)).obj (op R) ⟶ (tripleFrames F ℓ g f E).tot} {a : R}
    (ha : lineFunction a = i ≫ tripleLine F ℓ g f E ≫ s.toFun)
    {δ : (algSpec (.of k)).obj (op (.of k (Localization.Away a))) ⟶ hopfGroup k H}
    (hδ : IsFramePosition θ ((awayMap a ≫ i) ≫ tripleFst F ℓ g f E)
      ((awayMap a ≫ i) ≫ tripleSnd F ℓ g f E) δ) {n : ℕ} {c : H}
    {h : (tripleFrames F ℓ g f E).tot ⟶ lineMonoid k}
    (hh : IsPositionFunction θ n (lineMonoidEquiv.symm c) h) :
    algebraMap R (Localization.Away a) (lineMonoidEquiv (i ≫ h)) =
      algebraMap R _ a ^ n * lineMonoidEquiv (δ ≫ lineMonoidEquiv.symm c) := by
  have ha' : awayMap a ≫ lineFunction a = lineFunction (A := .of k (Localization.Away a))
      (algebraMap R _ a) := map_comp_lineFunction _ _
  obtain ⟨u, hu⟩ := exists_comp_eq_lineFunction (A := .of k (Localization.Away a))
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a)
  have h₁ := hh (t := awayMap a ≫ i) (u := u) (by rw [Category.assoc, ← ha, hu, ha']) hδ
  rw [hu, Category.assoc] at h₁
  refine (lineMonoidEquiv_comp (Algebra.algHom k R (Localization.Away a)) (i ≫ h)).symm.trans
    ((congrArg lineMonoidEquiv h₁).trans ((map_mul lineMonoidEquiv _ _).trans
      (congrArg (· * _) ((map_pow lineMonoidEquiv _ _).trans (congrArg (· ^ n) ?_)))))
  exact lineMonoidEquiv_lineFunction (A := .of k (Localization.Away a)) _

variable {r : ℕ} {d : Fin r → ℕ} {C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H} {n : Fin r → ℕ}
  {m : ℕ} (hs : s.HasDegree m)
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
  (w : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hw : w.hom ≫ s.toFun = s'.toFun)
  {c : Contraction P.borelGroup} (hC : IsCellSystem P C n c)

include hs hC

/-- **Near each triple of frames the positions are `b λ (s) h`.** -/
theorem IsCellSystem.exists_factors (hθ : HasPositionFunctions C n θ)
    (h : ∀ x, ¬ IsDegeneratePoint C n θ x) (t : (tripleFrames F ℓ g f E).tot.left) :
    ∃ (R : CommAlgCat.{u} k) (i : (algSpec (.of k)).obj (op R) ⟶ (tripleFrames F ℓ g f E).tot)
      (b : (algSpec (.of k)).obj (op R) ⟶ P.borelGroup)
      (h : (algSpec (.of k)).obj (op R) ⟶ hopfGroup k H), IsOpenImmersion i.left ∧
      t ∈ Set.range i.left ∧ ∀ {V : Over (Spec (CommRingCat.of k))}
        (x : V ⟶ (algSpec (.of k)).obj (op R)) (u : V ⟶ lineUnits k) (δ : V ⟶ hopfGroup k H),
        x ≫ i ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k →
        IsFramePosition θ (x ≫ i ≫ tripleFst F ℓ g f E) (x ≫ i ≫ tripleSnd F ℓ g f E) δ →
        δ = (x ≫ b ≫ P.borelInclusion) * (u ≫ c.cocharacter ≫ P.borelInclusion) * (x ≫ h) := by
  let T := tripleFrames F ℓ g f E
  have := s.mono_partMap f
  obtain ⟨R, i, hi, p, rfl⟩ := exists_algSpec_openImmersion T.tot t
  obtain ⟨a, ha⟩ := lineFunction_surjective (i ≫ tripleLine F ℓ g f E ≫ s.toFun)
  have has := hs.mem_nonZeroDivisors ha
  have ha' : awayMap a ≫ lineFunction a = lineFunction (A := .of k (Localization.Away a))
      (algebraMap R _ a) := map_comp_lineFunction _ _
  obtain ⟨u₀, hu₀⟩ := exists_comp_eq_lineFunction (A := .of k (Localization.Away a))
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a)
  have hu₁ : (awayMap a ≫ i) ≫ tripleLine F ℓ g f E ≫ s.toFun = u₀ ≫ lineUnitsInclusion k := by
    rw [Category.assoc, ← ha, hu₀, ha']
  obtain ⟨a₀, ha₀⟩ := exists_triple_part hu₁
  obtain ⟨δ, hδ⟩ := exists_triple_position θ ha₀
  choose φ hφ using hθ
  have hf' (j) : Ideal.span (Set.range fun q => lineMonoidEquiv (i ≫ φ j 0 q)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hM'⟩ := Ideal.exists_le_maximal _ hne
    let z : ((algSpec (.of k)).obj (op R)).left := (⟨M, hM.isPrime⟩ : PrimeSpectrum R)
    refine h _ ⟨j, i.left z, fun q h₁ hh₁ hz => ?_, rfl⟩
    have e : lineMonoidEquiv (i ≫ h₁) = lineMonoidEquiv (i ≫ φ j 0 q) :=
      IsLocalization.injective (Localization.Away a) (Submonoid.powers_le.2 has)
        ((IsPositionFunction.algebraMap_eq ha hδ hh₁).trans
          (IsPositionFunction.algebraMap_eq ha hδ (hφ j 0 q)).symm)
    refine (mem_basicOpen_lineFunction (lineMonoidEquiv (i ≫ h₁)) z).1 ?_
      (e ▸ hM' (Ideal.subset_span ⟨q, rfl⟩))
    have e' : lineFunction (lineMonoidEquiv (i ≫ h₁)) = i ≫ h₁ :=
      lineMonoidEquiv.injective (lineMonoidEquiv_lineFunction _)
    rw [e', coordinateOfMap_comp]
    exact (congrArg (z ∈ ·) (Scheme.preimage_basicOpen i.left (coordinateOfMap h₁))).mp hz
  obtain ⟨a', hp, b, h', H⟩ := hC.exists_frames has δ (fun j p q => lineMonoidEquiv (i ≫ φ j p q))
    (fun j p q => IsPositionFunction.algebraMap_eq ha hδ (hφ j p q)) hf' p
  refine ⟨.of k (Localization.Away a'), awayMap a' ≫ i, b, h', ?_, ?_, fun {V} x u δ' h₁ h₂ => ?_⟩
  · have := isOpenImmersion_awayMap a'
    exact inferInstanceAs (IsOpenImmersion ((awayMap a').left ≫ i.left))
  · obtain ⟨p', hp'⟩ := mem_range_awayMap hp
    exact ⟨p', congrArg i.left hp'⟩
  · have h₃ : (x ≫ awayMap a') ≫ lineFunction a = u ≫ lineUnitsInclusion k := by
      rw [ha, ← h₁]
      simp only [Category.assoc]
    obtain ⟨y, hy⟩ := exists_comp_awayMap a (x ≫ awayMap a') h₃
    have e {Z : Over (Spec (CommRingCat.of k))} (v : T.tot ⟶ Z) :
        y ≫ (awayMap a ≫ i) ≫ v = x ≫ (awayMap a' ≫ i) ≫ v := by
      rw [Category.assoc, reassoc_of% hy, Category.assoc]
    have h₄ := hδ.comp y
    rw [e, e] at h₄
    rw [h₂.unique h₄]
    exact H x y u hy.symm (by rw [reassoc_of% hy, ← h₃, Category.assoc])

include w hw

/-- **Bundles with a push**: where the entries extend and the first rows have no zeros there is one
for the Borel subgroup. -/
theorem IsCellSystem.exists_pushMap (hθ : HasPositionFunctions C n θ)
    (h : ∀ x, ¬ IsDegeneratePoint C n θ x) :
    ∃ (Q : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A)))
      (m : MapOver (𝟙 _) (inducedAlong P.borelInclusion Q) E)
      (p : PushMap c s' Q (X ◁ (algSpec (.of k)).map (g ≫ f).op) F),
        p.IsInducedFrom P.borelInclusion m θ := by
  have := s.mono_partMap f
  let T := tripleFrames F ℓ g f E
  have := T.flat
  have := T.surjective
  have := T.locallyOfFinitePresentation
  have : IsClosedImmersion P.borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  choose R i b h' hi ht H using hC.exists_factors hs hθ h
  have hl (t) : (i t ≫ tripleLine F ℓ g f E) ≫ ℓ.proj =
      (i t ≫ T.proj) ≫ X ◁ (algSpec (.of k)).map f.op := by
    rw [Category.assoc, Category.assoc, tripleLine_proj]
  refine exists_pushMap_of_parts P.borelInclusion (s := s')
    (fun l u h => SectionOfLine.exists_partMap_eq w hw h)
    (hs.of_mapOver w hw).hasRegularEquations θ (fun t => i t ≫ T.proj) (fun t => ?_) (fun t => ?_)
    ?_ (fun t => lift (i t ≫ tripleFst F ℓ g f E) (h' t)⁻¹ ≫ E.act) (fun t => ?_)
    (fun t => lift (i t ≫ tripleSnd F ℓ g f E) (b t) ≫ F.act) (fun t => ?_)
    (fun t => w.isPullback.lift _ _ (hl t)) (fun t => w.isPullback.lift_snd _ _ _)
    fun t V a u z h₁ h₂ => ?_
  · have := hi t
    exact inferInstanceAs (Flat ((i t).left ≫ T.proj.left))
  · have := hi t
    exact inferInstanceAs (LocallyOfFinitePresentation ((i t).left ≫ T.proj.left))
  · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_
    obtain ⟨t, rfl⟩ := T.proj.left.surjective y
    obtain ⟨p, hp⟩ := ht t
    exact ⟨t, p, congrArg T.proj.left hp⟩
  · rw [Category.assoc, E.lift_act_proj, Category.assoc, tripleFst_proj]
  · rw [Category.assoc, F.lift_act_proj, Category.assoc, tripleSnd_proj, Category.assoc]
  · have h₃ : (a ≫ i t) ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k := by
      rw [← h₁, ← hw, w.isPullback.lift_fst_assoc]
      simp only [Category.assoc]
    obtain ⟨a₀, ha₀⟩ := exists_triple_part h₃
    obtain ⟨δ, hδ⟩ := exists_triple_position θ ha₀
    rw [Category.assoc, Category.assoc] at hδ
    have e := H t a u δ ((Category.assoc _ _ _).symm.trans h₃) hδ
    have h₄ := hδ.act (a ≫ (h' t)⁻¹) (a ≫ b t)
    have e' : ((a ≫ b t) ≫ P.borelInclusion)⁻¹ * δ * (a ≫ (h' t)⁻¹) =
        u ≫ c.cocharacter ≫ P.borelInclusion := by
      rw [e, GrpObj.comp_inv, Category.assoc]
      group
    rw [e'] at h₄
    have h₅ := h₄.comp_hom (z := z) (h₂.trans (by rw [comp_lift_assoc]))
    rw [lift_act_toInducedAlong, comp_lift_assoc, h₅, Category.assoc u]

end Borel

end MainEquivalence
