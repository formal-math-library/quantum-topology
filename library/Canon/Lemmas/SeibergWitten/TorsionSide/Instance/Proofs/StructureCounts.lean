/-
The monopoles of a closed datum, one Euler structure at a time.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Basic
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModelCounts
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Closed
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ClosedFields

/-!
# The monopoles of each Euler structure

A monopole of a closed datum has the Euler structure of its field, which conjugation keeps.  The
monopoles of one structure are finitely many and their signed number is, up to the sign, the
value of the structure.  So a bijection of the structures with a group, here first homology with
its torsion, carries the signed monopoles to the series of the invariants, which is finite below
each level that bounds the level of the classes.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroStructure`: the structure of a zero.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_and_finsum_zeroStructure_eq`: one field.
* `SeibergWitten.TorsionSide.TorusManifold.Data.finite_and_finsum_zeroStructure_eq_of_counts`:
  the values, with `finsum_zeroStructure_eq_of_isInvariant` and
  `finsum_zeroStructure_eq_of_hasStretchedCount`.
* `SeibergWitten.TorsionSide.TorusManifold.Data.mapSeries_zeroStructure_eq`,
  `SeibergWitten.TorsionSide.TorusManifold.Data.isFiniteBelow_of_structure_level`: the series.
-/

universe u

open scoped Manifold ContDiff Quaternion
open Set Manifold Module MeasureTheory AlgebraicTopology SingularHomology GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} [CompactSpace P.carrier] [ConnectedSpace P.carrier]
  {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The Euler structure of a zero is that of its field. -/
def zeroStructure (z : d.Zero) : SmoothEulerStructure (𝓡 3) P.carrier :=
  SmoothEulerStructure.mk (d.zeroField z)
    (isRelativeVectorField_of_contMDiff (d.isEndField_zeroField z).contMDiff
      (d.isEndField_zeroField z).ne_zero)

omit [ConnectedSpace P.carrier] in
/-- The structure of the zero of a solution is the structure of its field. -/
theorem zeroStructure_mk (p : EndSolution d.isFrame d.endField d.form d.reference) :
    d.zeroStructure (Quot.mk _ p) = SmoothEulerStructure.mk p.1.1
      (isRelativeVectorField_of_contMDiff p.2.1.contMDiff p.2.1.ne_zero) := by
  obtain ⟨g, hg, hg1, hgc, -⟩ :=
    (endZero_mk_eq_iff (Quot.out (Quot.mk _ p : d.Zero)) p).1 (Quot.out_eq _)
  exact Eq.symm (Quotient.sound (homologous_of_conjugation d.isFrame
    (d.isEndField_zeroField _).contMDiff (d.isEndField_zeroField _).ne_zero p.2.1.contMDiff
    p.2.1.ne_zero hg.continuous hg1 hgc))

omit [ConnectedSpace P.carrier] in
/-- **The monopoles of one structure** are finitely many, and their signed number is the sign
times the count of a field of the structure. -/
theorem finite_and_finsum_zeroStructure_eq {v : P.Field}
    (hv : IsEndField d.isFrame d.endField v) {N : ℤ}
    (hN : IsMonopoleCount d.isFrame v (d.form v) N) {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c) :
    let A := {z | d.zeroStructure z = SmoothEulerStructure.mk v
      (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero)}
    A.Finite ∧ ∑ᶠ z ∈ A, sgn z = ε * N := by
  intro A
  have h := finite_and_finsum_eq_sum_monopoleCount (A := A) d.form_conjugate
    d.contMDiff_form_frame d.contMDiff_reference (fun _ : Unit => v) (fun _ => hv)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun p => ?_) hsgn (fun _ => hN)
  · simpa using h
  · show d.zeroStructure (Quot.mk _ p) = _ ↔ _
    rw [zeroStructure_mk]
    exact ⟨fun h => ⟨(), Quotient.exact h⟩, fun ⟨_, h⟩ => Quotient.sound h⟩

omit [ConnectedSpace P.carrier] in
/-- A field with a non-zero count carries a monopole of its structure. -/
theorem exists_zeroStructure_eq_of_count_ne_zero {v : P.Field}
    (hv : IsEndField d.isFrame d.endField v) {N : ℤ}
    (hN : IsMonopoleCount d.isFrame v (d.form v) N) (hN0 : N ≠ 0) :
    ∃ z, d.zeroStructure z = SmoothEulerStructure.mk v
      (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero) := by
  obtain ⟨hv', ⟨R, hR, hRu⟩, hsum⟩ := hN
  obtain ⟨r, hr⟩ : R.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 => hN0 (by
    rw [hsum R hR hRu, h0, Finset.sum_empty])
  obtain ⟨f, -, hf, heq, -, -⟩ := exists_smooth_gaugeEquivalent finrank_euclideanSpace_fin hv'
    (d.contMDiff_form_frame v) (hR r hr)
  exact ⟨_, d.zeroStructure_mk
    ⟨(v, f), hv, isEndMonopole_of_compactSpace hf d.contMDiff_reference heq⟩⟩

section Manifold

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M}
  {Ψ : SmoothEulerStructure (𝓡∂ 3) M ≃ SmoothEulerStructure (𝓡 3) P.carrier}
  (hΨ : ∀ u (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
    Ψ (SmoothEulerStructure.mk u hu) = SmoothEulerStructure.mk _
      (SmoothEulerStructure.IsRelativeVectorField.pullback_diffeomorph (F := Φ) hu))

include hΨ in
omit [CompactSpace P.carrier] [ConnectedSpace P.carrier] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A field of the piece carried to the manifold has the structure carried back. -/
theorem exists_field_of_structure (hP : P.numEnds = 0) (S : SmoothEulerStructure (𝓡∂ 3) M) :
    ∃ (v : P.Field) (hv : IsEndField d.isFrame d.endField v)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      (∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (v x) = u (Φ x)) ∧ SmoothEulerStructure.mk u hu = S ∧
      SmoothEulerStructure.mk v (isRelativeVectorField_of_contMDiff hv.contMDiff hv.ne_zero) =
        Ψ S := by
  have := P.compactSpace_of_numEnds_eq_zero hP
  obtain ⟨v, hv, hvf, hS⟩ := d.exists_isEndField_mk_eq hP (Ψ S)
  let w : (x : M) → TangentSpace (𝓡∂ 3) x :=
    pushFrame Φ (fun _ : Fin 1 => v) 0
  have hvw : ∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (v x) = w (Φ x) := fun x =>
    (pushFrame_apply Φ (fun _ : Fin 1 => v) 0 x).symm
  have hF : ∀ x i, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (d.frame i x) =
      pushFrame Φ d.frame i (Φ x) :=
    fun x i => (pushFrame_apply Φ d.frame i x).symm
  obtain ⟨hws, hw0⟩ :=
    (contMDiff_ne_zero_iff_of_diffeomorph hF hvw).1 ⟨hvf.contMDiff, hvf.ne_zero⟩
  have hw : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) w :=
    ⟨hws.continuous, hw0, fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩
  refine ⟨v, hvf, w, hw, hvw, Ψ.injective ?_, hS⟩
  rw [hΨ w hw, ← hS]
  refine congrArg (Quotient.mk _) (Subtype.ext (funext fun x => ?_))
  have h : (v (Φ.symm (Φ x)) : EuclideanSpace ℝ (Fin 3)) = v x :=
    congrArg (fun z => (v z : EuclideanSpace ℝ (Fin 3))) (Φ.symm_apply_apply x)
  exact (field_symm_of_diffeomorph hF hvw (Φ x)).trans h

include hΨ in
/-- **The monopoles of a structure against any reading of the counts.**  If `SW` has the value of
every count of a datum in the chamber, the monopoles of a structure are finitely many, their
signed number is `ε` times its value, and a structure of non-zero value has a monopole. -/
theorem finite_and_finsum_zeroStructure_eq_of_counts (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) {t : integralH1 P.carrier}
    (ht : bettiNumber 1 M = 1 → 0 < b.constr ℤ d.periods (P.classMap t))
    {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}
    (hSW : ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℤ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      (∀ k, IsSuitable he u k η) → IsMonopoleCount he u η N →
      (bettiNumber 1 M = 1 → ∀ k, η ∈ IsChamberInvariant.positiveChamber o he u k
        (singularHomologyCongr ℤ Φ.toHomeomorph 1 t)) →
      SW (SmoothEulerStructure.mk u hu) = N)
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (S : SmoothEulerStructure (𝓡∂ 3) M) :
    {z | d.zeroStructure z = Ψ S}.Finite ∧
      ∑ᶠ z ∈ {z | d.zeroStructure z = Ψ S}, sgn z = ε * SW S ∧
      (SW S ≠ 0 → ∃ z, d.zeroStructure z = Ψ S) := by
  obtain ⟨v, hv, u, hu, hvu, rfl, hS⟩ := d.exists_field_of_structure hΨ hP S
  obtain ⟨e, he, η, N, h1, h2, h3, h4, h5⟩ := d.exists_count_of_pushforward hP hΦo hv hvu
  rw [hSW e he u hu η N h1 h2 h3 fun hb => h5 hb t (ht hb), ← hS]
  exact ⟨(d.finite_and_finsum_zeroStructure_eq hv h4 hsgn).1,
    (d.finite_and_finsum_zeroStructure_eq hv h4 hsgn).2,
    d.exists_zeroStructure_eq_of_count_ne_zero hv h4⟩

include hΨ in
/-- **The monopoles of a structure against its invariant.** -/
theorem finsum_zeroStructure_eq_of_isInvariant (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) (hb : 2 ≤ bettiNumber 1 M)
    {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ} (hinv : ∀ S, IsInvariant o S (SW S))
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (S : SmoothEulerStructure (𝓡∂ 3) M) :
    {z | d.zeroStructure z = Ψ S}.Finite ∧
      ∑ᶠ z ∈ {z | d.zeroStructure z = Ψ S}, sgn z = ε * SW S ∧
      (SW S ≠ 0 → ∃ z, d.zeroStructure z = Ψ S) :=
  d.finite_and_finsum_zeroStructure_eq_of_counts hΨ hP hΦo (t := 0)
    (fun h1 => absurd hb (by rw [h1]; simp))
    (fun e he u hu η N ho hs hN _ => by
      obtain ⟨g, hg⟩ := exists_metric_orthonormal he
      exact (isInvariant_iff_eq_of_count hb g hu hg ho rfl hs hN _).1 (hinv _))
    hsgn S

include hΨ in
/-- **The monopoles of a structure against its count in the chamber.** -/
theorem finsum_zeroStructure_eq_of_hasStretchedCount (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) (hb : bettiNumber 1 M = 1) {t : integralH1 P.carrier}
    (ht : 0 < b.constr ℤ d.periods (P.classMap t)) {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}
    (hSW : ∀ S, MengTaubes.HasStretchedCount o S
      (singularHomologyCongr ℤ Φ.toHomeomorph 1 t) (SW S))
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (S : SmoothEulerStructure (𝓡∂ 3) M) :
    {z | d.zeroStructure z = Ψ S}.Finite ∧
      ∑ᶠ z ∈ {z | d.zeroStructure z = Ψ S}, sgn z = ε * SW S ∧
      (SW S ≠ 0 → ∃ z, d.zeroStructure z = Ψ S) :=
  d.finite_and_finsum_zeroStructure_eq_of_counts hΨ hP hΦo (fun _ => ht)
    (fun e he u hu η N ho hs hN hp => by
      obtain ⟨e₁, he₁, u₁, hu₁, η₁, ho₁, hS₁, hp₁, hs₁, hN₁⟩ := hSW (SmoothEulerStructure.mk u hu)
      have hT : ¬ IsOfFinAddOrder (singularHomologyCongr ℤ Φ.toHomeomorph 1 t) := fun h => by
        have h1 : IsOfFinAddOrder t := (Function.Injective.isOfFinAddOrder_iff
          (f := (singularHomologyCongr ℤ Φ.toHomeomorph 1).toAddEquiv.toAddMonoidHom)
          (singularHomologyCongr ℤ Φ.toHomeomorph 1).injective).1 h
        exact ht.ne' (by rw [show P.classMap t = 0 from (QuotientAddGroup.eq_zero_iff t).2 h1,
          map_zero])
      obtain ⟨K, hK, hK₁⟩ := exists_count_eq_of_chamber hb hT ho ho₁
        (Quotient.exact hS₁.symm) (hs 2) (hp hb 2) (hs₁ 2) (hp₁ 2)
      rw [(hK₁ _).1 hN₁, (hK N).1 hN])
    hsgn S

omit [CompactSpace P.carrier] [ConnectedSpace P.carrier] [T2Space M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **The series of the invariants from the monopoles**, through a bijection of the structures
with a group. -/
theorem mapSeries_zeroStructure_eq {A : Type*}
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ A) {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hcount : ∀ S, ∑ᶠ z ∈ {z | d.zeroStructure z = Ψ S}, sgn z = ε * SW S) :
    mapSeries (fun z => δ (Ψ.symm (d.zeroStructure z))) sgn = fun a => ε * SW (δ.symm a) := by
  funext a
  rw [← hcount]
  exact finsum_mem_congr (Set.ext fun z => show δ (Ψ.symm (d.zeroStructure z)) = a ↔
      d.zeroStructure z = Ψ (δ.symm a) from
    ⟨fun h => by rw [← h, δ.symm_apply_apply, Ψ.apply_symm_apply],
      fun h => by rw [h, Ψ.symm_apply_apply, δ.apply_symm_apply]⟩)
    fun _ _ => rfl

omit [T2Space M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- **The series of the invariants is finite below** a level which bounds the level of the
classes of the monopoles. -/
theorem isFiniteBelow_of_structure_level (hP : P.numEnds = 0) {A : Type*} [AddCommGroup A]
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ A) (ψ : A →+ ℤ) (m : P.H) {r C : ℝ} (hr : 0 ≤ r)
    (hlevel : ∀ z, b.constr ℤ d.periods (d.relClass m z) ≤
      r * ψ (δ (Ψ.symm (d.zeroStructure z))) + C)
    {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}
    (hne : ∀ S, SW S ≠ 0 → ∃ z, d.zeroStructure z = Ψ S) :
    IsFiniteBelow ψ fun a => SW (δ.symm a) := fun k => by
  refine ((d.finite_relClass_le_of_numEnds_eq_zero hP m (r * k + C)).image
    fun z => δ (Ψ.symm (d.zeroStructure z))).subset ?_
  rintro a ⟨h0, hk⟩
  obtain ⟨z, hz⟩ := hne _ h0
  have ha : δ (Ψ.symm (d.zeroStructure z)) = a := by rw [hz]; simp
  refine ⟨z, (hlevel z).trans ?_, ha⟩
  rw [ha]
  gcongr

end Manifold

end SeibergWitten.TorsionSide.TorusManifold.Data

end
