/-
The monopoles of a datum of the closed model against the invariants of the manifold.
-/
import Canon.Lemmas.Manifold.FrameMetric
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.SeibergWitten.MengTaubes.GluedCount
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedModel
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedPush

/-!
# The invariants of a closed manifold from a datum of its model

Let `Φ` be an orientation preserving diffeomorphism from a piece without ends to a closed
manifold `M` and `m = 2 m₀` a centre.  A datum of the piece
gives for each structure `S` of `M` a suitable perturbation with a count, in the positive
chamber of the classes on which its periods are positive, and the signed number of its monopoles
of a class `h` is, up to its sign, the sum of the counts of the structures whose half Chern class
is that of `h + m₀`.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_count_of_isHalfChernClass`: the counts.
* `SeibergWitten.TorsionSide.TorusManifold.Data.finsum_relClass_eq_of_isInvariant`,
  `SeibergWitten.TorsionSide.TorusManifold.Data.finsum_relClass_eq_of_hasStretchedCount`: sums.
-/

universe u

open scoped Manifold ContDiff Quaternion
open Set Manifold Module MeasureTheory AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {P : TorusManifold} [CompactSpace P.carrier] [ConnectedSpace P.carrier]
  {Φ : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ M} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)
  {m m₀ : P.H} {u : (x : M) → TangentSpace (𝓡∂ 3) x} {v : P.Field}
  {S : SmoothEulerStructure (𝓡∂ 3) M}

/-- **The count of a field on the manifold.**  The frame, the field and the form of a datum are
carried to `M`; the form is suitable there, in the positive chamber of the classes on which the
periods are positive, and its count is that on the piece. -/
theorem exists_count_of_pushforward (hP : P.numEnds = 0) (hΦo : P.orientation.Preserves o Φ)
    (hv : IsEndField d.isFrame d.endField v)
    (hu : ∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (v x) = u (Φ x)) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℤ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η N ∧
      IsMonopoleCount d.isFrame v (d.form v) N ∧
      (bettiNumber 1 M = 1 → ∀ t : integralH1 P.carrier,
        0 < b.constr ℤ d.periods (P.classMap t) → ∀ k,
        η ∈ IsChamberInvariant.positiveChamber o he u k
          (singularHomologyCongr ℤ Φ.toHomeomorph 1 t)) := by
  obtain ⟨e, he, -, η, hF', -, -, hη'⟩ :=
    exists_pullback_of_diffeomorph d.isFrame Φ.symm v (d.form v)
  have hF : ∀ x i, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (d.frame i x) = e i (Φ x) :=
    mfderiv_symm_of_diffeomorph (F := Φ.symm) hF'
  have hη : ∀ x i j, d.form v x ![d.frame i x, d.frame j x] = η (Φ x) ![e i (Φ x), e j (Φ x)] :=
    form_symm_of_diffeomorph (F := Φ.symm) hη'
  have hu₀ := (contMDiff_ne_zero_iff_of_diffeomorph hF hu).1 ⟨hv.contMDiff, hv.ne_zero⟩
  have hs : ∀ k, IsSuitable d.isFrame v k (d.form v) := isSuitable_form d hP hv
  obtain ⟨N, hN⟩ := (hs 0).exists_isMonopoleCount_iff finrank_euclideanSpace_fin
  have ho := (orientation_eq_iff_of_diffeomorph (he := he) (he' := d.isFrame) hΦo hF).1
    d.orientation_eq
  refine ⟨e, he, η, N, ho,
    fun k => (isSuitable_iff_of_diffeomorph (he := he) (he' := d.isFrame) hF hu hu₀ hη k).2 (hs k),
    (isMonopoleCount_iff_of_diffeomorph (he := he) (he' := d.isFrame) hF hu hu₀ hη N).2
      ((hN N).2 rfl), (hN N).2 rfl, fun hb t ht k => ?_⟩
  obtain rfl : n = 1 := by
    have h := toNat_bettiNumber_congr Φ.toHomeomorph 1
    rw [hb, bettiNumber_one_eq b] at h
    simpa using h
  have ht' : ¬ IsOfFinAddOrder t := fun h => ht.ne' (by
    rw [show P.classMap t = 0 from (QuotientAddGroup.eq_zero_iff t).2 h, map_zero])
  refine (mem_positiveChamber_iff_of_diffeomorph (he' := d.isFrame) hΦo hF ho hu hu₀ hη hb ht').1
    (form_mem_positiveChamber hP d hv ?_ k)
  rw [Basis.constr_apply_fintype, Fin.sum_univ_one, zsmul_eq_mul] at ht
  simpa [Basis.coord_apply, Basis.equivFun_apply] using ht

omit [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace P.carrier] in
/-- A structure on `M` with a half Chern class has on the piece a field, of that class. -/
theorem exists_field_of_isHalfChernClass (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m) {C}
    (h : IsHalfChernClass o S C) :
    ∃ (v : P.Field) (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      IsEndField d.isFrame d.endField v ∧ (∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (v x) = u (Φ x)) ∧
      SmoothEulerStructure.mk u hu = S ∧
      d.fieldClass m v + m₀ = (P.homologyEquiv Φ.toHomeomorph).symm C := by
  obtain ⟨e, he, u, hu₀, e', he', v, g, hΦ, hu, hS, -, hg, hC⟩ :=
    exists_isTuraevClass_of_isHalfChernClass hΦo h
  obtain ⟨-, -, ho', hvs, hv0, hval⟩ := hg
  have hv := d.isEndField_of_numEnds_eq_zero hP hvs hv0
  refine ⟨v, u, hu₀, hv, hu, hS, ?_⟩
  rw [← hC, AddEquiv.symm_apply_apply]
  refine b.ext_elem fun j => ?_
  have h1 := hm.coord_fieldClass d hv j
  have h2 : d.degree v j = (b.coord j (P.classMap g) : ℝ) :=
    (integral_wedgeOne_halfChernForm_eq_of_frames P.orientation d.isFrame d.orientation_eq he' ho'
      (d.contMDiff_circleMap j) (d.isWindingHom_circleMap j).2.1 hvs hv0).trans
      (hval _ _ (d.contMDiff_circleMap j) (d.isWindingHom_circleMap j))
  have h4 : (b.coord j m₀ : ℝ) + b.coord j m₀ = b.coord j m := by
    rw [← Int.cast_add, ← map_add, hm₀]
  rw [h2] at h1
  have h3 : (b.coord j (d.fieldClass m v) : ℝ) + b.coord j m₀ = b.coord j (P.classMap g) := by
    linarith
  rw [map_add, Finsupp.add_apply]
  exact_mod_cast h3

/-- **Every structure with a half Chern class has a count from the datum.** -/
theorem exists_count_of_isHalfChernClass (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m)
    {C} (h : IsHalfChernClass o S C) :
    ∃ (v : P.Field) (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
      (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℤ),
      IsEndField d.isFrame d.endField v ∧ (∀ x, mfderiv (𝓡 3) (𝓡∂ 3) Φ x (v x) = u (Φ x)) ∧
      d.fieldClass m v + m₀ = (P.homologyEquiv Φ.toHomeomorph).symm C ∧
      SmoothEulerStructure.mk u hu = S ∧
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η N ∧
      IsMonopoleCount d.isFrame v (d.form v) N ∧
      (bettiNumber 1 M = 1 → ∀ t : integralH1 P.carrier,
        0 < b.constr ℤ d.periods (P.classMap t) → ∀ k,
        η ∈ IsChamberInvariant.positiveChamber o he u k
          (singularHomologyCongr ℤ Φ.toHomeomorph 1 t)) := by
  obtain ⟨v, u, hu₀, hv, hu, hS, hC⟩ := d.exists_field_of_isHalfChernClass hP hΦo hm hm₀ h
  obtain ⟨e, he, η, N, h1, h2, h3, h4, h5⟩ :=
    d.exists_count_of_pushforward hP hΦo hv hu
  exact ⟨v, u, hu₀, e, he, η, N, hv, hu, hC, hS, h1, h2, h3, h4, h5⟩

omit [ConnectedSpace P.carrier] in
/-- A field with a non-zero count carries a monopole of its class. -/
theorem exists_relClass_eq_of_count_ne_zero (m : P.H) (hv : IsEndField d.isFrame d.endField v)
    {N : ℤ} (hN : IsMonopoleCount d.isFrame v (d.form v) N) (hN0 : N ≠ 0) :
    ∃ z, d.relClass m z = d.fieldClass m v := by
  obtain ⟨hv', ⟨R, hR, hRu⟩, hsum⟩ := hN
  obtain ⟨r, hr⟩ : R.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 => hN0 (by
    rw [hsum R hR hRu, h0, Finset.sum_empty])
  obtain ⟨f, -, hf, heq, -, -⟩ := exists_smooth_gaugeEquivalent finrank_euclideanSpace_fin hv'
    (d.contMDiff_form_frame v) (hR r hr)
  exact ⟨_, d.relClass_mk m ⟨(v, f), hv,
    isEndMonopole_of_compactSpace hf d.contMDiff_reference heq⟩⟩

/-- **The signed monopoles of a class against any reading of the counts.**  If `SW` has the value
of every count of a datum in the chamber, the signed number of the monopoles of class `h` is `ε`
times its sum over the structures of the class of `h + m₀`. -/
theorem finsum_relClass_eq_of_counts (hP : P.numEnds = 0) (hΦo : P.orientation.Preserves o Φ)
    (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m)
    (hcls : ∀ S, ∃ C, IsHalfChernClass o S C)
    (hfib : ∀ C, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S C}.Finite)
    {t : integralH1 P.carrier}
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
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c) :
    (∀ h, ∑ᶠ z ∈ {z | d.relClass m z = h}, sgn z = ε *
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S
        (P.homologyEquiv Φ.toHomeomorph h + P.homologyEquiv Φ.toHomeomorph m₀)), SW S) ∧
    ∀ S C, IsHalfChernClass o S C → SW S ≠ 0 → ∃ z,
      P.homologyEquiv Φ.toHomeomorph (d.relClass m z) + P.homologyEquiv Φ.toHomeomorph m₀ = C := by
  classical
  set e' := P.homologyEquiv Φ.toHomeomorph with he'
  obtain ⟨Ψ, hΨ⟩ := SmoothEulerStructure.exists_pullbackEquiv Φ
  have hkey : ∀ S C, IsHalfChernClass o S C → ∃ (v : P.Field)
      (hv : IsEndField d.isFrame d.endField v),
      IsMonopoleCount d.isFrame v (d.form v) (SW S) ∧ d.fieldClass m v + m₀ = e'.symm C ∧
      Ψ S = SmoothEulerStructure.mk v (isRelativeVectorField_of_contMDiff hv.contMDiff
        hv.ne_zero) := fun S C h => by
    obtain ⟨v, u, hu₀, e, he, η, N, hv, hu, hC, rfl, h1, h2, h3, h4, h5⟩ :=
      d.exists_count_of_isHalfChernClass hP hΦo hm hm₀ h
    refine ⟨v, hv, by rwa [hSW e he u hu₀ η N h1 h2 h3 fun hb => h5 hb t (ht hb)], hC, ?_⟩
    rw [hΨ u hu₀]
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun x => ?_))
    show mfderiv (𝓡∂ 3) (𝓡 3) Φ.symm (Φ x) (u (Φ x)) = v x
    rw [← hu x]
    exact Manifold.mfderiv_symm_mfderiv Φ (by simp) x (Φ x) rfl (v x)
  refine ⟨fun h => ?_, fun S C hS h0 => ?_⟩
  · let ι := ↥({S | IsHalfChernClass o S (e' h + e' m₀)} : Set (SmoothEulerStructure (𝓡∂ 3) M))
    have : Fintype ι := (hfib _).fintype
    choose v hv hN hC hΨv using fun S : ι => hkey S.1 _ S.2
    have hvh : ∀ S : ι, d.fieldClass m (v S) = h := fun S => add_right_cancel (b := m₀) (by
      rw [hC S, map_add, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply])
    refine Eq.trans ?_ (congrArg (ε * ·) ((Finset.sum_coe_sort (Set.toFinset
      {S | IsHalfChernClass o S (e' h + e' m₀)}) fun S => SW S).trans
      (finsum_mem_eq_toFinset_sum (fun S => SW S) _).symm))
    refine ((d.finite_and_finsum_relClass_eq_sum m h v hv (fun S T hST hh => hST (Subtype.ext
      (Ψ.injective ((hΨv S).trans ((Quotient.sound hh).trans (hΨv T).symm)))))
      (fun w hw => ⟨fun hwh => ?_, ?_⟩) hsgn hN).2).trans (congrArg (ε * ·) ?_)
    · obtain ⟨C, hC'⟩ := hcls (Ψ.symm (SmoothEulerStructure.mk w
        (isRelativeVectorField_of_contMDiff hw.contMDiff hw.ne_zero)))
      obtain ⟨v', hv', -, hCv, hΨ'⟩ := hkey _ C hC'
      rw [Equiv.apply_symm_apply] at hΨ'
      have hhom := Quotient.exact hΨ'
      rw [← fieldClass_eq_of_homologous d d m hw hv' hhom, hwh] at hCv
      have hCh : C = e' h + e' m₀ := by rw [← map_add, hCv, AddEquiv.apply_symm_apply]
      subst hCh
      refine ⟨⟨_, hC'⟩, ?_⟩
      have := hΨv ⟨_, hC'⟩
      rw [Equiv.apply_symm_apply] at this
      exact Quotient.exact this
    · rintro ⟨S, hS⟩
      exact (fieldClass_eq_of_homologous d d m hw (hv S) hS).trans (hvh S)
    · exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Set.mem_toFinset.symm) _ _
        fun _ => rfl
  · obtain ⟨v, hv, hN, hC, -⟩ := hkey S C hS
    obtain ⟨z, hz⟩ := d.exists_relClass_eq_of_count_ne_zero m hv hN h0
    exact ⟨z, by rw [hz, ← map_add, hC, AddEquiv.apply_symm_apply]⟩

include d in
/-- **First Betti number at least two: every structure with a class has an invariant.** -/
theorem exists_isInvariant (hP : P.numEnds = 0) (hΦo : P.orientation.Preserves o Φ)
    (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m)
    (hb : 2 ≤ bettiNumber 1 M) {C} (h : IsHalfChernClass o S C) :
    ∃ N, IsInvariant o S N := by
  obtain ⟨v, u, hu₀, e, he, η, N, -, -, -, hS, ho, hs, hN, -, -⟩ :=
    d.exists_count_of_isHalfChernClass hP hΦo hm hm₀ h
  obtain ⟨g, hg⟩ := exists_metric_orthonormal he
  exact ⟨N, (isInvariant_iff_eq_of_count hb g hu₀ hg ho hS hs hN N).2 rfl⟩

/-- **First Betti number one: every structure with a class has a count in the chamber.** -/
theorem exists_hasStretchedCount (hP : P.numEnds = 0) (hΦo : P.orientation.Preserves o Φ)
    (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m)
    (hb : bettiNumber 1 M = 1) {t : integralH1 P.carrier}
    (ht : 0 < b.constr ℤ d.periods (P.classMap t)) {C}
    (h : IsHalfChernClass o S C) :
    ∃ N, MengTaubes.HasStretchedCount o S (singularHomologyCongr ℤ Φ.toHomeomorph 1 t) N := by
  obtain ⟨v, u, hu₀, e, he, η, N, -, -, -, hS, ho, hs, hN, -, hp⟩ :=
    d.exists_count_of_isHalfChernClass hP hΦo hm hm₀ h
  exact ⟨N, e, he, u, hu₀, η, ho, hS, hp hb t ht, hs, hN⟩

/-- **The monopoles of a class against the invariants.** -/
theorem finsum_relClass_eq_of_isInvariant (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m)
    (hcls : ∀ S, ∃ C, IsHalfChernClass o S C)
    (hfib : ∀ C, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S C}.Finite)
    (hb : 2 ≤ bettiNumber 1 M) {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}
    (hinv : ∀ S, IsInvariant o S (SW S)) {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c) :
    (∀ h, ∑ᶠ z ∈ {z | d.relClass m z = h}, sgn z = ε *
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S
        (P.homologyEquiv Φ.toHomeomorph h + P.homologyEquiv Φ.toHomeomorph m₀)), SW S) ∧
    ∀ S C, IsHalfChernClass o S C → SW S ≠ 0 → ∃ z,
      P.homologyEquiv Φ.toHomeomorph (d.relClass m z) + P.homologyEquiv Φ.toHomeomorph m₀ = C :=
  d.finsum_relClass_eq_of_counts hP hΦo hm hm₀ hcls hfib (t := 0)
    (fun h1 => absurd hb (by rw [h1]; simp))
    (fun e he u hu η N ho hs hN _ => by
      obtain ⟨g, hg⟩ := exists_metric_orthonormal he
      exact (isInvariant_iff_eq_of_count hb g hu hg ho rfl hs hN _).1 (hinv _))
    hsgn

/-- **The monopoles of a class against the counts in the chamber.** -/
theorem finsum_relClass_eq_of_hasStretchedCount (hP : P.numEnds = 0)
    (hΦo : P.orientation.Preserves o Φ) (hm : P.IsCentre m) (hm₀ : m₀ + m₀ = m)
    (hcls : ∀ S, ∃ C, IsHalfChernClass o S C)
    (hfib : ∀ C, {S : SmoothEulerStructure (𝓡∂ 3) M | IsHalfChernClass o S C}.Finite)
    (hb : bettiNumber 1 M = 1) {t : integralH1 P.carrier}
    (ht : 0 < b.constr ℤ d.periods (P.classMap t)) {SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ}
    (hSW : ∀ S, MengTaubes.HasStretchedCount o S
      (singularHomologyCongr ℤ Φ.toHomeomorph 1 t) (SW S))
    {sgn : d.Zero → ℤ} {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c) :
    (∀ h, ∑ᶠ z ∈ {z | d.relClass m z = h}, sgn z = ε *
      ∑ᶠ (S : SmoothEulerStructure (𝓡∂ 3) M) (_ : IsHalfChernClass o S
        (P.homologyEquiv Φ.toHomeomorph h + P.homologyEquiv Φ.toHomeomorph m₀)), SW S) ∧
    ∀ S C, IsHalfChernClass o S C → SW S ≠ 0 → ∃ z,
      P.homologyEquiv Φ.toHomeomorph (d.relClass m z) + P.homologyEquiv Φ.toHomeomorph m₀ = C :=
  d.finsum_relClass_eq_of_counts hP hΦo hm hm₀ hcls hfib (fun _ => ht)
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
    hsgn

end SeibergWitten.TorsionSide.TorusManifold.Data

end
