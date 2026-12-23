import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.MainEquivalence.Levi.Sections
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Regular.BorelForm

/-!
# Rational points that can be made regular

A torsor under a reductive group on a curve has a rational point with translates that are regular at
the places. A torsor under a group that a one-parameter group contracts, as an attractor, has such a
point as soon as the torsor of the fixed points has one.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_rationalPoint_forall_isRegularAt`: reductive
  groups.
* `SatakeTheory.Parabolic.IsContraction.exists_rationalPoint`: groups that are contracted.
* `SatakeTheory.Parabolic.exists_rationalPoint_of_levi`: attractors.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

/-- **Rational points that can be made regular** exist for reductive groups. -/
theorem exists_rationalPoint_forall_isRegularAt {k H F : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Field F] [Algebra k F] [IsCurveField k F]
    {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
    (hH : IsReductive k H) (T : TwoChartTorsor H C k) :
    ∃ (s : T.RationalPoint ψ) (g : Place k F → Points k H F),
      ∀ x, (s.act (g x)).IsRegularAt x := by
  obtain ⟨X, _, _, _, ⟨P⟩⟩ := hH.exists_pinning
  obtain ⟨ι, _, D, b, -, -, -, -, _, -⟩ := P.toBorelTorus.exists_cellDatum hH
  have := HopfAlgebra.smooth_of_charZero (k := k) (H := H)
  obtain ⟨s⟩ := T.nonempty_rationalPoint hH hψ.injective
  obtain ⟨β, hβ⟩ := s.exists_borelForm (D := D) b
  exact ⟨s, β.point, hβ⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k} {s : T.RationalPoint ψ}
  {x : Place k F}

/-- A rational point with regular values on a chart has regular values on the overlap if the inverse
of the coordinate is regular, too. -/
theorem eval_mem {B : Type u} [CommRing B] [Algebra k B] {φ : B →ₐ[k] k ⊗[k] C.A}
    {E : AffineTorsor k H B} (f : AffineTorsor.Hom φ E T.P)
    (h : ∀ a, s.eval (f.toAlgHom a) ∈ x.ring) {u : (k ⊗[k] C.A)ˣ} (hu : ψ ↑u⁻¹ ∈ x.ring)
    (hφ : ∀ b, ∃ n : ℕ, ∃ c, φ c = ↑u ^ n * b) (a : T.P) : s.eval a ∈ x.ring := by
  refine f.mem_of_forall_mem (S := Subalgebra.comap s.eval
    { x.ring.toSubring with algebraMap_mem' := x.algebraMap_mem }) h (fun b ↦ ?_) a
  obtain ⟨n, c, hc⟩ := hφ b
  have hb : b = ↑u⁻¹ ^ n * φ c := by
    rw [hc, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  have hc' := h (algebraMap B E.A c)
  rw [f.map_algebraMap, s.eval_algebraMap] at hc'
  refine (congrArg (· ∈ x.ring) (s.eval_algebraMap b)).mpr ?_
  rw [hb, map_mul, map_pow]
  exact mul_mem (pow_mem hu n) hc'

/-- A rational point that is regular on the first chart is regular. -/
theorem IsRegularAt.of_mem₀ (h : ∀ a, s.eval (T.ι₀.toAlgHom a) ∈ x.ring) : s.IsRegularAt x :=
  ⟨fun _ ↦ h, fun hx _ ↦ s.eval_mem T.ι₀ h (u := C.coord k)
    (by rwa [← eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])] at hx)
    (C.exists_pow_res₀ k) _⟩

/-- A rational point that is regular on the second chart is regular. -/
theorem IsRegularAt.of_mem₁ (h : ∀ a, s.eval (T.ι₁.toAlgHom a) ∈ x.ring) : s.IsRegularAt x :=
  ⟨fun hx _ ↦ s.eval_mem T.ι₁ h (u := (C.coord k)⁻¹) (by rwa [inv_inv]) (C.exists_pow_res₁ k) _,
    fun _ ↦ h⟩

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

namespace SatakeTheory.Parabolic

namespace IsContraction

variable {k X K L : Type u} [Field k] [CharZero k] [AddCommGroup X] [CommRing K] [HopfAlgebra k K]
  [Algebra.FiniteType k K] [CommRing L] [HopfAlgebra k L] {T : CharacterAction k K X} {l : X →+ ℤ}
  {r : L →ₐc[k] K} {i : K →ₐc[k] L} (h : IsContraction T l r i)
include h

/-- A section over a chart of the map from a torsor of a contracted group to that of the fixed
points. -/
theorem exists_homAlong_of_chart {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {φ : B →ₐ[k] B'} {V : AffineTorsor k L B} {V' : AffineTorsor k L B'}
    {E : AffineTorsor k K B} {E' : AffineTorsor k K B'} (f : AffineTorsor.Hom φ V V')
    (g : AffineTorsor.Hom φ E E') (v : HomAlong r (AlgHom.id k B) V E)
    (v' : HomAlong r (AlgHom.id k B') V' E')
    (hv : v'.toAlgHom.comp f.toAlgHom = g.toAlgHom.comp v.toAlgHom) :
    ∃ σ : HomAlong i (AlgHom.id k B') E' V', σ.toAlgHom.comp v'.toAlgHom = AlgHom.id k V'.A ∧
      ∀ a, σ.toAlgHom (g.toAlgHom a) ∈ Set.range f.toAlgHom := by
  obtain ⟨σ₀, hσ₀⟩ := h.exists_homAlong_comp_eq_id v
  obtain ⟨σ, hσ, -⟩ := HomAlong.existsUnique_extend g (χ := AlgHom.id k B') (χ' := φ) (fun _ ↦ rfl)
    (σ₀.homComp f (χ := φ) fun _ ↦ rfl)
  refine ⟨σ, algHom_ext_of_hom f (fun b ↦ ?_) (AlgHom.ext fun a ↦ ?_), fun a ↦
    ⟨_, (DFunLike.congr_fun hσ a).symm⟩⟩
  · exact (congrArg σ.toAlgHom (v'.map_algebraMap b)).trans (σ.map_algebraMap _)
  · exact (congrArg σ.toAlgHom (DFunLike.congr_fun hv a)).trans ((DFunLike.congr_fun hσ _).trans
      (congrArg f.toAlgHom (DFunLike.congr_fun hσ₀ a)))

/-- **Rational points of a torsor of a contracted group.** -/
theorem exists_rationalPoint {F : Type u} [Field F] [Algebra k F] {C : TwoChartCurve k}
    {ψ : k ⊗[k] C.A →ₐ[k] F} {V : TwoChartTorsor L C k} {E : TwoChartTorsor K C k}
    (v : FamilyAlong r V E) (t : V.RationalPoint ψ) {m : Place k F → Points k L F}
    (hm : ∀ x, (t.act (m x)).IsRegularAt x) :
    ∃ (q : E.RationalPoint ψ) (p : Place k F → Points k K F),
      ∀ x, (q.act (p x)).IsRegularAt x ∧ Points.comap r (p x) = m x := by
  obtain ⟨σ₀, h₀, h₀'⟩ := h.exists_homAlong_of_chart V.ι₀ E.ι₀ v.hom₀ v.hom v.comm₀
  obtain ⟨σ₁, h₁, h₁'⟩ := h.exists_homAlong_of_chart V.ι₁ E.ι₁ v.hom₁ v.hom v.comm₁
  have hi (g : Points k L F) : Points.comap r (Points.comap i g) = g :=
    Points.toAlgHom_injective (AlgHom.ext fun a ↦ congrArg (pointHom g) (h.apply_apply a))
  let q (σ : HomAlong i (AlgHom.id k _) E.P V.P) : E.RationalPoint ψ :=
    ⟨t.eval.comp σ.toAlgHom, fun a ↦ (congrArg t.eval (σ.map_algebraMap a)).trans
      (t.eval_algebraMap a)⟩
  have hq (σ : HomAlong i (AlgHom.id k _) E.P V.P) (g) (a : E.P) :
      ((q σ).act (Points.comap i g)).eval a = (t.act g).eval (σ.toAlgHom a) :=
    (DFunLike.congr_fun (σ.act_comp t.eval g) a).symm
  obtain ⟨u, hu, -⟩ := E.P.existsUnique_act_eq (q σ₀).eval (q σ₁).eval fun a ↦ by
    rw [(q σ₀).eval_algebraMap, (q σ₁).eval_algebraMap]
  have hσ (σ : HomAlong i (AlgHom.id k _) E.P V.P)
      (h : σ.toAlgHom.comp v.hom.toAlgHom = AlgHom.id k V.P) :
      (q σ).eval.comp v.hom.toAlgHom = t.eval := congrArg t.eval.comp h
  have hu' : Points.comap r u = 1 := by
    refine (V.P.existsUnique_act_eq t.eval t.eval fun _ ↦ rfl).unique ?_ (V.P.act_one _)
    have h := v.hom.act_comp (q σ₀).eval u
    rw [hu, hσ _ h₁, hσ _ h₀] at h
    exact h.symm
  classical
  refine ⟨q σ₀, fun x ↦ if ψ (C.coord k) ∈ x.ring then Points.comap i (m x) else
    u * Points.comap i (m x), fun x ↦ ?_⟩
  dsimp only
  split_ifs with hx
  · refine ⟨.of_mem₀ fun a ↦ ?_, hi _⟩
    obtain ⟨b, hb⟩ := h₀' a
    rw [hq, ← hb]
    exact (hm x).1 hx b
  · refine ⟨.of_mem₁ fun a ↦ ?_, by rw [map_mul, hu', one_mul, hi]⟩
    obtain ⟨b, hb⟩ := h₁' a
    have h : (q σ₀).act (u * Points.comap i (m x)) = (q σ₁).act (Points.comap i (m x)) := by
      simp only [TwoChartTorsor.RationalPoint.act, E.P.act_mul, hu]
    rw [h, hq, ← hb]
    exact (hm x).2 ((x.ring.mem_or_inv_mem _).resolve_left hx) b

end IsContraction

/-- **Rational points of a torsor of an attractor.** -/
theorem exists_rationalPoint_of_levi {k H X F : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X] {T : CharacterAction k H X}
    {l : X →+ ℤ} [Field F] [Algebra k F] {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}
    {V : TwoChartTorsor (H ⧸ fixedIdeal T l) C k} {E : TwoChartTorsor (H ⧸ attractorIdeal T l) C k}
    (v : FamilyAlong (leviHom T l) V E) (t : V.RationalPoint ψ)
    {m : Place k F → Points k (H ⧸ fixedIdeal T l) F} (hm : ∀ x, (t.act (m x)).IsRegularAt x) :
    ∃ (q : E.RationalPoint ψ) (p : Place k F → Points k (H ⧸ attractorIdeal T l) F),
      ∀ x, (q.act (p x)).IsRegularAt x ∧ Points.comap (leviHom T l) (p x) = m x :=
  (isContraction_attractor T l).exists_rationalPoint v t hm

end SatakeTheory.Parabolic

end
