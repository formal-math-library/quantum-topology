import Canon.Other.Proofs.FiniteType.Goussarov.ProperVassiliev
import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.ProperImmersion
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Elementary properties of the Vassiliev–Goussarov filtration

`Vₖ`-equivalence is detected by invariants of type `k`, isotopy and resolution keep the ends of
the arcs, and in space a link with one circle is a knot, with the same singular knots and
resolutions.
-/

noncomputable section

open scoped Manifold ContDiff
open Function

namespace Canon

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- The alternating sum of the signs of all sign vectors on a non-empty set vanishes. -/
theorem sum_prod_units_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∑ ε : ι → ℤˣ, ((∏ i, ε i : ℤˣ) : ℤ) = 0 := by
  simp only [Units.coe_prod]
  rw [← Fintype.prod_sum (fun (_ : ι) (x : ℤˣ) => (x : ℤ))]
  simp

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- Away from the ends of an arc the velocity at a parameter is that of its curve. -/
theorem ComponentParam.velocity_eq_curveVelocity {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}
    (p : ComponentParam c a) (hp : ∀ i, p.1 = Sum.inr i → Set.Icc (0 : ℝ) 1 ∈ nhds p.2) :
    p.velocity J circle arc = (curveVelocity J (p.curve circle arc) p.2 : E) := by
  obtain ⟨i | i, t⟩ := p
  · rfl
  · show (mfderivWithin 𝓘(ℝ) J (arc i) (Set.Icc 0 1) t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ) J (arc i) t (1 : ℝ)
    rw [mfderivWithin_of_mem_nhds (hp i rfl)]

/-- The first and last points of the arcs of a link class. -/
def ProperLinkType.ends : ProperLinkType J M c a → Fin a → M × M :=
  Quot.lift (fun L i => (L.arc i 0, L.arc i 1)) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨Φ, Ψ, -, -, -, hend, -, hΨ⟩ := h
      funext i
      rw [← (hend i 1).1, ← (hend i 1).2, (hΨ i 0 (by simp)).2, (hΨ i 1 (by simp)).2]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

@[simp]
theorem ProperLinkType.ends_type (L : ProperLink J M c a) :
    ProperLinkType.ends L.type = fun i => (L.arc i 0, L.arc i 1) :=
  rfl

/-- A link passes no point at two different parameters. -/
theorem ProperLink.isSame_of_point_eq (L : ProperLink J M c a) {p q : ComponentParam c a}
    (hp : p.IsValid) (hq : q.IsValid)
    (h : p.point L.circle L.arc = q.point L.circle L.arc) : p.IsSame q := by
  obtain ⟨i | i, s⟩ := p <;> obtain ⟨j | j, t⟩ := q
  · obtain ⟨rfl, hk⟩ := L.isProperLinkFamily.circle_injective i j s t h
    exact ⟨rfl, hk⟩
  · exact absurd h (L.isProperLinkFamily.disjoint i j s t hq)
  · exact absurd h.symm (L.isProperLinkFamily.disjoint j i t s hp)
  · obtain ⟨rfl, rfl⟩ := L.isProperLinkFamily.arc_injective i j s hp t hq h
    exact ⟨rfl, rfl⟩

/-- A link as a singular link without double points. -/
def ProperLink.toSingular (L : ProperLink J M c a) : SingularProperLink J M c a where
  circle := L.circle
  arc := L.arc
  isProperImmersionFamily := L.isProperLinkFamily.toIsProperImmersionFamily
  eq_or_eq _ _ _ hp hq _ hpq _ := Or.inl (L.isSame_of_point_eq hp hq hpq)
  interior_of_double _ _ hp hq hpq hne := absurd (L.isSame_of_point_eq hp hq hpq) hne
  transverse _ _ hp hq hpq hne := absurd (L.isSame_of_point_eq hp hq hpq) hne
  finite_doublePoints := Set.finite_empty.subset fun _ ⟨_, _, hp, hq, hne, e, e'⟩ =>
    absurd (L.isSame_of_point_eq hp hq (e.trans e'.symm)) hne

@[simp]
theorem ProperLink.doublePoints_toSingular (L : ProperLink J M c a) :
    L.toSingular.doublePoints = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨p, q, hp, hq, hne, e, e'⟩ := (Set.Finite.mem_toFinset _).1 hx
  exact hne (L.isSame_of_point_eq hp hq (e.trans e'.symm))

variable {o : ManifoldOrientation J M}

/-- A link is its own resolution. -/
theorem ProperLink.isResolution_toSingular (L : ProperLink J M c a)
    (ε : L.toSingular.doublePoints → ℤˣ) : L.toSingular.IsResolution o ε L.type :=
  ⟨fun i p => L.circle i p.2, fun i p => L.arc i p.2,
    ⟨fun i => (L.isProperLinkFamily.circle_smooth i).comp contDiff_snd.contMDiff,
      fun i => (L.isProperLinkFamily.arc_smooth i).comp contDiff_snd.contMDiff.contMDiffOn
        fun _ hp => hp.2, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ => L.isProperLinkFamily,
      fun x => absurd x.2 (by simp)⟩, L, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩

/-- The step `0` of the filtration is the whole group. -/
theorem vassilievFiltration_zero : vassilievFiltration c a o 0 = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single κ n =>
    induction κ using Quot.ind with | _ L =>
    have h : Finsupp.single (Quot.mk _ L) (1 : ℤ) ∈ vassilievFiltration c a o 0 := by
      refine AddSubgroup.subset_closure ⟨L.toSingular, by simp, fun _ => L.type,
        L.isResolution_toSingular, ?_⟩
      have : IsEmpty L.toSingular.doublePoints := ⟨fun x => by simpa using x.2⟩
      rw [Fintype.sum_subsingleton _ (fun _ => 1)]
      simp [ProperLink.type]
      rfl
    have e := map_zsmul (Finsupp.singleAddHom (M := ℤ) (Quot.mk ProperLink.IsIsotopic L)) n 1
    rw [Finsupp.singleAddHom_apply, Finsupp.singleAddHom_apply, smul_eq_mul, mul_one] at e
    refine e ▸ ?_
    exact AddSubgroup.zsmul_mem _ h n

/-- A resolution has the ends of the singular link. -/
theorem SingularProperLink.IsResolution.ends_eq {S : SingularProperLink J M c a}
    {ε : S.doublePoints → ℤˣ} {k : ProperLinkType J M c a} (h : S.IsResolution o ε k) :
    k.ends = fun i => (S.arc i 0, S.arc i 1) := by
  obtain ⟨Φ, Ψ, ⟨-, -, -, -, hend, -, -⟩, L, -, hL, rfl⟩ := h
  funext i
  simp [hL i 0 (by simp), hL i 1 (by simp), (hend i 1 (by simp)).1, (hend i 1 (by simp)).2]

/-- A function of link classes that takes one value on all resolutions of each singular link gives
an invariant of every type. -/
theorem isProperLinkTypeInvariant_of_forall_resolution {A : Type*} [AddCommGroup A] {k : ℕ}
    (f : ProperLinkType J M c a → A)
    (hf : ∀ (S : SingularProperLink J M c a) ε ε' K K', S.IsResolution o ε K →
      S.IsResolution o ε' K' → f K = f K') :
    IsProperLinkTypeInvariant o k (Finsupp.liftAddHom fun K => zmultiplesHom A (f K)) := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨S, hS, K, hK, rfl⟩
  have : Nonempty S.doublePoints := Fintype.card_pos_iff.1 (by rw [Fintype.card_coe]; omega)
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
  simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  rw [Finset.sum_congr rfl fun ε _ => by rw [hf S ε 1 _ _ (hK ε) (hK 1)], ← Finset.sum_smul,
    sum_prod_units_eq_zero, zero_smul]

/-- Two links are `Vₖ`-equivalent exactly when no invariant of type `k` tells them apart. -/
theorem isVkEquivalent_iff_forall_invariant {k : ℕ} {L L' : ProperLink J M c a} :
    IsVkEquivalent o k L L' ↔ ∀ (A : Type w) [AddCommGroup A]
      (v : (ProperLinkType J M c a →₀ ℤ) →+ A), IsProperLinkTypeInvariant o k v →
        v (Finsupp.single L.type 1) = v (Finsupp.single L'.type 1) := by
  refine ⟨fun h A _ v hv => sub_eq_zero.1 (by rw [← map_sub]; exact hv h), fun h => ?_⟩
  have := h _ (QuotientAddGroup.mk' (vassilievFiltration c a o (k + 1)))
    (QuotientAddGroup.ker_mk' _).ge
  rw [QuotientAddGroup.mk'_eq_mk'] at this
  obtain ⟨z, hz, hz'⟩ := this
  exact sub_mem_comm_iff.1 (by rw [← hz', add_sub_cancel_left]; exact hz)

/-- Links with differently placed ends are not `Vₖ`-equivalent. -/
theorem IsVkEquivalent.ends_eq {k : ℕ} {L L' : ProperLink J M c a}
    (h : IsVkEquivalent o k L L') :
    ProperLinkType.ends L.type = ProperLinkType.ends L'.type := by
  classical
  by_contra hne
  have hv := isVkEquivalent_iff_forall_invariant.1 h (ULift.{w} ℤ) _
    (isProperLinkTypeInvariant_of_forall_resolution (o := o)
      (fun K => ULift.up (if K.ends = ProperLinkType.ends L.type then 1 else 0))
      fun S ε ε' K K' hK hK' => by rw [hK.ends_eq, hK'.ends_eq])
  simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul, ULift.up.injEq,
    if_pos, if_neg (Ne.symm hne), one_ne_zero] at hv

end Canon
