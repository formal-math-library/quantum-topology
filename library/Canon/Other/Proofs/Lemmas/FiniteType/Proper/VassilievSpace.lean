import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Other.Proofs.Lemmas.Analysis.PeriodicCircle
import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Vassiliev
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The Vassiliev–Goussarov filtration in space

In `ℝ³` a link with one circle and no arc is a knot, a singular one is a singular knot, and the
resolutions of the two correspond; so the filtration has Vassiliev's condition as its annihilator.
-/

noncomputable section

open scoped Manifold ContDiff
open Function

namespace Canon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem isSame_circle_iff {s t : ℝ} :
    ComponentParam.IsSame (c := 1) (a := 0) (Sum.inl 0, s) (Sum.inl 0, t) ↔
      (s : UnitAddCircle) = t := by
  simp [ComponentParam.IsSame, unitAddCircle_coe_eq_iff]

/-- With one circle every parameter lies on it. -/
theorem componentParam_one_zero (p : ComponentParam 1 0) : p = (Sum.inl 0, p.2) := by
  obtain ⟨i | i, t⟩ := p
  · rw [Subsingleton.elim i 0]
  · exact i.elim0

/-- One closed curve in space is a proper link exactly when it is a knot. -/
theorem isProperLinkFamily_space_iff {γ : ℝ → Space} {δ : Fin 0 → ℝ → Space} :
    IsProperLinkFamily (𝓡 3) (fun _ : Fin 1 => γ) δ ↔ ∃ K : Knot, K.curve = γ := by
  constructor
  · intro h
    exact ⟨Knot.ofCurve γ (contMDiff_iff_contDiff.1 (h.circle_smooth 0)) (h.circle_periodic 0)
      (fun t => by rw [← curveVelocity_eq_deriv]; exact h.circle_velocity 0 t)
      (fun s t hst => unitAddCircle_coe_eq_iff.2 (h.circle_injective 0 0 s t hst).2), rfl⟩
  · rintro ⟨K, rfl⟩
    exact
      { toIsProperImmersionFamily := isProperImmersionFamily_of_circles
          (fun _ => contMDiff_iff_contDiff.2 K.contDiff_curve) (fun _ => K.periodic_curve)
          (fun _ t => by rw [curveVelocity_eq_deriv]; exact K.deriv_curve_ne_zero t) δ
        circle_injective := fun i j _ _ hst =>
          ⟨Subsingleton.elim i j, unitAddCircle_coe_eq_iff.1 (K.coe_eq_of_curve_eq hst)⟩
        arc_injective := fun i => i.elim0
        disjoint := fun _ j => j.elim0 }

/-- A knot as a link with one circle in `ℝ³`. -/
def Knot.toProperLink (K : Knot) : ProperLink (𝓡 3) Space 1 0 :=
  ⟨fun _ => K.curve, Fin.elim0, isProperLinkFamily_space_iff.2 ⟨K, rfl⟩⟩

theorem exists_knot_curve_eq (L : ProperLink (𝓡 3) Space 1 0) :
    ∃ K : Knot, K.curve = L.circle 0 := by
  refine (isProperLinkFamily_space_iff (δ := L.arc)).1 ?_
  rw [show (fun _ : Fin 1 => L.circle 0) = L.circle from
    funext fun i => by rw [Subsingleton.elim i 0]]
  exact L.isProperLinkFamily

/-- The knot type of a link with one circle in `ℝ³`. -/
def ProperLinkType.knotType : ProperLinkType (𝓡 3) Space 1 0 → KnotType :=
  Quot.lift (fun L => (exists_knot_curve_eq L).choose.type) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨Φ, Ψ, hΦ, -, hfam, -, hcirc, -⟩ := h
      refine Knot.type_eq_of_family (H := fun u t => Φ 0 (u, t))
        (contMDiff_iff_contDiff.1 (hΦ 0)) (a := 0) (b := 1) (fun u _ => ?_)
        ((exists_knot_curve_eq L).choose_spec.trans (funext fun t => ((hcirc 0 t).1).symm))
        ((exists_knot_curve_eq L').choose_spec.trans (funext fun t => ((hcirc 0 t).2).symm))
      refine (isProperLinkFamily_space_iff (δ := fun i t => Ψ i (u, t))).1 ?_
      rw [show (fun _ : Fin 1 => fun t => Φ 0 (u, t)) = fun i t => Φ i (u, t) from
        funext fun i => by rw [Subsingleton.elim i 0]]
      exact hfam u
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem ProperLinkType.knotType_type {L : ProperLink (𝓡 3) Space 1 0} {K : Knot}
    (h : K.curve = L.circle 0) : ProperLinkType.knotType L.type = K.type :=
  Knot.type_eq_of_curve_eq ((exists_knot_curve_eq L).choose_spec.trans h.symm)

/-- A singular knot as a singular link with one circle. -/
def SingularKnot.toSingularProperLink (S : SingularKnot) :
    SingularProperLink (𝓡 3) Space 1 0 where
  circle _ := S.toFun
  arc := Fin.elim0
  isProperImmersionFamily :=
    isProperImmersionFamily_of_circles (fun _ => contMDiff_iff_contDiff.2 S.smooth)
      (fun _ => S.periodic) (fun _ t => by rw [curveVelocity_eq_deriv]; exact S.deriv_ne_zero t) _
  eq_or_eq p q r _ _ _ hpq hpr := by
    rw [componentParam_one_zero p, componentParam_one_zero q, componentParam_one_zero r] at *
    simpa only [isSame_circle_iff] using S.eq_or_eq _ _ _ hpq hpr
  interior_of_double _ _ _ _ _ _ := BoundarylessManifold.isInteriorPoint
  transverse p q _ _ hpq hne := by
    rw [componentParam_one_zero p, componentParam_one_zero q] at *
    simpa [ComponentParam.velocity, ComponentParam.curve, curveVelocity_eq_deriv] using
      S.transverse _ _ hpq (mt isSame_circle_iff.2 hne)
  finite_doublePoints := S.finite_doublePoints.subset fun x ⟨p, q, _, _, hne, hp, hq⟩ => by
    rw [componentParam_one_zero p, componentParam_one_zero q] at *
    exact ⟨_, _, mt isSame_circle_iff.2 hne, hp, hq⟩

/-- A singular link with one circle as a singular knot. -/
def SingularProperLink.toSingularKnot (S : SingularProperLink (𝓡 3) Space 1 0) : SingularKnot where
  toFun := S.circle 0
  smooth := contMDiff_iff_contDiff.1 (S.isProperImmersionFamily.circle_smooth 0)
  periodic := S.isProperImmersionFamily.circle_periodic 0
  deriv_ne_zero t := by
    rw [← curveVelocity_eq_deriv]; exact S.isProperImmersionFamily.circle_velocity 0 t
  eq_or_eq r s t hrs hrt := by
    simpa only [isSame_circle_iff] using
      S.eq_or_eq (Sum.inl 0, r) (Sum.inl 0, s) (Sum.inl 0, t) trivial trivial trivial hrs hrt
  transverse s t hst hne := by
    simpa [ComponentParam.velocity, ComponentParam.curve, curveVelocity_eq_deriv] using
      S.transverse (Sum.inl 0, s) (Sum.inl 0, t) trivial trivial hst (mt isSame_circle_iff.1 hne)
  finite_doublePoints := S.finite_doublePoints.subset fun x ⟨s, t, hne, hs, ht⟩ =>
    ⟨(Sum.inl 0, s), (Sum.inl 0, t), trivial, trivial, mt isSame_circle_iff.1 hne, hs, ht⟩

theorem SingularProperLink.doublePoints_toSingularKnot (S : SingularProperLink (𝓡 3) Space 1 0) :
    S.toSingularKnot.doublePoints = S.doublePoints := by
  ext x
  simp only [SingularKnot.doublePoints, SingularProperLink.doublePoints, Set.Finite.mem_toFinset]
  refine ⟨fun ⟨s, t, hne, hs, ht⟩ => ⟨(Sum.inl 0, s), (Sum.inl 0, t), trivial, trivial,
    mt isSame_circle_iff.1 hne, hs, ht⟩, fun ⟨p, q, _, _, hne, hp, hq⟩ => ?_⟩
  rw [componentParam_one_zero p, componentParam_one_zero q] at *
  exact ⟨_, _, mt isSame_circle_iff.2 hne, hp, hq⟩

/-- Resolving families correspond, with the signs read at the same points. -/
theorem SingularProperLink.isResolvingFamily_iff_space (S : SingularProperLink (𝓡 3) Space 1 0)
    (ε : S.doublePoints → ℤˣ) (Φ : Fin 1 → ℝ × ℝ → Space) (Ψ : Fin 0 → ℝ × ℝ → Space) :
    S.IsResolvingFamily (standardOrientation 3) ε Φ Ψ ↔
      S.toSingularKnot.IsResolvingFamily
        (fun x => ε ⟨x.1, S.doublePoints_toSingularKnot ▸ x.2⟩) fun u t => Φ 0 (u, t) := by
  have hΦ : ∀ u, (fun i t => Φ i (u, t)) = fun _ : Fin 1 => fun t => Φ 0 (u, t) := fun u =>
    funext fun i => by rw [Subsingleton.elim i 0]
  have hd : ∀ (s t : ℝ), ContDiff ℝ ∞ (Φ 0) →
      deriv (fun u => Φ 0 (u, s) - Φ 0 (u, t)) 0 =
        deriv (fun u => Φ 0 (u, s)) 0 - deriv (fun u => Φ 0 (u, t)) 0 := fun s t hc =>
    deriv_fun_sub ((hc.differentiable (by simp)).comp (by fun_prop : Differentiable ℝ
      fun u : ℝ => (u, s))).differentiableAt ((hc.differentiable (by simp)).comp
        (by fun_prop : Differentiable ℝ fun u : ℝ => (u, t))).differentiableAt
  constructor
  · rintro ⟨hs, -, h0, -, -, hfam, hsign⟩
    refine ⟨contMDiff_iff_contDiff.1 (hs 0), funext fun t => h0 0 t, fun u hu => ?_,
      fun x s t hxs hxt hne => ?_⟩
    · exact isProperLinkFamily_space_iff.1 (hΦ u ▸ hfam u hu)
    · obtain ⟨h, hp⟩ := hsign ⟨x.1, S.doublePoints_toSingularKnot ▸ x.2⟩ (Sum.inl 0, s)
        (Sum.inl 0, t) trivial trivial hxs hxt (mt isSame_circle_iff.1 hne)
      rw [hd s t (contMDiff_iff_contDiff.1 (hs 0))]
      simpa [ComponentParam.velocity, ComponentParam.shift, ComponentParam.curve,
        curveVelocity_eq_deriv, SingularProperLink.toSingularKnot] using
          (isPositiveFrame_euclideanOrientation_iff _ _ _ _ h).1 hp
  · rintro ⟨hs, h0, hfam, hsign⟩
    refine ⟨fun i => contMDiff_iff_contDiff.2 (by rw [Subsingleton.elim i 0]; exact hs),
      fun i => i.elim0, fun i t => by rw [Subsingleton.elim i 0]; exact congrFun h0 t,
      fun i => i.elim0, fun i => i.elim0,
      fun u hu => hΦ u ▸ isProperLinkFamily_space_iff.2 (hfam u hu),
      fun x p q _ _ hp hq hne => ⟨finrank_euclideanSpace_fin,
        (isPositiveFrame_euclideanOrientation_iff _ _ _ _ _).2 ?_⟩⟩
    rw [componentParam_one_zero p, componentParam_one_zero q] at *
    have := hsign ⟨x.1, S.doublePoints_toSingularKnot.symm ▸ x.2⟩ p.2 q.2 hp hq
      (mt isSame_circle_iff.2 hne)
    rw [hd p.2 q.2 hs] at this
    simpa [ComponentParam.velocity, ComponentParam.shift, ComponentParam.curve,
      curveVelocity_eq_deriv, SingularProperLink.toSingularKnot] using this

/-- The resolutions of a singular link in space give the resolutions of the singular knot. -/
theorem SingularProperLink.isResolution_space (S : SingularProperLink (𝓡 3) Space 1 0)
    (ε : S.doublePoints → ℤˣ) (κ : KnotType) :
    S.toSingularKnot.IsResolution (fun x => ε ⟨x.1, S.doublePoints_toSingularKnot ▸ x.2⟩) κ ↔
      ∃ K, S.IsResolution (standardOrientation 3) ε K ∧ ProperLinkType.knotType K = κ := by
  constructor
  · rintro ⟨G, hG, K, hK, rfl⟩
    exact ⟨K.toProperLink.type, ⟨fun _ p => G p.1 p.2, Fin.elim0,
      (S.isResolvingFamily_iff_space ε _ _).2 hG, K.toProperLink, fun _ t => congrFun hK t,
      fun i => i.elim0, rfl⟩, ProperLinkType.knotType_type rfl⟩
  · rintro ⟨_, ⟨Φ, Ψ, hH, L, hL, -, rfl⟩, rfl⟩
    obtain ⟨K, hK⟩ := exists_knot_curve_eq L
    exact ⟨_, (S.isResolvingFamily_iff_space ε Φ Ψ).1 hH, K, hK.trans (funext (hL 0)),
      (ProperLinkType.knotType_type hK).symm⟩

open scoped Classical in
/-- An invariant of knots annihilates the `k`-th step of the filtration exactly when its
alternating sums over the resolutions of singular knots with `k` double points vanish. -/
theorem vassilievFiltration_space_le_ker_iff {A : Type*} [AddCommGroup A] (v : KnotType → A)
    (k : ℕ) :
    vassilievFiltration 1 0 (standardOrientation 3) k ≤
        (Finsupp.liftAddHom fun K => zmultiplesHom A (v (ProperLinkType.knotType K))).ker ↔
      ∀ S : SingularKnot, S.numDoublePoints = k → ∀ K : (S.doublePoints → ℤˣ) → KnotType,
        (∀ ε, S.IsResolution ε (K ε)) → S.resolutionSum K v = 0 := by
  constructor
  · intro h S hS K hK
    let T := S.toSingularProperLink
    have hTS : T.toSingularKnot.doublePoints = T.doublePoints := T.doublePoints_toSingularKnot
    let e : S.doublePoints ≃ T.doublePoints :=
      Equiv.subtypeEquivRight fun x => by rw [← hTS]; rfl
    choose L hL hLK using fun δ : T.doublePoints → ℤˣ =>
      (T.isResolution_space δ (K (δ ∘ e))).1 (hK (δ ∘ e))
    have := h (AddSubgroup.subset_closure ⟨T, (congrArg Finset.card hTS).symm.trans hS, L, hL,
      rfl⟩)
    rw [AddMonoidHom.mem_ker, map_sum] at this
    simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, hLK] at this
    rw [← this, SingularKnot.resolutionSum]
    refine Finset.sum_equiv (e.arrowCongr (Equiv.refl _)) (by simp) fun ε _ => ?_
    rw [show (e.arrowCongr (Equiv.refl _)) ε ∘ e = ε from funext fun x => by simp]
    congr 2
    exact Fintype.prod_equiv e _ _ fun x => by simp
  · intro h
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨T, hT, K, hK, rfl⟩
    let e : T.toSingularKnot.doublePoints ≃ T.doublePoints :=
      Equiv.subtypeEquivRight fun x => by rw [T.doublePoints_toSingularKnot]
    have := h T.toSingularKnot ((congrArg Finset.card T.doublePoints_toSingularKnot).trans hT)
      (fun ε => ProperLinkType.knotType (K (ε ∘ e.symm))) fun ε => by
        have h' := (T.isResolution_space (ε ∘ e.symm) _).2 ⟨_, hK (ε ∘ e.symm), rfl⟩
        convert h' using 1
        funext x
        exact congrArg ε (Subtype.ext rfl)
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum]
    simp only [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
    rw [← this, SingularKnot.resolutionSum]
    refine Finset.sum_equiv (e.symm.arrowCongr (Equiv.refl _)) (by simp) fun ε _ => ?_
    rw [show (e.symm.arrowCongr (Equiv.refl _)) ε ∘ e.symm = ε from funext fun x => by simp]
    congr 2
    exact Fintype.prod_equiv e.symm _ _ fun x => by simp

end Canon
