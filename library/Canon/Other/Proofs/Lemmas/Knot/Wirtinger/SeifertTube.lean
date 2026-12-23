import Canon.Other.Proofs.Lemmas.Knot.Tube.Vertical
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Presentation
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ShiftedComponent
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.VerticalShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup

/-!
# The meridian and the preferred longitude of a diagram

A knot in general position has a Seifert-framed tube whose meridian is the generator of an arc of
its diagram and whose longitude is the product, along a traversal of the diagram from that arc, of
the generators of the upper arcs at the lower visits, each with the sign of its crossing and the
later ones on the left, times the power of the meridian that undoes their exponent sum.

## Main results

* `Canon.LinkDiagram.Visits.exists_seifertTube`
-/

noncomputable section

open Set Filter Topology Real

namespace Canon

open SolidTorus

variable {X : Type*} [TopologicalSpace X]

/-- A closed curve given by one period of a function of a real parameter is a span of it. -/
theorem curveClass_eq_spanClass {R : Set X} (hR : IsSimplyConnected R) (γ : C(Circle, X))
    {g : C(ℝ, X)} {a b : ℝ} (hab : b = a + 1) (h : ∀ s, g (a + s) = γ (Circle.exp (2 * π * s)))
    (hx₀ : γ 1 ∈ R) (ha : g a ∈ R) (hb : g b ∈ R) :
    curveClass γ = spanClass g hR hx₀ ha hb := by
  have h0 : g a = γ 1 := by simpa using h 0
  have h1 : g b = g a := by
    rw [h0, hab, h 1, mul_one, Circle.exp_two_pi]
  exact fromPath_eq_spanClass hR hx₀ ha hb h1 h0 (circlePath.map γ.continuous) fun s => by
    rw [AffineMap.lineMap_apply_module', hab, add_sub_cancel_left, smul_eq_mul, mul_one, add_comm,
      h]
    rfl

/-- The map of fundamental groups is bijective with any base point of the target that is the
image. -/
theorem bijective_mapOfEq {Y : Type*} [TopologicalSpace Y] (h : C(X, Y)) {x : X} {y : Y}
    (hy : h x = y) (hh : Function.Bijective (FundamentalGroup.map h x)) :
    Function.Bijective (FundamentalGroup.mapOfEq h hy) := by
  subst hy
  convert hh
  ext a
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

/-- The inclusion of the complement in space in that of the image in the sphere, however the
image is given. -/
theorem Link.exists_complementMap_eq {L : Link} {K : Set SphereThree} (hK : K = L.sphereImage) :
    ∃ h : C(↥L.complement, ↥Kᶜ), (∀ p, (h p).1 = toSphereThree p.1) ∧
      ∀ x, Function.Bijective (FundamentalGroup.map h x) := by
  subst hK
  exact ⟨L.complementMap, fun _ => rfl, L.bijective_map_complementMap⟩

namespace LinkDiagram

variable (D : LinkDiagram)

namespace Visits

variable {D} {L : Link} (V : D.Visits L)

/-- The part of the longitude contributed by the first visits of a traversal. -/
private def overProduct (w : ℕ → Fin D.numCrossings × Bool) (j : ℕ) : D.WirtingerGroup :=
  ((List.range j).map fun l =>
    D.arcGen ((w (l + 1)).1, 1) ^ D.longitudeExponent (w (l + 1))).reverse.prod

private lemma overProduct_succ (w : ℕ → Fin D.numCrossings × Bool) (j : ℕ) :
    overProduct w (j + 1) =
      D.arcGen ((w (j + 1)).1, 1) ^ D.longitudeExponent (w (j + 1)) * overProduct w j := by
  simp [overProduct, List.range_succ]

include V in
/-- The Seifert-framed tube of a knot in general position with, in the Wirtinger group of a
diagram of which it has the projection, its meridian and longitude along a traversal. -/
theorem exists_seifertTube (hL : L.IsKnot) (w : ℕ → Fin D.numCrossings × Bool) {N : ℕ}
    (hN : 0 < N)
    (hstep : ∀ j < N, D.edge ((w j).1, D.outSlot (w j).1 (w j).2) =
      ((w (j + 1)).1, D.inSlot (w (j + 1)).1 (w (j + 1)).2))
    (hper : w N = w 0) (hmin : ∀ j, 0 < j → j < N → w j ≠ w 0) :
    ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
      IsSeifertFramed τ ∧ tubeCore τ = L.sphereImage ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* D.WirtingerGroup,
        e hτ.meridianClass = D.arcGen ((w 0).1, D.outSlot (w 0).1 (w 0).2) ∧
        e hτ.longitudeClass = D.arcGen ((w 0).1, D.outSlot (w 0).1 (w 0).2) ^
            (-∑ j ∈ Finset.range N, D.longitudeExponent (w (j + 1))) *
          ((List.range N).map fun j =>
            D.arcGen ((w (j + 1)).1, 1) ^ D.longitudeExponent (w (j + 1))).reverse.prod := by
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  set i := V.comp (w 0)
  have hcomp : ∀ x, V.comp x = i := fun x => Subsingleton.elim _ _
  have hnext : ∀ j < N, D.nextVisit (w j) = w (j + 1) := fun j hj => by
    show D.visitOfSlot (D.edge ((w j).1, D.outSlot (w j).1 (w j).2)) = _
    rw [hstep j hj, D.visitOfSlot_inSlot]
  have hw : ∀ j ≤ N, D.nextVisit^[j] (w 0) = w j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), hnext j hj]
  have hperiod : Function.minimalPeriod D.nextVisit (w 0) = N := by
    have hle : Function.IsPeriodicPt D.nextVisit N (w 0) := (hw N le_rfl).trans hper
    refine le_antisymm (hle.minimalPeriod_le hN) (not_lt.1 fun hlt => ?_)
    have hpos := hle.minimalPeriod_pos hN
    exact hmin _ hpos hlt ((hw _ hlt.le).symm.trans Function.iterate_minimalPeriod)
  have hvisit : ∀ x, ∃ j < N, w j = x := by
    intro x
    obtain ⟨n, hn⟩ := D.exists_iterate_nextVisit
      (V.componentAt_eq_iff.2 (Subsingleton.elim (V.strand (w 0)).1 (V.strand x).1))
    refine ⟨n % N, Nat.mod_lt _ hN, ?_⟩
    rw [← hw _ (Nat.mod_lt _ hN).le, ← hn, ← hperiod, Function.iterate_mod_minimalPeriod_eq]
  -- a point just after each visit
  obtain ⟨η, hη, hη0⟩ : ∃ η, (∀ x, η < V.edgeLength x) ∧ (0 : ℝ) < η :=
    ((eventually_all.2 fun x => nhdsWithin_le_nhds
      (eventually_lt_nhds (V.edgeLength_spec x).1)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set T₀ := V.time (w 0)
  have hsimple : ¬ L.IsDoublePoint (i, T₀ + η) :=
    V.not_isDoublePoint_edge (w 0) (k := 0)
      ⟨by push_cast; linarith, by push_cast; linarith [hη (w 0)]⟩
  set k : ℤ := -∑ j ∈ Finset.range N, D.longitudeExponent (w (j + 1))
  -- the shift and the tube
  obtain ⟨δ₀, hδ₀, hgap₀⟩ := V.exists_shift_pos
  obtain ⟨ρ₀, hρ₀, hcircle⟩ := Link.spanClass_circle_eq_meridian V.generic hsimple
  obtain ⟨ρ, hρ, hρε, F, hFc, hFs, τ, hτ, hori, hcore, hτF⟩ :=
    Link.exists_verticalTube hL V.generic i (T₀ + η) k (lt_min hδ₀ hρ₀)
  have hρgap : ∀ c, ρ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
      L.curve (V.comp (c, false)) (V.time (c, false)) 2 := fun c =>
    lt_of_le_of_lt (hρε.trans (min_le_left _ _)) (hgap₀ c)
  let g : C(ℝ, ↥L.complement) :=
    ⟨fun t => ⟨L.curve i t + ρ • !₂[0, 0, 1], V.shift_mem_complement hρ hρgap i t⟩,
      ((L.smooth i).continuous.add continuous_const).subtype_mk _⟩
  have hg : ∀ t, (g t).1 = L.curve i t + ρ • !₂[0, 0, 1] := fun _ => rfl
  have hup : g (T₀ + η) ∈ L.upperRegion :=
    V.shift_mem_upperRegion hρ hg fun h => hsimple h.isDoublePoint
  let γm : C(Circle, ↥L.complement) := F.comp ⟨fun z => (1, z), by fun_prop⟩
  let γl : C(Circle, ↥L.complement) := F.comp ⟨fun z => (z, 1), by fun_prop⟩
  have hgF : ∀ s, g (T₀ + η + s) = γl (Circle.exp (2 * π * s)) := fun s =>
    Subtype.ext (hFs s).symm
  have hx₀ : F 1 ∈ L.upperRegion := by
    have := hgF 0
    rw [add_zero, mul_zero, Circle.exp_zero] at this
    exact this ▸ hup
  obtain ⟨e₀, gμ, -, hgμ, he₀, -⟩ := V.exists_mulEquiv_wirtingerGroup hx₀
  set m := D.arcGen ((w 0).1, D.outSlot (w 0).1 (w 0).2)
  have hμ : e₀ (L.meridian hx₀ V.generic i (T₀ + η)) = m := by
    rw [V.meridian_after_visit hx₀ hgμ (w 0) (hη _) hη0, he₀]
  have hcl : e₀ (curveClass γm) = m := by
    rw [← hμ]
    refine congrArg e₀ ?_
    let g' : C(ℝ, ↥L.complement) := γm.comp ⟨fun u => Circle.exp (2 * π * u), by fun_prop⟩
    have h0 : g' 0 = F 1 := congrArg F (show (1, Circle.exp (2 * π * 0)) = (1 : Torus) by simp)
    have h1 : g' 1 = F 1 := congrArg F (show (1, Circle.exp (2 * π * 1)) = (1 : Torus) by simp)
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γm (g := g') (zero_add 1).symm
      (fun s => by rw [zero_add]; rfl) hx₀ (h0 ▸ hx₀) (h1 ▸ hx₀)]
    exact hcircle ρ hρ (hρε.trans (min_le_right _ _)) g' hFc _ hx₀ _ _
  -- the shifted knot crosses once under at each lower visit
  have hprod : ∀ j ≤ N, D.upperProduct D.arcGen (w 0) j = overProduct w j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [upperProduct_succ, overProduct_succ, hw _ hj, ih (Nat.le_of_succ_le hj)]
  have hlong : e₀ (curveClass γl) = overProduct w N := by
    have hb : g (T₀ + η + 1) ∈ L.upperRegion := by
      rw [show g (T₀ + η + 1) = g (T₀ + η) from Subtype.ext (by rw [hg, hg, L.periodic i])]
      exact hup
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γl rfl hgF hx₀ hup hb,
      V.spanClass_shift_eq_upperProduct hx₀ hgμ (w 0) hη hη0 hρ hρgap hg hup hb, hperiod]
    refine ((map_upperProduct D e₀.toMonoidHom gμ (w 0) N).trans ?_).trans (hprod N le_rfl)
    exact congrArg (fun g => D.upperProduct g (w 0) N) (funext he₀)
  -- to the complement in the sphere
  obtain ⟨h, hh, hbij⟩ := Link.exists_complementMap_eq hcore
  have hF : ∀ p, hτ.torusToCompl p = h (F (p.1, p.1 ^ k * p.2)) := fun p =>
    Subtype.ext ((hτF p).trans (hh _).symm)
  have hy : h (F 1) = hτ.torusToCompl (1, 1) := by
    rw [hF, one_zpow, mul_one]; rfl
  let Ψ := FundamentalGroup.mapOfEq h hy
  let e := (MulEquiv.ofBijective Ψ (bijective_mapOfEq h hy (hbij _))).symm.trans e₀
  have hmer : hτ.meridianClass =
      Ψ (FundamentalGroup.mapOfEq F rfl (torusBaseClass 1 0)) := by
    rw [mapOfEq_comp h F rfl hy hy]
    exact (mapOfEq_torusBaseClass (h.comp F) hτ.meridianLoop 1 0 (fun z => by
      simp [IsTube.meridianLoop, torusCurve, hF]) hy).symm
  have hlon : hτ.longitudeClass =
      Ψ (FundamentalGroup.mapOfEq F rfl (torusBaseClass k 1)) := by
    rw [mapOfEq_comp h F rfl hy hy]
    exact (mapOfEq_torusBaseClass (h.comp F) hτ.longitudeLoop k 1 (fun z => by
      simp [IsTube.longitudeLoop, torusCurve, hF]) hy).symm
  have hem : e hτ.meridianClass = m := by
    rw [hmer, ← hcl, ← mapOfEq_torusBaseClass F γm 1 0 (fun z => by simp [γm, torusCurve]) rfl]
    exact congrArg e₀ ((MulEquiv.ofBijective Ψ _).symm_apply_apply _)
  have hel : e hτ.longitudeClass = m ^ k * overProduct w N := by
    rw [hlon, ← hlong, ← hcl,
      ← mapOfEq_torusBaseClass F γm 1 0 (fun z => by simp [γm, torusCurve]) rfl,
      ← mapOfEq_torusBaseClass F γl 0 1 (fun z => by simp [γl, torusCurve]) rfl, ← map_zpow,
      ← map_zpow, ← map_mul, ← map_mul, torusBaseClass_zpow, torusBaseClass_mul, mul_one,
      mul_zero, add_zero, zero_add]
    exact congrArg e₀ ((MulEquiv.ofBijective Ψ _).symm_apply_apply _)
  -- in first homology every arc is the meridian
  have hab : ∀ x, Abelianization.of (D.arcGen (x, 1)) = Abelianization.of m := by
    have hW := D.isWirtingerLabelling_arcGen
    have hio : ∀ x : Fin D.numCrossings × Bool, Abelianization.of (D.arcGen
        (x.1, D.outSlot x.1 x.2)) = Abelianization.of (D.arcGen (x.1, D.inSlot x.1 x.2)) := by
      rintro ⟨c, _ | _⟩
      · show Abelianization.of (D.arcGen (c, 2)) = Abelianization.of (D.arcGen (c, 0))
        rw [hW.lower c]
        split_ifs <;> simp [mul_comm]
      · cases hp : D.isPositive c <;> simp [outSlot, inSlot, hp, hW.upper]
    have hout : ∀ j ≤ N, Abelianization.of (D.arcGen ((w j).1, D.outSlot (w j).1 (w j).2)) =
        Abelianization.of m := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => rw [hio, ← hstep j hj, hW.edge, ih (Nat.le_of_succ_le hj)]
    intro c
    obtain ⟨j, hj, hwj⟩ := hvisit (c, true)
    rw [← hout j hj.le, hwj]
    cases hp : D.isPositive c <;> simp [outSlot, hp, hW.upper]
  have hnull : Abelianization.of (m ^ k * overProduct w N) = 1 := by
    have key : ∀ j, Abelianization.of (overProduct w j) =
        Abelianization.of m ^ ∑ l ∈ Finset.range j, D.longitudeExponent (w (l + 1)) := by
      intro j
      induction j with
      | zero => simp [overProduct]
      | succ j ih =>
        rw [overProduct_succ, map_mul, ih, map_zpow, hab, ← zpow_add, Finset.sum_range_succ,
          add_comm]
    rw [map_mul, map_zpow, key, ← zpow_add, neg_add_cancel, zpow_zero]
  refine ⟨τ, hτ, hori, ⟨hτ, ?_⟩, hcore, e, hem, hel⟩
  show Abelianization.of hτ.longitudeClass = 1
  have := congrArg (Abelianization.map e.symm.toMonoidHom) hnull
  rwa [map_one, Abelianization.map_of, ← hel, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] at this

end Visits

end LinkDiagram

end Canon
