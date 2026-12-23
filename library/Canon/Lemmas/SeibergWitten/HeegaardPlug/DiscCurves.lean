/-
Means along rigid discs are disjoint curves.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedChart
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeanEnds
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Means
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidDiscs
import Canon.Lemmas.HeegaardFloer.MaslovParity

/-!
# Curves of means along discs

A disc of a Heegaard diagram is turned by a half turn before it is compared with lines of the plug.
If it moves in the time, its means describe a curve between the means of its ends. These curves are
disjoint for different discs, and they have no double points.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsRigidDisc`: the discs of index one.
* `SeibergWitten.HeegaardPlug.clockPlace k`: the places of the means, together with the clocks `k`
  and their velocities.

## Main results

* `SeibergWitten.HeegaardPlug.discMeans_curves`: the curves.
* `SeibergWitten.HeegaardPlug.RigidDisc.exists_isRigidDisc`: rigid discs up to translation are
  those of the plug.
* `SeibergWitten.HeegaardPlug.isEmpty_rigidDisc_self`: none leads from a generator to itself.
-/

open Filter FloerAnalysis FloerAnalysis.Duality HeegaardFloer Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {y x : SymmetricProductSpace S g}

/-- A holomorphic disc of index one from `y` to `x` that has the multiplicity `n` at `z`. -/
def IsRigidDisc [RiemannSurface S] [Nonempty S] (a b : Fin g → Circle → S) (z : S)
    (y x : SymmetricProductSpace S g) (n : ℤ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) : Prop :=
  ∃ hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u,
    IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u ∧
    HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) y x u 1 ∧
    HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) z
      (Quot.mk _ ⟨u, hu⟩) n

/-- A disc of index one leads to another point. -/
theorem IsRigidDisc.ne [RiemannSurface S] [Nonempty S] (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {z : S} {n : ℤ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} (h : IsRigidDisc a b z y x n u)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) : x ≠ y := by
  rintro rfl
  obtain ⟨hu, -, hμ, -⟩ := h
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := hy
  choose σ hσ using hp
  choose τ hτ using hq
  obtain rfl : (fun j => a j (σ j)) = p := funext hσ
  obtain rfl : (fun j => b j (τ j)) = q := funext hτ
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpx.trans hqx.symm)
  have h := MaslovParity.negOnePow_eq_of_isMaslovIndex ha hb hab
    (φ := Quot.mk _ ⟨u, hu⟩) ⟨u, hu, rfl, hμ⟩ hpx hρ hpx hρ
  rw [Int.units_mul_self] at h
  exact absurd h (by decide)

variable {c : OpenPartialHomeomorph S ℂ} {Q : Type*}

/-- The places `(ρ, h)` of means, together with those of the clocks `k q` and their velocities. -/
def clockPlace (k : Q → Weight × PageFunction c) :
    (Weight × PageFunction c) ⊕ Q × ℕ → Weight × PageFunction c :=
  Sum.elim id fun i => (Prod.map Weight.velocity id)^[i.2] (k i.1)

/-- The velocities of the means at these places. -/
def placeVelocity (c : OpenPartialHomeomorph S ℂ) (Q : Type*) :
    (Weight × PageFunction c) ⊕ Q × ℕ → (Weight × PageFunction c) ⊕ Q × ℕ :=
  Sum.map (Prod.map Weight.velocity id) (Prod.map id (· + 1))

/-- The velocities of clocks. -/
theorem clockPlace_placeVelocity (k : Q → Weight × PageFunction c)
    (i : (Weight × PageFunction c) ⊕ Q × ℕ) :
    clockPlace k (placeVelocity c Q i) = Prod.map Weight.velocity id (clockPlace k i) := by
  obtain i | i := i
  · rfl
  · exact Function.iterate_succ_apply' _ _ _

/-- A periodic function with limits has the same limit at both ends. -/
private theorem eq_of_periodic {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X} {e e' : X}
    {τ : ℝ} (hf : Function.Periodic f τ) (hτ : τ ≠ 0) (h : Tendsto f atBot (𝓝 e))
    (h' : Tendsto f atTop (𝓝 e')) : e = e' := by
  wlog h0 : 0 < τ generalizing τ
  · exact this hf.neg (neg_ne_zero.2 hτ) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h0) hτ))
  have h1 : Tendsto (fun n : ℕ => n * τ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const h0
  have h2 := (h.comp (tendsto_neg_atTop_atBot.comp h1)).congr fun n => by
    simpa using hf.neg.nat_mul_eq n
  exact (tendsto_nhds_unique h2 tendsto_const_nhds).trans
    (tendsto_nhds_unique ((h'.comp h1).congr hf.nat_mul_eq) tendsto_const_nhds).symm

/-- The sums over the points of a disc, before they are averaged in the time. -/
private def pointSums (C : PageFunction c → ℝ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (t : ℝ) (h : PageFunction c) : ℝ :=
  C h - 4 * π * discMean u h.1 (-t)

omit [ChartedSpace ℂ S] in
private theorem discMean_const (w : SymmetricProductSpace S g) (h : S × ℝ → ℝ) (t : ℝ) :
    discMean (.const _ w) h t =
      ∫ s in (0 : ℝ)..1, ((SymmetricProductSpace.points w).map fun p => h (p, 2 - s)).sum := by
  simp [discMean, stripForm, diskExtension]

/-- The means of a translated disc. -/
theorem discMeans_eq_of_stripForm_eq (C : PageFunction c → ℝ)
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {τ : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm v (s, t) = stripForm u (s, t + τ)) (σ : ℝ) :
    discMeans C v σ = discMeans C u (σ - τ) := by
  have h1 (f : S × ℝ → ℝ) (t : ℝ) : discMean v f t = discMean u f (t + τ) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      simp only [h s hs]
  have h2 (t : ℝ) : -(t + σ) + τ = -(t + (σ - τ)) := by ring
  simp only [discMeans, h1, h2]

/-- The means of a disc that does not move. -/
theorem discMeans_const (C : PageFunction c → ℝ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {w : SymmetricProductSpace S g}
    (h : ∀ z, u z = w) (τ : ℝ) : discMeans C u τ = discMeans C (.const _ w) 0 := by
  obtain rfl : u = .const _ w := ContinuousMap.ext h
  simp only [discMeans, discMean_const]

variable [RiemannSurface S] [Nonempty S] [CompactSpace S]
  {u : Q → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The sums over the points determine a disc up to the time. -/
private theorem stripForm_eq_of_pointSums (hc : closedBall 0 1 ⊆ c.target)
    (hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet b))
    {x' y' : SymmetricProductSpace S g}
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u)
    (hu' : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y' x' u')
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hJ' : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u')
    {C : PageFunction c → ℝ} {τ : ℝ} (h : ∀ t, pointSums C u t = pointSums C u' (t - τ)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm u (s, t) = stripForm u' (s, t + τ) := by
  refine stripForm_eq_of_discMean hu hu' hJ hJ'
    ((isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono hc)).isClosed hcb
    fun k h1 h2 h3 t => ?_
  have h4 := congrFun (h (-t)) ⟨k, h1, h2, h3⟩
  convert mul_left_cancel₀ (by positivity) (sub_right_injective h4) using 2 <;> ring

/-- **The means of discs** are disjoint curves without double points. -/
theorem discMeans_curves (hc : closedBall 0 1 ⊆ c.target)
    (hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet b)) (hxy : x ≠ y)
    (hx : x ∈ torus fun j => range (b j)) (hy : y ∈ torus fun j => range (b j))
    (hu : ∀ q, IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x (u q))
    (hJ : ∀ q, IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) (u q))
    (hi : ∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q')
    (C : PageFunction c → ℝ) (k : Q → Weight × PageFunction c) :
    let e (w : SymmetricProductSpace S g) i := discMeans C (.const _ w) 0 (clockPlace k i)
    let f (q : Q) (τ : ℝ) i := discMeans C (u q) τ (clockPlace k i)
    e x ≠ e y ∧ (∀ q i τ, HasDerivAt (fun τ => f q τ i) (f q τ (placeVelocity c Q i)) τ) ∧
      (∀ q, Tendsto (f q) atBot (𝓝 (e x)) ∧ Tendsto (f q) atTop (𝓝 (e y))) ∧
      Function.Injective (fun p : Q × ℝ => f p.1 p.2) ∧ ∀ q τ, f q τ ≠ e x ∧ f q τ ≠ e y := by
  intro e f
  -- the sums of the ends and of the discs
  let E (w : SymmetricProductSpace S g) := pointSums C (.const _ w) 0
  have hE (w : SymmetricProductSpace S g) (t : ℝ) : pointSums C (.const _ w) t = E w := by
    funext h
    simp only [E, pointSums, discMean_const]
  have he (w : SymmetricProductSpace S g) : e w = (means fun _ => E w) ∘ clockPlace k := by
    rw [← show (fun t => pointSums C (.const _ w) (t + 0)) = fun _ => E w from
      funext fun t => hE w _]
    rfl
  have hEc (w : SymmetricProductSpace S g) (h : PageFunction c) :
      Continuous fun t => (fun _ : ℝ => E w) t h := continuous_const
  have h1 (q : Q) (h : PageFunction c) := continuous_discMean (hu q) h.2.1.continuous
  have hF (q : Q) (h : PageFunction c) : Continuous fun t => pointSums C (u q) t h :=
    continuous_const.sub (continuous_const.mul ((h1 q h).1.comp continuous_neg))
  have hFτ (q : Q) (τ : ℝ) (h : PageFunction c) : Continuous fun t => pointSums C (u q) (t + τ) h :=
    (hF q h).comp (continuous_add_const τ)
  have hlim (q : Q) : Tendsto (pointSums C (u q)) atBot (𝓝 (E x)) ∧
      Tendsto (pointSums C (u q)) atTop (𝓝 (E y)) := by
    simp only [← discMean_const _ _ (-0)] at h1
    exact ⟨tendsto_pi_nhds.2 fun h =>
        (((h1 q h).2.2.comp tendsto_neg_atBot_atTop).const_mul _).const_sub _,
      tendsto_pi_nhds.2 fun h =>
        (((h1 q h).2.1.comp tendsto_neg_atTop_atBot).const_mul _).const_sub _⟩
  -- the means determine them
  have hinj {f₁ f₂ : ℝ → PageFunction c → ℝ} (h₁ : ∀ h, Continuous fun t => f₁ t h)
      (h₂ : ∀ h, Continuous fun t => f₂ t h)
      (h : means f₁ ∘ clockPlace k = means f₂ ∘ clockPlace k) : f₁ = f₂ :=
    (means_of_continuous h₁ h₂).1 (funext fun i => congrFun h (.inl i))
  have hxy' : E x ≠ E y := fun h => by
    have h2 {w : SymmetricProductSpace S g} (hw : w ∈ torus fun j => range (b j)) :
        IsWhitneyDisk (torus fun j => range (b j)) (torus fun j => range (b j)) w w (.const _ w) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hw, fun _ _ _ => hw⟩
    have h3 := stripForm_eq_of_pointSums (τ := 0) hc hcb (h2 hx) (h2 hy)
      (PlaneModel.isHolomorphicDisk_constDisk _ _) (PlaneModel.isHolomorphicDisk_constDisk _ _)
      (fun t => ((hE x t).trans h).trans (hE y _).symm) 0 ⟨le_rfl, zero_le_one⟩ 0
    exact hxy (by simpa [stripForm, diskExtension] using h3)
  have hper {q : Q} {τ : ℝ} (h : Function.Periodic (pointSums C (u q)) τ) : τ = 0 :=
    by_contra fun h0 => hxy' (eq_of_periodic h h0 (hlim q).1 (hlim q).2)
  have hend (w : SymmetricProductSpace S g) (q : Q) (τ : ℝ) : f q τ ≠ e w := fun h => by
    have h2 (t : ℝ) := congrFun (hinj (hFτ q τ) (hEc w) (h.trans (he w))) (t - τ)
    simp only [sub_add_cancel] at h2
    exact one_ne_zero (hper (q := q) fun t => (h2 _).trans (h2 t).symm)
  refine ⟨fun h => hxy' (congrFun (hinj (hEc x) (hEc y) ((he x).symm.trans (h.trans (he y)))) 0),
    fun q i τ => ?_, fun q => ?_, ?_, fun q τ => ⟨hend x q τ, hend y q τ⟩⟩
  · have h2 := (means_of_continuous (hF q) (hF q)).2.2.1 (clockPlace k i) τ
    rwa [← clockPlace_placeVelocity] at h2
  · have h2 := (means_of_continuous (hF q) (hF q)).2.2.2
    rw [he, he]
    exact ⟨tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 ((h2 _).1 (hlim q).1) _,
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 ((h2 _).2 (hlim q).2) _⟩
  · rintro ⟨q, τ⟩ ⟨q', τ'⟩ h
    have h2 := congrFun (hinj (hFτ q τ) (hFτ q' τ') h)
    obtain rfl : q = q' := hi _ _ (τ - τ')
      (stripForm_eq_of_pointSums hc hcb (hu q) (hu q') (hJ q) (hJ q') fun t => by
        convert h2 (t - τ) using 2 <;> ring)
    have h3 := hper (q := q) (τ := τ - τ') fun t => by
      convert h2 (t - τ') using 2 <;> ring
    rw [sub_eq_zero.1 h3]

end Curves

section Diagram

/-- A half turn reverses the translations. -/
private theorem stripForm_halfTurn_translate {X : Type*} [TopologicalSpace X]
    (v : C(closedBall (0 : ℂ) 1, X)) (τ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    stripForm (halfTurn (translate τ v)) (s, t) = stripForm (halfTurn v) (s, t - τ) := by
  have h (t : ℝ) : (s, t) ∈ strip := ⟨hs, trivial⟩
  rw [StripTurn.stripForm_halfTurn _ (h _), StripTurn.stripForm_halfTurn _ (h _),
    NICE.stripForm_translate _ _ (StripTurn.turn_mem_strip_iff.2 (h _)), StripTurn.turn_apply,
    StripTurn.turn_apply, neg_sub, neg_add_eq_sub]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {s : Manifold.VectorFieldClass (𝓡 3) Y}

private theorem RigidDisc.ext {x y : E.spinGenerators s} {n : ℤ} {q q' : RigidDisc x y n}
    (h : q.1.1.1 = q'.1.1.1)
    (h' : (q.1.2 : Set C(closedBall (0 : ℂ) 1, E.SymProduct)) = q'.1.2) : q = q' := by
  obtain ⟨⟨⟨φ, _⟩, O, _⟩, _⟩ := q
  obtain ⟨⟨⟨φ', _⟩, O', _⟩, _⟩ := q'
  obtain rfl : φ = φ' := h
  obtain rfl : O = O' := h'
  rfl

/-- **Rigid discs up to translation** have representatives for the plug. -/
theorem RigidDisc.exists_isRigidDisc (x y : E.spinGenerators s) (n : ℤ) :
    ∃ u : RigidDisc x y n → C(closedBall (0 : ℂ) 1, E.SymProduct),
      (∀ q, halfTurn (u q) ∈ (q.1.2 : Set C(closedBall (0 : ℂ) 1, E.SymProduct)) ∧
        IsRigidDisc E.upper E.lower E.basepoint y.1.1 x.1.1 n (u q)) ∧
      (∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q') ∧
      ∀ v, IsRigidDisc E.upper E.lower E.basepoint y.1.1 x.1.1 n v → ∃ q τ, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t, stripForm v (s, t) = stripForm (u q) (s, t + τ) := by
  have : IsManifold 𝓘(ℂ, Fin (E.genus + 1 - 1) → ℂ) 1 E.SymProduct :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨hl, hup, hc⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower)
    (b := E.upper) fun _ _ => ⟨rfl, rfl⟩
  choose v hv hvO using fun q : RigidDisc x y n => q.1.2.2
  refine ⟨fun q => halfTurn (v q), fun q => ⟨?_, ?_⟩, fun q q' τ h => ?_,
    fun w ⟨hw, hJ, hμ, hn⟩ => ?_⟩
  · rw [halfTurn_halfTurn, hvO]
    exact IsTranslate.refl _
  · obtain ⟨-, hu, hq, hJ⟩ := hv q
    refine ⟨isWhitneyDisk_halfTurn hu, isHolomorphicDisk_halfTurn (fun _ _ => rfl) hJ,
      hasMaslovIndex_halfTurn SymmetricProductSpace.mk_eq_mk_iff hl hup hc hu ?_,
      (hasClassMultiplicity_classEquiv_iff (Quot.mk _ ⟨v q, hu⟩) n).2 (hq ▸ q.2)⟩
    obtain ⟨μ, hμ, -⟩ := ClassMaslov.exists_maslovIndex_family SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
      hl hup (ContinuousMap.HomotopicWith.refl _ hu)
    rwa [(DiagramClasses.existsUnique_hasClassMaslovIndex hl hup hc q.1.1.1).unique q.1.1.2
      ⟨_, hu, hq, hμ⟩]
  · obtain ⟨-, hu, hq, -⟩ := hv q
    obtain ⟨-, hu', hq', -⟩ := translate_mem_moduliSpace (hv q') (-τ)
    have h1 : v q = translate (-τ) (v q') := by
      rw [← halfTurn_halfTurn (v q), ← halfTurn_halfTurn (translate (-τ) (v q'))]
      refine congrArg halfTurn (GLUB.eq_of_stripForm_eq (isWhitneyDisk_halfTurn hu)
        (isWhitneyDisk_halfTurn hu') fun p hp => (h _ hp.1 p.2).trans ?_)
      exact ((stripForm_halfTurn_translate _ _ hp.1 _).trans (by rw [sub_neg_eq_add])).symm
    refine RigidDisc.ext (hq.symm.trans ?_) ?_
    · rw [← hq']
      simp only [h1]
    · rw [hvO, hvO, h1]
      exact (GLUB.isTranslate_translate _ _).setOf_eq
  · let q : RigidDisc x y n := ⟨⟨⟨Quot.mk _ ⟨halfTurn w, isWhitneyDisk_halfTurn hw⟩, _, _, rfl,
        hasMaslovIndex_halfTurn SymmetricProductSpace.mk_eq_mk_iff hup hl (crosses_symm hc) hw hμ⟩,
      {v | IsTranslate (halfTurn w) v}, halfTurn w,
        ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, _, rfl,
          isHolomorphicDisk_halfTurn (fun _ _ => rfl) hJ⟩, rfl⟩,
      (hasClassMultiplicity_classEquiv_iff (Quot.mk _ ⟨w, hw⟩) n).2 hn⟩
    have h1 : halfTurn w ∈ {v' | IsTranslate (v q) v'} := hvO q ▸ IsTranslate.refl _
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq h1
    refine ⟨q, -τ, fun s hs t => ?_⟩
    rw [← halfTurn_halfTurn w, ← hτ, stripForm_halfTurn_translate _ _ hs, sub_eq_add_neg]

/-- **No rigid disc** leads from a generator to itself. -/
theorem isEmpty_rigidDisc_self (x : E.spinGenerators s) (n : ℤ) : IsEmpty (RigidDisc x x n) := by
  obtain ⟨hl, hup, hc⟩ := DiagramClasses.isCurveFamily_and_crosses E.isDiagram (a := E.lower)
    (b := E.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨u, hu, -⟩ := RigidDisc.exists_isRigidDisc x x n
  exact ⟨fun q => (hu q).2.ne hup hl (crosses_symm hc) ⟨x.1.2.2, x.1.2.1⟩ rfl⟩

end Diagram

end SeibergWitten.HeegaardPlug
