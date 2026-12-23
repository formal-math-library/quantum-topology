/-
The orientation of a triangle with a strip of a joining glued at its last corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Sides
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilySign

/-!
# The law of gluing for strips of a joining

At the last corner of a triangle a strip is glued whose structures depend on the time: they lead
from the path of the corner to another one.  For long necks the family over the triangle that
consists of the two families is tamed and the orientations multiply, as they do for a strip of the
path of the corner.

## Main results

* `RefinedNotions.isFredholmField_familyLead`: the field of a tamed joining is Fredholm.
* `RefinedNotions.eventually_transportSign_scaled_joining`: the transport along the scaling.
* `RefinedNotions.exists_triangleOrientationSign_glueJoining`: the law of gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Punctured (moveTime)
open FloerAnalysis.Orientation (IsTamedJoining IsSignSystem familyLead familyScaling
  familyScaling_zero familySign familySign_eq fieldOperator complexPath gaugeSign FramedTori
  orientationSign_complexPath isContinuousFamily_const two_lt_four four_ne_top IsFredholmField
  IsSupContinuous IsTamedPath hasUniformDerivBounds_coefficients)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleStatic triangleOperator
  triangleSections triangleTargets triangleForms triangleStrip)
open FarFloer.ContactIndependence.TriangleOrientation (glueOutgoing outgoingBorder)
open FarFloer.Signs

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

section Point

variable {q r : StripRep d X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ × ℝ} (t : ℝ)

/-- The scaled structure in the frame at a point reads the map, the frames and the family there. -/
theorem frameStructure_scaled_congr (hm : q.map p = r.map p) (hf : q.frame p = r.frame p)
    (hc : q.coframe p = r.coframe p) (hK : K (stripPoint p) = K' (stripPoint p)) :
    FarFloer.ContactIndependence.frameStructure q (scaledFamily t K) p =
      FarFloer.ContactIndependence.frameStructure r (scaledFamily t K') p := by
  rw [frameStructure_congr_point hm hf hc]
  show (r.coframe p).comp ((FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) t
    (FloerAnalysis.Scaling.modelMap (K (stripPoint p) (r.map p)))).comp (r.frame p)) = _
  rw [hK]
  rfl

/-- A moved potential reads the representative and the family at the point. -/
theorem scaledTriangleRep_potential_family_congr (hm : q.map p = r.map p)
    (hf : q.frame p = r.frame p) (hc : q.coframe p = r.coframe p)
    (hp : q.potential p = r.potential p) (hK : K (stripPoint p) = K' (stripPoint p)) :
    (scaledTriangleRep q K t).potential p = (scaledTriangleRep r K' t).potential p := by
  have h : FarFloer.ContactIndependence.frameStructure q K p =
      FarFloer.ContactIndependence.frameStructure r K' p := by
    rw [frameStructure_congr_point hm hf hc]
    show (r.coframe p).comp
      ((K (stripPoint p) (r.map p) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p)) = _
    rw [hK]
    rfl
  show q.potential p + _ = r.potential p + _
  rw [hp, h, frameStructure_scaled_congr t hm hf hc hK]

end Point

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **The field of a tamed joining** in the frame of a representative is Fredholm. -/
theorem isFredholmField_familyLead {Ta Tb : Set X} {F : FramedTori (d := d) Ta Tb}
    {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {M : ℝ} {a b : X} {φ : WhitneyClass Ta Tb a b}
    {r : StripRep d X} (hS : IsTamedJoining Ta Tb S M) (hF : F.ExtendsLocally) (hr : r.IsOver φ) :
    IsFredholmField 4 two_lt_four four_ne_top (familyLead r S) r.potential := by
  have hA := (hS.hasBoundedDeriv_lead hr).uniform
  have hB := (hasUniformDerivBounds_coefficients hr (hS.tamed M).1).2
  obtain ⟨C, -, hC⟩ := hA.exists_norm_le
  obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
  exact ⟨(hA.1 ()).continuousOn, (hB.1 ()).continuousOn,
    ⟨max C C', fun p hp => ⟨(hC () p hp).trans (le_max_left _ _),
      (hC' () p hp).trans (le_max_right _ _)⟩⟩,
    hS.realises two_lt_four four_ne_top hF hr, hS.isFredholm two_lt_four four_ne_top hF hr⟩

variable {Tα Tβ Tγ : Set X} {x y v v' : X} {r r' : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {L : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {b b' : StripBorder d} {M R : ℝ}

/-- **Transport along the scaling with a strip of a joining at an outer end.**  A triangle that
agrees with the representative `r` up to the time `3T/2` of the end `σ` and with the moved strip
`r'` from the time `T/2` on, for a family that agrees with `K` and with the moved joining there,
transports the appended borders by the product of the two transported signs. -/
theorem eventually_transportSign_scaled_joining {σ : ℤˣ} {Ta Tb : Set X}
    {F' : FramedTori (d := d) Ta Tb} {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {a e : X}
    {φ : WhitneyClass Ta Tb a e} (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hF : F.ExtendsLocally)
    (hL : ∀ᶠ T in atTop, IsTamedTriangleFamily Tα Tβ Tγ (L T))
    (hS : IsTamedJoining Ta Tb S M) (hF' : F'.ExtendsLocally) (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) {Q : ℝ → StripRep d X}
    (hagree : ∀ᶠ T in atTop, ∀ p ∈ interior strip,
      (((σ : ℤ) : ℝ) * p.2 ≤ 3 * T / 2 → ((Q T).map p = r.map p ∧ (Q T).frame p = r.frame p ∧
        (Q T).coframe p = r.coframe p ∧ (Q T).potential p = r.potential p) ∧
        L T (stripPoint p) = K (stripPoint p)) ∧
      (T / 2 ≤ ((σ : ℤ) : ℝ) * p.2 →
        ((Q T).map p = r'.map (moveTime (sideShift σ T) p) ∧
          (Q T).frame p = r'.frame (moveTime (sideShift σ T) p) ∧
          (Q T).coframe p = r'.coframe (moveTime (sideShift σ T) p) ∧
          (Q T).potential p = r'.potential (moveTime (sideShift σ T) p)) ∧
        L T (stripPoint p) = S (moveTime (sideShift σ T) p).2 (moveTime (sideShift σ T) p).1))
    {f f' : StripBorder d}
    (hf : f.IsFraming (triangleScalingOperator r K 0) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hf' : f'.IsFraming (r'.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : b'.IsFraming (fieldOperator (familyLead r' S) r'.potential) (stripSections d)
      (stripTargets d) (stripForms d))
    {τ τ' : ℤ}
    (hσ : TransportSign (triangleScalingOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d) f b τ)
    (hσ' : TransportSign (familyScaling r' S) (stripSections d) (stripTargets d) (stripForms d)
      f' b' τ') (x₁ y₁ v₁ : X) :
    ∀ᶠ T in atTop, ∀ χ : TriangleClass Tα Tβ Tγ x₁ y₁ v₁, IsOverTriangle (Q T) (L T) χ →
      TransportSign (triangleScalingOperator (Q T) (L T)) (triangleSections d) (triangleTargets d)
          (triangleForms d) (f.append (sideBorder σ f' T)) (b.append (sideBorder σ b' T))
          ((-1) ^ (f.m * (f'.m + f'.n) + b.m * (b'.m + b'.n)) * τ * τ') ∧
        (f.append (sideBorder σ f' T)).IsFraming (triangleScalingOperator (Q T) (L T) 0)
          (triangleSections d) (triangleTargets d) (triangleForms d) := by
  set A' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun c =>
    familyLead r' fun t => FloerAnalysis.Scaling.scaledPath (fun _ _ => c) (S t)
  set good : Set ℝ := {T | IsTamedTriangleFamily Tα Tβ Tγ (L T) ∧
    ∃ χ : TriangleClass Tα Tβ Tγ x₁ y₁ v₁, IsOverTriangle (Q T) (L T) χ}
  have hfield : ∀ {N : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x y v : X}
      {χ : TriangleClass Tα Tβ Tγ x y v} {q : StripRep d X}, IsTamedTriangleFamily Tα Tβ Tγ N →
      IsOverTriangle q N χ → ∀ c ∈ Icc (0 : ℝ) 1,
        IsTriangleField
          (FarFloer.ContactIndependence.frameStructure (scaledTriangleRep q N c) (scaledFamily c N))
          (scaledTriangleRep q N c).potential ∧ (triangleScalingMap q N c).IsFredholm :=
    fun hN hq c hc => ⟨(hN.scaled hc).isTriangleField hF (hN.isOverTriangle_scaled hq hc),
      (hN.scaled hc).isFredholm hF (hN.isOverTriangle_scaled hq hc)⟩
  -- the strip
  have hadm : ∀ c ∈ Icc (0 : ℝ) 1,
      IsFredholmField 4 two_lt_four four_ne_top (A' c) r'.potential := fun c hc =>
    isFredholmField_familyLead (hS.scaled hc) hF' hr'
  have hcA : IsSupContinuous A' (Icc 0 1) :=
    hS.isSupContinuous_scaled (r := fun _ => r') (g := fun _ : ℝ => (0 : ℝ)) isCompact_Icc
      continuousOn_id (mapsTo_id _) continuousOn_const (fun _ _ => left_mem_Icc.2 zero_le_one)
      (fun _ _ => hr') (isContinuousFamily_const hr')
  have hcB : IsSupContinuous (fun _ : ℝ => r'.potential) (Icc 0 1) :=
    fun τ₀ _ ε hε => Eventually.of_forall fun τ p _ => by simpa using hε.le
  obtain ⟨C, -, hC⟩ := hK.exists_bound_scaled hr
  obtain ⟨C', -, hC'⟩ := hcA.exists_bound isCompact_Icc
    fun c hc => (hadm c hc).exists_bound.imp fun _ h p hp => (h p hp).1
  have hint : ∀ p ∈ interior strip, p ∈ triangleStrip := fun p hp => by
    refine ⟨interior_subset hp, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    subst h
    rw [strip, interior_prod_eq, interior_Icc] at hp
    exact lt_irrefl _ hp.1.1
  have main := exists_transportSign_sideFields (σ := σ) (r := max (max C C') 0)
    (l := atTop ⊓ 𝓟 good)
    (A := fun c =>
      FarFloer.ContactIndependence.frameStructure (scaledTriangleRep r K c) (scaledFamily c K))
    (B := fun c => (scaledTriangleRep r K c).potential)
    (A' := A') (B' := fun _ => r'.potential)
    (AT := fun T c => FarFloer.ContactIndependence.frameStructure (scaledTriangleRep (Q T) (L T) c)
      (scaledFamily c (L T)))
    (BT := fun T c => (scaledTriangleRep (Q T) (L T) c).potential)
    (le_max_right _ _) (fun c hc => hfield hK hr c hc)
    (hK.continuousOn_triangleFieldMap_scaled hF hr) hadm hcA hcB
    (fun c hc p hp w =>
      ((FarFloer.ContactIndependence.frameStructure r (scaledFamily c K) p).le_opNorm w)
      |>.trans (mul_le_mul_of_nonneg_right
        (((hC c hc p (hint p hp)).trans (le_max_left _ _)).trans (le_max_left _ _))
        (norm_nonneg w)))
    (fun c hc p hp w => ((A' c p).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      (((hC' c hc p hp).trans (le_max_right _ _)).trans (le_max_left _ _)) (norm_nonneg w)))
    (eventually_inf_principal.2 <| Eventually.of_forall fun T ⟨hT, χ, hχ⟩ =>
      ⟨fun c hc => hfield hT hχ c hc, hT.continuousOn_triangleFieldMap_scaled hF hχ⟩)
    (((hagree.and (eventually_ge_atTop 2)).filter_mono inf_le_left).mono
      fun T ⟨hT, hT2⟩ c _ p hp => ⟨fun h => ?_, fun h => ?_⟩)
    hf (by
      show b.IsFraming (triangleScalingOperator r K 1) _ _ _
      rw [show triangleScalingOperator r K 1 = triangleOperator r K from
        hK.triangleOperator_scaled_one hr]
      exact hb)
    (by
      show f'.IsFraming (familyScaling r' S 0) _ _ _
      rw [familyScaling_zero]
      exact hf')
    (by
      show b'.IsFraming (familyScaling r' S 1) _ _ _
      rw [hS.familyScaling_one]
      exact hb')
    hσ hσ' inf_le_left
  · refine ((eventually_inf_principal.1 main).and hL).mono fun T ⟨hT, hLT⟩ χ hχ => ?_
    exact (hT ⟨hLT, χ, hχ⟩).1
  · obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := (hT p hp).1 h
    exact ⟨frameStructure_scaled_congr c e1 e2 e3 e5,
      scaledTriangleRep_potential_family_congr c e1 e2 e3 e4 e5⟩
  · obtain ⟨⟨e1, e2, e3, e4⟩, e5⟩ := (hT p hp).2 h
    refine ⟨frameStructure_scaledFamily_eq_lead e1 e2 e3 e5 c, ?_⟩
    rw [scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate (p := p) ?_)]
    · exact e4
    · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The moved representative reads the family only near the middle corner. -/
theorem scaledTriangleRep_congr_family {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : ∀ p : ℝ × ℝ, |p.2| < 1 → K (stripPoint p) = K' (stripPoint p)) (r : StripRep d X) (t : ℝ) :
    scaledTriangleRep r K t = scaledTriangleRep r K' t := by
  have e : (scaledTriangleRep r K t).potential = (scaledTriangleRep r K' t).potential := by
    funext p
    rcases le_or_gt 1 |p.2| with hp | hp
    · rw [scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate hp),
        scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate hp)]
    · exact scaledTriangleRep_potential_family_congr t rfl rfl rfl rfl (h p hp)
  exact congrArg (fun B => ((r.map, r.frame, r.coframe, B) : StripRep d X)) e

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At a static last corner the triangle and a static strip with the same frames agree. -/
theorem eq_outgoing_seam {w w' : X} {ψ : TriangleClass Tα Tβ Tγ x y w}
    {φ : WhitneyClass Tα Tγ w w'} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hr : IsOverTriangle r K ψ) (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R)
    (hst' : r'.IsStaticBeyond R) (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t t' : ℝ} (ht : R ≤ t) (ht' : t' ≤ -R) :
    r.map (u, t) = r'.map (u, t') ∧ r.frame (u, t) = r'.frame (u, t') ∧
      r.coframe (u, t) = r'.coframe (u, t') ∧ r.potential (u, t) = r'.potential (u, t') := by
  have hR1 : 1 ≤ R := hst.1
  obtain ⟨φr, hφr⟩ := exists_isOver_rightFold hr (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hl : ∀ (u : ℝ) {t : ℝ}, R ≤ t → rightFold (1 / 4) (u, t) = (u, t) := fun u {t} ht =>
    (rightFold_eq (by norm_num) (by norm_num) _).1 (Or.inl (by show _ ≤ t; linarith))
  have h := eq_of_common_end hφr hr' hφr.2.2.2.2.2.2 hr'.2.2.2.2.2.1 (M := R)
    (fun w hw a a' ha ha' => by
      obtain ⟨c1, c2, -, c4⟩ := (still_of_isTriangleStatic hr hst hw (t := a) (t' := a')).1 1
        ha ha'
      simp only [Units.val_one, Int.cast_one, one_mul] at ha ha'
      simp only [reparam, StripRep.map, StripRep.frame, StripRep.potential, Function.comp_apply,
        hl w ha, hl w ha']
      exact ⟨c1, c2, c4⟩)
    (fun w _ a a' ha ha' => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at ha ha'
      exact hst' w a a' (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
        (ha.trans (neg_le_abs a)) (ha'.trans (neg_le_abs a')))
    (fun w hw => by
      simp only [reparam, StripRep.frame, Function.comp_apply, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, hl w le_rfl]
      exact hseam w hw)
    hu (t := t) (t' := t') (by simpa using ht) (by simp; linarith)
  simpa only [reparam, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
    Function.comp_apply, hl u ht] using h

variable {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **The law of gluing for strips of a joining.**  The strip `r'` of the joining `S` of the path at
the last corner is glued to the triangle `r` there, for the families `L T` over the triangle that
are `K` up to late times and then the moved joining.  For long necks the orientations multiply. -/
theorem exists_triangleOrientationSign_glueJoining [T2Space X] (hs : IsSignSystem s)
    (hins : IsNormalised s) (hsgn : IsTriangleSignSystem s sgn) (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath Tα Tγ J)
    (hI : complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hL : ∀ᶠ T in atTop, IsTamedTriangleFamily Tα Tβ Tγ (L T))
    {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hS : IsTamedJoining Tα Tγ S M)
    (hLc : ∀ᶠ T in atTop, ∀ p : ℝ × ℝ, |p.2| < 1 → L T (stripPoint p) = K (stripPoint p))
    (hLK : ∀ᶠ T in atTop, ∀ p ∈ strip, p.2 ≤ 3 * T / 2 → L T (stripPoint p) = K (stripPoint p))
    (hLS : ∀ᶠ T in atTop, ∀ p ∈ strip, T / 2 ≤ p.2 → L T (stripPoint p) = S (p.2 - 2 * T) p.1)
    {w w' : ↥(Tα ∩ Tγ)} {ψ : TriangleClass Tα Tβ Tγ x y w} {φ : WhitneyClass Tα Tγ (w : X) w'}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hr : IsOverTriangle r K ψ)
    (hr' : r'.IsOver φ) (hst : IsTriangleStatic r K Jab Jbc Jac R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ u ∈ Icc (0 : ℝ) 1, r.frame (u, R) = r'.frame (u, -R))
    (hb : b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (fieldOperator (familyLead r' S) r'.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ χ : TriangleClass Tα Tβ Tγ x y w',
      IsOverTriangle (glueOutgoing r r' T) (L T) χ →
        triangleOrientationSign sgn F x y w' (L T) (glueOutgoing r r' T)
            (b.append (outgoingBorder b' T)) =
          StripRep.gluingSign b b' (triangleOrientationSign sgn F x y w K r b *
            familySign (orientationOfSigns hs hins hF.2.2 h𝒥) φ r' S b') := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := hK.isOverTriangle_scaled hr m0
  have hIt := h𝒥 _ hI
  have hfam := fun {N : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x y v : X}
    {χ : TriangleClass Tα Tβ Tγ x y v} {q : StripRep d X} (hN : IsTamedTriangleFamily Tα Tβ Tγ N)
    (hq : IsOverTriangle q N χ) => isTriangleFredholmFamily_scaling hN hF hq
  obtain ⟨k, k', G, G', f, f', ρ, hG, hG', hf, hf', -, -, T₁, hT₁⟩ :=
    exists_base_outgoing hIt hF hs hsgn h0 hr' hst hst' hseam
  obtain ⟨τ, hτ⟩ := (hfam hK hr).exists_transportSign f b
  obtain ⟨τ', hτ'⟩ := hS.exists_transportSign_familyScaling hF.2.2 hr' f' b'
  have hR1 : 1 ≤ R := hst.1
  have hmain := eventually_transportSign_scaled_joining (σ := 1) hK hF hL hS hF.2.2 hr hr'
    (Q := glueOutgoing r r') (by
      filter_upwards [eventually_ge_atTop (2 * R), hLK, hLS] with T hT hTK hTS p hp
      have hp0 : p ∈ strip := interior_subset hp
      have hsh : moveTime (sideShift 1 T) p = (p.1, p.2 - 2 * T) := by
        simp [moveTime, sideShift]
      rw [hsh]
      simp only [Units.val_one, Int.cast_one, one_mul]
      refine ⟨fun h => ⟨?_, hTK p hp0 h⟩, fun h => ⟨?_, hTS p hp0 h⟩⟩
      · by_cases hle : T ≤ p.2
        · obtain ⟨c1, c2, c3, c4⟩ := eq_outgoing_seam hr hr' hst hst' hseam hp0.1
            (t := p.2) (t' := p.2 - 2 * T) (by linarith) (by linarith)
          simpa [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle] using ⟨c1.symm, c2.symm, c3.symm, c4.symm⟩
        · simp [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle]
      · by_cases hle : T ≤ p.2
        · simp [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle]
        · have e := eq_outgoing_seam hr hr' hst hst' hseam hp0.1
            (t := p.2) (t' := p.2 - 2 * T) (by linarith) (by linarith [not_le.1 hle])
          simpa [glueOutgoing, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
            hle] using e)
    hf hb hf' hb' hτ hτ' x y w'
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hmain.and (hL.and hLc))
  refine ⟨max T₁ T₂, fun T hT χ hχ => ?_⟩
  obtain ⟨hTm, hLT, hc⟩ := hT₂ T ((le_max_right _ _).trans hT)
  obtain ⟨hσg, hfg⟩ := hTm χ hχ
  rw [sideBorder_one] at hfg
  rw [sideBorder_one, sideBorder_one] at hσg
  have h0χ := hLT.isOverTriangle_scaled hχ m0
  have erep := scaledTriangleRep_congr_family hc (glueOutgoing r r' T) 0
  have h0χ' := h0χ
  rw [erep, scaledFamily_zero_eq (L T) K] at h0χ'
  obtain ⟨G'', hG'', hv⟩ := hT₁ T ((le_max_left _ _).trans hT) χ h0χ'
  rw [← erep] at hG'' hv
  have hms := hsgn.isModelSign
  have hlin := (hS.realises two_lt_four four_ne_top hF.2.2 hr').isLinearMap
  have hstrip : familySign (orientationOfSigns hs hins hF.2.2 h𝒥) φ r' S b' =
      τ' * gaugeSign s F.ac r' (w : X) w' k' G' f' := by
    rw [familySign_eq hI hF.2.2 hS hr' hf' hτ']
    exact congrArg _ (orientationSign_complexPath hIt hF.2.2 hr' hs.isModelSign hG' hf')
  rw [triangleOrientationSign_eq h0χ (hfam hLT hχ) hms hG'' hfg hσg, hv,
    triangleOrientationSign_eq h0 (hfam hK hr) hms hG hf hτ, hstrip,
    FloerAnalysis.Orientation.gluingSign_eq_pow fun hd =>
      FloerAnalysis.Orientation.IsFraming.even_of_dim_zero hd hlin hb',
    pow_add]
  rcases neg_one_pow_eq_or ℤ (f.m * (f'.m + f'.n)) with h | h <;> rw [h] <;> ring

end RefinedNotions
