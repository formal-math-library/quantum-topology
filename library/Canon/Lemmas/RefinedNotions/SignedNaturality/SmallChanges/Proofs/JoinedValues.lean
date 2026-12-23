/-
Functions of paths with one value near joined paths without low discs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.HatDatum
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.StripChanges

/-!
# Values near joined paths

Let a function be given on the paths over marked surfaces that are regular in low index.  If it is
constant near each continuous curve of paths without low discs, and does not depend on the data,
then it has one value near any two joined paths of this kind.

## Main definitions

* `RefinedNotions.SignedNaturality.HasValueNear`: the value of a function near a path.
* `RefinedNotions.SignedNaturality.IsConstantNear`: the condition on the function.

## Main result

* `RefinedNotions.SignedNaturality.HatDatum.IsJoined.exists_hasValueNear`: joined paths.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {S : Set D.Generator} {m : Fin D.k} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {α : Type*} {f : ∀ {X : MarkedSurface D.Surface}, PathDatum S X → α}

variable (f) in
/-- Near the path `P` of the data `A` the function `f` has the value `a`. -/
def HasValueNear (A : AnalyticData D) {X : MarkedSurface D.Surface} (P : SurfacePath D X) (a : α) :
    Prop :=
  ∃ O ∈ 𝓝 P, ∀ r : LowPath A 3 S X, r.1 ∈ O → f ⟨A, r⟩ = a

/-- There is only one such value. -/
theorem HasValueNear.eq {A : AnalyticData D} {X : MarkedSurface D.Surface} {P : SurfacePath D X}
    {a b : α} (h : HasValueNear f A P a) (h' : HasValueNear f A P b)
    (hP : (markedData X A).IsPath P) : a = b := by
  obtain ⟨O, hO, h⟩ := h
  obtain ⟨O', hO', h'⟩ := h'
  obtain ⟨r, hr, hr'⟩ := exists_lowPath_mem S hP (inter_mem hO hO')
  exact (h r hr).symm.trans (h' r hr')

variable (f m) in
/-- The function `f` of paths is *constant near paths without low discs*: along continuous curves of
such paths, and it does not depend on the data. -/
structure IsConstantNear : Prop where
  data {A A' : AnalyticData D} {X : MarkedSurface D.Surface} {P : SurfacePath D X} (h h') :
    f (X := X) ⟨A, P, h⟩ = f (X := X) ⟨A', P, h'⟩
  curve {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {P : ∀ t, SurfacePath D (c t)}
    (hP : IsContinuousCurve A.nearDiagonal c P) (hA : ∀ t, (markedData (c t) A).IsPath (P t))
    (h : HasNoLowHatDiscs S m (c 0) (P 0)) : ∃ a, ∀ᶠ t in 𝓝 0, HasValueNear f A (P t) a

/-- **Joined paths** have one value. -/
theorem HatDatum.IsJoined.exists_hasValueNear (hf : IsConstantNear m f) {p q : HatDatum S m}
    (h : p.IsJoined q) :
    ∃ a, HasValueNear f p.data p.path a ∧ HasValueNear f q.data q.path a := by
  have key : ∀ {A : AnalyticData D} {X : MarkedSurface D.Surface} {P : SurfacePath D X},
      (markedData X A).IsPath P → HasNoLowHatDiscs S m X P → ∃ a, HasValueNear f A P a :=
    fun hA hP => (hf.curve (isContinuousCurve_const hA) (fun _ => hA) hP).imp
      fun _ h => h.self_of_nhds
  induction h with
  | refl => exact (key p.isPath p.hasNoLowHatDiscs).imp fun a h => ⟨h, h⟩
  | tail _ hstep ih =>
    obtain ⟨a, ha, hb⟩ := ih
    refine ⟨a, ha, ?_⟩
    cases hstep with
    | curve c A P hP hA t t' h =>
      suffices H : ∀ b, HasValueNear f A (P t) b → HasValueNear f A (P t') b from H a hb
      refine isPreconnected_uIcc.induction₂' (fun t t' => ∀ b, HasValueNear f A (P t) b →
        HasValueNear f A (P t') b) (fun t₀ ht₀ => ?_)
        (fun t t' t'' _ _ _ h h' b hb => h' b (h b hb)) left_mem_uIcc right_mem_uIcc
      obtain ⟨b, hev⟩ := hf.curve (hP t₀) (fun t => hA (t₀ + t)) (by rw [add_zero]; exact h _ ht₀)
      have h0 : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
        (continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)
      have hev' : ∀ᶠ t in 𝓝 t₀, HasValueNear f A (P t) b := by
        refine (h0.eventually hev).mono fun t ht => ?_
        have : ∀ s, s = t → HasValueNear f A (P s) b → HasValueNear f A (P t) b := by
          rintro _ rfl h
          exact h
        exact this _ (by ring) ht
      refine eventually_nhdsWithin_of_eventually_nhds (hev'.mono fun t ht => ⟨fun b' hb' => ?_,
        fun b' hb' => ?_⟩)
      · exact hb'.eq hev'.self_of_nhds (hA t₀) ▸ ht
      · exact hb'.eq ht (hA t) ▸ hev'.self_of_nhds
    | data X A A' P hA hA' h =>
      obtain ⟨b, hb'⟩ := key hA' h
      obtain ⟨O, hO, e⟩ := id hb
      obtain ⟨O', hO', e'⟩ := id hb'
      obtain ⟨Q, hQ, h₁, h₂⟩ := exists_isSurfaceRegular_pair hA hA' (inter_mem hO hO')
      have r := fun {B : AnalyticData D} (h : IsSurfaceRegular B Q) =>
        (⟨isPath_surfaceData_iff.1 h.path, isLowRegular_of_isRegularPath h _⟩ :
          (markedData X B).IsPath Q ∧ IsLowRegular (D := markedDiagram D X) 3
            (markedGenerator D X '' S) Q)
      exact (e ⟨Q, r h₁⟩ hQ.1).symm.trans ((hf.data _ _).trans (e' ⟨Q, r h₂⟩ hQ.2)) ▸ hb'

end RefinedNotions.SignedNaturality
