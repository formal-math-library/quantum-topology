/-
The signed complexes of the regular paths near joined paths of positive index are equal.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.PositiveTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CarriedIsos
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Complexes near joined paths

Two paths over marked surfaces are joined if a family of paths of positive index leads from the one
to the other.  Then the regular paths near the one and those near the other have one signed complex,
and their identification is the identity.  The proof reads the complexes themselves as a theory of
regular paths, with one isomorphism between any two objects.

## Main definitions

* `RefinedNotions.SignedNaturality.complexTheory`: the complexes of the regular paths, as a theory.

## Main results

* `RefinedNotions.SignedNaturality.exists_nhds_surfaceComplex_eq`: joined paths.
-/

open CategoryTheory Set Filter Metric Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- With one morphism between any two objects, isomorphisms of equal objects are equal. -/
theorem sigmaIso_codiscrete {α : Type*} {A B A' B' : Codiscrete α} {e : A ≅ B} {e' : A' ≅ B'}
    (h : A = A') (h' : B = B') : sigmaIso e = sigmaIso e' := by
  subst h h'
  exact congrArg sigmaIso (Subsingleton.elim e e')

/-- The isomorphisms between objects that are constant near two points. -/
theorem eventually_sigmaIso_codiscrete {α T T' : Type*} {l : Filter T} {l' : Filter T'} {f : T → α}
    {f' : T' → α} {p : T → Prop} {p' : T' → Prop} {A B : α} (h : ∀ᶠ q in l, p q → f q = A)
    (h' : ∀ᶠ q in l', p' q → f' q = B) : ∀ᶠ q in l ×ˢ l', p q.1 → p' q.2 →
      sigmaIso (Codiscrete.iso (A := α) ⟨f q.1⟩ ⟨f' q.2⟩) =
        sigmaIso (Codiscrete.iso (A := α) ⟨A⟩ ⟨B⟩) :=
  (h.prod_mk h').mono fun _ hq g g' =>
    sigmaIso_codiscrete (congrArg _ (hq.1 g)) (congrArg _ (hq.2 g'))

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator}
  (W : C(D.Surface, Circle)) (m : Fin D.k) {X Y Z : MarkedSurface D.Surface}
  (hk : D.k = 1) (hS : IsDiscSetting D .hat S) (H : HasTranslateIsos W m S)

/-- The complexes of the regular paths, as a theory with one isomorphism between any two objects. -/
def complexTheory : RegularTheory S (Codiscrete ClassComplex) where
  obj P := ⟨surfaceComplex D W m S P⟩
  IsRegular A _ P := IsSurfaceRegular A P
  exists_isRegular := (signedTheory H hk hS).exists_isRegular
  exists_common := (signedTheory H hk hS).exists_common
  change _ _ := Codiscrete.iso _ _
  change_trans _ _ _ := Subsingleton.elim _ _
  change_eq _ _ _ _ := Subsingleton.elim _ _
  exists_change_eq {X A} r r' := by
    have h (r : LowPath A 3 S X) := (eventually_surfaceComplex_eq hk hS (r := fun _ => r)
      (isContinuousCurve_const r.2.1) W m).self_of_nhds
    exact ⟨Codiscrete.iso _ _, eventually_sigmaIso_codiscrete (h r) (h r')⟩

/-- The complexes are constant near paths of positive index. -/
theorem isPositivelyContinuous_complexTheory (hord : HasDomainOrder D S) :
    (complexTheory W m hk hS H).IsPositivelyContinuous :=
  have hF := isPositivelyContinuous_signedTheory H hk hS hord
  { exists_common := hF.exists_common
    exists_common_near := hF.exists_common_near
    eventually_change_eq := fun hr hr' => ⟨Codiscrete.iso _ _,
      ((eventually_surfaceComplex_eq hk hS hr W m).and
        (eventually_surfaceComplex_eq hk hS hr' W m)).mono
          fun _ h => eventually_sigmaIso_codiscrete h.1 h.2⟩
    exists_change_near := fun {_ _ _} hq {_} hP hA hpos => by
      obtain ⟨Z, hZ⟩ := exists_surfaceComplex_near H hk hS hP hA (.of_isPositivePath hpos)
      exact ⟨⟨Z⟩, Codiscrete.iso _ _, ((eventually_surfaceComplex_eq hk hS hq W m).and hZ).mono
        fun _ h => eventually_sigmaIso_codiscrete h.1 h.2⟩ }

/-- **Joined paths**: the regular paths near the one and the other have one complex, and their
identification is the identity. -/
theorem exists_nhds_surfaceComplex_eq (hord : HasDomainOrder D S) {A A' : AnalyticData D}
    {P : SurfacePath D X} {P' : SurfacePath D Y} {h₀ h₁ h₂ h₃}
    (h : PositiveDatum.IsJoined (S := S) ⟨X, A, P, h₀, h₁⟩ ⟨Y, A', P', h₂, h₃⟩) :
    ∃ O ∈ 𝓝 P, ∃ O' ∈ 𝓝 P', ∀ (r : LowPath A 3 S X) (r' : LowPath A' 3 S Y), r.1 ∈ O → r'.1 ∈ O' →
      ∃ e : surfaceComplex D W m S r.1 = surfaceComplex D W m S r'.1,
        (isContinuous_signedTheory H hk hS hord).pathTheory.transport hk hS.closed hord
          (⟨_, r⟩ : PathDatum S _) ⟨_, r'⟩ = eqToIso (congrArg ClassComplex.group e) := by
  obtain ⟨O, hO, O', hO', h₁⟩ :=
    (isPositivelyContinuous_signedTheory H hk hS hord).isIdentityNear hk hS.closed hord h
  obtain ⟨U, hU, U', hU', h₂⟩ :=
    (isPositivelyContinuous_complexTheory W m hk hS H hord).isIdentityNear hk hS.closed hord h
  exact ⟨_, inter_mem hO hU, _, inter_mem hO' hU', fun r r' hr hr' =>
    ⟨congrArg Codiscrete.as (h₂ r r' hr.2 hr'.2).choose, (h₁ r r' hr.1 hr'.1).choose_spec⟩⟩

end RefinedNotions.SignedNaturality
