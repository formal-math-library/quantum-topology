import Canon.Other.Proofs.Lemmas.Knot.CableSurface.CableTorus
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Disc
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Essential
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.KnottedCompanion
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TorusKnotSurface
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Transport
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.UnknottedCable
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.UnknottedChange
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Iteration

/-!
# Degree branches realised by straight surfaces

Along iterated cablings the exterior is either that of an unknot and the coloured Jones
polynomials are the quantum integers, or it has an incompressible boundary torus and the branches
of both extreme degrees are realised by straight surfaces. Changing the tube keeps this.

## Main results

* `Canon.CableSurface.IsRealized.cable`
* `Canon.CableSurface.IsRealized.map`
-/

noncomputable section

open Set Topology LaurentPolynomial Filter

namespace Canon

namespace CableSurface

variable {τ : SolidTorus → SphereThree}

/-- An injective straight surface of slope `s` with ratio `x`. -/
def HasInjectiveSurface (hτ : IsTube τ) (s x : ℚ) : Prop :=
  ∃ (a : ℤ) (S : StraightSurface hτ a), IsPi1Injective S.carrier ∧ S.IsBoundaryInjective ∧
    s = a ∧ x = S.euler / S.numCircles

/-- Either an unknotted tube and the values of the unknot, or an injective boundary torus and
branches of both extreme degrees realised by straight surfaces. -/
def IsRealized (hτ : IsTube τ) (J : ℤ → ℤ[T;T⁻¹]) : Prop :=
  IsUnknottedTube hτ ∧ (∀ n : ℕ, J n = bracketQInt n) ∨
    IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ())) ∧
      CableDegree.HasIntegralBranches (fun s b => HasInjectiveSurface hτ s (b / 2))
          (fun n => invert (J n)) ∧
        CableDegree.HasIntegralBranches (fun s b => HasInjectiveSurface hτ (-s) (b / 2))
          fun n => J n

/-- An injective surface realises its slope and ratio. -/
theorem HasInjectiveSurface.hasSurfaceOfSlopeAndRatio {hτ : IsTube τ} {s x : ℚ}
    (h : HasInjectiveSurface hτ s x) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) : HasSurfaceOfSlopeAndRatio (tubeCore τ) s x := by
  obtain ⟨a, S, hinj, hbd, rfl, rfl⟩ := h
  exact S.hasSurfaceOfSlopeAndRatio ho hn hinj hbd

variable {τ' : SolidTorus → SphereThree} {hτ : IsTube τ} {hτ' : IsTube τ'}
  (e : knotExterior τ ≃ₜ knotExterior τ') {ε : ℤ} (hε : ε * ε = 1)
  (he : ∀ x, e (hτ.isTubeFamily.boundaryTorus () x) =
    hτ'.isTubeFamily.boundaryTorus () (x ^ ε))

include hε he in
/-- A change of tube keeps injective surfaces. -/
theorem HasInjectiveSurface.map {s x : ℚ} (h : HasInjectiveSurface hτ s x) :
    HasInjectiveSurface hτ' s x := by
  obtain ⟨a, S, hinj, hbd, rfl, rfl⟩ := h
  exact ⟨a, S.map e hε hτ' he, StraightSurface.isPi1Injective_map hε hinj, hbd.map hε, rfl, rfl⟩

include hε he in
/-- A change of tube keeps the property. -/
theorem IsRealized.map {J : ℤ → ℤ[T;T⁻¹]} (h : IsRealized hτ J) : IsRealized hτ' J := by
  rcases h with ⟨hU, hJ⟩ | ⟨hT, h1, h2⟩
  · exact .inl ⟨hU.map e hε he, hJ⟩
  · refine .inr ⟨?_, h1.mono fun s b hs => hs.map e hε he, h2.mono fun s b hs => hs.map e hε he⟩
    have : e '' range (hτ.isTubeFamily.boundaryTorus ()) =
        range (hτ'.isTubeFamily.boundaryTorus ()) := by
      rw [← range_comp]
      ext z
      exact ⟨fun ⟨x, hx⟩ => ⟨_, (he x).symm.trans hx⟩, fun ⟨x, hx⟩ => ⟨x ^ ε, (he _).trans (by
        rw [← zpow_mul, hε, zpow_one, hx])⟩⟩
    exact this ▸ hT.image e

/-- The disc of an unknotted tube is an injective surface of slope `0` and ratio `1`. -/
theorem IsUnknottedTube.hasInjectiveSurface {hτ : IsTube τ} (h : IsUnknottedTube hτ) :
    HasInjectiveSurface hτ 0 1 := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨0, discSurface hτ Φ hΦ, isPi1Injective_discSurface hτ Φ hΦ,
    isBoundaryInjective_discSurface hτ Φ hΦ, by simp, by simp [discSurface]⟩

/-- Realised values are branched. -/
theorem IsRealized.isBranched {hτ : IsTube τ} {J : ℤ → ℤ[T;T⁻¹]} (h : IsRealized hτ J) :
    CableDegree.IsBranched (HasInjectiveSurface hτ) J :=
  h.imp And.right And.right

/-- Realised values give realised branches of both extreme degrees. -/
theorem IsRealized.branchesRealized {hτ : IsTube τ} {J : ℤ → ℤ[T;T⁻¹]} (h : IsRealized hτ J) :
    BranchesRealized (HasInjectiveSurface hτ) (fun n => maxQDegree (J n)) ∧
      BranchesRealized (fun r x => HasInjectiveSurface hτ r (-x)) fun n => minQDegree (J n) := by
  refine h.isBranched.branchesRealized fun hu => ?_
  rcases h with ⟨hU, -⟩ | ⟨-, -, h2⟩
  · exact hU.hasInjectiveSurface
  · exact absurd hu h2.not_forall_eq_bracketQInt

section Step

variable {τ : SolidTorus → SphereThree} {hτ : IsTube τ} {p : ℤ} {q : ℕ} (hq : 2 ≤ q)
  (hpq : IsCoprime p (q : ℤ)) (hc : IsTube (cableTube τ p q (one_le_two.trans hq)))

include hpq in
/-- A cable of an unknotted tube with `|p| = 1` is unknotted. -/
theorem isUnknottedTube_of_abs_eq_one (hU : IsUnknottedTube hτ) (hp : |p| = 1) :
    IsUnknottedTube hc := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  exact isUnknottedTube_cableTube hf hfτ hq hpq hτ hp hU

include hpq in
/-- For `|p| ≥ 2` the boundary torus of the cable and the cabling annulus are injective. -/
theorem isPi1Injective_and_annulus (hU : IsUnknottedTube hτ) (hp : 2 ≤ |p|) :
    IsPi1Injective (range (hc.isTubeFamily.boundaryTorus ())) ∧
      HasInjectiveSurface hc (p * q) 0 := by
  obtain ⟨_, _⟩ := connectivity_sphereThree
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨Φ, hΦ⟩ := hU
  let ψ : C(knotExterior τ, Circle) := ⟨fun x => (Φ.symm x).1, by fun_prop⟩
  have hψ : ∀ z, ψ (hτ.isTubeFamily.boundaryTorus () z) = z.2 := fun z => by
    show (Φ.symm (hτ.isTubeFamily.boundaryTorus () z)).1 = z.2
    rw [← hΦ, Φ.symm_apply_apply]
    rfl
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hp' : 2 ≤ p.natAbs := by
    rw [Int.abs_eq_natAbs] at hp
    exact_mod_cast hp
  exact ⟨isPi1Injective_boundaryTorus_cableTube hf hfτ hq hpq hτ hX ψ hψ hp',
    p * q, cablingAnnulus hf hfτ hq hpq,
    isPi1Injective_annulus hf hfτ hq hpq hτ ψ hψ (by omega),
    isBoundaryInjective_cablingAnnulus hf hfτ hq hpq hτ hX ψ hψ hp', by push_cast; ring,
    by simp [cablingAnnulus]⟩

include hpq in
/-- The Seifert surface of a torus knot. -/
theorem hasInjectiveSurface_seifert (hU : IsUnknottedTube hτ) (hp : p ≠ 0) :
    HasInjectiveSurface hc 0 (q - (q - 1) * |(p : ℚ)|) := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨S, hinj, hbd, hcirc, hχ⟩ := exists_straightSurface_of_isUnknottedTube hf hfτ hq hpq hτ
    manifoldInterior_eq_univ_of_chartedSpace hU hp
  refine ⟨0, S, hinj, hbd, by simp, ?_⟩
  rw [hcirc, hχ]
  push_cast
  ring

include hpq in
/-- Over a companion with injective boundary torus: the torus of the cable, the cabling annulus
and the glued surfaces. -/
theorem isPi1Injective_and_surfaces
    (hT : IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ()))) :
    IsPi1Injective (range (hc.isTubeFamily.boundaryTorus ())) ∧
      HasInjectiveSurface hc (p * q) 0 ∧
      ∀ (a : ℤ) (x : ℚ), p - q * a ≠ 0 → HasInjectiveSurface hτ a x →
        HasInjectiveSurface hc ((q : ℚ) ^ 2 * a) (q * x - (q - 1) * |(p : ℚ) - q * a|) := by
  obtain ⟨_, _⟩ := connectivity_sphereThree
  obtain ⟨f, hf, hfτ⟩ := id hτ
  have hX : manifoldInterior 3 SphereThree = univ := manifoldInterior_eq_univ_of_chartedSpace
  refine ⟨isPi1Injective_boundaryTorus_cableTube_of_knotted hf hfτ hq hpq hτ hX hT,
    ⟨p * q, cablingAnnulus hf hfτ hq hpq,
      isPi1Injective_cablingAnnulus_of_knotted hf hfτ hq hpq hτ hX hT,
      isBoundaryInjective_cablingAnnulus_of_knotted hf hfτ hq hpq hτ hX hT, by push_cast; ring,
      by simp [cablingAnnulus]⟩, fun a x hk h => ?_⟩
  obtain ⟨b, S, hinj, hbd, hb, rfl⟩ := h
  obtain rfl : a = b := by exact_mod_cast hb
  refine ⟨(q : ℤ) ^ 2 * a, S.horizontal hf hfτ hq hpq hk hX,
    StraightSurface.isPi1Injective_horizontal hf hfτ hq hpq hτ hX hT S hk hbd hinj,
    StraightSurface.isBoundaryInjective_horizontal hf hfτ hq hpq hτ hX hT S hk hbd,
    by push_cast; ring, ?_⟩
  have hc0 : (S.numCircles : ℚ) ≠ 0 := by exact_mod_cast S.numCircles_pos.ne'
  show _ = ((S.horizontal hf hfτ hq hpq hk hX).euler : ℚ) / S.numCircles
  simp only [StraightSurface.horizontal]
  push_cast
  field_simp
  ring

include hpq in
/-- One cabling keeps values realised. -/
theorem IsRealized.cable {J J' : ℤ → ℤ[T;T⁻¹]} (h : IsRealized hτ J)
    (hJ : ∀ m, J (-m) = -J m)
    (hf : ∀ n : ℕ, J' n =
      T (-(p * q * ((n : ℤ) ^ 2 - 1))) * CableDegree.cableSum p q J (fun _ => 1) n) :
    IsRealized hc J' := by
  have hS := h.isBranched
  rcases h with ⟨hU, hu⟩ | ⟨hT, -, h2⟩
  · rcases le_or_gt 2 |p| with hp | hp
    · obtain ⟨hT', hann⟩ := isPi1Injective_and_annulus hq hpq hc hU hp
      exact .inr ⟨hT', hS.cable hq hpq hJ hf (fun _ => hp) hann (absurd hu)
        fun _ => hasInjectiveSurface_seifert hq hpq hc hU (by rintro rfl; simp at hp)⟩
    · have hp1 : p = 1 ∨ p = -1 := by
        have hp0 : p ≠ 0 := fun hp0 => CableDegree.add_mul_ne_zero hq hpq 0 (by simp [hp0])
        rw [abs_lt] at hp
        omega
      refine .inl ⟨isUnknottedTube_of_abs_eq_one hq hpq hc hU
        (by rcases hp1 with rfl | rfl <;> rfl), fun n => ?_⟩
      rw [hf, CableDegree.eq_bracketQInt_of_forall_natCast hJ hu]
      exact CableDegree.cableSum_bracketQInt hp1 q n
  · obtain ⟨hT', hann, hglue⟩ := isPi1Injective_and_surfaces hq hpq hc hT
    have hne : ∀ s : ℤ, p - q * s ≠ 0 := fun s hs =>
      CableDegree.add_mul_ne_zero hq hpq (-s) (by linarith)
    exact .inr ⟨hT', hS.cable hq hpq hJ hf (fun hu => absurd hu h2.not_forall_eq_bracketQInt) hann
      (fun _ s x _ hs => hglue s x (hne s) hs)
      fun hu => absurd hu h2.not_forall_eq_bracketQInt⟩

end Step

end CableSurface

end Canon

end
