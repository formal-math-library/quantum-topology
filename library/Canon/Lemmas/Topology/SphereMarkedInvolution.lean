/-
Homeomorphisms of the sphere with at most two marked points are isotopic to involutions.
-/
import Canon.Lemmas.Braid.SphereMotion.Generation
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Lemmas.Topology.SphereFixInfty
import Canon.Lemmas.Topology.SphereMappingClass

/-!
# The sphere with at most two marked points

A homeomorphism of the sphere that keeps one of the sets `∅`, `{∞}`, `{∞, 0}` is isotopic,
keeping that set, to one of the four involutions composed of the conjugation and the inversion.
A set of at most two points is carried to one of these three by a homeomorphism.

## Main results

* `Homeomorph.exists_involution_isotopicThrough_preserving`: the involution.
* `Homeomorph.exists_homeomorph_image_onePoint`: normalising the marked points.
-/

open OnePoint Set Topology MarkedSurface Braid.SphereMotion

noncomputable section

namespace Homeomorph

/-- The conjugation of the sphere. -/
def sphereConj : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.conjCLE.toHomeomorph.onePointCongr

/-- The conjugation is an involution. -/
theorem sphereConj_mul_self : sphereConj * sphereConj = 1 := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.conj_conj z)

/-- The conjugation fixes `∞`. -/
theorem sphereConj_infty : sphereConj ∞ = ∞ := rfl

/-- The conjugation fixes `0`. -/
theorem sphereConj_zero : sphereConj ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
  congrArg ((↑) : ℂ → OnePoint ℂ) (map_zero Complex.conjCLE)

/-- The conjugation commutes with the inversion. -/
theorem sphereConj_mul_sphereInv : sphereConj * sphereInv = sphereInv * sphereConj := by
  ext x
  show sphereConj (sphereInv x) = sphereInv (sphereConj x)
  induction x using OnePoint.rec with
  | infty => rw [sphereInv_infty, sphereConj_infty, sphereInv_infty, sphereConj_zero]
  | coe z =>
    by_cases hz : z = 0
    · rw [hz, sphereConj_zero, sphereInv_zero, sphereConj_infty]
    · have hz' : Complex.conjCLE z ≠ 0 := by simpa using hz
      have hc : ∀ w : ℂ, sphereConj (w : OnePoint ℂ) = ((Complex.conjCLE w : ℂ) : OnePoint ℂ) :=
        fun _ => rfl
      rw [sphereInv_coe hz, hc, hc, sphereInv_coe hz']
      exact congrArg ((↑) : ℂ → OnePoint ℂ) (map_inv₀ (starRingEnd ℂ) z)

/-- An isotopy through the homeomorphisms of a group is one through every larger group. -/
theorem IsotopicThrough.of_le {X : Type*} [TopologicalSpace X] {G G' : Subgroup (X ≃ₜ X)}
    {f g : X ≃ₜ X} (h : IsotopicThrough G f g) (hG : G ≤ G') : IsotopicThrough G' f g := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  exact isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun k hk => ⟨hG hk.1, hk.2⟩⟩

/-- Composing with the conjugation turns the two isotopy classes into one. -/
theorem exists_isotopicB_refl_mul (g : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    ∃ η : OnePoint ℂ ≃ₜ OnePoint ℂ, (η = 1 ∨ η = sphereConj) ∧
      (g * η).IsotopicB (Homeomorph.refl _) := by
  rcases isotopicB_refl_or_conj_onePoint g with h | h
  · exact ⟨1, .inl rfl, by simpa using h⟩
  · refine ⟨sphereConj, .inr rfl, ?_⟩
    have h1 := (IsotopicB.refl sphereConj).trans_homeomorph h
    have h2 : sphereConj.trans Complex.conjCLE.toHomeomorph.onePointCongr =
        Homeomorph.refl (OnePoint ℂ) := sphereConj_mul_self
    rwa [h2] at h1

/-- A member `g` becomes `η⁻¹` when `g * η` becomes the identity. -/
private theorem isotopicThrough_of_mul {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)}
    {g η : X ≃ₜ X} (h : IsotopicThrough G (g * η) 1) (hη : η ∈ G) :
    IsotopicThrough G g η⁻¹ := by
  simpa using h.mul (IsotopicThrough.refl (inv_mem hη))

/-- **The sphere with at most two marked points.** A homeomorphism keeping one of the sets `∅`,
`{∞}`, `{∞, 0}` is isotopic, keeping it, to an involution. -/
theorem exists_involution_isotopicThrough_preserving {P : Set (OnePoint ℂ)}
    (hP : P = ∅ ∨ P = {∞} ∨ P = insert ∞ {((0 : ℂ) : OnePoint ℂ)})
    {g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hg : g '' P = P) :
    ∃ ρ : OnePoint ℂ ≃ₜ OnePoint ℂ, ρ * ρ = 1 ∧ IsotopicThrough (preserving P) g ρ := by
  have hconj : ∀ η : OnePoint ℂ ≃ₜ OnePoint ℂ, η = 1 ∨ η = sphereConj →
      η * η = 1 ∧ η ∞ = ∞ ∧ η ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
        η * sphereInv = sphereInv * η := by
    rintro η (rfl | rfl)
    · exact ⟨one_mul 1, rfl, rfl, by rw [one_mul, mul_one]⟩
    · exact ⟨sphereConj_mul_self, rfl, sphereConj_zero, sphereConj_mul_sphereInv⟩
  rcases hP with rfl | rfl | rfl
  · obtain ⟨η, hη, hiso⟩ := exists_isotopicB_refl_mul g
    have hinv : η⁻¹ = η := inv_eq_of_mul_eq_one_left (hconj η hη).1
    refine ⟨η, (hconj η hη).1, ?_⟩
    obtain ⟨F, h0, h1, hF⟩ := isotopic_iff.1 hiso
    have h := isotopicThrough_of_mul (G := preserving (∅ : Set (OnePoint ℂ)))
      (isotopicThrough_iff.2 ⟨F, h0, h1, fun t => ⟨(hF t).homeomorph, image_empty _,
        fun _ => rfl⟩⟩) (image_empty _)
    rwa [hinv] at h
  · rw [image_singleton, singleton_eq_singleton_iff] at hg
    obtain ⟨η, hη, hiso⟩ := exists_isotopicB_refl_mul g
    obtain ⟨hsq, hinf, -, -⟩ := hconj η hη
    refine ⟨η, hsq, ?_⟩
    have h := (isotopicThrough_fixing_infty hiso
      (show g (η ∞) = ∞ by rw [hinf, hg])).symm.of_le (G' := preserving {(∞ : OnePoint ℂ)})
      fun k hk => by
        show k '' {∞} = {∞}
        rw [image_singleton, hk ∞ rfl]
    have := isotopicThrough_of_mul h (show η '' {∞} = {∞} by rw [image_singleton, hinf])
    rwa [inv_eq_of_mul_eq_one_left hsq] at this
  · obtain ⟨θ, hθ, hθinf⟩ : ∃ θ : OnePoint ℂ ≃ₜ OnePoint ℂ,
        (θ = 1 ∨ θ = sphereInv) ∧ g (θ ∞) = ∞ := by
      have : (∞ : OnePoint ℂ) ∈ g '' insert ∞ {((0 : ℂ) : OnePoint ℂ)} := by
        rw [hg]
        exact mem_insert _ _
      obtain ⟨y, rfl | rfl, hy⟩ := this
      · exact ⟨1, .inl rfl, hy⟩
      · exact ⟨sphereInv, .inr rfl, by rwa [sphereInv_infty]⟩
    have hθsq : θ * θ = 1 := by
      rcases hθ with rfl | rfl
      · exact one_mul 1
      · exact Homeomorph.ext sphereInv_sphereInv
    have hθP : θ '' insert ∞ {((0 : ℂ) : OnePoint ℂ)} = insert ∞ {((0 : ℂ) : OnePoint ℂ)} := by
      rcases hθ with rfl | rfl
      · exact image_id _
      · rw [image_insert_eq, image_singleton, sphereInv_infty, sphereInv_zero, pair_comm]
    obtain ⟨η, hη, hiso⟩ := exists_isotopicB_refl_mul (g * θ)
    obtain ⟨hsq, hinf, hzero, hcomm⟩ := hconj η hη
    have hP : (((↑) : ℂ → OnePoint ℂ) '' natPoints 1) = {((0 : ℂ) : OnePoint ℂ)} := by
      simp [natPoints, range_unique]
    have hηP : η '' insert ∞ {((0 : ℂ) : OnePoint ℂ)} = insert ∞ {((0 : ℂ) : OnePoint ℂ)} := by
      rw [image_insert_eq, image_singleton, hinf, hzero]
    have hfix : (g * θ * η) ∞ = ∞ := by
      show g (θ (η ∞)) = ∞
      rw [hinf, hθinf]
    have hmark : g * θ * η ∈ markedGroup 1 := by
      show (g ∘ θ ∘ η) '' _ = _
      rw [hP, image_comp, image_comp, hηP, hθP, hg]
    obtain ⟨w, hw⟩ := exists_wordSphere_isotopic (n := 1) hiso
      (mem_planeGroup_iff.2 ⟨hmark, hfix⟩)
    have hw0 : w = [] := by
      rcases w with - | ⟨⟨i, -⟩, w⟩
      · rfl
      · exact i.elim0
    rw [hw0, wordSphere_nil] at hw
    refine ⟨η * θ, ?_, ?_⟩
    · have hcθ : η * θ = θ * η := by
        rcases hθ with rfl | rfl
        · rw [mul_one, one_mul]
        · exact hcomm
      calc η * θ * (η * θ) = η * θ * (θ * η) := congrArg (η * θ * ·) hcθ
        _ = η * (θ * θ) * η := by simp only [mul_assoc]
        _ = 1 := by rw [hθsq, mul_one, hsq]
    have h := hw.of_le (G' := preserving (insert ∞ {((0 : ℂ) : OnePoint ℂ)})) fun k hk => by
      obtain ⟨h1, h2⟩ := mem_planeGroup.1 hk
      show k '' _ = _
      rw [image_insert_eq, h1, ← hP, h2]
    rw [mul_assoc] at h
    have := isotopicThrough_of_mul h (by
      show (θ ∘ η) '' _ = _
      rw [image_comp, hηP, hθP])
    rwa [mul_inv_rev, inv_eq_of_mul_eq_one_left hsq, inv_eq_of_mul_eq_one_left hθsq] at this

/-- A set of at most two points of the sphere is carried by a homeomorphism to `∅`, `{∞}` or
`{∞, 0}`. -/
theorem exists_homeomorph_image_onePoint {R : Set (OnePoint ℂ)} (hR : R.Finite)
    (h : R.ncard ≤ 2) :
    ∃ m : OnePoint ℂ ≃ₜ OnePoint ℂ,
      m '' R = ∅ ∨ m '' R = {∞} ∨ m '' R = insert ∞ {((0 : ℂ) : OnePoint ℂ)} := by
  have hmove : ∀ p : OnePoint ℂ, ∃ m : OnePoint ℂ ≃ₜ OnePoint ℂ, m p = ∞ := fun p => by
    induction p using OnePoint.rec with
    | infty => exact ⟨1, rfl⟩
    | coe z =>
      refine ⟨(Homeomorph.addRight (-z)).onePointCongr.trans sphereInv, ?_⟩
      show sphereInv (((z + -z : ℂ)) : OnePoint ℂ) = ∞
      rw [add_neg_cancel, sphereInv_zero]
  rcases lt_trichotomy R.ncard 1 with h0 | h1 | h2
  · exact ⟨1, .inl (by rw [(ncard_eq_zero hR).1 (by omega), image_empty])⟩
  · obtain ⟨p, rfl⟩ := ncard_eq_one.1 h1
    obtain ⟨m, hm⟩ := hmove p
    exact ⟨m, .inr (.inl (by rw [image_singleton, hm]))⟩
  · obtain ⟨p, q, hpq, rfl⟩ := ncard_eq_two.1 (by omega : R.ncard = 2)
    obtain ⟨m, hm⟩ := hmove p
    obtain ⟨z, hz⟩ := ne_infty_iff_exists.1
      (fun he : m q = ∞ => hpq (m.injective (hm.trans he.symm)))
    refine ⟨m.trans (Homeomorph.addRight (-z)).onePointCongr, .inr (.inr ?_)⟩
    rw [image_insert_eq, image_singleton]
    show insert ((Homeomorph.addRight (-z)).onePointCongr (m p))
      {(Homeomorph.addRight (-z)).onePointCongr (m q)} = _
    rw [hm, ← hz]
    show insert ∞ {(((z + -z : ℂ)) : OnePoint ℂ)} = _
    rw [add_neg_cancel]

end Homeomorph

end
