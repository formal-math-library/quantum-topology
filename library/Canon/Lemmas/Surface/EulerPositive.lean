/-
Closed surfaces with positive Euler characteristic have finite fundamental group.
-/
import Canon.Lemmas.Surface.ClosedTypes.Classification
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.Port.Manifold.Surface.Smoothable
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Lemmas.Surface.ClosedClassification
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.SmallTypesNull

/-!
# Closed surfaces with positive Euler characteristic

The crosscap polygon of genus `g` has one corner, `g` edges and one face, so its Euler
characteristic is `2 - g`.  By the classification a closed connected surface with positive Euler
characteristic has the sphere or the projective plane as its type, every map from it to the
circle has a logarithm, and so its fundamental group has at most two elements.

## Main results

* `Surface.IsNonorientableOfGenus.eulerCharacteristic_eq`: `χ = 2 - g`.
* `Surface.isOfFinOrder_of_eulerCharacteristic_pos`: loops have finite order when `0 < χ`.
-/

open Set Metric Topology Function AlgebraicTopology Bruschlinsky
open scoped Real Manifold ContDiff

noncomputable section

namespace Surface

namespace CrosscapPolygon

variable {g : ℕ}

/-- The side glued to a side of the crosscap polygon. -/
private def mate (k : Fin (2 * g)) : Fin (2 * g) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by omega⟩ else ⟨k - 1, by omega⟩

private theorem mate_mate (k : Fin (2 * g)) : mate (mate k) = k := by
  apply Fin.ext
  by_cases h : (k : ℕ) % 2 = 0
  · simp [mate, h, show ((k : ℕ) + 1) % 2 ≠ 0 by omega]
  · simp [mate, h, show ((k : ℕ) - 1) % 2 = 0 by omega]
    omega

private theorem mate_ne (k : Fin (2 * g)) : mate k ≠ k := fun h => by
  have := congrArg Fin.val h
  by_cases h' : (k : ℕ) % 2 = 0 <;> simp [mate, h'] at this
  omega

/-- The parameter on the crosscap polygon runs as the one on the rim. -/
private theorem rim_eq (t : ℝ) : rim (2 * g) t = (Circle.exp (π * t / g) : ℂ) := by
  rw [rim]
  congr 2
  push_cast
  rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- Related points are the two copies of one point of a pair of sides. -/
private theorem rel_iff {z w : closedBall (0 : ℂ) 1} :
    CrosscapRel g z w ↔ ∃ (k : Fin (2 * g)) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ (k : ℕ) % 2 = 0 ∧
      (z : ℂ) = rim (2 * g) (k + s) ∧ (w : ℂ) = rim (2 * g) (mate k + s) := by
  constructor
  · rintro ⟨j, s, hs, hz, hw⟩
    refine ⟨⟨2 * j, by omega⟩, s, hs, by simp, ?_, ?_⟩
    · rw [hz, rim_eq]; push_cast; rfl
    · rw [hw, rim_eq]; simp [mate]
  · rintro ⟨k, s, hs, hk, hz, hw⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin g, (k : ℕ) = 2 * j := ⟨⟨k / 2, by omega⟩, by simp; omega⟩
    refine ⟨j, s, hs, ?_, ?_⟩
    · rw [hz, rim_eq, hj]; push_cast; rfl
    · rw [hw, rim_eq]; simp [mate, hk]; simp [hj]

/-- A point of an open side is related to at most the point opposite to it. -/
private theorem eq_of_rel {k : Fin (2 * g)} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {z w : closedBall (0 : ℂ) 1} (h : CrosscapRel g z w) :
    ((z : ℂ) = rim (2 * g) (k + t) → (w : ℂ) = rim (2 * g) (mate k + t)) ∧
      ((w : ℂ) = rim (2 * g) (k + t) → (z : ℂ) = rim (2 * g) (mate k + t)) := by
  obtain ⟨k', s, hs, -, hz, hw⟩ := rel_iff.1 h
  constructor <;> intro he
  · obtain ⟨h1, rfl⟩ := eq_of_rim_eq k.2 k'.2 ht hs (he.symm.trans hz)
    rw [Fin.ext h1]
    exact hw
  · obtain ⟨h1, rfl⟩ := eq_of_rim_eq k.2 (mate k').2 ht hs (he.symm.trans hw)
    rw [Fin.ext h1, mate_mate]
    exact hz

/-- A point off the rim is related to itself alone. -/
private theorem eq_of_eqvGen_ball {z w : closedBall (0 : ℂ) 1}
    (h : Relation.EqvGen (CrosscapRel g) z w) : (‖(z : ℂ)‖ < 1 ∨ ‖(w : ℂ)‖ < 1) → z = w := by
  induction h with
  | rel a b hab =>
    obtain ⟨k, s, -, -, ha, hb⟩ := rel_iff.1 hab
    simp [ha, hb]
  | refl a => exact fun _ => rfl
  | symm a b _ ih => exact fun h => (ih h.symm).symm
  | trans a b c _ _ ih₁ ih₂ =>
    rintro (h | h)
    · exact (ih₁ (Or.inl h)).trans (ih₂ (Or.inl (ih₁ (Or.inl h) ▸ h)))
    · exact (ih₁ (Or.inr ((ih₂ (Or.inr h)).symm ▸ h))).trans (ih₂ (Or.inr h))

/-- The class of a point of an open side is that point and the one opposite to it. -/
private theorem mem_pair_of_eqvGen {k : Fin (2 * g)} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {z w : closedBall (0 : ℂ) 1} (h : Relation.EqvGen (CrosscapRel g) z w) :
    ((z : ℂ) = rim (2 * g) (k + t) ∨ (z : ℂ) = rim (2 * g) (mate k + t)) ↔
      ((w : ℂ) = rim (2 * g) (k + t) ∨ (w : ℂ) = rim (2 * g) (mate k + t)) := by
  induction h with
  | rel a b hab =>
    have h₁ := eq_of_rel (k := k) ht hab
    have h₂ := eq_of_rel (k := mate k) ht hab
    rw [mate_mate] at h₂
    exact ⟨fun h => h.elim (fun h => Or.inr (h₁.1 h)) fun h => Or.inl (h₂.1 h),
      fun h => h.elim (fun h => Or.inr (h₁.2 h)) fun h => Or.inl (h₂.2 h)⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {S : Type} [TopologicalSpace S] {f : closedBall (0 : ℂ) 1 → S}

/-- The quotient of the crosscap polygon as a presentation by one polygon. -/
private theorem exists_presentation (hg : 0 < g) (hq : IsQuotientMap f)
    (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (CrosscapRel g) z w) :
    ∃ P : PolygonPresentation S Unit, (∀ i, P.sides i = 2 * g) ∧
      ∀ (s : P.Side), P.point s 0 = f (edgePoint g 0) := by
  classical
  let F : ℂ → S := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f ⟨0, mem_closedBall_self zero_le_one⟩
  have hF : ∀ {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1), F z = f ⟨z, h⟩ := fun h => dif_pos h
  let P : PolygonPresentation S Unit :=
    { sides := fun _ => 2 * g
      two_le := fun _ => by omega
      map := fun _ => F
      continuousOn := fun _ => continuousOn_iff_continuous_domRestrict.2
        (hq.continuous.congr fun z => (hF z.2).symm)
      partner := fun s => ⟨s.1, mate s.2⟩
      partner_partner := fun s => by rw [mate_mate]
      partner_ne := fun s h => mate_ne s.2 (eq_of_heq (Sigma.mk.inj h).2)
      flipped := fun _ => false
      glue := fun s t ht => by
        rw [hF (rim_mem_closedBall _ _), hF (rim_mem_closedBall _ _), hfib]
        by_cases h : (s.2 : ℕ) % 2 = 0
        · exact .rel _ _ (rel_iff.2 ⟨s.2, t, ht, h, rfl, by simp [turnParam]⟩)
        · refine .symm _ _ (.rel _ _ (rel_iff.2 ⟨mate s.2, t, ht, ?_, by simp [turnParam], ?_⟩))
          · simp [mate, h]; omega
          · rw [mate_mate]
      cover := fun x => by
        obtain ⟨z, rfl⟩ := hq.surjective x
        exact ⟨(), z, z.2, hF z.2⟩
      interior_inj := fun _ z hz _ w hw he => by
        rw [hF hw, hF (ball_subset_closedBall hz), hfib] at he
        exact ⟨rfl, congrArg Subtype.val
          (eq_of_eqvGen_ball he (Or.inr (mem_ball_zero_iff.1 hz)))⟩
      side_inj := fun s t ht _ w hw he => by
        rw [hF hw, hF (rim_mem_closedBall _ _), hfib] at he
        rcases (mem_pair_of_eqvGen (k := s.2) ht he).2 (Or.inl rfl) with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, by simpa [turnParam] using h⟩ }
  refine ⟨P, fun _ => rfl, fun s => ?_⟩
  show F (rim (2 * g) ((s.2 : ℕ) + (0 : ℝ))) = _
  rw [hF (rim_mem_closedBall _ _), ← rim_natCast hfib (m := (s.2 : ℕ)) (le_of_lt s.2.2)]
  refine congrArg f (Subtype.ext ?_)
  simp [rim_eq, edgePoint]

end CrosscapPolygon

open CrosscapPolygon in
/-- **The Euler characteristic of a closed non-orientable surface of genus `g` is `2 - g`.** -/
theorem IsNonorientableOfGenus.eulerCharacteristic_eq {S : Type} [TopologicalSpace S]
    [T2Space S] {g : ℕ} (hS : IsNonorientableOfGenus S g) :
    eulerCharacteristic S = 2 - g := by
  obtain ⟨hg, f, hq, hfib⟩ := hS
  obtain ⟨P, hsides, hpoint⟩ := exists_presentation hg hq hfib
  have hc : NormalSurfaces.cornerSet P univ = {f (edgePoint g 0)} := by
    ext x
    constructor
    · rintro ⟨s, -, rfl⟩
      exact hpoint s
    · rintro rfl
      exact ⟨⟨(), ⟨0, by rw [hsides]; omega⟩⟩, mem_univ _, hpoint _⟩
  have hcar : NormalSurfaces.carrier P univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨i, z, hz, rfl⟩ := P.cover x
    exact ⟨i, mem_univ i, z, hz, rfl⟩
  have h := NormalSurfaces.two_mul_eulerCharacteristic_carrier (P := P) univ
  rw [hc, hcar] at h
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ S)] at h
  simp only [mem_univ, ofPred_true, not_true_eq_false, and_false, ofPred_false,
    ncard_empty, ncard_singleton, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma,
    hsides, Fintype.card_fin, Finset.sum_const, Finset.card_univ, Fintype.card_unit] at h
  rw [one_smul] at h
  push_cast at h
  linarith

/-- **In a closed connected surface with positive Euler characteristic every loop has finite
order.** -/
theorem isOfFinOrder_of_eulerCharacteristic_pos {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hpos : 0 < eulerCharacteristic S) (x : S) (γ : FundamentalGroup S x) : IsOfFinOrder γ := by
  have hnull : ∀ u : C(S, Circle), IsNull u := by
    let _ : ChartedSpace ℂ (EuclideanSpace ℝ (Fin 2)) :=
      (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
        |>.toOpenPartialHomeomorph).singletonChartedSpace rfl
    let _ : ChartedSpace ℂ S := ChartedSpace.comp ℂ (EuclideanSpace ℝ (Fin 2)) S
    obtain ⟨b, g, hg⟩ := exists_closedType S
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hg
    · obtain rfl : g = 1 := by
        have := hg.eulerCharacteristic_eq
        have := hg.1
        omega
      exact fun u => hg.isNull_of_one u
    · obtain rfl : g = 0 := by
        have := hg.eulerCharacteristic_eq_of_punctured
        omega
      exact fun u => hg.isNull_of_genus_zero u
  obtain ⟨cs, hcs⟩ := Port.exists_chartedSpace_isManifold_of_surface
    (Port.manifoldInterior_eq_univ_of_chartedSpace (n := 2) (M := S))
  let _ := cs
  have := hcs
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  rcases sphere_or_projectivePlane_or_exists_hom (S := S) with ⟨⟨e⟩⟩ | ⟨q, hq, hfib⟩ | h
  · have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
    rw [Subsingleton.elim γ 1]
    exact IsOfFinOrder.one
  · have hcard := card_fundamentalGroup_of_antipodal hq hfib x
    have : Finite (FundamentalGroup S x) := Nat.finite_of_card_ne_zero (by omega)
    exact isOfFinOrder_of_finite γ
  · obtain ⟨φ, hφ⟩ := h x
    obtain ⟨u, hu⟩ := Circle.exists_fundamentalGroupEquiv_map_eq
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S) φ
    refine absurd (MonoidHom.ext fun δ => ?_) hφ
    obtain ⟨Q, hQ⟩ := hnull u
    rw [← hu δ, Circle.map_eq_one_of_lift u Q (fun a => (hQ a).symm) x δ, map_one,
      MonoidHom.one_apply]

end Surface
