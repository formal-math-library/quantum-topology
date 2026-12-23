/-
Two families of tangles with the same moving ends.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.SlideUnique

/-!
# Families of tangles with the same ends

The ends of a smooth family of balanced tangles are brought to rest by level preserving
diffeomorphisms of the cylinder.  So two families with the same moving ends whose last members are
isotopic relative to the boundary have isotopic first members.

## Main results

* `RefinedNotions.BalancedTangle.exists_isotopy_of_families`
-/

open Set Function IsotopyExtension FloerLinks.GrigsbyNi FurtherTheory.TangleClosure
open scoped ContDiff

noncomputable section

namespace RefinedNotions

namespace BalancedTangle

open Knot (cylinder openCylinder)

variable {n c : ℕ}

/-- The ends of a smooth family of tangles keep their heights. -/
theorem height_endPoint_eq {F : ℝ → Knot.BalancedTangle n c}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) (u v : ℝ) (p : Fin n × Bool) :
    (endPoint (F u) p).2 = (endPoint (F v) p).2 :=
  isPreconnected_univ.constant_of_mapsTo (T := {0, 1}) (toFinite _).isDiscrete
    (continuous_snd.comp ((hF p.1).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn
    (fun u _ => (endPoint_mem (F u) p).2) (mem_univ u) (mem_univ v)

/-- **The ends of a family of tangles are brought to rest** by a smooth family `L` of level
preserving diffeomorphisms with the inverses `K`, which begins at the identity. -/
theorem exists_levels_of_family {F : ℝ → Knot.BalancedTangle n c}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) :
    ∃ L K : ℝ → ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => L p.1 p.2) ∧
      (∀ u, ContDiff ℝ ∞ (K u)) ∧ (∀ u, LeftInverse (K u) (L u)) ∧
      (∀ u, LeftInverse (L u) (K u)) ∧ (∀ u x, (L u x).2 = x.2) ∧
      (∀ u x, ‖(L u x).1‖ < 1 ↔ ‖x.1‖ < 1) ∧
      (∀ u x, ((K u x ∈ cylinder ↔ x ∈ cylinder) ∧ (K u x ∈ openCylinder ↔ x ∈ openCylinder)) ∧
        (L u x ∈ cylinder ↔ x ∈ cylinder) ∧ (L u x ∈ openCylinder ↔ x ∈ openCylinder)) ∧
      (∀ x, L 0 x = x) ∧
      ∀ u p, L u (endPoint (F (Real.smoothTransition u)) p) = endPoint (F 0) p := by
  have hend : ∀ p, ContDiff ℝ ∞ fun u => (endPoint (F u) p).1 := fun p =>
    contDiff_fst.comp ((hF p.1).comp (contDiff_id.prodMk contDiff_const))
  have hplane := fun h : ℝ => exists_plane_isotopy
    (fun (p : {p // (endPoint (F 0) p).2 = h}) u => (endPoint (F u) p).1) (fun p => hend p)
    (fun p u _ => mem_ball_zero_iff.1 (endPoint_mem (F u) p).1) fun p q u _ he =>
      Subtype.ext (endPoint_injective (F u) (Prod.ext he (by
        rw [height_endPoint_eq hF u 0, height_endPoint_eq hF u 0, p.2, q.2])))
  obtain ⟨g₀, χ₀, hg₀, hχ₀, hχg₀, hgχ₀, hg₀0, hfix₀, hball₀, htrack₀⟩ := hplane 0
  obtain ⟨g₁, χ₁, hg₁, hχ₁, hχg₁, hgχ₁, hg₁0, hfix₁, hball₁, htrack₁⟩ := hplane 1
  have hχ₀0 : ∀ z, χ₀ 0 z = z := fun z => by conv_lhs => rw [← hg₀0 z, hχg₀]
  have hχ₁0 : ∀ z, χ₁ 0 z = z := fun z => by conv_lhs => rw [← hg₁0 z, hχg₁]
  refine ⟨levelInv χ₀ χ₁, levelMap g₀ g₁, (contDiff_levelMap hχ₀ hχ₁).2, fun u =>
    (contDiff_levelMap hg₀ hg₁).1.comp (contDiff_const.prodMk contDiff_id), fun u x => by
    simp [levelMap, levelInv, hgχ₀, hgχ₁], fun u x => by simp [levelMap, levelInv, hχg₀, hχg₁],
    fun u x => rfl, fun u x => ⟨fun h => ?_, fun h => (hball₁ _ _ (hball₀ _ _ h).2).2⟩,
    fun u x => ⟨(levelMap_mem (fun u z => ⟨fun h => (hfix₀ u z h).1, fun h => (hball₀ u z h).1⟩)
      (fun u z => ⟨fun h => (hfix₁ u z h).1, fun h => (hball₁ u z h).1⟩) u x).1,
      (levelMap_mem (fun u z => ⟨fun h => (hfix₀ u z h).2, fun h => (hball₀ u z h).2⟩)
      (fun u z => ⟨fun h => (hfix₁ u z h).2, fun h => (hball₁ u z h).2⟩) u x).2⟩,
    fun x => by simp [levelInv, hχ₀0, hχ₁0], fun u p => ?_⟩
  · by_contra hc
    have h1 := not_lt.1 hc
    simp only [levelInv, (hfix₀ _ _ h1).2, (hfix₁ _ _ h1).2] at h
    exact hc h
  · have hp := height_endPoint_eq hF (Real.smoothTransition u) 0 p
    refine Prod.ext ?_ hp
    rcases (endPoint_mem (F 0) p).2 with h | h
    · simp only [levelInv, hp, h, Real.smoothTransition.zero, sub_zero, mul_one, mul_zero, hχ₁0,
        ← htrack₀ u ⟨p, h⟩, hχg₀]
    · rw [mem_singleton_iff] at h
      simp only [levelInv, hp, h, Real.smoothTransition.one, sub_self, mul_one, mul_zero, hχ₀0,
        ← htrack₁ u ⟨p, h⟩, hχg₁]

/-- **Families with the same moving ends.**  If the ends of two smooth families of balanced tangles
agree at all times and an ambient isotopy relative to the cylinder carries the last member of one to
that of the other, then the same holds for the first members. -/
theorem exists_isotopy_of_families {F F' : ℝ → Knot.BalancedTangle n c}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hc : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2)
    (hF' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F' p.1).arc i p.2)
    (hc' : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F' p.1).circle j p.2)
    (hend : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∃ j, ∃ s ∈ ({0, 1} : Set ℝ),
      ∀ u, (F' u).arc i t = (F u).arc j s)
    (h : ∃ H, IsAmbientIsotopyRel cylinder H ∧ H 1 '' (F 1).carrier = (F' 1).carrier) :
    ∃ H, IsAmbientIsotopyRel cylinder H ∧ H 1 '' (F 0).carrier = (F' 0).carrier := by
  obtain ⟨L, K, hL, hK, hKL, hLK, hlev, hball, hmem, hL0, hrest⟩ := exists_levels_of_family hF
  have hL1 : ContDiff ℝ ∞ (L 1) := hL.comp (contDiff_const.prodMk contDiff_id)
  have key : ∀ G : ℝ → Knot.BalancedTangle n c,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).arc i p.2) →
      (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).circle j p.2) →
      (∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∃ x, ∀ u,
        L u ((G (Real.smoothTransition u)).arc i t) = x) →
      ∃ H, IsAmbientIsotopyRel cylinder H ∧ H 1 '' (G 0).carrier = L 1 '' (G 1).carrier := by
    intro G hG hGc hGe
    obtain ⟨H, hH, hH1⟩ := exists_isotopy_of_levelled (fun u => G (Real.smoothTransition u))
      (fun i => ContDiff.comp (g := fun p : ℝ × ℝ => curve (G p.1) i p.2)
        (by rcases i with i | j; exacts [hG i, hGc j])
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      hL hK hKL hlev hball fun i t ht s s' => by
        obtain ⟨x, hx⟩ := hGe i t ht
        rw [hx, hx]
    refine ⟨H, hH, ?_⟩
    rw [carrier_eq_iUnion_curve, carrier_eq_iUnion_curve, image_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image, image_image]
    refine image_congr fun t ht => ?_
    simpa only [Real.smoothTransition.zero, Real.smoothTransition.one, hL0] using hH1 i t ht
  have hrestF : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∃ x, ∀ u,
      L u ((F (Real.smoothTransition u)).arc i t) = x := fun i t ht => by
    rcases ht with rfl | rfl
    exacts [⟨_, fun u => hrest u (i, false)⟩, ⟨_, fun u => hrest u (i, true)⟩]
  obtain ⟨H, hH, hH1⟩ := h
  obtain ⟨H₁, hH₁, hH₁1⟩ := key F hF hc hrestF
  obtain ⟨H₂, hH₂, hH₂1⟩ := key F' hF' hc' fun i t ht => by
    obtain ⟨j, s, hs, he⟩ := hend i t ht
    simpa only [he] using hrestF j s hs
  obtain ⟨H₃, hH₃, hH₃1⟩ := hH₂.exists_reverse
  refine ⟨_, (hH₁.comp (isAmbientIsotopyRel_conj hH hL1 (hK 1) (hKL 1) (hLK 1)
    (fun x => (hmem 1 x).2) fun x => (hmem 1 x).1)).comp hH₃, ?_⟩
  have e : (fun x => H₃ 1 (L 1 (H 1 (K 1 (H₁ 1 x))))) '' (F 0).carrier =
      H₃ 1 '' (L 1 '' (H 1 '' (K 1 '' (H₁ 1 '' (F 0).carrier)))) := by
    simp only [image_image]
  rw [e, hH₁1, (hKL 1).image_image, hH1, ← hH₂1, image_image]
  simp only [hH₃1, image_id']

end BalancedTangle

end RefinedNotions
