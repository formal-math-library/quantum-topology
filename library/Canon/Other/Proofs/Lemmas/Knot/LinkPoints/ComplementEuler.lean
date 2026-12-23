import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Euler characteristic of the complement of a link in the sphere

The sphere is covered by the complement of a link and the tubes about its components; the tubes
and the tubes without their cores have Euler characteristic zero, as has the sphere.

## Main results

* `Canon.Link.IsOpenTubeFamily.hasEulerChar_compl_sphereImage`
-/

noncomputable section

open Set Function Topology Complex

namespace Canon

/-- The three-sphere has Euler characteristic zero. -/
theorem hasEulerChar_sphereThree : HasEulerChar SphereThree 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 + 2 := finrank_euclideanSpace_fin
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, hfin]; norm_num
  have : PathConnectedSpace SphereThree :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  refine ⟨fun n => if n = 0 ∨ n = 3 then 1 else 0, 4, fun n => ?_, fun n hn => if_neg (by omega),
    by simp [alternatingRankSum, Finset.sum_range_succ]⟩
  rcases n with _ | n
  · simpa using rank_reducedHomology_addPoint_zero (X := SphereThree)
  rw [rank_reducedHomology_addPoint_succ]
  by_cases h : n = 2
  · subst h
    obtain ⟨e⟩ := nonempty_singularHomology_sphere_equiv (E := EuclideanSpace ℝ (Fin 4)) hfin
    simpa using e.toIntLinearEquiv.rank_eq.trans (Module.rank_self ℤ)
  · have := subsingleton_singularHomology_sphere (E := EuclideanSpace ℝ (Fin 4)) (m := 2 + 1)
      hfin (k := n + 1) (by omega) (by omega)
    simp [h]

/-- A product of the circle with a contractible subset of the plane has Euler characteristic
zero. -/
private theorem hasEulerChar_circle_prod {s : Set ℂ} (hne : s.Nonempty) {z : ℂ}
    (hs : StarConvex ℝ z s) : HasEulerChar ↥((univ : Set Circle) ×ˢ s) 0 := by
  have : ContractibleSpace s := hs.contractibleSpace hne
  exact (hasEulerChar_circle.prod_contractible (Y := s)).of_homeomorph
    (((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl s)).trans
      (Homeomorph.Set.prod univ s).symm)

/-- The circle times the punctured plane has Euler characteristic zero. -/
theorem hasEulerChar_circle_prod_punctured :
    HasEulerChar ↥((univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ)) 0 := by
  set X := ↥((univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ))
  let A : Set X := {p | (p.1.2 : ℂ) ∈ slitPlane}
  let B : Set X := {p | -(p.1.2 : ℂ) ∈ slitPlane}
  have hA : IsOpen A := isOpen_slitPlane.preimage (by fun_prop)
  have hB : IsOpen B := isOpen_slitPlane.preimage (by fun_prop)
  have part : ∀ (s : Set ℂ) (hs : s ⊆ {0}ᶜ) (W : Set X),
      (∀ p : X, p ∈ W ↔ (p.1.2 : ℂ) ∈ s) →
      HasEulerChar ↥((univ : Set Circle) ×ˢ s) 0 → HasEulerChar W 0 := fun s hs W hW h =>
    h.of_homeomorph
      { toFun := fun p => ⟨⟨p.1, trivial, hs p.2.2⟩, (hW _).2 p.2.2⟩
        invFun := fun p => ⟨p.1.1, trivial, (hW _).1 p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hne : ∀ z ∈ slitPlane, z ∈ ({0}ᶜ : Set ℂ) := fun z hz h0 =>
    zero_notMem_slitPlane (h0 ▸ hz)
  have hAχ : HasEulerChar A 0 := part slitPlane hne A (fun _ => Iff.rfl)
    (hasEulerChar_circle_prod ⟨1, one_mem_slitPlane⟩ starConvex_one_slitPlane)
  have hBχ : HasEulerChar B 0 := part (-slitPlane) (fun z hz h0 => zero_notMem_slitPlane
      (by simpa [mem_singleton_iff.1 h0] using (show -z ∈ slitPlane from hz))) B
    (fun _ => Iff.rfl)
    (hasEulerChar_circle_prod (z := -1) ⟨-1, by simp [one_mem_slitPlane]⟩
      starConvex_one_slitPlane.neg)
  let upper : Set X := {p | 0 < (p.1.2 : ℂ).im}
  let lower : Set X := {p | (p.1.2 : ℂ).im < 0}
  have hI : A ∩ B = upper ∪ lower := by
    ext p
    simp only [A, B, upper, lower, mem_inter_iff, mem_union, mem_ofPred_eq,
      mem_slitPlane_iff, neg_re, neg_im, neg_ne_zero]
    constructor
    · rintro ⟨h | h, h' | h'⟩ <;>
        first | (exfalso; linarith) | exact (ne_iff_lt_or_gt.1 ‹_ ≠ _›).symm
    · rintro (h | h)
      · exact ⟨Or.inr h.ne', Or.inr h.ne'⟩
      · exact ⟨Or.inr h.ne, Or.inr h.ne⟩
  have hcover : A ∪ B = univ := eq_univ_of_forall fun p => by
    simp only [A, B, mem_union, mem_ofPred_eq, mem_slitPlane_iff, neg_re, neg_im, neg_ne_zero]
    by_cases h : (p.1.2 : ℂ).im = 0
    · have : (p.1.2 : ℂ).re ≠ 0 := fun hr => p.2.2 (Complex.ext hr h)
      rcases lt_or_gt_of_ne this with hr | hr
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (Or.inl hr)
    · exact Or.inl (Or.inr h)
  have hup : HasEulerChar upper 0 := part {z | 0 < z.im}
    (fun z (hz : 0 < z.im) h0 => by simp [mem_singleton_iff.1 h0] at hz) upper (fun _ => Iff.rfl)
    (hasEulerChar_circle_prod ⟨I, by simp⟩ ((convex_halfSpace_im_gt 0).starConvex
      (show I ∈ {z : ℂ | 0 < z.im} by simp)))
  have hlo : HasEulerChar lower 0 := part {z | z.im < 0}
    (fun z (hz : z.im < 0) h0 => by simp [mem_singleton_iff.1 h0] at hz) lower (fun _ => Iff.rfl)
    (hasEulerChar_circle_prod ⟨-I, by simp⟩ ((convex_halfSpace_im_lt 0).starConvex
      (show -I ∈ {z : ℂ | z.im < 0} by simp)))
  have hIχ : HasEulerChar ↥(A ∩ B) 0 := by
    rw [hI]
    simpa using hup.union (isOpen_lt continuous_const (by fun_prop))
      (isOpen_lt (by fun_prop) continuous_const)
      (disjoint_left.2 fun p (h : 0 < _) (h' : _ < 0) => lt_irrefl (0 : ℝ) (h.trans h')) hlo
  simpa using hAχ.of_cover hA hB hcover hBχ hIχ

namespace Link.IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The complement of a link in the three-sphere has Euler characteristic zero. -/
theorem hasEulerChar_compl_sphereImage (h : L.IsOpenTubeFamily τ) :
    HasEulerChar ↥(L.sphereImage)ᶜ 0 := by
  let U : Set SphereThree := (L.sphereImage)ᶜ
  let T : (Circle × ℂ) × Fin L.numComponents → SphereThree := fun p => sphereTube τ p.2 p.1
  have hT : IsOpenEmbedding T := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_right.2 fun i => (isOpenEmbedding_sphereTube h i).continuous)
      (fun p q e => Prod.ext (sphereTube_eq h e).2 (sphereTube_eq h e).1) fun W hW => ?_
    have : T '' W = ⋃ i, sphereTube τ i '' {p | (p, i) ∈ W} := by
      ext q
      constructor
      · rintro ⟨⟨p, i⟩, hp, rfl⟩
        exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
      · intro hq
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact ⟨(p, i), hp, rfl⟩
    rw [this]
    exact isOpen_iUnion fun i => (isOpenEmbedding_sphereTube h i).isOpenMap _
      (hW.preimage (Continuous.prodMk_left i))
  have hU : IsOpen U := L.isClosed_sphereImage.isOpen_compl
  have hcover : U ∪ range T = univ := eq_univ_of_forall fun q => by
    by_cases hq : q ∈ L.sphereImage
    · obtain ⟨i, a, e⟩ := h.mem_sphereImage_iff.1 hq
      exact Or.inr ⟨((a, 0), i), e⟩
    · exact Or.inl hq
  have hV : HasEulerChar (range T) 0 := by
    have := (hasEulerChar_circle.prod_contractible (Y := ℂ)).prod_finite (Fin L.numComponents)
    rw [mul_zero] at this
    exact this.of_homeomorph hT.isEmbedding.toHomeomorph
  have hI : HasEulerChar ↥(U ∩ range T) 0 := by
    let s : Set (Circle × ℂ) := (univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ)
    have := hasEulerChar_circle_prod_punctured.prod_finite (Fin L.numComponents)
    rw [mul_zero] at this
    let g : ↥s × Fin L.numComponents → SphereThree := fun p => T (p.1.1, p.2)
    have hg : IsEmbedding g :=
      hT.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
    refine (this.of_homeomorph hg.toHomeomorph).of_homeomorph (Homeomorph.setCongr ?_)
    ext q
    constructor
    · rintro ⟨⟨⟨⟨a, z⟩, -, hz⟩, i⟩, rfl⟩
      exact ⟨h.sphereTube_notMem (mem_compl_singleton_iff.1 hz), mem_range_self _⟩
    · rintro ⟨hq, ⟨⟨⟨a, z⟩, i⟩, rfl⟩⟩
      exact ⟨(⟨(a, z), trivial, fun h0 : z = 0 =>
        hq (h.mem_sphereImage_iff.2 ⟨i, a, h0 ▸ rfl⟩)⟩, i), rfl⟩
  obtain ⟨b, hb⟩ :=
    HasEulerChar.exists_of_cover hU hT.isOpen_range hcover hasEulerChar_sphereThree hI
  have e := (hb.of_cover hU hT.isOpen_range hcover hV hI).unique hasEulerChar_sphereThree
  rwa [show b = 0 by simpa using e] at hb

end Link.IsOpenTubeFamily

end Canon

end
