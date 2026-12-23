/-
The classes of the simple closed curves of the torus lie in the span of the unit and the threaded
curves.
-/
import Canon.Lemmas.Skein.EssentialCurve
import Canon.Lemmas.Skein.NullCurve
import Canon.Lemmas.Skein.TorusCurveLift
import Canon.Lemmas.Skein.TorusAlgebraUnique
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Curves of the torus in its skein algebra

In the skein algebra of the torus `Circle × Circle`, the class of every link of the torus, framed
vertically, is a linear combination of the unit and of the threaded elements `(p, q)_T`: each
component is either a curve of slope `(p, q)` up to isotopy and twists of the framing, or a
trivial knot up to twists of the framing, the class of the link is the product of the classes of
its components, and by the product-to-sum formula the span of the unit and the threaded elements
is closed under products.

## Main results

* `Skein.IsThreadedFamily.mem_span_repFamily`: every member of a family obeying the
  product-to-sum formula lies in the span of the unit and of the members of the representatives.
* `Skein.IsThreadedFamily.mul_mem_span_repFamily`: the span of the unit and of a family obeying
  the product-to-sum formula is closed under products.
* `Skein.curveClass_mem_span_repFamily_torusThreaded`: the class of a link of the torus lies in
  the span of the unit and the threaded elements.
* `Skein.span_repFamily_torusThreaded_eq_top`: if the classes of the links of the torus span its
  skein algebra, so do the unit and the threaded elements.
-/

open scoped Manifold ContDiff Pointwise
open Set

noncomputable section

namespace Skein

open TorusProductToSum

/-- Every member of a family obeying the product-to-sum formula lies in the span of the unit and
of the members indexed by the representatives. -/
theorem IsThreadedFamily.mem_span_repFamily {R : Type*} [CommRing R] {K : Type*} [Ring K]
    [Algebra R K] {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) (v : ℤ × ℤ) :
    t v ∈ Submodule.span R (range (repFamily t)) := by
  rcases eq_zero_or_isRep_or_isRep_neg v with rfl | h | h
  · have h1 : (1 : K) ∈ Submodule.span R (range (repFamily t)) :=
      Submodule.subset_span ⟨none, rfl⟩
    rw [ht.1, ← one_add_one_eq_two]
    exact add_mem h1 h1
  · exact Submodule.subset_span ⟨some ⟨v, h⟩, rfl⟩
  · rw [← ht.2.1 v]
    exact Submodule.subset_span ⟨some ⟨-v, h⟩, rfl⟩

/-- The span of the unit and of the members of a family obeying the product-to-sum formula is
closed under products. -/
theorem IsThreadedFamily.mul_mem_span_repFamily {R : Type*} [CommRing R] {K : Type*} [Ring K]
    [Algebra R K] {z : Rˣ} {t : ℤ × ℤ → K} (ht : IsThreadedFamily z t) {a b : K}
    (ha : a ∈ Submodule.span R (range (repFamily t)))
    (hb : b ∈ Submodule.span R (range (repFamily t))) :
    a * b ∈ Submodule.span R (range (repFamily t)) := by
  have hgen : range (repFamily t) * range (repFamily t) ⊆
      (Submodule.span R (range (repFamily t)) : Set K) := by
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    rcases i with _ | v
    · simpa only [repFamily, one_mul] using
        (Submodule.subset_span ⟨j, rfl⟩ : repFamily t j ∈ Submodule.span R (range (repFamily t)))
    rcases j with _ | w
    · simpa only [repFamily, mul_one] using
        (Submodule.subset_span ⟨some v, rfl⟩ :
          repFamily t (some v) ∈ Submodule.span R (range (repFamily t)))
    · change t v * t w ∈ Submodule.span R (range (repFamily t))
      rw [ht.2.2]
      exact add_mem (Submodule.smul_mem _ _ (IsThreadedFamily.mem_span_repFamily ht _))
        (Submodule.smul_mem _ _ (IsThreadedFamily.mem_span_repFamily ht _))
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  exact Submodule.span_le.2 hgen h

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a component of a link of the torus, framed vertically, lies in the span of the
unit and the threaded elements. -/
theorem curveClass_range_mem_span_repFamily_torusThreaded {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) (i : Fin n) :
    curveClass Surface.torusOrientation R A (range (K i)) ∈
      Submodule.span R (range (repFamily (torusThreaded R A))) := by
  obtain ⟨p, q, r, s, d, x, y, hdet, hd, hlift, himg⟩ := exists_isPlanarLift_component K i
  have hπ := isLatticeCover_frameCover_int hdet
  have ho : (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation Surface.torusOrientation)
      (frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ))) := preserves_frameCover_int hdet
  have hci : (K.component i).carrier = range (K i) := by
    ext z
    simp only [Knot.Link.carrier, mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨0, hz⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = range (K i) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← hci]
    exact exists_framedLink_carrier_prod_Icc (K.component i)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)
  have hcl : curveClass Surface.torusOrientation R A (range (K i)) =
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L := by
    rw [curveClass_eq_mk_of_coe_eq _ R A hL]
  have hL' : (L : Set ((Circle × Circle) × ℝ)) =
      frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' bandSet ![liftBand x y] :=
    hL.trans himg.symm
  rw [hcl]
  rcases hd with rfl | rfl
  · refine Submodule.span_le.2 ?_ (hlift.mk_mem_span_empty hπ ho R A hL')
    rintro _ rfl
    exact Submodule.subset_span ⟨none, rfl⟩
  · have hcop : IsCoprime p q := ⟨s, -r, by linarith⟩
    have hL₀ := (coe_ofSet_torusCurve_prod_Icc hcop (a := -1) (b := 1) (by norm_num)).trans
      (frameCover_image_fst_axis p q r s (-1) 1).symm
    refine Submodule.span_le.2 ?_ (hlift.mk_mem_span_axis hπ ho R A hL' hL₀)
    rintro _ rfl
    have hthr : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
        (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (torusCurve p q ×ˢ Icc (-1 : ℝ) 1)) = torusThreaded R A (p, q) :=
      (curveClass_of_boundaryless _ R A _).symm.trans (torusThreaded_of_isCoprime R A hcop).symm
    rw [SetLike.mem_coe, hthr]
    exact IsThreadedFamily.mem_span_repFamily (torusThreaded_isThreadedFamily R A) (p, q)

/-- **Links of the torus in its skein algebra.**  The class of every link of the torus
`Circle × Circle`, framed vertically, is a linear combination of the unit and of the threaded
elements `(p, q)_T`. -/
theorem curveClass_mem_span_repFamily_torusThreaded {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) :
    curveClass Surface.torusOrientation R A K.carrier ∈
      Submodule.span R (range (repFamily (torusThreaded R A))) := by
  induction n with
  | zero =>
    have h : K.carrier = ∅ := by
      simp [Knot.Link.carrier]
    have h1 : curveClass Surface.torusOrientation R A (∅ : Set (Circle × Circle)) = 1 := by
      rw [curveClass_of_boundaryless, Set.empty_prod, FramedLink.ofSet_empty]
      rfl
    rw [h, h1]
    exact Submodule.subset_span ⟨none, rfl⟩
  | succ n ih =>
    have hcar : K.carrier = range (K 0) ∪ (K.sublink (Fin.succEmb n)).carrier := by
      ext x
      simp only [Knot.Link.carrier, mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.cases with
        | zero => exact Or.inl hi
        | succ j => exact Or.inr ⟨j, hi⟩
      · rintro (hi | ⟨j, hj⟩)
        · exact ⟨0, hi⟩
        · exact ⟨j.succ, hj⟩
    have hd : Disjoint (range (K 0)) (K.sublink (Fin.succEmb n)).carrier := by
      rw [Set.disjoint_left]
      rintro x ⟨s, rfl⟩ hx
      simp only [Knot.Link.carrier, mem_iUnion] at hx
      obtain ⟨j, t, ht⟩ := hx
      exact Fin.succ_ne_zero j (K.injective ht).1
    have hc0 : (K.component 0).carrier = range (K 0) := by
      ext x
      simp only [Knot.Link.carrier, mem_iUnion]
      constructor
      · rintro ⟨_, hx⟩
        exact hx
      · intro hx
        exact ⟨0, hx⟩
    have h₁ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        (L : Set ((Circle × Circle) × ℝ)) = range (K 0) ×ˢ Icc (-1 : ℝ) 1 := by
      rw [← hc0]
      exact exists_framedLink_carrier_prod_Icc (K.component 0)
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)
    have h₂ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
        (L : Set ((Circle × Circle) × ℝ)) =
          (K.sublink (Fin.succEmb n)).carrier ×ˢ Icc (-1 : ℝ) 1 :=
      exists_framedLink_carrier_prod_Icc (K.sublink (Fin.succEmb n))
        (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)
    have hmul : curveClass Surface.torusOrientation R A K.carrier =
        curveClass Surface.torusOrientation R A (range (K 0)) *
          curveClass Surface.torusOrientation R A (K.sublink (Fin.succEmb n)).carrier := by
      rw [hcar]
      simp only [curveClass_of_boundaryless]
      exact SkeinAlgebra.mk_ofSet_union_prod Surface.torusOrientation R A h₁ h₂ hd
    rw [hmul]
    exact IsThreadedFamily.mul_mem_span_repFamily (torusThreaded_isThreadedFamily R A)
      (curveClass_range_mem_span_repFamily_torusThreaded R A K 0) (ih _)

/-- If the classes of the links of the torus, framed vertically, span its skein algebra, then so
do the unit and the threaded elements. -/
theorem span_repFamily_torusThreaded_eq_top
    (h : Submodule.span R {x | ∃ (n : ℕ) (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n),
      x = curveClass Surface.torusOrientation R A K.carrier} = ⊤) :
    Submodule.span R (range (repFamily (torusThreaded R A))) = ⊤ := by
  rw [eq_top_iff, ← h, Submodule.span_le]
  rintro x ⟨n, K, rfl⟩
  exact curveClass_mem_span_repFamily_torusThreaded R A K

end Skein
