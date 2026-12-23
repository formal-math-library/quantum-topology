/-
The filtration of the skein algebra of the torus associated to the meridian.
-/
import Canon.Lemmas.Skein.TorusMeridianDegree
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Skein.IntersectionFiltration

/-!
# The filtration of the skein algebra of the torus associated to the meridian

A component of a link of the torus whose lift to the plane advances by `(p, q)` meets every
isotopic copy of the meridian in at least `|q|` points, and its class is that of a curve of slope
`(p, q)` up to a scalar, or a scalar.  So a simple diagram which can be pulled to meet the
meridian in at most `n` points has its class in the span of the classes of the links labelled by
the pairs `v` with `|v.2| ≤ n`.

## Main results

* `Skein.intersectionFiltration_torus_meridian_le_span`: the term `F_n` of the filtration
  associated to the meridian lies in the span of these classes.
* `Skein.curveClass_torusMulticurve_notMem_span`: for `n < |v.2|` the class of the link
  labelled `v` does not lie in this span.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein

open TorusProductToSum

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A component of a link of the torus has, for some `m`, its class in the span of the unit and
of the threaded elements `v_T` with `|v.2| ≤ m`, while every copy of it under an isotopy meets
every copy of the meridian under an isotopy in at least `m` points. -/
theorem exists_mem_span_and_le_encard_component {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) (i : Fin n) :
    ∃ m : ℕ, curveClass Surface.torusOrientation R A (range (K i)) ∈
        Submodule.span R (insert (1 : SkeinAlgebra Surface.torusOrientation R A)
      (torusThreaded R A '' {v : ℤ × ℤ | v.2.natAbs ≤ m})) ∧
      ∀ h k : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
        Continuous (fun x : unitInterval × (Circle × Circle) => h x.1 x.2) →
        Continuous (fun x : unitInterval × (Circle × Circle) => k x.1 x.2) →
        h 0 = Homeomorph.refl _ → k 0 = Homeomorph.refl _ →
        (m : ℕ∞) ≤ (h 1 '' range (K i) ∩ k 1 '' {x | x.2 = 1}).encard := by
  obtain ⟨c, p, q, hc, hK, hper, hder, hinj, hpq⟩ := K.exists_torus_lift i
  have hπ2 : (2 * Real.pi) ≠ 0 := by positivity
  have hci : (K.component i).carrier = range (K i) := by
    ext z
    simp only [Knot.Link.carrier, mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨0, hz⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = range (K i) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [← hci]
    exact exists_framedLink_carrier_prod_Icc (K.component i)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (by norm_num)
  rw [curveClass_eq_mk_of_coe_eq _ R A hL]
  rcases hpq with ⟨hp, hq⟩ | hcop
  · refine ⟨0, ?_, fun h k _ _ _ _ => by simp⟩
    refine Submodule.span_mono (singleton_subset_iff.2 (mem_insert _ _)) ?_
    exact (isPlanarLift_frame hc hper hder hinj (P := 1) (Q := 0) (R := 0) (S := 1) (d := 0)
      (by norm_num) (by simp [hp]) (by simp [hq])).mk_mem_span_empty
        (isLatticeCover_frameCover_int (by norm_num)) (preserves_frameCover_int (by norm_num))
        R A (hL.trans (frameCover_image_bandSet_liftBand K i hK (by norm_num)).symm)
  · refine ⟨q.natAbs, ?_, fun h k hh hk hh0 hk0 => ?_⟩
    · obtain ⟨u, v, huv⟩ := id hcop
      have hdet : p * u - q * -v = 1 := by linear_combination huv
      have hL₀ := (coe_ofSet_torusCurve_prod_Icc hcop (a := -1) (b := 1) (by norm_num)).trans
        (frameCover_image_fst_axis p q (-v) u (-1) 1).symm
      refine Submodule.span_le.2 ?_ ((isPlanarLift_frame hc hper hder hinj (R := -v) (S := u)
        (d := 1) hdet (by simp) (by simp)).mk_mem_span_axis (isLatticeCover_frameCover_int hdet)
          (preserves_frameCover_int hdet) R A
          (hL.trans (frameCover_image_bandSet_liftBand K i hK hdet).symm) hL₀)
      rintro _ rfl
      exact Submodule.subset_span (mem_insert_of_mem _ ⟨(p, q), Nat.le_refl _,
        (torusThreaded_of_isCoprime R A hcop).trans (curveClass_of_boundaryless _ R A _)⟩)
    · set g : ℝ → ℝ × ℝ := fun s =>
        c (s / (2 * Real.pi)) - (s / (2 * Real.pi)) • ((p : ℝ), (q : ℝ)) with hgdef
      have hg : Function.Periodic g (2 * Real.pi) := by
        intro s
        simp only [hgdef]
        rw [add_div, div_self hπ2, hper, add_smul, one_smul]
        abel
      have hgc : Continuous g := by
        have := hc.continuous
        simp only [hgdef]
        fun_prop
      have hG : Continuous (Manifold.circleDescent g) := by
        rw [(isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
          fun z => ⟨Complex.arg z, Circle.exp_arg z⟩).continuous_iff]
        simpa [Function.comp_def, Manifold.circleDescent_exp hg] using hgc
      set H : unitInterval × Circle → Circle × Circle := fun x =>
        (x.2 ^ p * Circle.exp (2 * Real.pi * ((x.1 : ℝ) * (Manifold.circleDescent g x.2).1)),
          x.2 ^ q * Circle.exp (2 * Real.pi * ((x.1 : ℝ) * (Manifold.circleDescent g x.2).2)))
        with hHdef
      have hHc : Continuous H := by
        simp only [hHdef]
        fun_prop
      have hH1 : ∀ s : ℝ, H (1, Circle.exp (2 * Real.pi * s)) = K i (2 * Real.pi * s) := by
        intro s
        rw [← hK s]
        simp only [hHdef, Manifold.circleDescent_exp hg]
        simp only [hgdef, mul_div_cancel_left₀ _ hπ2, Icc.coe_one, one_mul,
          ← Circle.exp_intCast_mul, ← Circle.exp_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul]
        ext1 <;> (congr 1; ring_nf)
      have hexp : ∀ z : Circle, ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z := fun z =>
        ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ hπ2, Circle.exp_arg]⟩
      have hHinj : Function.Injective fun z => H (1, z) := by
        intro z w hzw
        obtain ⟨s, rfl⟩ := hexp z
        obtain ⟨s', rfl⟩ := hexp w
        have hzw' : K i (2 * Real.pi * s) = K i (2 * Real.pi * s') := by
          simpa only [hH1] using hzw
        rw [← hK, ← hK, Prod.ext_iff] at hzw'
        obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 hzw'.1.symm
        obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 hzw'.2.symm
        obtain ⟨j, hj⟩ := hinj s s' a b (Prod.ext
          (mul_left_cancel₀ hπ2 (by simp only [Prod.fst_add]; linear_combination ha))
          (mul_left_cancel₀ hπ2 (by simp only [Prod.snd_add]; linear_combination hb)))
        exact (Circle.exp_eq_exp.2 ⟨j, by rw [hj]; ring⟩).symm
      have hrange : range (fun z => H (1, z)) = range (K i) := by
        ext x
        constructor
        · rintro ⟨z, rfl⟩
          obtain ⟨s, rfl⟩ := hexp z
          exact ⟨_, (hH1 s).symm⟩
        · rintro ⟨τ, rfl⟩
          refine ⟨Circle.exp (2 * Real.pi * (τ / (2 * Real.pi))), ?_⟩
          exact (hH1 _).trans (by rw [mul_div_cancel₀ _ hπ2])
      have key := Torus.natAbs_le_encard_of_homotopy (p := p) (q := q) (r := 1) (s := 0)
        (A := fun x : unitInterval × Circle => h x.1 (H x))
        (B := fun x : unitInterval × Circle => k x.1 (x.2, 1))
        (hh.comp (continuous_fst.prodMk hHc))
        (hk.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
        (fun z => by simp [hh0, hHdef]) (fun z => by simp [hk0]) hcop
        ((h 1).injective.comp hHinj)
        ((k 1).injective.comp fun z w e => congrArg Prod.fst e)
      rw [show (p * 0 - q * 1).natAbs = q.natAbs by simp] at key
      refine key.trans (encard_le_encard (inter_subset_inter ?_ ?_))
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, hrange ▸ mem_range_self z, rfl⟩
      · rintro _ ⟨z, rfl⟩
        exact ⟨(z, 1), rfl, rfl⟩

/-- A link of the torus has, for some `m`, its class in the span of the unit and of the threaded
elements `v_T` with `|v.2| ≤ m`, while every copy of it under an isotopy meets every copy of
the meridian under an isotopy in at least `m` points. -/
theorem exists_mem_span_and_le_encard {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) :
    ∃ m : ℕ, curveClass Surface.torusOrientation R A K.carrier ∈
        Submodule.span R (insert (1 : SkeinAlgebra Surface.torusOrientation R A)
      (torusThreaded R A '' {v : ℤ × ℤ | v.2.natAbs ≤ m})) ∧
      ∀ h k : unitInterval → (Circle × Circle) ≃ₜ (Circle × Circle),
        Continuous (fun x : unitInterval × (Circle × Circle) => h x.1 x.2) →
        Continuous (fun x : unitInterval × (Circle × Circle) => k x.1 x.2) →
        h 0 = Homeomorph.refl _ → k 0 = Homeomorph.refl _ →
        (m : ℕ∞) ≤ (h 1 '' K.carrier ∩ k 1 '' {x | x.2 = 1}).encard := by
  induction n with
  | zero =>
    have h1 : curveClass Surface.torusOrientation R A (∅ : Set (Circle × Circle)) = 1 := by
      rw [curveClass_of_boundaryless, Set.empty_prod, FramedLink.ofSet_empty]
      rfl
    refine ⟨0, ?_, fun h k _ _ _ _ => by simp⟩
    rw [show K.carrier = ∅ by simp [Knot.Link.carrier], h1]
    exact Submodule.subset_span (mem_insert _ _)
  | succ n ih =>
    obtain ⟨m₀, hm₀, hb₀⟩ := exists_mem_span_and_le_encard_component R A K 0
    obtain ⟨m₁, hm₁, hb₁⟩ := ih (K.sublink (Fin.succEmb n))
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
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩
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
    refine ⟨m₀ + m₁, ?_, fun h k hh hk hh0 hk0 => ?_⟩
    · rw [hmul]
      exact (torusThreaded_isThreadedFamily R A).span_mul_span_le m₀ m₁
        (Submodule.mul_mem_mul hm₀ hm₁)
    · rw [hcar, image_union, union_inter_distrib_right, encard_union_eq
        (((disjoint_image_iff (h 1).injective).2 hd).mono inter_subset_left inter_subset_left)]
      push_cast
      exact add_le_add (hb₀ h k hh hk hh0 hk0) (hb₁ h k hh hk hh0 hk0)

/-- The span of the unit and of the threaded elements `v_T` with `|v.2| ≤ n` lies in the span of
the classes of the links labelled by the pairs `v` with `|v.2| ≤ n`. -/
theorem span_torusThreaded_le_span_curveClass (n : ℕ) :
    Submodule.span R (insert (1 : SkeinAlgebra Surface.torusOrientation R A)
      (torusThreaded R A '' {v : ℤ × ℤ | v.2.natAbs ≤ n})) ≤ Submodule.span R
      ((fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v)) ''
        {v | v.2.natAbs ≤ n}) := by
  rw [Submodule.span_le]
  rintro _ (rfl | ⟨v, hv, rfl⟩)
  · refine Submodule.subset_span ⟨((0 : ℤ), (0 : ℤ)), Nat.zero_le n, ?_⟩
    simpa using curveClass_torusMulticurve_nsmul R A (a := 1) (b := 0) isCoprime_one_left 0
  · refine Submodule.span_mono (image_mono (fun w hw => ?_))
      (torusThreaded_mem_span_curveClass_torusMulticurve R A v)
    exact Nat.le_trans hw hv

/-- **The filtration of the torus for its meridian.**  The term `F_n` of the filtration
associated to the meridian lies in the span of the classes of the links labelled by the pairs
`v` with `|v.2| ≤ n`. -/
theorem intersectionFiltration_torus_meridian_le_span (n : ℕ) :
    intersectionFiltration Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} n ≤
      Submodule.span R
        ((fun v : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve v)) ''
          {v | v.2.natAbs ≤ n}) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨α, ⟨-, hn⟩, rfl⟩
  refine span_torusThreaded_le_span_curveClass R A n ?_
  rcases curveClass_eq_one_or_exists_link Surface.torusOrientation R A α with h | ⟨l, K, hK⟩
  · rw [h]
    exact Submodule.subset_span (mem_insert _ _)
  rw [inwardCopy_of_boundaryless] at hK
  subst hK
  obtain ⟨m, hm, hb⟩ := exists_mem_span_and_le_encard R A K
  rw [Finset.sum_singleton] at hn
  have hmn : m ≤ n := by
    have h' : (m : ℕ∞) ≤ Surface.geometricIntersection K.carrier {x | x.2 = 1} :=
      Surface.le_geometricIntersection_of_ambientIsotopic fun α' β' hα hβ => by
        obtain ⟨h, hh, hh0, rfl⟩ := hα
        obtain ⟨k, hk, hk0, rfl⟩ := hβ
        exact hb h k hh hk hh0 hk0
    exact_mod_cast h'.trans hn
  exact Submodule.span_mono (insert_subset_insert (image_mono
    fun w (hw : _ ≤ _) => le_trans hw hmn)) hm

/-- For `n < |v.2|` the class of the link labelled `v` does not lie in the span of the classes
of the links labelled by the pairs `w` with `|w.2| ≤ n`, over a ring with `0 ≠ 1`. -/
theorem curveClass_torusMulticurve_notMem_span [Nontrivial R] {v : ℤ × ℤ} {n : ℕ}
    (hn : n < v.2.natAbs) :
    curveClass Surface.torusOrientation R A (torusMulticurve v) ∉ Submodule.span R
      ((fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve w)) ''
        {w | w.2.natAbs ≤ n}) := by
  set S : Set (ℤ × ℤ) := {w | 0 < w.1 ∨ (w.1 = 0 ∧ 0 ≤ w.2)}
  have hrep : ∀ w : ℤ × ℤ, ∃ u ∈ S, u.2.natAbs = w.2.natAbs ∧
      torusMulticurve u = torusMulticurve w := by
    intro w
    by_cases hw : w ∈ S
    · exact ⟨w, hw, rfl, rfl⟩
    · refine ⟨-w, ?_, by simp, torusMulticurve_neg w⟩
      simp only [S, mem_ofPred_eq, not_or, not_and, Prod.fst_neg, Prod.snd_neg] at hw ⊢
      omega
  obtain ⟨u, hu, hu2, huv⟩ := hrep v
  rw [← huv]
  intro hmem
  have hmem' : curveClass Surface.torusOrientation R A (torusMulticurve u) ∈ Submodule.span R
      ((fun w : ℤ × ℤ => curveClass Surface.torusOrientation R A (torusMulticurve w)) ''
        {w | w ∈ S ∧ w.2.natAbs ≤ n}) := by
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨w', hw', h2, he⟩ := hrep w
    exact ⟨w', ⟨hw', h2.trans_le hw⟩, by simp only [he]⟩
  have hli : LinearIndependent R fun w : S =>
      curveClass Surface.torusOrientation R A (torusMulticurve (w : ℤ × ℤ)) :=
    linearIndepOn_curveClass_torusMulticurve R A
  refine hli.notMem_span_image (x := ⟨u, hu⟩) (s := {w | (w : ℤ × ℤ).2.natAbs ≤ n})
    (fun h => Nat.not_le.2 (hu2.symm ▸ hn) h) ?_
  refine Submodule.span_mono ?_ hmem'
  rintro _ ⟨w, ⟨hwS, hw⟩, rfl⟩
  exact ⟨⟨w, hwS⟩, hw, rfl⟩

end Skein

end
