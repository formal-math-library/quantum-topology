/-
Framed links in a thickened surface: the stack of a link above a lower link is their union.
-/
import Canon.Lemmas.Skein.Algebra

/-!
# The stack of a framed link above a lower one is isotopic to their union

Let `L₁` and `L₂` be framed links in a thickened surface `F × ℝ` such that, wherever both lie
over the same point of `F`, the point of `L₁` is higher than the point of `L₂`.  Then the stack
of `L₁` above `L₂` is joined to the union `L₁ ∪ L₂` by an isotopy of bands, which brings both
links back to their own heights: at every moment the points of `L₁` stay above the points of
`L₂` over the same point of the surface.  This holds in particular when the projections of `L₁`
and `L₂` to `F` (their shadows) are disjoint.

A framed link is also joined by an isotopy of bands to each of its translates along the heights.
Hence the product of the classes of two framed links in the skein algebra is the class of the
union of the second link with a translate of the first that lies above it.

## Main results

* `Skein.FramedLink.bandIsotopic_stack_union_of_above`: the isotopy of bands.
* `Skein.FramedLink.bandIsotopic_stack_union`: the case of disjoint shadows.
* `Skein.FramedLink.bandIsotopic_add_height`: translating a framed link along the heights.
* `Skein.SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height`: the product of two link classes as the
  class of a union.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace FramedLink

/-- At every time, the height change `unitDown` of a height stays below the height change
`unitUp` of a greater height. -/
theorem _root_.Skein.Height.unitDown_lt_unitUp (u : ℝ) {t t' : ℝ} (h : t' < t) :
    unitDown u t' < unitUp u t := by
  have h1 : 0 < (1 - Real.smoothTransition u) * (up t - down t') +
      Real.smoothTransition u * (t - t') :=
    mix_weights_pos (sub_pos.2 ((down_neg t').trans (up_pos t))) (sub_pos.2 h) u
  simp only [unitUp, unitDown, mix, id]
  linarith

/-- Let `L₁`, `L₂` be framed links in `F × ℝ` such that, wherever both lie over the same point of
`F`, the point of `L₁` is higher than the point of `L₂`.  Then a framed link `S` whose
underlying set is the stack of `L₁` above `L₂` and a framed link `U` whose underlying set is the
union of `L₁` and `L₂` are joined by an isotopy of bands. -/
theorem bandIsotopic_stack_union_of_above {L₁ L₂ S U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2)
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂ : Set (F × ℝ)))
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    S.BandIsotopic U := by
  obtain ⟨n, b, hb, hL⟩ := L₁.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L₂.exists_bands
  have hL₁ : (L₁ : Set (F × ℝ)) = bandSet b := hL
  have hL₂ : (L₂ : Set (F × ℝ)) = bandSet b' := hL'
  have hdisj : ∀ u : ℝ, Disjoint (bandSet fun i p => ((b i p).1, unitUp u (b i p).2))
      (bandSet fun i p => ((b' i p).1, unitDown u (b' i p).2)) := by
    intro u
    rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
    have h1 : b i (s, t) ∈ (L₁ : Set (F × ℝ)) := by
      rw [hL₁]
      exact mem_bandSet b i ht
    have h2 : b' j (s', t') ∈ (L₂ : Set (F × ℝ)) := by
      rw [hL₂]
      exact mem_bandSet b' j ht'
    have h3 := hd _ h1 _ h2 (Prod.ext_iff.1 he).1.symm
    exact (unitDown_lt_unitUp u h3).ne (Prod.ext_iff.1 he).2
  refine ⟨n + n', fun u => Fin.append (fun i p => ((b i p).1, unitUp u (b i p).2))
    fun i p => ((b' i p).1, unitDown u (b' i p).2), ?_, fun u _ => ?_, ?_, ?_⟩
  · exact contMDiff_append_family (G := fun u i p => ((b i p).1, unitUp u (b i p).2))
      (G' := fun u i p => ((b' i p).1, unitDown u (b' i p).2))
      (fun i => contMDiff_family_vector contDiff_unitUp (contMDiff_const_family (hb.1 i)))
      fun i => contMDiff_family_vector contDiff_unitDown (contMDiff_const_family (hb'.1 i))
  · exact (hb.prodMap_id (contDiff_mix_apply contDiff_up contDiff_id u)
      (deriv_unitUp_pos u)).append (hb'.prodMap_id (contDiff_mix_apply contDiff_down contDiff_id u)
        (deriv_unitDown_pos u)) (hdisj u)
  · have h0 : (fun i p => ((b i p).1, unitUp 0 (b i p).2)) =
        fun (i : Fin n) p => Prod.map id up (b i p) := by
      funext i p
      rw [unitUp_zero]
      rfl
    have h0' : (fun i p => ((b' i p).1, unitDown 0 (b' i p).2)) =
        fun (i : Fin n') p => Prod.map id down (b' i p) := by
      funext i p
      rw [unitDown_zero]
      rfl
    beta_reduce
    rw [hS, bandSet_append, h0, h0', bandSet_comp, bandSet_comp, ← hL₁, ← hL₂]
  · have h1 : (fun i p => ((b i p).1, unitUp 1 (b i p).2)) = b := by
      funext i p
      rw [unitUp_one]
    have h1' : (fun i p => ((b' i p).1, unitDown 1 (b' i p).2)) = b' := by
      funext i p
      rw [unitDown_one]
    beta_reduce
    rw [hU, bandSet_append, h1, h1', ← hL₁, ← hL₂]

/-- If two framed links `L₁`, `L₂` in `F × ℝ` have disjoint projections to `F`, then a framed
link `S` whose underlying set is the stack of `L₁` above `L₂` and a framed link `U` whose
underlying set is the union of `L₁` and `L₂` are joined by an isotopy of bands. -/
theorem bandIsotopic_stack_union {L₁ L₂ S U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ))))
    (hS : (S : Set (F × ℝ)) = Prod.map id up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id down '' (L₂ : Set (F × ℝ)))
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    S.BandIsotopic U :=
  bandIsotopic_stack_union_of_above
    (fun p hp q hq h => (Set.disjoint_left.1 hd ⟨p, hp, rfl⟩ ⟨q, hq, h.symm⟩).elim) hS hU

/-- A framed link of a thickened surface is joined by an isotopy of bands to its translate by a
height `c`. -/
theorem bandIsotopic_add_height {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (c : ℝ)
    (hL' : (L' : Set (F × ℝ)) = Prod.map id (fun t => t + c) '' (L : Set (F × ℝ))) :
    L.BandIsotopic L' := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set (F × ℝ)) = bandSet b := hL
  have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 + q.1 * c :=
    contDiff_snd.add (contDiff_fst.mul contDiff_const)
  refine ⟨n, fun u i p => ((b i p).1, (b i p).2 + u * c), fun i => ?_, fun u _ => ?_, ?_, ?_⟩
  · exact contMDiff_family_vector_const hH (hb.1 i)
  · refine hb.prodMap_id (h := fun t => t + u * c) (contDiff_id.add contDiff_const) fun t => ?_
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  · have h0 : (fun (i : Fin n) (p : ℝ × ℝ) => ((b i p).1, (b i p).2 + 0 * c)) = b := by
      funext i p
      rw [zero_mul, add_zero]
    beta_reduce
    rw [h0, hL]
  · have h1 : (fun (i : Fin n) (p : ℝ × ℝ) => ((b i p).1, (b i p).2 + 1 * c)) =
        fun i p => Prod.map id (fun t => t + c) (b i p) := by
      funext i p
      rw [one_mul]
      rfl
    beta_reduce
    rw [h1, bandSet_comp, hL', hL]

end FramedLink

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The product of two link classes as a union.**  Let `L₁`, `L₂` be framed links in a
thickened surface and `c` a height such that the translate of `L₁` by `c` lies above `L₂`
wherever both lie over the same point of the surface.  Then the product of the classes of `L₁`
and `L₂` in the skein algebra is the class of every framed link whose underlying set is the
union of that translate of `L₁` and of `L₂`. -/
theorem SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height [T2Space F]
    {L₁ L₂ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : ℝ}
    (hc : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2 + c)
    (hU : (U : Set (F × ℝ)) =
      Prod.map id (fun t => t + c) '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    SkeinModule.mk (thickenedOrientation o) R A L₁ *
        SkeinModule.mk (thickenedOrientation o) R A L₂ =
      SkeinModule.mk (thickenedOrientation o) R A U := by
  obtain ⟨n, b, hb, hL⟩ := L₁.exists_bands
  have hL : (L₁ : Set (F × ℝ)) = bandSet b := hL
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i p => ((b i p).1, (b i p).2 + c) :=
    hb.prodMap_id (h := fun t => t + c) (contDiff_id.add contDiff_const) fun t => by
      rw [deriv_add_const, deriv_id'']
      exact one_pos
  let L₁' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n, _, hb', rfl⟩
  have hL₁' : (L₁' : Set (F × ℝ)) = Prod.map id (fun t => t + c) '' (L₁ : Set (F × ℝ)) := by
    rw [hL, ← bandSet_comp]
    rfl
  rw [SkeinModule.mk_eq_of_isotopic (thickenedOrientation o) R A
    (FramedLink.bandIsotopic_add_height c hL₁').isotopic, SkeinAlgebra.mk_mul_mk]
  refine SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_stack_union_of_above ?_
    (FramedLink.coe_stack L₁' L₂) (by rw [hU, hL₁'])).isotopic
  intro p hp q hq hpq
  rw [hL₁'] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  exact hc p' hp' q hq hpq

end Product

end Skein
