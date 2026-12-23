/-
Forgetting marked points: the part of the skein module of a marked surface spanned by the tangles
with ends over some of the marked points.
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.TangleEnds

/-!
# Restriction of the skein module of a marked surface to fewer marked points

Let `Q ⊆ P` be sets of marked points of a surface `S` such that `Q` contains the connected
component in `P` of each of its points; for isolated marked points this is no condition.  A
`P`-tangle all of whose ends lie over `Q` is a `Q`-tangle.  During an isotopy an end stays over
one component of `P`, the tangles of a skein triple and a tangle and its union with a trivial
loop have the same ends, and a trivial arc whose ends lie over `Q` bounds a disc with a path over
`Q`.  Hence the assignment sending a `P`-tangle with ends over `Q` to its class in the skein
module of `(S, Q)`, and every other `P`-tangle to zero, induces a linear map from the skein
module of `(S, P)` to the skein module of `(S, Q)`.  It is a left inverse of the homomorphism
induced by the identity of `S`.

## Main statements

* `Skein.IsTangleParam.connectedComponentIn_end_eq`: during an isotopy, an end stays over one
  connected component of the end locus.
* `Skein.MullerSkein.exists_linearMap_restrict`: the linear map.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-- During an isotopy of boundary tangles, the point of the surface under an end stays in one
connected component of the end locus. -/
theorem IsTangleParam.connectedComponentIn_end_eq {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) (e : Fin m × Bool) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn X (a 0 e.1 (endParam e.2, 0)).1 =
      connectedComponentIn X (a u e.1 (endParam e.2, 0)).1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcont : ContinuousOn (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) (Icc 0 1) := by
    refine continuous_fst.comp_continuousOn ?_
    exact (hsm.2 e.1).continuousOn.comp (f := fun u : ℝ => (u, (endParam e.2, (0 : ℝ))))
      (by fun_prop)
      fun u _ => ⟨mem_univ _, endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩⟩
  have hpre := isPreconnected_Icc.image _ hcont
  have hsub : (fun u : ℝ => (a u e.1 (endParam e.2, 0)).1) '' Icc 0 1 ⊆ X := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hpar u hu).end_mem e
  exact connectedComponentIn_eq
    (hpre.subset_connectedComponentIn (mem_image_of_mem _ h0) hsub (mem_image_of_mem _ hu))

/-- The point at the middle of an end of a parametrised tangle without labels is an end point. -/
theorem endParam_mem_bandEnds {M : Type*} (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → Unit)
    (e : Fin m × Bool) : a e.1 (endParam e.2, 0) ∈ bandEnds a σ () := by
  obtain ⟨j, b⟩ := e
  cases b
  · exact ⟨j, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨j, 0, ⟨by norm_num, by norm_num⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- An end point of a parametrised tangle without labels lies over the same point of the surface
as the middle of one of the ends. -/
theorem IsTangleParam.exists_fst_eq_of_mem_bandEnds {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) (σ : Fin m → Bool → Unit)
    {p : S × ℝ} (hp : p ∈ bandEnds a σ ()) :
    ∃ e : Fin m × Bool, p.1 = (a e.1 (endParam e.2, 0)).1 := by
  obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
  · exact ⟨(j, false), (h.2.1 j 0 (Or.inl rfl) s hs).2⟩
  · exact ⟨(j, true), (h.2.1 j 1 (Or.inr rfl) s hs).2⟩

/-- A parametrised boundary tangle with end locus `X` whose ends lie over the subset `X'` of `X`
is a boundary tangle with end locus `X'`; here the ends are given by their middle points. -/
theorem IsTangleParam.mono_of_forall_end {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a) {X' : Set S} (hX : X' ⊆ X)
    (hends : ∀ e : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ X') : IsTangleParam I X' c a := by
  refine h.mono hX ?_
  rintro j t (rfl | rfl)
  · exact hends (j, false)
  · exact hends (j, true)

namespace MullerSkein

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **Forgetting marked points.**  Let `Q ⊆ P` be sets of marked points of `S` such that `Q`
contains the connected component in `P` of each of its points.  There is a linear map from the
skein module of `(S, P)` to the skein module of `(S, Q)` that sends the class of a `P`-tangle
which is also a `Q`-tangle to its class as a `Q`-tangle, and the class of a `P`-tangle with an
end that does not lie over `Q` to zero. -/
theorem exists_linearMap_restrict (o : Manifold.Orientation I S) {P Q : Set S} (hQP : Q ⊆ P)
    (hsat : ∀ x ∈ Q, connectedComponentIn P x ⊆ Q) (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ r : MullerSkein o P R q →ₗ[R] MullerSkein o Q R q,
      (∀ (T : StatedTangle I P Unit) (U : StatedTangle I Q Unit), U.1.1 = T.1.1 →
        r (mk o P R q T) = mk o Q R q U) ∧
      ∀ T : StatedTangle I P Unit, (∃ p ∈ T.1.2 (), p.1 ∉ Q) → r (mk o P R q T) = 0 := by
  classical
  -- a `P`-tangle with ends over `Q` is a `Q`-tangle, for each of its parametrisations
  have hparam : ∀ (T : StatedTangle I P Unit), (∀ p ∈ T.1.2 (), p.1 ∈ Q) →
      ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ},
        IsTangleParam I P c a → T.1.1 = bandSystemSet c a → IsTangleParam I Q c a := by
    intro T hT n m c a h hB
    refine h.mono_of_forall_end hQP fun e => hT _ ?_
    rw [T.ends_eq_inter_boundary, hB]
    have hr : (endParam e.2, (0 : ℝ)) ∈ bandRect :=
      endParam_mem_bandRect e.2 ⟨by norm_num, by norm_num⟩
    exact ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, hr, rfl⟩),
      (h.1.2.2.2.2.1 e.1 _ hr).2 (by cases e.2 <;> simp [endParam])⟩
  have hclosed : ∀ T : StatedTangle I P Unit, (∀ p ∈ T.1.2 (), p.1 ∈ Q) →
      IsStatedTangle I Q Unit T.1.1 T.1.2 := by
    intro T hT
    obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
    exact ⟨n, m, c, a, σ, hparam T hT h hB, hB, he⟩
  let f : StatedTangle I P Unit → MullerSkein o Q R q := fun T =>
    if hT : ∀ p ∈ T.1.2 (), p.1 ∈ Q then mk o Q R q ⟨T.1, hclosed T hT⟩ else 0
  have hf : ∀ (T : StatedTangle I P Unit) (hT : ∀ p ∈ T.1.2 (), p.1 ∈ Q),
      f T = mk o Q R q ⟨T.1, hclosed T hT⟩ := fun T hT => dif_pos hT
  have hf0 : ∀ T : StatedTangle I P Unit, ¬(∀ p ∈ T.1.2 (), p.1 ∈ Q) → f T = 0 :=
    fun T hT => dif_neg hT
  have hiso : ∀ T T' : StatedTangle I P Unit, T.IsotopicB T' → f T = f T' := by
    intro T T' hTT'
    obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := hTT'
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    -- the ends at the time `u` lie over `Q` exactly when the ends at the time `0` do
    have key : ∀ u ∈ Icc (0 : ℝ) 1, (∀ e : Fin m × Bool, (a 0 e.1 (endParam e.2, 0)).1 ∈ Q) →
        ∀ e : Fin m × Bool, (a u e.1 (endParam e.2, 0)).1 ∈ Q := by
      intro u hu h e
      have hcc := IsTangleParam.connectedComponentIn_end_eq hsm hpar e hu
      exact hsat _ (h e) (hcc ▸ mem_connectedComponentIn ((hpar u hu).end_mem e))
    have key' : (∀ e : Fin m × Bool, (a 1 e.1 (endParam e.2, 0)).1 ∈ Q) →
        ∀ e : Fin m × Bool, (a 0 e.1 (endParam e.2, 0)).1 ∈ Q := by
      intro h e
      have hcc := IsTangleParam.connectedComponentIn_end_eq hsm hpar e ho
      exact hsat _ (h e) (hcc ▸ mem_connectedComponentIn ((hpar 0 hz).end_mem e))
    have e0 : (∀ p ∈ T.1.2 (), p.1 ∈ Q) ↔
        ∀ e : Fin m × Bool, (a 0 e.1 (endParam e.2, 0)).1 ∈ Q := by
      rw [congrArg Prod.snd h0]
      refine ⟨fun h e => h _ (endParam_mem_bandEnds (a 0) σ e), fun h p hp => ?_⟩
      obtain ⟨e, he⟩ := (hpar 0 hz).exists_fst_eq_of_mem_bandEnds σ hp
      rw [he]
      exact h e
    have e1 : (∀ p ∈ T'.1.2 (), p.1 ∈ Q) ↔
        ∀ e : Fin m × Bool, (a 1 e.1 (endParam e.2, 0)).1 ∈ Q := by
      rw [congrArg Prod.snd h1]
      refine ⟨fun h e => h _ (endParam_mem_bandEnds (a 1) σ e), fun h p hp => ?_⟩
      obtain ⟨e, he⟩ := (hpar 1 ho).exists_fst_eq_of_mem_bandEnds σ hp
      rw [he]
      exact h e
    by_cases hm : ∀ e : Fin m × Bool, (a 0 e.1 (endParam e.2, 0)).1 ∈ Q
    · rw [hf T (e0.2 hm), hf T' (e1.2 (key 1 ho hm))]
      exact mk_eq_of_isotopic o Q R q ⟨n, m, c, a, σ, hsm, fun u hu =>
        (hpar u hu).mono_of_forall_end hQP (key u hu hm), h0, h1⟩
    · rw [hf0 T fun h => hm (e0.1 h), hf0 T' fun h => hm (key' (e1.1 h))]
  have hskein : ∀ Tp T0 Ti : StatedTangle I P Unit, StatedTangle.IsSkeinTriple o Tp T0 Ti →
      f Tp = (q : R) • f T0 + ((q⁻¹ : Rˣ) : R) • f Ti := by
    intro Tp T0 Ti hT
    obtain ⟨φ, hφ, ⟨n, m, c, a, hc, hTp, hover, hunder⟩, hp, h0, hi, hp0, hpi, he0, hei⟩ := hT
    by_cases hcl : ∀ p ∈ Tp.1.2 (), p.1 ∈ Q
    · have hcl0 : ∀ p ∈ T0.1.2 (), p.1 ∈ Q := by rwa [← he0]
      have hcli : ∀ p ∈ Ti.1.2 (), p.1 ∈ Q := by rwa [← hei]
      rw [hf Tp hcl, hf T0 hcl0, hf Ti hcli]
      exact mk_skein o Q R q ⟨φ, hφ, ⟨n, m, c, a, hparam Tp hcl hc hTp, hTp, hover, hunder⟩,
        hp, h0, hi, hp0, hpi, he0, hei⟩
    · have hcl0 : ¬∀ p ∈ T0.1.2 (), p.1 ∈ Q := by rwa [← he0]
      have hcli : ¬∀ p ∈ Ti.1.2 (), p.1 ∈ Q := by rwa [← hei]
      rw [hf0 Tp hcl, hf0 T0 hcl0, hf0 Ti hcli, smul_zero, smul_zero, add_zero]
  have hloop : ∀ T T' : StatedTangle I P Unit, StatedTangle.IsTrivialLoopUnion o T T' →
      f T' = -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) • f T) := by
    intro T T' hT
    obtain ⟨φ, hφ, hdisj, hT', he⟩ := hT
    by_cases hcl : ∀ p ∈ T.1.2 (), p.1 ∈ Q
    · have hcl' : ∀ p ∈ T'.1.2 (), p.1 ∈ Q := by rwa [he]
      rw [hf T hcl, hf T' hcl']
      exact mk_trivialLoop o Q R q ⟨φ, hφ, hdisj, hT', he⟩
    · have hcl' : ¬∀ p ∈ T'.1.2 (), p.1 ∈ Q := by rwa [he]
      rw [hf0 T hcl, hf0 T' hcl', smul_zero, neg_zero]
  have harc : ∀ T T' : StatedTangle I P Unit, T.IsContractibleArcUnion T' → f T' = 0 := by
    intro T T' hT
    by_cases hcl' : ∀ p ∈ T'.1.2 (), p.1 ∈ Q
    · obtain ⟨n, m, c, a, σ, k, D, hc, hT', hT0, hD, htop, hside, hDinj, hdisj⟩ := hT
      have hcl : ∀ p ∈ T.1.2 (), p.1 ∈ Q := by
        intro p hp
        refine hcl' p ?_
        rw [congrArg Prod.snd hT']
        rw [congrArg Prod.snd hT0] at hp
        exact hp.1
      rw [hf T' hcl']
      have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      -- the path under the disc starts over `Q` and runs inside `P`, so it stays over `Q`
      have hstart : (D (0, 0)).1 ∈ Q := by
        rw [(hside 0 hz).1]
        refine hcl' _ ?_
        rw [congrArg Prod.snd hT']
        exact endParam_mem_bandEnds a σ (k, false)
      have hcont : ContinuousOn (fun t : ℝ => (D (t, 0)).1) (Icc 0 1) := by
        refine continuous_fst.comp_continuousOn ?_
        exact hD.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) fun t ht => ⟨ht, hz⟩
      have hpre := isPreconnected_Icc.image _ hcont
      have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc 0 1 ⊆ P := by
        rintro _ ⟨t, ht, rfl⟩
        exact (htop t ht).2
      have hbot : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 0)).1 ∈ Q := fun t ht =>
        hsat _ hstart (hpre.subset_connectedComponentIn (mem_image_of_mem _ hz) hsub
          (mem_image_of_mem _ ht))
      exact mk_contractibleArc o Q R q (T := ⟨T.1, hclosed T hcl⟩)
        ⟨n, m, c, a, σ, k, D, hparam T' hcl' hc (congrArg Prod.fst hT'), hT', hT0, hD,
          fun t ht => ⟨(htop t ht).1, hbot t ht⟩, hside, hDinj, hdisj⟩
    · exact hf0 T' hcl'
  obtain ⟨r, hr⟩ := exists_lift o P R q f hiso hskein hloop harc
  refine ⟨r, fun T U hU => ?_, fun T hT => (hr T).trans (hf0 T ?_)⟩
  · have hT : ∀ p ∈ T.1.2 (), p.1 ∈ Q := by
      intro p hp
      rw [T.ends_eq_inter_boundary, ← hU, ← U.ends_eq_inter_boundary] at hp
      obtain ⟨n, m, c, a, σ, h, -, he⟩ := U.2
      rw [he] at hp
      obtain ⟨e, he'⟩ := h.exists_fst_eq_of_mem_bandEnds σ hp
      rw [he']
      exact h.end_mem e
    rw [hr, hf T hT]
    exact congrArg _ (StatedTangle.ext_of_fst_eq hU.symm)
  · obtain ⟨p, hp, hpQ⟩ := hT
    exact fun h => hpQ (h p hp)

end MullerSkein

end Skein
