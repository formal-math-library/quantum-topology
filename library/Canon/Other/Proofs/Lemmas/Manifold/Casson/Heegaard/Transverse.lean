import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Regular

/-!
# Surface maps are made transverse by small ambient isotopies

If the irreducible meetings of two maps of handlebodies' tuples form a compact set, some small
ambient isotopy keeps them in any given neighbourhood and at time one makes them transverse, so
finitely many up to conjugation, each with a sign. In particular every splitting pair has an
intersection number.

## Main results

* `Canon.CassonHeegaard.IsSurfaceMap.exists_isAmbientIsotopy_signs`
* `Canon.CassonHeegaard.IsSplittingPair.exists_isAmbientIsotopy_hasIntersectionNumber`
* `Canon.CassonHeegaard.IsSplittingPair.exists_hasIntersectionNumber`
-/

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff

namespace Canon.CassonHeegaard

open Transverse

variable {g : ℕ}

/-- A surface map is continuous. -/
theorem IsSurfaceMap.continuous {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsSurfaceMap f) : Continuous f :=
  hf.smooth.continuous_uncurry.comp (continuous_const.prodMk continuous_id :
    Continuous fun u => ((0 : ℝ), u))

/-- One representative of each class of pairs up to conjugation that meets a finite set. -/
theorem exists_representatives (T : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))) :
    ∃ R ⊆ T, ∀ x y : SUTwoTuple (Fin g) × SUTwoTuple (Fin g), y ∈ T →
      (∃ k, conjugate k y.1 = x.1 ∧ conjugate k y.2 = x.2) →
      ∃! r, r ∈ R ∧ ∃ k, conjugate k r.1 = x.1 ∧ conjugate k r.2 = x.2 := by
  classical
  let rel : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) →
      SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → Prop :=
    fun a b => ∃ k, conjugate k a.1 = b.1 ∧ conjugate k a.2 = b.2
  have hmul : ∀ k l (u : SUTwoTuple (Fin g)), conjugate k (conjugate l u) = conjugate (k * l) u :=
    fun k l u => funext fun i => by simp [conjugate, mul_assoc]
  have hone : ∀ u : SUTwoTuple (Fin g), conjugate 1 u = u := fun u =>
    funext fun i => by simp [conjugate]
  have hrefl : ∀ a, rel a a := fun a => ⟨1, hone _, hone _⟩
  have hsymm : ∀ {a b}, rel a b → rel b a := by
    rintro a b ⟨k, h1, h2⟩
    exact ⟨k⁻¹, by rw [← h1, hmul, inv_mul_cancel, hone], by rw [← h2, hmul, inv_mul_cancel, hone]⟩
  have htrans : ∀ {a b c}, rel a b → rel b c → rel a c := by
    rintro a b c ⟨k, h1, h2⟩ ⟨l, h3, h4⟩
    exact ⟨l * k, by rw [← hmul, h1, h3], by rw [← hmul, h2, h4]⟩
  let rep := fun x => Classical.epsilon fun y => y ∈ T ∧ rel y x
  have hrep : ∀ y ∈ T, rep y ∈ T ∧ rel (rep y) y := fun y hy =>
    Classical.epsilon_spec (p := fun z => z ∈ T ∧ rel z y) ⟨y, hy, hrefl y⟩
  have hcongr : ∀ {a b}, rel a b → rep a = rep b := fun {a b} hab =>
    congrArg Classical.epsilon (funext fun y => propext
      ⟨fun h => ⟨h.1, htrans h.2 hab⟩, fun h => ⟨h.1, htrans h.2 (hsymm hab)⟩⟩)
  refine ⟨T.image rep, fun r hr => ?_, fun x y hy hyx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
    exact (hrep y hy).1
  · refine ⟨rep y, ⟨Finset.mem_image_of_mem _ hy, htrans (hrep y hy).2 hyx⟩, ?_⟩
    rintro r ⟨hr, hrx⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
    exact hcongr (htrans (hsymm (hrep z hz).2) (htrans hrx (hsymm hyx)))

namespace IsSurfaceMap

/-- A small ambient isotopy keeps the irreducible meetings in a given neighbourhood and at time
one makes them transverse, with signs, one for each class. -/
theorem exists_isAmbientIsotopy_signs {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsSurfaceMap f) (hh : IsSurfaceMap h)
    (hK : IsCompact {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
      IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧ f x.1 = h x.2})
    {N : Set (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))} (hN : IsOpen N)
    (hKN : {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
      IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧ f x.1 = h x.2} ⊆ N) :
    ∃ Ψ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2),
      IsAmbientIsotopy Ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
        Ψ t (f u) = h v → (u, v) ∈ N) ∧
      ∃ (R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)))
        (s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ),
        (∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
          HasLocalSign (Ψ 1 ∘ f) h p.1 p.2 (s p)) ∧
        ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v → Ψ 1 (f u) = h v →
          ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v := by
  classical
  set K := {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
      IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧ f x.1 = h x.2} with hKdef
  have hq : Continuous fun x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
      irreducibility (entries (f x.1)) :=
    contDiff_irreducibility.continuous.comp
      (continuous_entries.comp (hf.continuous.comp continuous_fst))
  obtain ⟨c, hc, hcK⟩ := hK.exists_forall_le' (a := 0) hq.continuousOn fun x hx =>
    (irreducibility_pos_iff _).2 (hf.mem x.1 hx.1).2
  set ε := c / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Φ, F, hFs, hFΦ, hΦ, hfix, hid, htime, hvel⟩ := exists_isotopyFamily (g := g) hε0
  obtain ⟨Ff', hFf', hFf'f⟩ := isSmoothFamily_iff.1 hf.smooth
  have hFf : ContDiff ℝ ∞ (Ff' 0) := hFf'.comp (contDiff_const.prodMk contDiff_id)
  let F' : (FieldIndex g → ℝ) × (Fin g → Fin 2 → Fin 2 → ℂ) → Entries g :=
    fun q => F (q.1, Ff' 0 q.2)
  have hF' : ContDiff ℝ ∞ F' := hFs.comp (contDiff_fst.prodMk (hFf.comp contDiff_snd))
  have hF'f : ∀ p u, F' (p, entries u) = entries ((Φ p 1 ∘ f) u) := fun p u => by
    simp only [F', hFf'f]
    exact hFΦ p _
  have hloc : ∀ x ∈ K, ∃ W ∈ 𝓝 x, ∃ δ > 0, ∃ B : Set (FieldIndex g → ℝ), volume B = 0 ∧
      ∀ p, ‖p‖ < δ → p ∉ B → ∃ T : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)),
        (∀ y ∈ T, IsIrreducibleTuple y.1 ∧ IsIrreducibleTuple y.2 ∧ (Φ p 1 ∘ f) y.1 = h y.2 ∧
          IsTransverseAt (Φ p 1 ∘ f) h y.1 y.2) ∧
        ∀ y ∈ W, IsIrreducibleTuple y.1 → IsIrreducibleTuple y.2 → (Φ p 1 ∘ f) y.1 = h y.2 →
          ∃ z ∈ T, ∃ k, conjugate k z.1 = y.1 ∧ conjugate k z.2 = y.2 := by
    rintro ⟨u, v⟩ ⟨hu, hv, he⟩
    have h0 : (Φ 0 1 ∘ f) u = f u := hid _
    refine exists_regular_neighbourhood hF' (fun p => hf.comp (hΦ p) 1) hF'f hh hu hv
      (h0.trans he) fun w hw => ?_
    rw [h0] at hw
    obtain ⟨p, hp⟩ := hvel (f u) (by linarith [hcK (u, v) ⟨hu, hv, he⟩]) w hw
    refine ⟨p, ?_⟩
    have hj : HasFDerivAt (fun q : (FieldIndex g → ℝ) × (Fin g → Fin 2 → Fin 2 → ℂ) =>
        (q.1, Ff' 0 q.2))
        ((ContinuousLinearMap.fst ℝ _ _).prod ((fderiv ℝ (Ff' 0) (entries u)).comp
          (ContinuousLinearMap.snd ℝ _ _))) (0, entries u) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := Ff' 0) (f := Prod.snd) (0, entries u)
        ((hFf.differentiable (by simp)) _).hasFDerivAt hasFDerivAt_snd)
    have hd := HasFDerivAt.comp (g := F) (0, entries u)
      ((hFs.differentiable (by simp)) _).hasFDerivAt hj
    rw [show F' = F ∘ fun q => (q.1, Ff' 0 q.2) from rfl, hd.fderiv, h0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, hFf'f]
    exact hp
  choose! W hW δ hδ B hB hT using hloc
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => interior (W x))
    fun x hx => interior_mem_nhds.2 (hW x hx)
  set U := N ∩ ⋃ x ∈ t, interior (W x) with hU
  have hUo : IsOpen U := hN.inter (isOpen_biUnion fun x _ => isOpen_interior)
  have hKU : K ⊆ U := fun x hx => ⟨hKN hx, hcover hx⟩
  set C := {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) | ε ≤ irreducibility (entries (f x.1))}
  have := CharacterVariety.compactSpace_suTwo
  have hC : IsCompact C := (isClosed_le continuous_const hq).isCompact
  have hsep : ∀ᶠ p in 𝓝 (0 : FieldIndex g → ℝ), ∀ x ∈ C \ U,
      F (p, entries (f x.1)) ≠ entries (h x.2) := by
    refine (hC.diff hUo).eventually_forall_of_forall_eventually fun x hx => ?_
    have hx1 : IsIrreducibleTuple x.1 := (hf.isIrreducibleTuple_iff _).1
      ((irreducibility_pos_iff _).1 (hε0.trans_le hx.1))
    have hne : F (0, entries (f x.1)) ≠ entries (h x.2) := fun e => hx.2 (hKU (by
      rw [hFΦ, hid] at e
      have e' : f x.1 = h x.2 := funext fun j => Subtype.ext (Matrix.ext fun r s =>
        congrFun (congrFun (congrFun e j) r) s)
      exact ⟨hx1, (hh.isIrreducibleTuple_iff _).1 (e' ▸ (hf.mem _ hx1).2), e'⟩))
    have hl : Continuous fun z : (FieldIndex g → ℝ) × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) =>
        F (z.1, entries (f z.2.1)) :=
      hFs.continuous.comp (continuous_fst.prodMk
        (continuous_entries.comp (hf.continuous.comp (continuous_fst.comp continuous_snd))))
    have hr : Continuous fun z : (FieldIndex g → ℝ) × (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)) =>
        entries (h z.2.2) :=
      continuous_entries.comp (hh.continuous.comp (continuous_snd.comp continuous_snd))
    exact (isOpen_ne_fun hl hr).mem_nhds hne
  have hsmall : ∀ᶠ p in 𝓝 (0 : FieldIndex g → ℝ), ∀ x ∈ t, ‖p‖ < δ x :=
    t.eventually_all.2 fun x hx =>
      (continuous_norm.tendsto' 0 0 norm_zero).eventually (gt_mem_nhds (hδ x (htK x hx)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hsep.and hsmall).and ((continuous_norm.tendsto' (0 : FieldIndex g → ℝ) 0 norm_zero).eventually
      (eventually_le_nhds one_pos)))
  obtain ⟨p, hp, hpB⟩ : (Metric.ball (0 : FieldIndex g → ℝ) ρ \ ⋃ x ∈ t, B x).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    have hnull : volume (⋃ x ∈ t, B x) = 0 :=
      (measure_biUnion_null_iff t.countable_toSet).2 fun x hx => hB x (htK x hx)
    rw [measure_sdiff_null hnull]
    exact (Metric.measure_ball_pos volume 0 hρ).ne'
  obtain ⟨⟨-, hpδ⟩, hp1⟩ := hball p hp
  have hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      Φ p s (f u) = h v → (u, v) ∈ U := fun s hs u v hu hv he => by
    rw [htime p hp1 s hs] at he
    by_cases hle : irreducibility (entries (f u)) ≤ ε
    · rw [hfix _ _ _ hle] at he
      exact hKU ⟨hu, hv, he⟩
    · by_contra hn
      have hsp : s • p ∈ Metric.ball (0 : FieldIndex g → ℝ) ρ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg p) hs.2) (mem_ball_zero_iff.1 hp)
      refine (hball _ hsp).1.1 (u, v) ⟨(not_le.1 hle).le, hn⟩ ?_
      rw [hFΦ, he]
  have hB' : ∀ x ∈ t, p ∉ B x := fun x hx h' => hpB (mem_iUnion₂.2 ⟨x, hx, h'⟩)
  choose! T hTm hTc using fun x (hx : x ∈ t) => hT x (htK x hx) p (hpδ x hx) (hB' x hx)
  obtain ⟨R, hRT, hR⟩ := exists_representatives (t.biUnion T)
  have hsign : ∀ y ∈ t.biUnion T, IsIrreducibleTuple y.1 ∧ IsIrreducibleTuple y.2 ∧
      ∃ s, HasLocalSign (Φ p 1 ∘ f) h y.1 y.2 s := fun y hy => by
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨h1, h2, he, htr⟩ := hTm x hx y hy
    exact ⟨h1, h2, htr.exists_hasLocalSign (hf.comp (hΦ p) 1) hh h1 h2 he⟩
  choose! h1 h2 s hs using hsign
  refine ⟨Φ p, hΦ p, fun t ht u v hu hv he => (hmeet t ht u v hu hv he).1, R, s,
    fun y hy => ⟨h1 y (hRT hy), h2 y (hRT hy), hs y (hRT hy)⟩, fun u v hu hv he => ?_⟩
  obtain ⟨x, hx, hxW⟩ := mem_iUnion₂.1 (hmeet 1 ⟨zero_le_one, le_rfl⟩ u v hu hv he).2
  obtain ⟨y, hy, hk⟩ := hTc x hx (u, v) (interior_subset hxW) hu hv he
  exact hR (u, v) y (Finset.mem_biUnion.2 ⟨x, hx, hy⟩) hk

end IsSurfaceMap

namespace IsSplittingPair

variable {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- The irreducible pairs with the same restriction to the surface form a compact set. -/
theorem isCompact_meetings (hp : IsSplittingPair wU wV) :
    IsCompact {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) | IsIrreducibleTuple x.1 ∧
      IsIrreducibleTuple x.2 ∧ restriction wU x.1 = restriction wV x.2} := by
  have := CharacterVariety.compactSpace_suTwo
  have hU := (continuous_restriction wU).comp
    (continuous_fst (X := SUTwoTuple (Fin g)) (Y := SUTwoTuple (Fin g)))
  refine IsClosed.isCompact ?_
  convert (isClosed_eq hU ((continuous_restriction wV).comp continuous_snd)).inter
    (hp.isCompact_inter.isClosed.preimage hU) using 1
  ext x
  refine ⟨fun ⟨h1, h2, e⟩ => ⟨e, ⟨x.1, h1, rfl⟩, x.2, h2, e.symm⟩, ?_⟩
  rintro ⟨e, ⟨u, hu, hue⟩, -⟩
  have h1 : IsIrreducibleTuple x.1 := by
    rw [← isIrreducibleTuple_restriction_iff hp.closure_range_left,
      ← show restriction wU u = restriction wU x.1 from hue,
      isIrreducibleTuple_restriction_iff hp.closure_range_left]
    exact hu
  refine ⟨h1, ?_, e⟩
  rw [← isIrreducibleTuple_restriction_iff hp.closure_range_right,
    ← show restriction wU x.1 = restriction wV x.2 from e,
    isIrreducibleTuple_restriction_iff hp.closure_range_left]
  exact h1

/-- An ambient isotopy makes the two handlebodies of a splitting pair transverse. -/
theorem exists_isAmbientIsotopy_hasIntersectionNumber (hp : IsSplittingPair wU wV) :
    ∃ Ψ n, IsAmbientIsotopy Ψ ∧ HasIntersectionNumber wU wV Ψ n := by
  obtain ⟨Ψ, hΨ, -, R, s, hR, hclass⟩ :=
    (isSurfaceMap_restriction hp.closure_range_left hp.relator_left).exists_isAmbientIsotopy_signs
      (isSurfaceMap_restriction hp.closure_range_right hp.relator_right)
      (isCompact_meetings hp) isOpen_univ (subset_univ _)
  exact ⟨Ψ, _, hΨ, hp.isUnit_det.ne_zero, hΨ.isEquivariantIsotopy,
    ⟨hp.handlebodyImage_left_subset, hp.handlebodyImage_right_subset⟩, R, s, hR, hclass, rfl⟩

/-- Every splitting pair has an intersection number. -/
theorem exists_hasIntersectionNumber (hp : IsSplittingPair wU wV) :
    ∃ n Φ, HasIntersectionNumber wU wV Φ n :=
  let ⟨Ψ, n, _, h⟩ := hp.exists_isAmbientIsotopy_hasIntersectionNumber
  ⟨n, Ψ, h⟩

end IsSplittingPair

end Canon.CassonHeegaard

end
