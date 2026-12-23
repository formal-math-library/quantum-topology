import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CyclicRegion
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TorusKnotComplement
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Torus ends of finite volume hyperbolic manifolds are π₁-injective

If a loop of a torus end were null-homotopic in the manifold, the middle torus would lift into an
invariant region of a cyclic group. The complement of that region, being connected, would lie in
the lifted end, and the rest of the space in the region; so the cyclic group would have finite
index, and the covolume would be infinite.

## Main results

* `Canon.HasHyperbolicVolume.injective_fundamentalGroupMap_torusEnd`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- The space that covers a torus end. -/
abbrev EndCover : Type := (ℝ × ℝ) × Ioc (0 : ℝ) 1

/-- The covering of a torus end by the plane times an interval. -/
def endExp : C(EndCover, Torus × Ioc (0 : ℝ) 1) :=
  ⟨fun w => ((Circle.exp w.1.1, Circle.exp w.1.2), w.2), by fun_prop⟩

instance : SimplyConnectedSpace EndCover := by
  have := (convex_Ioc (0 : ℝ) 1).contractibleSpace ⟨1, by norm_num⟩
  infer_instance

instance : LocallyPathConnectedSpace EndCover := by
  have := (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  infer_instance

/-- The translate by the periods `2π n`. -/
def endShift (n : ℤ × ℤ) (w : EndCover) : EndCover :=
  ((w.1.1 + n.1 * (2 * Real.pi), w.1.2 + n.2 * (2 * Real.pi)), w.2)

theorem continuous_endShift (n : ℤ × ℤ) : Continuous (endShift n) := by
  unfold endShift; fun_prop

theorem endExp_endShift (n : ℤ × ℤ) (w : EndCover) : endExp (endShift n w) = endExp w := by
  simp [endExp, endShift, Circle.exp_add]

theorem exists_eq_endShift {w w' : EndCover} (h : endExp w' = endExp w) :
    ∃ n, w' = endShift n w := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h1).1
  obtain ⟨b, hb⟩ := Circle.exp_eq_exp.1 (Prod.ext_iff.1 h1).2
  exact ⟨(a, b), Prod.ext (Prod.ext ha hb) h2⟩

theorem endExp_surjective : Function.Surjective endExp := fun ⟨⟨z, w⟩, t⟩ =>
  ⟨((Complex.arg z, Complex.arg w), t), by simp [endExp, Circle.exp_arg]⟩

variable {X : Type*} [TopologicalSpace X]

/-- No period of the lifted end is trivial in a group of finite covolume. -/
theorem IsUniformizingGroup.deck_torusEnd_ne_one
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (hΓ : IsUniformizingGroup Γ X)
    {s : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
    (hfin : hyperbolicMeasure s ≠ ⊤) {q : UpperHalfSpace3 → X} (hq : IsCoveringMap q)
    (horb : ∀ p p', q p = q p' ↔ p ∈ MulAction.orbit Γ p')
    {e : Torus × Ioc (0 : ℝ) 1 → X} (he : IsClosedEmbedding e)
    (ho : IsOpen (e '' {x | (x.2 : ℝ) < 1})) {L : C(EndCover, UpperHalfSpace3)}
    (hL : ∀ w, q (L w) = e (endExp w)) {δ : ℤ × ℤ → Γ}
    (hδ : ∀ n w, L (endShift n w) = δ n • L w) {n : ℤ × ℤ} (hn : n ≠ 0) : δ n ≠ 1 := by
  intro hn1
  have hadd : ∀ a b, δ (a + b) = δ a * δ b := fun a b => by
    refine hΓ.eq_of_smul_eq (p := L ((0, 0), ⟨1, by norm_num⟩)) ?_
    rw [mul_smul, ← hδ, ← hδ, ← hδ]
    congr 1
    simp only [endShift, Prod.fst_add, Prod.snd_add]
    push_cast
    ext <;> simp <;> ring
  let D : Multiplicative (ℤ × ℤ) →* Γ := MonoidHom.mk' (fun a => δ a.toAdd) fun a b => hadd _ _
  -- a second period, twice a unit vector, independent of the first
  obtain ⟨u, hu⟩ : ∃ u : ℤ × ℤ, n.1 * (2 * u.2) - n.2 * (2 * u.1) ≠ 0 := by
    by_cases h : n.1 = 0
    · exact ⟨(1, 0), by simp [h]; exact fun h2 => hn (Prod.ext h h2)⟩
    · exact ⟨(0, 1), by simpa using h⟩
  obtain ⟨g, hg⟩ := exists_sq_eq_toIsometryEquiv (δ u).1
  have hgΓ : toIsometryEquiv g ∈ Γ := hg ▸ Γ.pow_mem (δ u).2 2
  set G : Γ := ⟨toIsometryEquiv g, hgΓ⟩ with hG
  have hperiod : ∀ i j : ℤ, δ (i • n + (2 * j) • u) = G ^ j := fun i j => by
    have hGu : G = δ u ^ (2 : ℤ) := Subtype.ext (by
      rw [Subgroup.coe_zpow, zpow_two, ← sq, hg])
    change D (Multiplicative.ofAdd (i • n + (2 * j) • u)) = _
    rw [ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow,
      show D (Multiplicative.ofAdd n) = δ n from rfl,
        show D (Multiplicative.ofAdd u) = δ u from rfl,
      hn1, one_zpow, one_mul, zpow_mul, hGu]
  have hfree : toIsometryEquiv g = 1 ∨ ∀ p : UpperHalfSpace3, g • p ≠ p := by
    by_cases h1 : toIsometryEquiv g = 1
    · exact Or.inl h1
    · exact Or.inr fun p hp => h1 (congrArg Subtype.val (hΓ.eq_one_of_smul_eq G p hp))
  -- the middle torus lies in the translates of a compact set
  set half : Ioc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let box : ℝ × ℝ → EndCover := fun c =>
    ((c.1 * (n.1 * (2 * Real.pi)) + c.2 * ((2 * u.1 : ℤ) * (2 * Real.pi)),
      c.1 * (n.2 * (2 * Real.pi)) + c.2 * ((2 * u.2 : ℤ) * (2 * Real.pi))), half)
  have hbox : Continuous fun c => L (box c) := L.continuous.comp (by fun_prop)
  obtain ⟨A, K, hA, hK, hCA, hAK⟩ := hasRegions_of_free hfree _
    ((isCompact_Icc.prod isCompact_Icc).image hbox (f := fun c => L (box c))
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  have hmid : ∀ v : ℝ × ℝ, L (v, half) ∈ A := fun v => by
    obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, box c = (v, half) := by
      have hdet : (n.1 : ℝ) * (2 * u.2 : ℤ) - n.2 * (2 * u.1 : ℤ) ≠ 0 := by exact_mod_cast hu
      refine ⟨((v.1 * (2 * u.2 : ℤ) - v.2 * (2 * u.1 : ℤ)) /
          ((n.1 * (2 * u.2 : ℤ) - n.2 * (2 * u.1 : ℤ)) * (2 * Real.pi)),
        ((n.1 : ℝ) * v.2 - n.2 * v.1) /
          ((n.1 * (2 * u.2 : ℤ) - n.2 * (2 * u.1 : ℤ)) * (2 * Real.pi))), ?_⟩
      have h2π : 2 * Real.pi ≠ 0 := by positivity
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      · simp only [box]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          div_eq_iff (mul_ne_zero hdet h2π)]
        ring
    have hsplit : box c = endShift (⌊c.1⌋ • n + (2 * ⌊c.2⌋) • u)
        (box (Int.fract c.1, Int.fract c.2)) := by
      simp only [box, endShift, Int.fract, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      push_cast
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> ring
    rw [← hc, hsplit, hδ, hperiod]
    exact hCA _ _ ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  -- the lifted outer part of the end is open
  have hlow : IsOpen {w : EndCover | (w.2 : ℝ) < 1} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hopen : ∀ W : Set EndCover, IsOpen W → W ⊆ {w | (w.2 : ℝ) < 1} → IsOpen (L '' W) := by
    intro W hW hWl
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨f, hf, hfq⟩ := hq.isLocalHomeomorph (L w)
    set W' := W ∩ L ⁻¹' f.source
    have himage : IsOpen (e '' (endExp '' W')) := by
      have hopenExp : IsOpenMap endExp := by
        have : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
        exact (this.prodMap this).prodMap IsOpenMap.id
      have hV := hopenExp W' (hW.inter (f.open_source.preimage L.continuous))
      obtain ⟨V, hVo, hV'⟩ := he.isEmbedding.isInducing.isOpen_iff.1 hV
      rw [show e '' (endExp '' W') = V ∩ e '' {x | (x.2 : ℝ) < 1} from ?_]
      · exact hVo.inter ho
      rw [← hV', ← image_preimage_inter]
      refine congrArg (e '' ·) (inter_eq_left.2 ?_).symm
      rw [hV']
      rintro _ ⟨w', hw', rfl⟩
      exact (show (w'.2 : ℝ) < 1 from hWl hw'.1)
    refine ⟨L '' W', image_mono inter_subset_left, ?_, w, ⟨hw, hf⟩, rfl⟩
    have heq : L '' W' = f.source ∩ f ⁻¹' (e '' (endExp '' W')) := by
      ext p
      constructor
      · rintro ⟨w', hw', rfl⟩
        exact ⟨hw'.2, _, mem_image_of_mem _ hw', by rw [← hfq, hL]⟩
      · rintro ⟨hp, _, ⟨w', hw', rfl⟩, hpw⟩
        exact ⟨w', hw', f.injOn hw'.2 hp (by rw [← hfq, hL, hpw, hfq])⟩
    rw [heq]
    exact f.continuousOn.isOpen_inter_preimage f.open_source himage
  -- its part below the middle torus has closure inside the part up to that torus
  set U := L '' {w : EndCover | (w.2 : ℝ) < 1 / 2}
  have hU : IsOpen U := hopen _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
    continuous_const) fun w hw => show (w.2 : ℝ) < 1 by linarith [hw.out]
  have hclosed : IsClosed (L '' {w : EndCover | (w.2 : ℝ) ≤ 1 / 2}) := by
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun p hp => ?_)
    by_cases hqp : q p ∈ e '' {x | (x.2 : ℝ) ≤ 1 / 2}
    · obtain ⟨x, hx, hxp⟩ := hqp
      obtain ⟨w, rfl⟩ := endExp_surjective x
      obtain ⟨γ, hγ⟩ := (horb p (L w)).1 (by rw [hL, hxp])
      refine ⟨(fun r => γ • r) '' (L '' {w | (w.2 : ℝ) < 1}), ?_,
        (isOpenMap_smul γ) _ (hopen _ hlow subset_rfl),
        ⟨L w, ⟨w, show (w.2 : ℝ) < 1 by linarith [show (w.2 : ℝ) ≤ 1 / 2 from hx], rfl⟩, hγ⟩⟩
      rintro _ ⟨_, ⟨w', -, rfl⟩, rfl⟩ ⟨w'', hw'', he'⟩
      have hq' : endExp w'' = endExp w' := he.injective (by
        rw [← hL, ← hL, he']
        exact (horb _ _).2 ⟨γ, rfl⟩)
      obtain ⟨m, rfl⟩ := exists_eq_endShift hq'
      obtain rfl : δ m = γ := hΓ.eq_of_smul_eq ((hδ m w').symm.trans he')
      refine hp ⟨endShift m w, hx, ?_⟩
      rw [hδ]
      exact hγ
    · refine ⟨q ⁻¹' (e '' {x | (x.2 : ℝ) ≤ 1 / 2})ᶜ, ?_, ((he.isClosedMap _ (isClosed_le
        (continuous_subtype_val.comp continuous_snd) continuous_const)).isOpen_compl.preimage
          hq.continuous), hqp⟩
      rintro _ h ⟨w', hw', rfl⟩
      exact h ⟨endExp w', hw', (hL w').symm⟩
  have hsub : Aᶜ ⊆ U := by
    refine hA.subset_left_of_subset_union hU hclosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono fun w hw => hw.out.le)) ?_ ?_
    · intro p hp
      by_cases h : p ∈ L '' {w : EndCover | (w.2 : ℝ) ≤ 1 / 2}
      · obtain ⟨⟨v, t⟩, ht, rfl⟩ := h
        rcases ht.out.lt_or_eq with h | h
        · exact Or.inl ⟨(v, t), h, rfl⟩
        · exact absurd (hmid v) (by rw [← show t = half from Subtype.ext h]; exact hp)
      · exact Or.inr h
    · -- the end is not relatively compact
      by_contra hne
      have hUA : U ⊆ A := fun p hp => by_contra fun h => hne ⟨p, h, hp⟩
      have hcpt : IsCompact ((fun x : Torus × Ioc (0 : ℝ) 1 => (x.2 : ℝ)) '' (e ⁻¹' (q '' K))) :=
        (he.isCompact_preimage (hK.image hq.continuous)).image
          (continuous_subtype_val.comp continuous_snd)
      have hsub' : Ioo (0 : ℝ) (1 / 2) ⊆ (fun x : Torus × Ioc (0 : ℝ) 1 => (x.2 : ℝ)) ''
          (e ⁻¹' (q '' K)) := fun t ht => by
        let w : EndCover := ((0, 0), ⟨t, ht.1, by linarith [ht.2]⟩)
        obtain ⟨k, hk⟩ := hAK _ (hUA ⟨w, ht.2, rfl⟩)
        refine ⟨endExp w, ⟨_, hk, ?_⟩, rfl⟩
        rw [← hL, horb]
        exact ⟨G ^ k, show (G ^ k).1 (L w) = _ by rw [Subgroup.coe_zpow]⟩
      have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1 / 2)) := by
        rw [closure_Ioo (by norm_num)]; norm_num
      obtain ⟨x, -, hx⟩ := closure_minimal hsub' hcpt.isClosed h0
      exact absurd x.2.2.1 (by simp [show (x.2 : ℝ) = 0 from hx])
  -- so a point off the end has only finitely many translates modulo the periods
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, q p₀ = e (endExp ((0, 0), ⟨1, by norm_num⟩)) := ⟨_, hL _⟩
  have horbit : ∀ γ : Γ, γ • p₀ ∈ A := fun γ => by_contra fun h => by
    obtain ⟨w, hw, hwe⟩ := hsub h
    have h1 : endExp w = endExp ((0, 0), ⟨1, by norm_num⟩) := he.injective (by
      rw [← hL, hwe, ← hp₀]
      exact (horb _ _).2 ⟨γ, rfl⟩)
    have : (w.2 : ℝ) = 1 := congrArg (fun x : Torus × Ioc (0 : ℝ) 1 => (x.2 : ℝ)) h1
    linarith [hw.out]
  have := hΓ.properlyDiscontinuous
  have hFfin : {f : Γ | f • p₀ ∈ K}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (K := {p₀}) (L := K)
      isCompact_singleton hK).subset fun f hf => ⟨f • p₀, ⟨p₀, rfl, rfl⟩, hf⟩
  refine hfin (hΓ.measure_eq_top_of_forall_mem hgΓ hFfin (fun γ => ?_) hs)
  obtain ⟨k, hk⟩ := hAK _ (horbit γ)
  refine ⟨k, G ^ k * γ, ?_, rfl⟩
  show (G ^ k * γ) • p₀ ∈ K
  rwa [mul_smul, Subgroup.smul_def, Subgroup.coe_zpow]

/-- A torus end of a hyperbolic manifold of finite volume is π₁-injective: an end is a closed
copy of `S¹ × S¹ × (0, 1]` whose part below height one is open. -/
theorem HasHyperbolicVolume.injective_fundamentalGroupMap_torusEnd {v : ℝ}
    (hv : HasHyperbolicVolume X v) {e : C(Torus × Ioc (0 : ℝ) 1, X)} (he : IsClosedEmbedding e)
    (ho : IsOpen (e '' {x | (x.2 : ℝ) < 1})) (x : Torus × Ioc (0 : ℝ) 1) :
    Function.Injective (FundamentalGroup.map e x) := by
  obtain ⟨-, Γ, hΓ, s, hs, hsv⟩ := hv
  obtain ⟨q, hq, hqs, horb⟩ := hΓ.exists_isCoveringMap
  obtain ⟨w₀, rfl⟩ := endExp_surjective x
  obtain ⟨p, hp⟩ := hqs (e (endExp w₀))
  obtain ⟨L, ⟨hL0, hL'⟩, -⟩ := hq.existsUnique_continuousMap_lifts (e.comp endExp) w₀ p hp
  have hL : ∀ w, q (L w) = e (endExp w) := fun w => congrFun hL' w
  have hdeck : ∀ n, ∃ γ : Γ, ∀ w, L (endShift n w) = γ • L w := fun n => by
    obtain ⟨γ, hγ⟩ := (horb (L (endShift n w₀)) (L w₀)).1 (by rw [hL, hL, endExp_endShift])
    refine ⟨γ, congrFun (hq.eq_of_comp_eq (g₁ := fun w => L (endShift n w))
      (g₂ := fun w => γ • L w) (L.continuous.comp (continuous_endShift n))
      (L.continuous.const_smul γ) (funext fun w => ?_) w₀ hγ.symm)⟩
    simp only [Function.comp_apply]
    rw [(horb (γ • L w) (L w)).2 ⟨γ, rfl⟩, hL, hL, endExp_endShift]
  choose δ hδ using hdeck
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  induction a using Path.Homotopic.Quotient.ind with
  | mk c =>
  -- lift the loop to the plane
  obtain ⟨c₁, hc₁, hc₁0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (c t).1.1, by fun_prop⟩ w₀.1.1
    (congrArg (fun x : Torus × Ioc (0 : ℝ) 1 => x.1.1) c.source)
  obtain ⟨c₂, hc₂, hc₂0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (c t).1.2, by fun_prop⟩ w₀.1.2
    (congrArg (fun x : Torus × Ioc (0 : ℝ) 1 => x.1.2) c.source)
  let l : C(unitInterval, EndCover) := ⟨fun t => ((c₁ t, c₂ t), (c t).2), by fun_prop⟩
  have hl : ∀ t, endExp (l t) = c t := fun t =>
    Prod.ext (Prod.ext (congrFun hc₁ t) (congrFun hc₂ t)) rfl
  have hl0 : l 0 = w₀ :=
    Prod.ext (Prod.ext hc₁0 hc₂0) (congrArg (fun x : Torus × Ioc (0 : ℝ) 1 => x.2) c.source)
  obtain ⟨m, hm⟩ := exists_eq_endShift (w := w₀) (w' := l 1) (by rw [hl, c.target])
  by_cases hm0 : m = 0
  · have hend : l 1 = w₀ := by rw [hm, hm0]; simp [endShift]
    let C : Path w₀ w₀ := ⟨l, hl0, hend⟩
    refine Path.Homotopic.Quotient.eq.2 ?_
    have h1 : c = C.map endExp.continuous := Path.ext (funext fun t => (hl t).symm)
    rw [h1]
    exact (SimplyConnectedSpace.paths_homotopic C (Path.refl w₀)).map endExp
  · exfalso
    refine hΓ.deck_torusEnd_ne_one hs (hsv ▸ ENNReal.ofReal_ne_top) hq horb he ho hL hδ hm0 ?_
    have hhom : (c.map e.continuous).Homotopic (Path.refl (e (endExp w₀))) :=
      Path.Homotopic.Quotient.eq.1 ha
    obtain ⟨H⟩ := hhom
    have hlift := hq.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ p
      (by simp [hp]) (by simp [hp])
    have h1 : L.comp l = hq.liftPath (c.map e.continuous).toContinuousMap p (by simp [hp]) :=
      (hq.eq_liftPath_iff' _).2 ⟨funext fun t => by simp [hL, hl], by simp [hl0, hL0]⟩
    have h2 : ContinuousMap.const unitInterval p =
        hq.liftPath (Path.refl (e (endExp w₀))).toContinuousMap p (by simp [hp]) :=
      (hq.eq_liftPath_iff' _).2 ⟨funext fun t => by simp [hp], rfl⟩
    rw [← h1, ← h2] at hlift
    have h3 : δ m • p = p := by
      rw [← hL0, ← hδ, ← hm]
      exact hlift.trans (hL0 ▸ rfl)
    exact hΓ.eq_one_of_smul_eq _ _ h3

end Canon

end
