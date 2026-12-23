/-
The map of the cobordism that caps a pair off and bears it anew, in the theory of colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringBraids
import Canon.Lemmas.StatementNotions.CapCup

/-!
# The cobordism `⌣ ∘ ⌢` on colourings

In the lasagna algebra of colourings a class of a cable is a function of the colours of its
parallels.  The cobordism `⌣ ∘ ⌢` sums over the common colours of the last pair and gives a function
that vanishes unless the last pair has one colour.

## Main results

* `StatementNotions.stateSum_capCup`: the sum over the colourings of the surface.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set
open FloerLinks.ColouringTheory

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {C : Type}

/-- One of the annuli of the cobordism. -/
def sheetOf (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (x : Strand k ⊕ Bool) :
    Set E4 :=
  (fun q : ℝ × ℝ => (capCupCurve k i x q.2).1 •
    (T (capCupComp k i x) (q.1, (capCupCurve k i x q.2).2) : E4)) '' (univ ×ˢ Icc 0 1)

/-- The annuli cover the surface. -/
theorem carrier_eq_iUnion_sheetOf
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) : E.surface.carrier = ⋃ x, sheetOf T k i x := by
  rw [h.2.1, ← tubeSheets_capCup]
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨x, t, u, hu, rfl⟩
    exact ⟨x, (t, u), ⟨trivial, hu⟩, rfl⟩
  · rintro ⟨x, ⟨t, u⟩, ⟨-, hu⟩, rfl⟩
    exact ⟨x, t, u, hu, rfl⟩

/-- The parametrisation of an annulus is continuous. -/
theorem continuous_sheetOf (x : Strand k ⊕ Bool) :
    Continuous fun q : ℝ × ℝ => (capCupCurve k i x q.2).1 •
      (T (capCupComp k i x) (q.1, (capCupCurve k i x q.2).2) : E4) := by
  have hc := (contDiff_capCupCurve k i x).continuous.comp (continuous_snd (X := ℝ) (Y := ℝ))
  exact hc.fst.smul (continuous_subtype_val.comp ((T.contMDiff _).continuous.comp
    (continuous_fst.prodMk hc.snd)))

/-- The annuli are closed. -/
theorem isClosed_sheetOf (x : Strand k ⊕ Bool) : IsClosed (sheetOf T k i x) := by
  have e : sheetOf T k i x = (fun q : ℝ × ℝ => (capCupCurve k i x q.2).1 •
      (T (capCupComp k i x) (q.1, (capCupCurve k i x q.2).2) : E4)) ''
        (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩
    have h := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, u), ⟨⟨h.1, by simpa using h.2.le⟩, hu⟩, ?_⟩
    have hp : Function.Periodic (fun s : ℝ => T (capCupComp k i x)
        (s, (capCupCurve k i x u).2)) (2 * Real.pi) := fun s => T.periodic _ s _
    show _ • (T _ (toIcoMod Real.two_pi_pos 0 t, _) : E4) = _
    rw [toIcoMod, zsmul_eq_mul]
    exact congrArg (fun p : sphere (0 : E4) 1 => (capCupCurve k i x u).1 • (p : E4))
      (hp.sub_int_mul_eq _)
  rw [e]
  exact ((isCompact_Icc.prod isCompact_Icc).image (continuous_sheetOf x)).isClosed

/-- A point lies on one annulus only. -/
theorem sheetOf_unique {x y : Strand k ⊕ Bool} {p : E4} (hx : p ∈ sheetOf T k i x)
    (hy : p ∈ sheetOf T k i y) : x = y := by
  obtain ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩ := hx
  obtain ⟨⟨s, v⟩, ⟨-, hv⟩, e⟩ := hy
  have hn : ∀ (r : ℝ) (p : sphere (0 : E4) 1), 1 / 2 ≤ r → ‖r • (p : E4)‖ = r := fun r p hr => by
    simp [norm_smul, abs_of_pos (lt_of_lt_of_le one_half_pos hr)]
  have e1 : (capCupCurve k i y v).1 = (capCupCurve k i x u).1 := by
    have := congrArg norm e
    rwa [hn _ _ (capCupCurve_mem_Icc k i y hv).1, hn _ _ (capCupCurve_mem_Icc k i x hu).1] at this
  simp only [e1] at e
  obtain ⟨h1, h2, -⟩ := T.injective (Subtype.ext (smul_right_injective E4
    (lt_of_lt_of_le one_half_pos (capCupCurve_mem_Icc k i x hu).1).ne' e))
  exact (capCupCurve_injective k i hv hu h1 (Prod.ext e1 h2)).1.symm

/-- **A colouring of the surface is a colour for each annulus.** -/
theorem sheetColours_bijective
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) :
    ∃ e : LocallyConstant E.surface.carrier C ≃ (Strand k ⊕ Bool → C),
      ∀ (f : LocallyConstant E.surface.carrier C) (x : Strand k ⊕ Bool) (p : E.surface.carrier),
        (p : E4) ∈ sheetOf T k i x → f p = e f x := by
  classical
  have hc := carrier_eq_iUnion_sheetOf h
  have h0 : ∀ x : Strand k ⊕ Bool, (capCupCurve k i x 0).1 •
      (T (capCupComp k i x) (0, (capCupCurve k i x 0).2) : E4) ∈ sheetOf T k i x := fun x =>
    ⟨(0, 0), ⟨trivial, left_mem_Icc.2 zero_le_one⟩, rfl⟩
  let p₀ : Strand k ⊕ Bool → E.surface.carrier := fun x =>
    ⟨_, hc.superset (mem_iUnion.2 ⟨x, h0 x⟩)⟩
  have hconst : ∀ (f : LocallyConstant E.surface.carrier C) (x : Strand k ⊕ Bool)
      (p : E.surface.carrier), (p : E4) ∈ sheetOf T k i x → f p = f (p₀ x) := by
    intro f x p hp
    have hpre : IsPreconnected (Subtype.val ⁻¹' sheetOf T k i x : Set E.surface.carrier) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hc ▸ subset_iUnion (sheetOf T k i) x)]
      exact (isPreconnected_univ.prod isPreconnected_Icc).image _
        (continuous_sheetOf x).continuousOn
    exact f.isLocallyConstant.apply_eq_of_isPreconnected hpre hp (h0 x)
  have hex : ∀ p : E.surface.carrier, ∃ x, (p : E4) ∈ sheetOf T k i x := fun p =>
    mem_iUnion.1 (hc.subset p.2)
  choose lab hlab using hex
  have hlc : IsLocallyConstant lab := (IsLocallyConstant.iff_isOpen_fiber).2 fun x => by
    have e : lab ⁻¹' {x} = (⋃ y : {y : Strand k ⊕ Bool // y ≠ x},
        (Subtype.val ⁻¹' sheetOf T k i y : Set E.surface.carrier))ᶜ := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Subtype.exists,
        not_exists]
      exact ⟨fun hp y hy hpy => hy ((sheetOf_unique hpy (hlab p)).trans hp), fun hp => by
        by_contra hne
        exact hp _ hne (hlab p)⟩
    rw [e]
    exact (isClosed_iUnion_of_finite fun y =>
      (isClosed_sheetOf _).preimage continuous_subtype_val).isOpen_compl
  refine ⟨⟨fun f x => f (p₀ x), fun g => (⟨lab, hlc⟩ : LocallyConstant _ _).map g, fun f => ?_,
    fun g => ?_⟩, hconst⟩
  · ext p
    exact (hconst f _ p (hlab p)).symm
  · funext x
    exact congrArg g (sheetOf_unique (hlab (p₀ x)) (h0 x))

/-- The places of the parallels on the annuli, at the inner sphere and at the outer one: the last
pair bounds the capped annulus inside and the born one outside. -/
theorem mem_sheetOf (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (t : ℝ) :
    (∀ a : Strand k, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
      ρ • (T a.1 (t, a.point) : E4) ∈ sheetOf T k i (.inl a)) ∧
    (∀ b : Bool, (1 / 2 : ℝ) • (T i (t, (Strand.born k i b).point) : E4) ∈
      sheetOf T k i (.inr false) ∧
      (1 : ℝ) • (T i (t, (Strand.born k i b).point) : E4) ∈ sheetOf T k i (.inr true)) := by
  refine ⟨fun a ρ hρ => ?_, fun b => ?_⟩
  · obtain ⟨u, hu, h⟩ := exists_shellRadius_eq a hρ
    exact ⟨(t, u), ⟨trivial, hu⟩, by rw [← h]; rfl⟩
  · obtain ⟨h0, h1⟩ := pairArc_ends k i
    cases b
    · refine ⟨⟨(t, 1), ⟨trivial, right_mem_Icc.2 zero_le_one⟩, ?_⟩,
        ⟨(t, 0), ⟨trivial, left_mem_Icc.2 zero_le_one⟩, ?_⟩⟩
      · simp [capCupCurve, cappedRadius, capCupComp, h1]
      · simp [capCupCurve, bornRadius, capCupComp, h1]
    · refine ⟨⟨(t, 0), ⟨trivial, left_mem_Icc.2 zero_le_one⟩, ?_⟩,
        ⟨(t, 1), ⟨trivial, right_mem_Icc.2 zero_le_one⟩, ?_⟩⟩
      · simp [capCupCurve, cappedRadius, capCupComp, h0]
      · simp [capCupCurve, bornRadius, capCupComp, h0]

variable [Fintype C] [DecidableEq C] {R : Type} [CommRing R]

/-- The colours of the parallels with the colour `x` on the last pair. -/
def withPairColour (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (χ : Strand (addPair k i) → C)
    (x : C) : Strand (addPair k i) → C :=
  Function.update (Function.update χ (Strand.born k i true) x) (Strand.born k i false) x

/-- **The sum over the colourings of the surface**: the colours of the last pair agree outside, and
inside the sum is over their common colour. -/
theorem stateSum_capCup
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (u : LocallyConstant (cable T (addPair k i)).carrier C → R)
    (c : LocallyConstant (cable T (addPair k i)).carrier C) :
    stateSum E (fun _ => u) c =
      if colours T c (Strand.born k i true) = colours T c (Strand.born k i false) then
        ∑ x, u ((colours T).symm (withPairColour k i (colours T c) x)) else 0 := by
  obtain ⟨e, he⟩ := sheetColours_bijective (C := C) h
  have hout : ∀ (f : LocallyConstant E.surface.carrier C),
      (∀ a, colours T (out E f) (Strand.old i a) = e f (.inl a)) ∧
      ∀ b, colours T (out E f) (Strand.born k i b) = e f (.inr true) := fun f => by
    refine ⟨fun a => he f _ _ ?_, fun b => he f _ _ ?_⟩
    · have := (mem_sheetOf T k i ((Strand.old i a).direction * 0)).1 a 1 ⟨by norm_num, le_rfl⟩
      rwa [one_smul, ← Strand.point_old (i := i) a] at this
    · have := ((mem_sheetOf T k i ((Strand.born k i b).direction * 0)).2 b).2
      rw [one_smul] at this
      cases b <;> exact this
  have hinp : ∀ (f : LocallyConstant E.surface.carrier C),
      (∀ a, colours T (inp E () f) (Strand.old i a) = e f (.inl a)) ∧
      ∀ b, colours T (inp E () f) (Strand.born k i b) = e f (.inr false) := fun f => by
    have hb : ∀ p, (E.ball ()).sphereMap p = (1 / 2 : ℝ) • (p : E4) := fun p =>
      h.1 p (sphere_subset_closedBall p.2)
    refine ⟨fun a => he f _ _ ?_, fun b => he f _ _ ?_⟩
    · have := (mem_sheetOf T k i ((Strand.old i a).direction * 0)).1 a (1 / 2) ⟨le_rfl, by norm_num⟩
      rw [← Strand.point_old (i := i) a] at this
      exact mem_of_eq_of_mem (hb _) this
    · have := ((mem_sheetOf T k i ((Strand.born k i b).direction * 0)).2 b).1
      refine mem_of_eq_of_mem (hb _) ?_
      cases b <;> exact this
  have hcol : ∀ (χ χ' : Strand (addPair k i) → C), (∀ a, χ (Strand.old i a) = χ' (Strand.old i a)) →
      (∀ b, χ (Strand.born k i b) = χ' (Strand.born k i b)) → χ = χ' := fun χ χ' h1 h2 =>
    funext fun s => by
      rcases Strand.old_or_born s with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [h1 a, h2 b]
  rw [stateSum]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  split_ifs with hc
  · let g : C → Strand k ⊕ Bool → C := fun x s => match s with
      | .inl a => colours T c (Strand.old i a)
      | .inr true => colours T c (Strand.born k i true)
      | .inr false => x
    refine (Finset.sum_bij (fun x _ => e.symm (g x)) (fun x _ => ?_) (fun x _ y _ hxy => ?_)
      (fun f hf => ?_) fun x _ => ?_).symm
    · refine (mem_extensions E).2 ((colours T).injective (hcol _ _ (fun a => ?_) fun b => ?_))
      · rw [(hout _).1, Equiv.apply_symm_apply]
      · rw [(hout _).2, Equiv.apply_symm_apply]
        cases b
        exacts [hc, rfl]
    · exact congrFun (e.symm.injective hxy) (.inr false)
    · refine ⟨e f (.inr false), Finset.mem_univ _, e.symm_apply_eq.2 (funext fun s => ?_)⟩
      have hf' := (mem_extensions E).1 hf
      rcases s with a | _ | _
      · exact (congrArg (fun c' => colours T c' (Strand.old i a)) hf').symm.trans ((hout f).1 a)
      · rfl
      · exact (congrArg (fun c' => colours T c' (Strand.born k i true)) hf').symm.trans
          ((hout f).2 true)
    · refine congrArg u ((colours T).symm_apply_eq.2 (hcol _ _ (fun a => ?_) fun b => ?_))
      · rw [(hinp _).1, Equiv.apply_symm_apply, withPairColour,
          Function.update_of_ne (Strand.old_ne_born a _),
          Function.update_of_ne (Strand.old_ne_born a _)]
      · rw [(hinp _).2, Equiv.apply_symm_apply, withPairColour]
        cases b
        · rw [Function.update_self]
        · rw [Function.update_of_ne, Function.update_self]
          intro e
          have := congrArg Strand.direction e
          norm_num [Strand.direction_born] at this
  · refine Finset.sum_eq_zero fun f hf => absurd ?_ hc
    rw [← (mem_extensions E).1 hf, (hout f).2, (hout f).2]

/-- **The cobordism twice**: the torus between the two gives the number of colours. -/
theorem stateSum_stateSum_capCup
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (u : LocallyConstant (cable T (addPair k i)).carrier C → R) :
    (stateSum E fun _ => stateSum E fun _ => u) = (Fintype.card C : R) • stateSum E fun _ => u := by
  funext c
  have hne : Strand.born k i true ≠ Strand.born k i false := fun e => by
    have := congrArg Strand.direction e
    norm_num [Strand.direction_born] at this
  have hpair : ∀ (χ : Strand (addPair k i) → C) (x : C),
      withPairColour k i χ x (Strand.born k i true) = x ∧
      withPairColour k i χ x (Strand.born k i false) = x := fun χ x => by
    constructor
    · rw [withPairColour, Function.update_of_ne hne, Function.update_self]
    · rw [withPairColour, Function.update_self]
  have htwice : ∀ (χ : Strand (addPair k i) → C) (x y : C),
      withPairColour k i (withPairColour k i χ x) y = withPairColour k i χ y := fun χ x y => by
    funext s
    rcases Strand.old_or_born s with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
    · simp only [withPairColour, Function.update_of_ne (Strand.old_ne_born a _)]
    · rw [(hpair _ _).2, (hpair _ _).2]
    · rw [(hpair _ _).1, (hpair _ _).1]
  have hin : ∀ x, stateSum E (fun _ => u) ((colours T).symm (withPairColour k i (colours T c) x)) =
      ∑ y, u ((colours T).symm (withPairColour k i (colours T c) y)) := fun x => by
    rw [stateSum_capCup h, Equiv.apply_symm_apply, (hpair _ _).1, (hpair _ _).2, if_pos rfl]
    simp only [htwice]
  rw [stateSum_capCup h, Pi.smul_apply, stateSum_capCup h]
  simp only [hin, Finset.sum_const, Finset.card_univ]
  split_ifs
  · rw [nsmul_eq_mul, smul_eq_mul]
  · rw [smul_zero]

/-- The same for the classes of the theory of colourings. -/
theorem of_evaluation_capCup
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (d : ℤ × ℤ) (v : Part C R (cable T (addPair k i)) d) :
    DirectSum.of (Part C R (cable T (addPair k i))) _
        (evaluation E (fun _ => E.surface.degree 1 fun _ => d) fun _ =>
          evaluation E (fun _ => d) fun _ => v) =
      DirectSum.of (Part C R (cable T (addPair k i))) _
        ((Fintype.card C : R) • evaluation E (fun _ => d) fun _ => v) := by
  refine of_eq_of_values_eq ?_
  rw [map_smul]
  simp only [values_evaluation]
  exact stateSum_stateSum_capCup h _

end StatementNotions

end
