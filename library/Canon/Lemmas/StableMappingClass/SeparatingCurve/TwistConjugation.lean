/-
The twist of an annulus acts on the loops of one side as a conjugation by the core.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.AnnulusExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Path

/-!
# Twists seen from the two sides

A twist supported in a collar of a closed set `A` along one of its boundary circles is homotopic
to the identity on `A` by unwinding, and the track of a point of the circle runs once around it.
So on the loops of `A` based on the circle the twist is the conjugation by the circle.  The twist
of an annulus along a curve with sides `A` and `B` is in its mapping class moved into either side,
where it fixes the other side pointwise.

## Main results

* `StableMappingClass.mapOfEq_eq_conj_evalAt`: homotopic maps differ by the track of the point.
* `StableMappingClass.mapOfEq_subtype_eq_conj_of_collar`: the collar twist conjugates.
* `StableMappingClass.mapOfEq_subtype_eq_self_of_collar`: it fixes the loops based off the collar.
* `StableMappingClass.exists_twist_rep_upper`, `StableMappingClass.exists_twist_rep_lower`: the
  representatives fixing one side and conjugating the other.
-/

open scoped Manifold ContDiff unitInterval
open Set Topology Function

noncomputable section

namespace StableMappingClass

open FundamentalGroup

/-- Homotopic maps fixing a point induce maps which differ by the conjugation with the track of
that point. -/
theorem mapOfEq_eq_conj_evalAt {X : Type*} [TopologicalSpace X] {x : X} {f g : C(X, X)}
    (H : f.Homotopy g) (hf : f x = x) (hg : g x = x) (p : FundamentalGroup X x) :
    mapOfEq g hg p =
      fromPath (Path.Homotopic.Quotient.mk ((H.evalAt x).cast hf.symm hg.symm)) *
        mapOfEq f hf p *
        (fromPath (Path.Homotopic.Quotient.mk ((H.evalAt x).cast hf.symm hg.symm)))⁻¹ := by
  let q : Path x x := (H.evalAt x).cast hf.symm hg.symm
  let Q : FundamentalGroup X x := fromPath (Path.Homotopic.Quotient.mk q)
  have key : Q * mapOfEq f hf p = mapOfEq g hg p * Q := by
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, mapOfEq_apply, mapOfEq_apply]
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast, Q,
      FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq]
    obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H r
    refine ⟨(K.pathCast hf.symm hg.symm).cast ?_ ?_⟩ <;> (ext t; simp [q, Path.trans_apply])
  show mapOfEq g hg p = Q * mapOfEq f hf p * Q⁻¹
  rw [key, mul_inv_cancel_right]

section Collar

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- A map which is fixed pointwise on a set acts trivially on its loops. -/
theorem mapOfEq_subtype_eq_self {B : Set X} {b : ↥B} {x : X} (hb : (b : X) = x) (f : C(X, X))
    (hf : f x = x) (hid : ∀ y ∈ B, f y = y) (p : FundamentalGroup ↥B b) :
    mapOfEq f hf (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hb p) =
      mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ hb p := by
  rw [← MonoidHom.comp_apply, mapOfEq_comp _ _ hb hf (by simp [hb, hf])]
  have h : f.comp ⟨Subtype.val, continuous_subtype_val⟩ =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) :=
    ContinuousMap.ext fun y => hid y y.2
  simp only [h]

/-- The unwinding: a map which on `A` is the rotation of the collar `band` by the angles `θ`,
a full number of turns at the inner end, is homotopic on `A` to the identity by a homotopy that is
constant off the collar and turns the inner circle. -/
theorem exists_unwinding_of_collar {A : Set X} (band : C(Circle × I, X)) (hband : Injective band)
    (hA : ∀ p, band p ∈ A)
    (hopen : IsClosed (Subtype.val ⁻¹' (band '' {p | p.2 < 1})ᶜ : Set ↥A))
    (f : C(X, X)) (θ : C(ℝ, ℝ))
    (hfb : ∀ z (t : I), f (band (z, t)) = band (z * Circle.exp (θ t), t))
    (hfo : ∀ x ∈ A, x ∉ range band → f x = x) (hexp : Circle.exp (θ 1) = 1) :
    ∃ (fA : C(↥A, ↥A)) (H : (ContinuousMap.id ↥A).Homotopy fA),
      (∀ y, (fA y : X) = f y) ∧
      (∀ (s : I) (y : ↥A), (y : X) ∉ band '' {q | q.2 < 1} → H (s, y) = y) ∧
      ∀ (s : I) (y : ↥A), (y : X) = band (1, 0) →
        (H (s, y) : X) = band (Circle.exp ((s : ℝ) * (θ 0 - θ 1)), 0) := by
  classical
  -- the band inside `A`
  let bA : C(Circle × I, ↥A) := ⟨fun q => ⟨band q, hA q⟩, by fun_prop⟩
  have hbi : Injective bA := fun q q' h => hband (congrArg Subtype.val h)
  have hbe : IsClosedEmbedding bA := bA.continuous.isClosedEmbedding hbi
  let L : (Circle × I) ≃ₜ ↥(range bA) := hbe.isEmbedding.toHomeomorph
  -- the unwinding at time `s`
  let rot : I × (Circle × I) → Circle × I := fun q =>
    (q.2.1 * Circle.exp ((q.1 : ℝ) * (θ q.2.2 - θ 1)), q.2.2)
  have hrot : Continuous rot := by fun_prop
  let D : I × ↥A → ↥A := fun q =>
    if h : q.2 ∈ range bA then bA (rot (q.1, L.symm ⟨q.2, h⟩)) else q.2
  have hDband : ∀ s c, D (s, bA c) = bA (rot (s, c)) := by
    intro s c
    have h : bA c ∈ range bA := mem_range_self c
    have hL : L.symm ⟨bA c, h⟩ = c := L.injective (by rw [L.apply_symm_apply]; rfl)
    simp only [D, dif_pos h, hL]
  have hDout : ∀ (s : I) (y : ↥A), (y : X) ∉ band '' {q | q.2 < 1} → D (s, y) = y := by
    intro s y hy
    by_cases h : y ∈ range bA
    · obtain ⟨⟨z, t⟩, rfl⟩ := h
      have ht : t = 1 := le_antisymm t.2.2 (not_lt.1 fun ht => hy ⟨(z, t), ht, rfl⟩)
      subst ht
      rw [hDband]
      simp [rot]
    · simp only [D, dif_neg h]
  have hDc : Continuous D := by
    rw [← continuousOn_univ]
    have hU : (univ : Set (I × ↥A)) =
        {q | q.2 ∈ range bA} ∪ {q | (q.2 : X) ∉ band '' {c | c.2 < 1}} := by
      refine (eq_univ_of_forall fun q => ?_).symm
      by_cases h : q.2 ∈ range bA
      · exact Or.inl h
      · exact Or.inr fun ⟨c, _, hc⟩ => h ⟨c, Subtype.ext hc⟩
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_
      ((continuous_snd.continuousOn).congr fun q hq => hDout q.1 q.2 hq)
      (hbe.isClosed_range.preimage continuous_snd) (hopen.preimage continuous_snd)
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : {q : I × ↥A | q.2 ∈ range bA} =>
        bA (rot (q.1.1, L.symm ⟨q.1.2, q.2⟩)) := by fun_prop
    exact this.congr fun q => by
      have hq : q.1.2 ∈ range bA := q.2
      rw [Set.domRestrict_apply]
      simp only [D, dif_pos hq]
  have hD0 : ∀ y, D (0, y) = y := by
    intro y
    by_cases h : y ∈ range bA
    · obtain ⟨c, rfl⟩ := h
      simp [hDband, rot]
    · simp only [D, dif_neg h]
  have hD1 : ∀ y, (D (1, y) : X) = f y := by
    intro y
    by_cases h : y ∈ range bA
    · obtain ⟨⟨z, t⟩, rfl⟩ := h
      rw [hDband]
      show band (rot (1, (z, t))) = f (band (z, t))
      rw [hfb]
      simp [rot, Circle.exp_sub, hexp]
    · simp only [D, dif_neg h]
      exact (hfo y y.2 fun ⟨c, hc⟩ => h ⟨c, Subtype.ext hc⟩).symm
  let fA : C(↥A, ↥A) := ⟨fun y => D (1, y), hDc.comp (by fun_prop)⟩
  let H : (ContinuousMap.id ↥A).Homotopy fA :=
    { toFun := D
      continuous_toFun := hDc
      map_zero_left := hD0
      map_one_left := fun y => rfl }
  refine ⟨fA, H, hD1, hDout, fun s y hy => ?_⟩
  obtain rfl : y = bA (1, 0) := Subtype.ext hy
  show (D (s, bA (1, 0)) : X) = _
  rw [hDband]
  show band (rot (s, ((1 : Circle), (0 : I)))) = _
  simp only [rot, one_mul, Set.Icc.coe_zero]

/-- A map which on `A` is the rotation of the collar by full turns acts trivially on the loops
of `A` based off the collar. -/
theorem mapOfEq_subtype_eq_self_of_collar {A : Set X} (band : C(Circle × I, X))
    (hband : Injective band) (hA : ∀ p, band p ∈ A)
    (hopen : IsClosed (Subtype.val ⁻¹' (band '' {p | p.2 < 1})ᶜ : Set ↥A))
    (f : C(X, X)) (θ : C(ℝ, ℝ))
    (hfb : ∀ z (t : I), f (band (z, t)) = band (z * Circle.exp (θ t), t))
    (hfo : ∀ x ∈ A, x ∉ range band → f x = x) (hexp : Circle.exp (θ 1) = 1) {a : ↥A} {x : X}
    (ha : (a : X) = x) (hfx : f x = x) (hoff : x ∉ band '' {q | q.2 < 1})
    (p : FundamentalGroup ↥A a) :
    mapOfEq f hfx (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p) =
      mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p := by
  obtain ⟨fA, H, hf, hout, -⟩ := exists_unwinding_of_collar band hband hA hopen f θ hfb hfo hexp
  let incl : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hfA : fA a = a := Subtype.ext (by rw [hf, ha, hfx])
  have key := mapOfEq_eq_conj_evalAt H (ContinuousMap.id_apply a) hfA p
  have htrack : fromPath (Path.Homotopic.Quotient.mk
      ((H.evalAt a).cast (ContinuousMap.id_apply a).symm hfA.symm)) =
      (1 : FundamentalGroup ↥A a) := by
    have hp : (H.evalAt a).cast (ContinuousMap.id_apply a).symm hfA.symm = Path.refl a :=
      Path.ext (funext fun s => hout s a (ha ▸ hoff))
    simp only [hp]
    rfl
  have hsq : mapOfEq f hfx (mapOfEq incl ha p) = mapOfEq incl ha (mapOfEq fA hfA p) := by
    rw [← MonoidHom.comp_apply, mapOfEq_comp incl f ha hfx (by simp [incl, ha, hfx]),
      ← MonoidHom.comp_apply (mapOfEq incl ha),
      mapOfEq_comp fA incl hfA ha (by simp [hfA, incl, ha])]
    have h : f.comp incl = incl.comp fA := ContinuousMap.ext fun y => (hf y).symm
    simp only [h]
  rw [hsq, key, htrack, one_mul, inv_one, mul_one]
  exact congrArg _ ((mapOfEq_rfl_apply _ _).trans (FundamentalGroup.map_id_apply a p))

/-- Let `band` be a collar of the closed set `A` along the circle `γ`.  A map which on `A` is the
rotation of the collar by angles going from `0` on `γ` to `2πn`, `n = ±1`, and the identity
elsewhere, acts on the loops of `A` at `γ 1` as the conjugation by `γ ^ (-n)`. -/
theorem mapOfEq_subtype_eq_conj_of_collar {A : Set X} (γ : C(Circle, X))
    (band : C(Circle × I, X)) (hband : Injective band) (hA : ∀ p, band p ∈ A)
    (hγ : ∀ z, band (z, 0) = γ z)
    (hopen : IsClosed (Subtype.val ⁻¹' (band '' {p | p.2 < 1})ᶜ : Set ↥A))
    (f : C(X, X)) (θ : C(ℝ, ℝ))
    (hfb : ∀ z (t : I), f (band (z, t)) = band (z * Circle.exp (θ t), t))
    (hfo : ∀ x ∈ A, x ∉ range band → f x = x)
    (hθ0 : θ 0 = 0) {n : ℤ} (hn : n = 1 ∨ n = -1) (hθ1 : θ 1 = 2 * Real.pi * n)
    {a : ↥A} (ha : (a : X) = γ 1) (hfx : f (γ 1) = γ 1) (p : FundamentalGroup ↥A a) :
    mapOfEq f hfx (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p) =
      circleClass γ ^ (-n) * mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p *
        circleClass γ ^ n := by
  have hexp : Circle.exp (θ 1) = 1 := by
    rw [hθ1, mul_comm]
    exact Circle.exp_int_mul_two_pi n
  obtain ⟨fA, H, hD1, -, htr⟩ := exists_unwinding_of_collar band hband hA hopen f θ hfb hfo hexp
  have hfA : fA a = a := Subtype.ext (by rw [hD1 a, ha, hfx])
  have key := mapOfEq_eq_conj_evalAt H (ContinuousMap.id_apply a) hfA p
  -- the track of the base point
  let incl : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have htrack : mapOfEq incl ha
      (fromPath (Path.Homotopic.Quotient.mk ((H.evalAt a).cast rfl hfA.symm))) =
      circleClass γ ^ (-n) := by
    have hval : ∀ s : I, (((H.evalAt a).cast rfl hfA.symm) s : X) =
        γ (Circle.exp (-((s : ℝ) * (2 * Real.pi * n)))) := by
      intro s
      refine (htr s a (ha.trans (hγ 1).symm)).trans ?_
      rw [hγ]
      simp [hθ0, hθ1, mul_neg]
    rw [mapOfEq_apply]
    rcases hn with rfl | rfl
    · rw [zpow_neg_one, circleClass, FundamentalGroup.inv_def]
      simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_symm]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
      refine (hval s).trans ?_
      show γ _ = γ (Circle.exp (2 * Real.pi * ((σ s : I) : ℝ)))
      rw [unitInterval.coe_symm_eq, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div,
        ← Circle.exp_neg]
      push_cast
      congr 2
      ring
    · rw [neg_neg, zpow_one, circleClass]
      simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_cast]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
      refine (hval s).trans ?_
      show γ _ = γ (Circle.exp (2 * Real.pi * (s : ℝ)))
      push_cast
      congr 2
      ring
  have hsq : ∀ q, mapOfEq f hfx (mapOfEq incl ha q) = mapOfEq incl ha (mapOfEq fA hfA q) := by
    intro q
    rw [← MonoidHom.comp_apply, mapOfEq_comp incl f ha hfx (by simp [incl, ha, hfx]),
      ← MonoidHom.comp_apply (mapOfEq incl ha),
      mapOfEq_comp fA incl hfA ha (by simp [hfA, incl, ha])]
    have h : f.comp incl = incl.comp fA := ContinuousMap.ext fun y => (hD1 y).symm
    simp only [h]
  have hid : mapOfEq (ContinuousMap.id ↥A) (ContinuousMap.id_apply a) p = p :=
    (mapOfEq_rfl_apply _ _).trans (FundamentalGroup.map_id_apply a p)
  rw [hsq, key, map_mul, map_mul, map_inv, hid, htrack, zpow_neg, inv_inv]

end Collar

section Twist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S]
  {o : Manifold.Orientation J S} {P : Set S}

open Surface Surface.AnnulusExtension

/-- If `A` contains the upper half of the annulus `e` as a collar and `B` meets the annulus in
the lower half only, then the class of the twist of `e` has a representative which fixes `B`
pointwise and acts on the loops of `A` as the conjugation by the inverse of the core. -/
theorem exists_twist_rep_upper {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) J ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) J e p))
    (hP : Disjoint (range e) P) {f : diffeoGroup o P}
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x)
    {A B : Set S} (hA : ∀ p, (1 / 2 : ℝ) ≤ (p.2 : ℝ) → e p ∈ A)
    (hB : ∀ p, e p ∈ B → (p.2 : ℝ) ≤ 1 / 2)
    (hopen : IsClosed
      (Subtype.val ⁻¹' (e '' {p | 1 / 2 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < 1})ᶜ : Set ↥A))
    (γ : C(Circle, S)) (hγ : ∀ z, γ z = e (z, ⟨1 / 2, by norm_num, by norm_num⟩)) :
    ∃ f' : diffeoGroup o P, (QuotientGroup.mk f' : Mod o P) = QuotientGroup.mk f ∧
      (∀ x ∈ B, (f' : S ≃ₜ S) x = x) ∧
      ∀ (a : ↥A) (ha : (a : S) = γ 1) (hx : (f' : S ≃ₜ S) (γ 1) = γ 1)
        (p : FundamentalGroup ↥A a),
        mapOfEq ((f' : S ≃ₜ S) : C(S, S)) hx
            (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p) =
          (circleClass γ)⁻¹ * mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p *
            circleClass γ := by
  obtain ⟨f', hf'e, hf'o, hf'⟩ := exists_twist_rescale o he hsm hbij hP hfe hfo
    (α := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hr : ∀ p : Circle × Icc (0 : ℝ) 1,
      ((rescale (1 / 2) (1 / 2) p).2 : ℝ) = 1 / 2 + 1 / 2 * p.2 :=
    coe_rescale_snd (by norm_num) (by norm_num) (by norm_num)
  refine ⟨f', hf', fun x hx => ?_, fun a ha hxfix p => ?_⟩
  · by_cases hxr : x ∈ range (e ∘ rescale (1 / 2) (1 / 2))
    · obtain ⟨q, rfl⟩ := hxr
      have hq : (q.2 : ℝ) = 0 := by
        have := hB _ hx
        rw [hr] at this
        linarith [q.2.2.1]
      have htw : AnnulusTwist.twist 1 q = q := by
        rw [AnnulusTwist.twist_apply, hq, AnnulusTwist.profile_of_le (by norm_num)]
        simp
      show (f' : S ≃ₜ S) (e (rescale (1 / 2) (1 / 2) q)) = _
      rw [hf'e, htw]
      rfl
    · exact hf'o x hxr
  · let band : C(Circle × I, S) := ⟨e ∘ rescale (1 / 2) (1 / 2),
      hsm.continuous.comp (contMDiff_rescale (by norm_num) (by norm_num) (by norm_num)).continuous⟩
    let θ : C(ℝ, ℝ) := ⟨fun t => 2 * Real.pi * 1 * AnnulusTwist.profile t, by
      have := AnnulusTwist.contDiff_profile.continuous
      fun_prop⟩
    have himage : band '' {q | q.2 < 1} = e '' {p | 1 / 2 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hq' : (q.2 : ℝ) < 1 := hq
        exact ⟨_, ⟨by rw [hr]; linarith [q.2.2.1], by rw [hr]; linarith⟩, rfl⟩
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
        refine ⟨(q.1, ⟨2 * q.2 - 1, by linarith, by linarith⟩),
          (show 2 * (q.2 : ℝ) - 1 < 1 by linarith),
          congrArg e (Prod.ext rfl (Subtype.ext ?_))⟩
        rw [hr]
        ring
    refine (mapOfEq_subtype_eq_conj_of_collar γ band
      (he.comp (injective_rescale (by norm_num) (by norm_num) (by norm_num)))
      (fun q => hA (rescale (1 / 2) (1 / 2) q) (by rw [hr]; linarith [q.2.2.1])) ?_
      (by rw [himage]; exact hopen)
      ((f' : S ≃ₜ S) : C(S, S)) θ (fun z t => ?_) (fun x _ hx => hf'o x hx) ?_ (n := 1)
      (Or.inl rfl) ?_ ha hxfix p).trans ?_
    · intro z
      rw [hγ]
      refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
      rw [hr]
      simp
    · show (f' : S ≃ₜ S) (e (rescale (1 / 2) (1 / 2) (z, t))) = _
      rw [hf'e, AnnulusTwist.twist_apply]
      rfl
    · show 2 * Real.pi * 1 * AnnulusTwist.profile 0 = 0
      rw [AnnulusTwist.profile_of_le (by norm_num), mul_zero]
    · show 2 * Real.pi * 1 * AnnulusTwist.profile 1 = 2 * Real.pi * ((1 : ℤ) : ℝ)
      rw [AnnulusTwist.profile_of_ge (by norm_num)]
      norm_num
    · rw [zpow_neg_one, zpow_one]

/-- If `A` contains the lower half of the annulus `e` as a collar and `B` meets the annulus in
the upper half only, then the class of the twist of `e` has a representative which fixes `B`
pointwise, acts on the loops of `A` at the core as the conjugation by the core and acts trivially on
the loops of `A` based off the collar. -/
theorem exists_twist_rep_lower {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) J ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) J e p))
    (hP : Disjoint (range e) P) {f : diffeoGroup o P}
    (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range e → (f : S ≃ₜ S) x = x)
    {A B : Set S} (hA : ∀ p, (p.2 : ℝ) ≤ 1 / 2 → e p ∈ A)
    (hB : ∀ p, e p ∈ B → (1 / 2 : ℝ) ≤ (p.2 : ℝ))
    (hopen : IsClosed
      (Subtype.val ⁻¹' (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2})ᶜ : Set ↥A))
    (γ : C(Circle, S)) (hγ : ∀ z, γ z = e (z, ⟨1 / 2, by norm_num, by norm_num⟩)) :
    ∃ f' : diffeoGroup o P, (QuotientGroup.mk f' : Mod o P) = QuotientGroup.mk f ∧
      (∀ x ∈ B, (f' : S ≃ₜ S) x = x) ∧
      (∀ (a : ↥A) (ha : (a : S) = γ 1) (hx : (f' : S ≃ₜ S) (γ 1) = γ 1)
        (p : FundamentalGroup ↥A a),
        mapOfEq ((f' : S ≃ₜ S) : C(S, S)) hx
            (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p) =
          circleClass γ * mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p *
            (circleClass γ)⁻¹) ∧
      ∀ (a : ↥A) (x : S) (ha : (a : S) = x) (hx : (f' : S ≃ₜ S) x = x),
        x ∉ e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2} → ∀ p : FundamentalGroup ↥A a,
        mapOfEq ((f' : S ≃ₜ S) : C(S, S)) hx
            (mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p) =
          mapOfEq ⟨Subtype.val, continuous_subtype_val⟩ ha p := by
  obtain ⟨f', hf'e, hf'o, hf'⟩ := exists_twist_rescale o he hsm hbij hP hfe hfo
    (α := 0) (β := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have hr : ∀ p : Circle × Icc (0 : ℝ) 1, ((rescale 0 (1 / 2) p).2 : ℝ) = 0 + 1 / 2 * p.2 :=
    coe_rescale_snd le_rfl (by norm_num) (by norm_num)
  have hside : ∀ x ∈ B, (f' : S ≃ₜ S) x = x := fun x hx => by
    by_cases hxr : x ∈ range (e ∘ rescale 0 (1 / 2))
    · obtain ⟨q, rfl⟩ := hxr
      have hq : (q.2 : ℝ) = 1 := by
        have := hB _ hx
        rw [hr] at this
        linarith [q.2.2.2]
      have htw : AnnulusTwist.twist 1 q = q := by
        rw [AnnulusTwist.twist_apply, hq, AnnulusTwist.profile_of_ge (by norm_num)]
        simp
      show (f' : S ≃ₜ S) (e (rescale 0 (1 / 2) q)) = _
      rw [hf'e, htw]
      rfl
    · exact hf'o x hxr
  let band : C(Circle × I, S) := ⟨fun q => e (rescale 0 (1 / 2) (q.1, σ q.2)),
    (hsm.continuous.comp (contMDiff_rescale le_rfl (by norm_num) (by norm_num)).continuous).comp
      (by fun_prop : Continuous fun q : Circle × I => (q.1, σ q.2))⟩
  let θ : C(ℝ, ℝ) := ⟨fun t => 2 * Real.pi * AnnulusTwist.profile (1 - t) - 2 * Real.pi, by
    have := AnnulusTwist.contDiff_profile.continuous
    fun_prop⟩
  have himage : band '' {q | q.2 < 1} = e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 / 2} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : (q.2 : ℝ) < 1 := hq
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;>
        (rw [hr]; simp only [unitInterval.coe_symm_eq]; linarith [q.2.2.1])
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      refine ⟨(q.1, ⟨1 - 2 * q.2, by linarith, by linarith⟩),
        (show 1 - 2 * (q.2 : ℝ) < 1 by linarith),
        congrArg e (Prod.ext rfl (Subtype.ext ?_))⟩
      rw [hr]
      simp [unitInterval.coe_symm_eq]
  have hbi : Injective band :=
    (he.comp (injective_rescale le_rfl (by norm_num) (by norm_num))).comp fun q q' h =>
      Prod.ext (Prod.mk.inj h).1 (unitInterval.symm_bijective.injective (Prod.mk.inj h).2)
  have hbA : ∀ q, band q ∈ A := fun q =>
    hA (rescale 0 (1 / 2) (q.1, σ q.2)) (by rw [hr]; linarith [(σ q.2).2.2])
  have hcl : IsClosed (Subtype.val ⁻¹' (band '' {q | q.2 < 1})ᶜ : Set ↥A) := by
    rw [himage]; exact hopen
  have hfb : ∀ z (t : I), (f' : S ≃ₜ S) (band (z, t)) =
      band (z * Circle.exp (θ t), t) := fun z t => by
    show (f' : S ≃ₜ S) (e (rescale 0 (1 / 2) (z, σ t))) = _
    rw [hf'e, AnnulusTwist.twist_apply]
    simp only [band, θ, ContinuousMap.coe_mk, unitInterval.coe_symm_eq, Circle.exp_sub,
      Circle.exp_two_pi, div_one, mul_one]
  have hfo' : ∀ x ∈ A, x ∉ range band → (f' : S ≃ₜ S) x = x := fun x _ hx =>
    hf'o x fun ⟨q, hq⟩ => hx ⟨(q.1, σ q.2), by
      show e (rescale 0 (1 / 2) (q.1, σ (σ q.2))) = x
      rw [unitInterval.symm_symm]
      exact hq⟩
  have hθ1 : θ 1 = 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
    show 2 * Real.pi * AnnulusTwist.profile (1 - 1) - 2 * Real.pi = _
    rw [AnnulusTwist.profile_of_le (by norm_num)]
    simp
  refine ⟨f', hf', hside, fun a ha hxfix p => ?_, fun a x ha hxfix hoff p => ?_⟩
  · refine (mapOfEq_subtype_eq_conj_of_collar γ band hbi hbA ?_ hcl
      ((f' : S ≃ₜ S) : C(S, S)) θ hfb hfo' ?_ (n := -1) (Or.inr rfl) hθ1 ha hxfix p).trans ?_
    · intro z
      rw [hγ]
      refine congrArg e (Prod.ext rfl (Subtype.ext ?_))
      rw [hr]
      simp
    · show 2 * Real.pi * AnnulusTwist.profile (1 - 0) - 2 * Real.pi = 0
      rw [AnnulusTwist.profile_of_ge (by norm_num)]
      ring
    · simp
  · exact mapOfEq_subtype_eq_self_of_collar band hbi hbA hcl ((f' : S ≃ₜ S) : C(S, S)) θ hfb hfo'
      (by rw [hθ1, mul_comm]; exact Circle.exp_int_mul_two_pi _) ha hxfix
      (himage ▸ hoff) p

end Twist

end StableMappingClass
