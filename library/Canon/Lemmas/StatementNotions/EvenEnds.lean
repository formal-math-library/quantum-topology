/-
Kirby tangles in the unit box whose ends are evenly spaced.
-/
import Canon.Lemmas.StatementNotions.KirbyEnds
import Canon.Lemmas.Tangle.Coloured.Colouring
import Canon.Lemmas.Tangle.ExistsMarking
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.ProductClass

/-!
# Evenly spaced ends

A rescaling and a horizontal shear carry any box to the unit box and move the ends of a Kirby
tangle along the two lines to evenly spaced points.

## Main results

* `StatementNotions.AreSpanningDisks.map`: the image of spanning disks under a diffeomorphism.
* `StatementNotions.KirbyTangle.exists_evenEnds`.
-/

open Function Metric Set TangleB
open scoped ContDiff

namespace StatementNotions

variable {a c m : ℕ} {T T' : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}

/-- A diffeomorphism that carries a tangle to a tangle, and the open box of the first into that of
the second, carries spanning disks to spanning disks. -/
theorem AreSpanningDisks.map (h : AreSpanningDisks T Δ) {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hinj : Injective Φ) (hd : ∀ p, Injective (fderiv ℝ Φ p))
    (hbox : MapsTo Φ (openBox T.width T.height) (openBox T'.width T'.height))
    (harc : ∀ i, T'.arc i = Φ ∘ T.arc i) (hcircle : ∀ j, T'.circle j = Φ ∘ T.circle j) :
    AreSpanningDisks T' fun i => Φ ∘ Δ i := by
  have hΦ' := fun p => (hΦ.differentiable (by simp) p).hasFDerivAt
  have hΔ : ∀ i w u, fderiv ℝ (Φ ∘ Δ i) w u = fderiv ℝ Φ (Δ i w) (fderiv ℝ (Δ i) w u) :=
    fun i w u => congrArg (· u)
      ((hΦ' _).comp w ((h.1 i).differentiable (by simp) w).hasFDerivAt).fderiv
  have hγ : ∀ {γ : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ → ∀ t,
      deriv (Φ ∘ γ) t = fderiv ℝ Φ (γ t) (deriv γ t) := fun hγ t =>
    ((hΦ' _).comp_hasDerivAt t (hγ.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨fun i => hΦ.comp (h.1 i), fun i j w hw w' hw' e => h.2.1 i j w hw w' hw' (hinj e),
    fun i w hw => ⟨fun u u' e => ?_, hbox (h.2.2.1 i w hw).2⟩, fun i w hw v hv => ?_⟩
  · rw [hΔ, hΔ] at e
    exact (h.2.2.1 i w hw).1 (hd _ e)
  · obtain ⟨v', hv', rfl⟩ : ∃ v', (Δ i w, v') ∈ T.orientedCarrier ∧ v = fderiv ℝ Φ (Δ i w) v' := by
      rcases hv with ⟨j, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩
      · rw [harc, hγ (T.arc_contDiff j), ← map_smul, Prod.mk.injEq] at e
        have e' := hinj e.1
        exact ⟨_, Or.inl ⟨j, t, ht, k, hk, Prod.ext e' rfl⟩, e' ▸ e.2⟩
      · rw [hcircle, hγ (T.circle_contDiff j), ← map_smul, Prod.mk.injEq] at e
        have e' := hinj e.1
        exact ⟨_, Or.inr ⟨j, t, k, hk, Prod.ext e' rfl⟩, e' ▸ e.2⟩
    refine ⟨(h.2.2.2 i w hw v' hv').1, ?_⟩
    rintro ⟨u, e⟩
    rw [hΔ] at e
    exact (h.2.2.2 i w hw v' hv').2 ⟨u, hd _ e⟩

/-- The ends on one line of a box of width `1` can be moved to evenly spaced points. -/
theorem exists_isIncrDiffeo_even (T : TangleB a c) (hw : T.width = 1) (top : Bool) :
    ∃ (χ : ℝ → ℝ) (n : ℕ) (e : Fin n ≃ {e : Fin a × Bool // T.IsTopEnd e ↔ top = true}),
      IsIncrDiffeo χ ∧ χ 0 = 0 ∧ χ 1 = 1 ∧
        ∀ i, χ (T.endPoint (e i)).1 = ((i : ℕ) + 1 : ℝ) / (n + 1) := by
  have hinj : Injective fun e : {e : Fin a × Bool // T.IsTopEnd e ↔ top = true} =>
      (T.endPoint e).1 := fun e e' h => Subtype.ext (T.endPoint_injective
    ((T.endPoint_eq_of_face e.2).trans ((congrArg (fun x => (x, 0, if top = true then T.height
      else 0)) h).trans (T.endPoint_eq_of_face e'.2).symm)))
  obtain ⟨n, hn⟩ : ∃ n, Nat.card {e : Fin a × Bool // T.IsTopEnd e ↔ top = true} = n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_equiv_strictMono _ hinj hn
  have hlist : ∀ {y : Fin n → ℝ}, StrictMono y → (∀ i, 0 < y i ∧ y i < 1) →
      ((0 : ℝ) :: (List.ofFn y ++ [1])).Pairwise (· < ·) := fun hy h01 => by
    simp only [List.pairwise_cons, List.pairwise_append, List.pairwise_ofFn, List.mem_append,
      List.mem_ofFn, List.mem_singleton]
    refine ⟨?_, fun i j hij => hy hij, by simp, ?_⟩
    · rintro _ (⟨i, rfl⟩ | rfl)
      exacts [(h01 i).1, one_pos]
    · rintro _ ⟨i, rfl⟩ _ rfl
      exact (h01 i).2
  obtain ⟨χ, h1, h2, h3⟩ := exists_isIncrDiffeo_map_eq
    (List.ofFn (fun i => (T.endPoint (e i)).1) ++ [1])
    (List.ofFn (fun i : Fin n => ((i : ℕ) + 1 : ℝ) / (n + 1)) ++ [1]) 0 (by simp)
    (hlist he fun i => hw ▸ ⟨(T.endPoint_mem_endLines _).1, (T.endPoint_mem_endLines _).2.1⟩)
    (hlist (fun i j h => by
      have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
      gcongr) fun i => ⟨by positivity, (div_lt_one (by positivity)).2 (by
        have : ((i : ℕ) : ℝ) < n := Nat.cast_lt.2 i.isLt
        linarith)⟩)
  rw [List.map_append] at h3
  obtain ⟨h3, h4⟩ := List.append_inj h3 (by simp)
  rw [List.map_ofFn, List.ofFn_inj] at h3
  exact ⟨χ, n, e, h1, h2 0 le_rfl, by simpa using h4, fun i => congrFun h3 i⟩

/-- The set `E_k` of `k` points which are uniformly distributed along the open unit interval. -/
noncomputable def evenPoints (k : ℕ) : Finset ℝ :=
  Finset.univ.image fun i : Fin k => ((i : ℕ) + 1 : ℝ) / (k + 1)

/-- The ends on one face, listed by an enumeration of the end points on it. -/
theorem endSet_eq_image {n : ℕ} (T : TangleB a c) {top : Bool}
    (e : Fin n ≃ {e : Fin a × Bool // T.IsTopEnd e ↔ top = true}) :
    endSet T top = Finset.univ.image fun i => (T.endPoint (e i)).1 := by
  classical
  ext x
  simp only [endSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨e.symm ⟨p, hp⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e i, (e i).2, rfl⟩

theorem card_endSet_of_equiv {n : ℕ} (T : TangleB a c) {top : Bool}
    (e : Fin n ≃ {e : Fin a × Bool // T.IsTopEnd e ↔ top = true}) : (endSet T top).card = n := by
  rw [endSet_eq_image T e, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  by_contra hij
  exact T.fst_endPoint_ne (fun h => hij (e.injective (Subtype.ext h)))
    ((e i).2.trans (e j).2.symm) h

/-- **Kirby tangles in the unit box**: a diffeomorphism of space that carries box to box takes
every Kirby tangle from `k` points to `l` points to one from `E_k` to `E_l` in the box of width and
height `1`.  It rescales the heights, keeps the depths, and stretches each horizontal line. -/
theorem KirbyTangle.exists_evenEnds (K : KirbyTangle a c m) :
    ∃ (K' : KirbyTangle a c m) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      K'.width = 1 ∧ K'.height = 1 ∧ K'.source = evenPoints K.source.card ∧
      K'.target = evenPoints K.target.card ∧
      ContDiff ℝ ∞ Φ ∧ Bijective Φ ∧ (∀ p, Injective (fderiv ℝ Φ p)) ∧
      (∃ f : ℝ → ℝ → ℝ, (∀ z, StrictMono (f z)) ∧
        ∀ p, Φ p = (f p.2.2 p.1, p.2.1, p.2.2 / K.height)) ∧
      Φ '' openBox K.width K.height = openBox 1 1 ∧
      (∀ i t, K'.arc i t = Φ (K.arc i t)) ∧ (∀ j t, K'.circle j t = Φ (K.circle j t)) ∧
      ∀ i w, K'.disk i w = Φ (K.disk i w) := by
  have hw0 := K.width_pos
  have hh0 := K.height_pos
  have hf : ∀ {r : ℝ}, 0 < r → IsIncrDiffeo fun x => r⁻¹ * x := fun {r} hr => by
    refine ⟨contDiff_const.mul contDiff_id, fun t => ?_, fun y => ⟨r * y, by field_simp⟩⟩
    simpa using hr
  -- the tangle in the unit box
  let T := K.toFramedTangleB.rescale _ _ (hf hw0) (hf hh0) (mul_zero _) (mul_zero _)
  have hw : T.width = 1 := inv_mul_cancel₀ hw0.ne'
  have hh : T.height = 1 := inv_mul_cancel₀ hh0.ne'
  obtain ⟨χb, k, eb, hb1, hb2, hb3, hb4⟩ := exists_isIncrDiffeo_even T.toTangleB hw false
  obtain ⟨χt, l, et, ht1, ht2, ht3, ht4⟩ := exists_isIncrDiffeo_even T.toTangleB hw true
  let χ : ℝ × ℝ → ℝ := fun p =>
    (1 - Real.smoothTransition p.2) * χb p.1 + Real.smoothTransition p.2 * χt p.1
  have hχ : IsXShear χ T.width := hw ▸
    isXShear_lerp hb1 ht1 hb2 hb3 ht2 ht3 Real.smoothTransition.contDiff
      fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- the diffeomorphism
  let S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (K.width⁻¹ * p.1, p.2.1, K.height⁻¹ * p.2.2)
  have hS : Bijective S := by
    refine ⟨fun p q e => ?_, fun q => ⟨(K.width * q.1, q.2.1, K.height * q.2.2), ?_⟩⟩
    · simpa [S, Prod.ext_iff, hw0.ne', hh0.ne'] using e
    · simp [S, hw0.ne', hh0.ne']
  have hχb : Bijective (xShearMap χ) := ⟨hχ.xShearMap_injective, fun q => by
    obtain ⟨x, hx⟩ := (hχ.isIncrDiffeo q.2.2).surjective q.1
    exact ⟨(x, q.2), Prod.ext hx rfl⟩⟩
  have hΦ : ContDiff ℝ ∞ (xShearMap χ ∘ S) := contDiff_xShearMap hχ.contDiff (by fun_prop)
  have hd : ∀ p, Injective (fderiv ℝ (xShearMap χ ∘ S) p) := fun p => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h2 : HasDerivAt (fun t : ℝ => S (p + t • v)) (S v) 0 :=
      (HasDerivAt.const_mul _ h1.fst).prodMk
        (h1.snd.fst.prodMk (HasDerivAt.const_mul _ h1.snd.snd))
    have h3 := ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h1).unique
      (hasDerivAt_xShearMap hχ.contDiff h2)
    rw [zero_smul, add_zero, hv] at h3
    exact hS.1 ((hχ.xShearVec_eq_zero h3.symm).trans (by ext <;> simp [S]))
  have hbox : ∀ p, (xShearMap χ ∘ S) p ∈ openBox 1 1 ↔ p ∈ openBox K.width K.height := fun p => by
    have hx : ∀ {x x'}, χ (x, (S p).2.2) < χ (x', (S p).2.2) ↔ x < x' :=
      (hχ.isIncrDiffeo (S p).2.2).strictMono.lt_iff_lt
    have h0 := hx (x := 0) (x' := (S p).1)
    have h1 := hx (x := (S p).1) (x' := T.width)
    rw [hχ.apply_zero] at h0
    rw [hχ.apply_width, hw] at h1
    have h0' : 0 < (S p).1 ↔ 0 < p.1 := by simp [S, hw0]
    have h1' : (S p).1 < 1 ↔ p.1 < K.width := by simp [S, inv_mul_lt_iff₀ hw0]
    have h2 : 0 < (S p).2.2 ↔ 0 < p.2.2 := by simp [S, hh0]
    have h3 : (S p).2.2 < 1 ↔ p.2.2 < K.height := by simp [S, inv_mul_lt_iff₀ hh0]
    exact and_congr (h0.trans h0') (and_congr (h1.trans h1') (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr h2 h3))))
  -- the ends
  have hT : ∀ e, T.IsTopEnd e ↔ K.IsTopEnd e := fun e =>
    (mul_right_injective₀ (inv_ne_zero hh0.ne')).eq_iff
  have hk : K.source.card = k := by
    rw [K.source_eq]
    exact card_endSet_of_equiv _ (eb.trans (Equiv.subtypeEquivRight fun e => by rw [hT]))
  have hl : K.target.card = l := by
    rw [K.target_eq]
    exact card_endSet_of_equiv _ (et.trans (Equiv.subtypeEquivRight fun e => by rw [hT]))
  have hb5 : endSet (T.xShear χ hχ).toTangleB false = evenPoints k := by
    refine (endSet_eq_image (T.xShear χ hχ).toTangleB (top := false) eb).trans ?_
    refine congrArg (Finset.univ.image ·) (funext fun i => ?_)
    change (xShearMap χ (T.endPoint (eb i))).1 = _
    rw [T.endPoint_eq_of_face (eb i).2]
    simp [xShearMap, χ, hb4]
  have ht5 : endSet (T.xShear χ hχ).toTangleB true = evenPoints l := by
    refine (endSet_eq_image (T.xShear χ hχ).toTangleB (top := true) et).trans ?_
    refine congrArg (Finset.univ.image ·) (funext fun i => ?_)
    change (xShearMap χ (T.endPoint (et i))).1 = _
    rw [T.endPoint_eq_of_face (et i).2]
    simp [xShearMap, χ, ht4, hh]
  refine ⟨.ofDisks (T.xShear χ hχ) (fun i => (xShearMap χ ∘ S) ∘ K.disk i) ?_
    (K.areSpanningDisks.map hΦ (hχb.comp hS).1 hd ?_ (fun _ => rfl) fun _ => rfl), xShearMap χ ∘ S,
    hw, hh, hk ▸ hb5, hl ▸ ht5, hΦ, hχb.comp hS, hd,
    ⟨fun z x => χ (K.width⁻¹ * x, K.height⁻¹ * z), fun z => ?_, fun p => ?_⟩, ?_, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩
  · refine ⟨fun i t ht => ?_, fun j t => ?_⟩
    · simp [FramedTangleB.xShear, T, FramedTangleB.rescale, K.isBlackboard.1 i t ht,
        xShearVec_zero_neg_one_zero]
    · simp [FramedTangleB.xShear, T, FramedTangleB.rescale, K.isBlackboard.2 j t,
        xShearVec_zero_neg_one_zero]
  · exact fun p hp => by
      change _ ∈ openBox T.width T.height
      rw [hw, hh]
      exact (hbox p).2 hp
  · exact (hχ.isIncrDiffeo _).strictMono.comp (hf hw0).strictMono
  · exact Prod.ext rfl (Prod.ext rfl (inv_mul_eq_div _ _))
  · ext q
    obtain ⟨p, rfl⟩ := (hχb.comp hS).2 q
    rw [(hχb.comp hS).1.mem_set_image, hbox]

end StatementNotions
