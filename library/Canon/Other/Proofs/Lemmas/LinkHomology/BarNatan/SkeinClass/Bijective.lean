import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SkeinClass.Pairing
import Canon.Other.Proofs.LinkHomology.BarNatan.SkeinClass

/-!
# The trace group is the skein module

The pairings with the crossingless tangles are triangular in the highest power of `q`, so they
separate skein elements; and every trace of an endomorphism is that of a multiple of the identity
of a crossingless tangle, as dotted discs factor through one.
-/

namespace Canon.BarNatan

open CategoryTheory LaurentPolynomial LinkHomology Cobordism

variable {b : ℕ} {k : Type*} [CommRing k]

/-- The number of closed curves formed by the arcs of two matchings. -/
def arcLoops (R Q : PlanarMatching 0 b) : ℕ :=
  Fintype.card {c : Finset (Fin b) //
    c ∈ Finset.univ.image (closureUnder (Smoothing.bare R).arc (Smoothing.bare Q).arc)}

theorem card_boundaryCurve (R : PlanarMatching 0 b) (S : Smoothing b) :
    Fintype.card (BoundaryCurve (Smoothing.bare R) S) =
      Fintype.card S.Circle + arcLoops R S.matching := by
  simp only [Fintype.card_sum, Fintype.card_fin, zero_add, arcLoops, Fintype.card_coe]
  rfl

/-- The closed curve through an end is that through the other end of its arc. -/
theorem closureUnder_arc (S T : Smoothing b) (i : Fin b) :
    closureUnder S.arc T.arc (S.arc i) = closureUnder S.arc T.arc i := by
  rw [← orbitSet_pair]
  exact (orbitSet_eq_iff).2 (.symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩))

theorem arcLoops_eq_card_image (R Q : PlanarMatching 0 b) :
    arcLoops R Q = ((Finset.univ.filter fun i => i < (Smoothing.bare R).arc i).image
      (closureUnder (Smoothing.bare R).arc (Smoothing.bare Q).arc)).card := by
  rw [arcLoops, Fintype.card_coe]
  refine congrArg Finset.card (Finset.ext fun c => ?_)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
  rcases lt_or_gt_of_ne ((Smoothing.bare R).arc_ne i) with h | h
  · exact ⟨(Smoothing.bare R).arc i, by rwa [Smoothing.arc_arc], (closureUnder_arc _ _ i).trans hi⟩
  · exact ⟨i, h, hi⟩

theorem arcLoops_le (R Q : PlanarMatching 0 b) : arcLoops R Q ≤ (Smoothing.bare R).numArcs := by
  rw [arcLoops_eq_card_image]
  exact Finset.card_image_le

/-- A matching is known from its arcs. -/
theorem eq_of_arc_eq {R Q : PlanarMatching 0 b}
    (h : ∀ i, (Smoothing.bare R).arc i = (Smoothing.bare Q).arc i) : R = Q := by
  refine PlanarMatching.ext (funext ?_)
  rintro (i | i)
  · exact i.elim0
  · rw [← Smoothing.inr_otherEnd, ← Smoothing.inr_otherEnd]
    exact congrArg Sum.inr (h i)

theorem arcLoops_self (R : PlanarMatching 0 b) : arcLoops R R = (Smoothing.bare R).numArcs := by
  rw [arcLoops_eq_card_image]
  refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  rcases mem_closureUnder_self_pair hij with h | h
  · exact h
  · rw [h, Smoothing.arc_arc] at hi
    rw [h] at *
    exact absurd hj hi.asymm

theorem eq_of_arcLoops_eq {R Q : PlanarMatching 0 b}
    (h : arcLoops R Q = (Smoothing.bare R).numArcs) : R = Q := by
  rw [arcLoops_eq_card_image, Smoothing.numArcs, Finset.card_image_iff] at h
  refine eq_of_arc_eq fun i => ?_
  set S := Smoothing.bare R
  set T := Smoothing.bare Q
  have hmin : ∀ i, min i (S.arc i) < S.arc (min i (S.arc i)) ∧
      closureUnder S.arc T.arc (min i (S.arc i)) = closureUnder S.arc T.arc i := fun i => by
    rcases lt_or_gt_of_ne (S.arc_ne i) with hi | hi
    · rw [min_eq_right hi.le]
      exact ⟨by rwa [S.arc_arc], closureUnder_arc S T i⟩
    · rw [min_eq_left hi.le]
      exact ⟨hi, rfl⟩
  have hTi : closureUnder S.arc T.arc (T.arc i) = closureUnder S.arc T.arc i := by
    rw [← orbitSet_pair]
    exact (orbitSet_eq_iff).2 (.symm _ _ (.rel _ _ ⟨T.arc, by simp, rfl⟩))
  have hkey := h (by simpa using (hmin i).1) (by simpa using (hmin (T.arc i)).1)
    ((hmin i).2.trans (hTi.symm.trans (hmin (T.arc i)).2.symm))
  rcases min_choice i (S.arc i) with hi | hi <;>
    rcases min_choice (T.arc i) (S.arc (T.arc i)) with hj | hj <;> rw [hi, hj] at hkey
  · exact absurd hkey.symm (T.arc_ne i)
  · exact (congrArg S.arc hkey).trans (S.arc_arc _)
  · exact hkey
  · exact absurd (S.arc.injective hkey).symm (T.arc_ne i)

/-- The coefficient of a product of a monomial. -/
theorem coeff_C_mul_T_mul (c : k) (m : ℤ) (g : k[T;T⁻¹]) (N : ℤ) :
    (C c * T m * g).coeff N = c * g.coeff (N - m) := by
  rw [← single_eq_C_mul_T]
  conv_lhs => rw [← add_sub_cancel m N]
  exact AddMonoidAlgebra.coeff_single_mul_add _ _ _ _

theorem coeff_pow_add (j : ℕ) :
    (∀ i : ℤ, (j : ℤ) < i → ((T 1 + T (-1) : k[T;T⁻¹]) ^ j).coeff i = 0) ∧
      ((T 1 + T (-1) : k[T;T⁻¹]) ^ j).coeff j = 1 := by
  induction j with
  | zero =>
    refine ⟨fun i hi => ?_, ?_⟩ <;> rw [pow_zero, ← map_one (C (R := k)), C_apply]
    · rw [if_neg]
      simp only [Nat.cast_zero] at hi
      omega
    · simp
  | succ j ih =>
    have h : ∀ i : ℤ, ((T 1 + T (-1) : k[T;T⁻¹]) ^ (j + 1)).coeff i =
        ((T 1 + T (-1) : k[T;T⁻¹]) ^ j).coeff (i - 1) +
          ((T 1 + T (-1) : k[T;T⁻¹]) ^ j).coeff (i - (-1)) := fun i => by
      have e : (T 1 + T (-1) : k[T;T⁻¹]) = C 1 * T 1 + C 1 * T (-1) := by simp
      conv_lhs => rw [pow_succ', e, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_C_mul_T_mul, coeff_C_mul_T_mul, one_mul, one_mul, ← e]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h, ih.1 _ (by push_cast at hi; omega), ih.1 _ (by push_cast at hi; omega), add_zero]
    · rw [h, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; omega, ih.2,
        ih.1 (((j + 1 : ℕ) : ℤ) - -1) (by push_cast; omega), add_zero]

variable (k) in
/-- The value of the pairing of two crossingless tangles. -/
noncomputable def loopPolynomial (R Q : PlanarMatching 0 b) : k[T;T⁻¹] :=
  T (-((Smoothing.bare R).numArcs : ℤ)) * (T 1 + T (-1)) ^ arcLoops R Q

theorem coeff_loopPolynomial (R Q : PlanarMatching 0 b) :
    (∀ i : ℤ, 0 < i → (loopPolynomial k R Q).coeff i = 0) ∧
      (loopPolynomial k R Q).coeff 0 = if R = Q then 1 else 0 := by
  have h : ∀ i, (loopPolynomial k R Q).coeff i =
      ((T 1 + T (-1) : k[T;T⁻¹]) ^ arcLoops R Q).coeff (i + (Smoothing.bare R).numArcs) := fun i => by
    rw [loopPolynomial, ← one_mul (T _), ← map_one (C (R := k)), coeff_C_mul_T_mul, one_mul,
      sub_neg_eq_add]
  have hle := arcLoops_le R Q
  refine ⟨fun i hi => by rw [h, (coeff_pow_add _).1 _ (by omega)], ?_⟩
  rw [h, zero_add]
  split_ifs with hRQ
  · subst hRQ
    rw [← arcLoops_self R, (coeff_pow_add _).2]
  · exact (coeff_pow_add _).1 _ (by exact_mod_cast lt_of_le_of_ne hle fun e => hRQ (eq_of_arcLoops_eq e))

theorem skeinClass_single (P : PlanarMatching b 0) (c : k) (m : ℤ) :
    skeinClass k b (Finsupp.single P (C c * T m)) =
      TraceGroup.universalTrace (matchingObject k P m) (c • 𝟙 (matchingObject k P m)) := by
  rw [← single_eq_C_mul_T, skeinClass]
  exact (Finsupp.liftAddHom_apply_single _ _ _).trans (Finsupp.liftAddHom_apply_single _ _ _)

/-- The pairings of a skein element. -/
theorem pairing_skeinClass (R : PlanarMatching 0 b) (u : PlanarMatching b 0 →₀ k[T;T⁻¹]) :
    pairing k R (skeinClass k b u) = u.sum fun P f => f * loopPolynomial k R P.reflect := by
  induction u using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index]
    exact (congrArg (pairing k R) (map_zero (skeinClass k b))).trans (map_zero _)
  | add u v hu hv =>
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _, ← hu, ← hv]
    exact (congrArg (pairing k R) (map_add (skeinClass k b) u v)).trans (map_add _ _ _)
  | single P f =>
    rw [Finsupp.sum_single_index (zero_mul _)]
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      rw [Finsupp.single_add, add_mul, ← hf, ← hg]
      exact (congrArg (pairing k R) (map_add (skeinClass k b) _ _)).trans (map_add _ _ _)
    | C_mul_T m c =>
      refine (congrArg (pairing k R) (skeinClass_single P c m)).trans ?_
      rw [pairing_smul_id, card_boundaryCurve,
        show Fintype.card (matchingObject k P m).toDottedCob.smoothing.Circle = 0 from
          Fintype.card_fin 0, zero_add]
      simp only [matchingObject, loopPolynomial, sub_eq_add_neg, T_add, mul_assoc]

/-- The pairings separate skein elements. -/
theorem eq_zero_of_pairing_skeinClass
    {u : TLCat.of (T 1 + T (-1) : k[T;T⁻¹]) b ⟶ TLCat.of (T 1 + T (-1)) 0}
    (hu : ∀ R, pairing k R (skeinClass k b u) = 0) : u = 0 := by
  by_contra hne
  let u' : PlanarMatching b 0 →₀ k[T;T⁻¹] := u
  have hs : (u'.support.biUnion fun P => (u' P).coeff.support).Nonempty := by
    obtain ⟨P, hP⟩ := Finsupp.ne_iff.1 (show u' ≠ 0 from hne)
    obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 (fun e => hP (AddMonoidAlgebra.ext (x := u' P) (y := 0) e))
    exact ⟨m, Finset.mem_biUnion.2 ⟨P, Finsupp.mem_support_iff.2 hP,
      Finsupp.mem_support_iff.2 hm⟩⟩
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image _ id hs
  obtain ⟨P, hP, hPN⟩ := Finset.mem_biUnion.1 hN
  have hbound : ∀ Q i, N < i → (u' Q).coeff i = 0 := fun Q i hi => by
    by_contra h
    exact hi.not_ge (hmax i (Finset.mem_biUnion.2 ⟨Q,
      Finsupp.mem_support_iff.2 fun e => h (by rw [e]; rfl), Finsupp.mem_support_iff.2 h⟩))
  have htop : ∀ f g : k[T;T⁻¹], (∀ i, N < i → f.coeff i = 0) → (∀ i, 0 < i → g.coeff i = 0) →
      (f * g).coeff N = f.coeff N * g.coeff 0 := by
    intro f g hf hg
    have key : ∀ f : k[T;T⁻¹], (f * g).coeff N = f.coeff.sum fun i a => a * g.coeff (N - i) := by
      intro f
      induction f using LaurentPolynomial.induction_on' with
      | add p q hp hq =>
        rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add,
          Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
      | C_mul_T m c =>
        rw [coeff_C_mul_T_mul, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.sum_single_index (zero_mul _)]
    rw [key, Finsupp.sum, Finset.sum_eq_single N (fun i hi hiN => ?_) fun h => ?_, sub_self]
    · have : i < N := lt_of_le_of_ne (not_lt.1 fun h => Finsupp.mem_support_iff.1 hi (hf i h)) hiN
      rw [hg (N - i) (by omega), mul_zero]
    · rw [Finsupp.notMem_support_iff.1 h, zero_mul]
  have h0 : (u'.sum fun Q f => f * loopPolynomial k P.reflect Q.reflect).coeff N = 0 := by
    rw [← pairing_skeinClass, hu]
    rfl
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single P] at h0
  · rw [htop _ _ (hbound P) (coeff_loopPolynomial _ _).1, (coeff_loopPolynomial _ _).2,
      if_pos rfl, mul_one] at h0
    exact Finsupp.mem_support_iff.1 hPN h0
  · intro Q _ hQ
    rw [htop _ _ (hbound Q) (coeff_loopPolynomial _ _).1, (coeff_loopPolynomial _ _).2, if_neg,
      mul_zero]
    exact fun e => hQ (by rw [← Q.reflect_reflect, ← e, P.reflect_reflect])
  · exact fun h => absurd hP h

/-- The comparison with the trace group is injective. -/
theorem skeinClass_injective : Function.Injective (skeinClass k b) :=
  (injective_iff_map_eq_zero _).2 fun u hu =>
    eq_zero_of_pairing_skeinClass fun R => by rw [hu, map_zero]

/-- The endomorphisms of degree zero of a crossingless tangle are the multiples of its
identity. -/
theorem exists_smul_id_of_bare (M : PlanarMatching 0 b) (m : ℤ)
    (f : (⟨⟨Smoothing.bare M⟩, m⟩ : GradedDottedCob k b) ⟶ ⟨⟨Smoothing.bare M⟩, m⟩) :
    ∃ c : k, f = c • 𝟙 _ := by
  let X : DottedCob k b := ⟨Smoothing.bare M⟩
  let B := curveBasis k X X
  have hcard : Fintype.card (BoundaryCurve X.smoothing X.smoothing) = X.smoothing.numArcs := by
    rw [card_boundaryCurve, arcLoops_self]
    simp [X]
  have hx : ∀ x : BoundaryCurve X.smoothing X.smoothing → KhovanovLabel,
      -∑ c, (x c).degree - (X.smoothing.numArcs : ℤ) = 0 → x = fun _ => .x := by
    intro x hx
    have hsum : ∑ c, ((x c).degree + 1) = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one, hcard]
      linarith
    funext c
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => by
      rcases x c <;> simp [KhovanovLabel.degree]).1 hsum c (Finset.mem_univ c)
    rcases h : x c
    · simp [h, KhovanovLabel.degree] at hc
    · rfl
  obtain ⟨x₁, hx₁⟩ := exists_eq_labelledCurveDiscs (f := Cobordism.id X.smoothing) fun p hp =>
    ⟨(isDiscs_id p hp).1, by rw [(isDiscs_id p hp).2]; omega⟩
  have hid : B x₁ = 𝟙 X := by
    rw [curveBasis_apply, ← hx₁]
    rfl
  have hx₁' : x₁ = fun _ => .x := hx x₁ (by rw [← degree_labelledCurveDiscs, ← hx₁, degree_id])
  refine ⟨B.repr f.1 x₁, Subtype.ext ?_⟩
  conv_lhs => rw [← B.sum_repr f.1, Finset.sum_eq_single x₁
    (fun y _ hy => by
      rw [curveBasis_repr_eq_zero f.2 (fun h => hy ((hx y (h.trans (sub_self m))).trans hx₁'.symm)),
        zero_smul])
    (fun h => absurd (Finset.mem_univ _) h), hid]
  rfl

/-- Every class in the trace group comes from the skein module. -/
theorem skeinClass_surjective : Function.Surjective (skeinClass k b) := by
  classical
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  suffices h : ∀ z, z ∈ (skeinClass k b).range from fun z _ => h z
  intro z
  induction z using QuotientAddGroup.induction_on with | H v => ?_
  induction v using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of X f =>
    show TraceGroup.universalTrace X f ∈ _
    set S := X.toDottedCob.smoothing
    set B := curveBasis k X.toDottedCob X.toDottedCob
    set deg : (BoundaryCurve S S → KhovanovLabel) → ℤ :=
      fun x => -∑ c, (x c).degree - S.numArcs
    let e : (BoundaryCurve S S → KhovanovLabel) → (X ⟶ X) := fun x =>
      if h : deg x = X.shift - X.shift then ⟨B x, h ▸ curveBasis_mem_homogeneous _ _ x⟩ else 0
    have hf : f = ∑ x, B.repr f.1 x • e x := by
      refine (GradedDottedCob.forget k b).map_injective ?_
      rw [Functor.map_sum]
      refine (B.sum_repr f.1).symm.trans (Finset.sum_congr rfl fun x _ => ?_)
      by_cases h : deg x = X.shift - X.shift
      · rw [show e x = ⟨B x, h ▸ curveBasis_mem_homogeneous _ _ x⟩ from dif_pos h]
        rfl
      · rw [curveBasis_repr_eq_zero f.2 h, zero_smul, zero_smul]
        rfl
    rw [hf, map_sum]
    refine sum_mem fun x _ => ?_
    by_cases h : deg x = X.shift - X.shift
    swap
    · rw [show e x = 0 from dif_neg h, smul_zero, map_zero]
      exact zero_mem _
    rw [show e x = ⟨B x, h ▸ curveBasis_mem_homogeneous _ _ x⟩ from dif_pos h]
    let fa : Cobordism S (Smoothing.bare S.matching) :=
      curveDiscs (Sum.elim (fun s => labelDots x (.inl s)) fun _ => 0)
    let fb : Cobordism (Smoothing.bare S.matching) S :=
      curveDiscs (Sum.elim Fin.elim0 fun c => labelDots x (.inr c))
    have hcomp : fa.comp fb = labelledCurveDiscs x := curveDiscs_eq_comp (labelDots x)
    have hdeg : fa.degree + fb.degree = 0 := by
      rw [← Cobordism.degree_comp, hcomp, degree_labelledCurveDiscs]
      exact h.trans (sub_self _)
    let Y : GradedDottedCob k b := ⟨⟨Smoothing.bare S.matching⟩, X.shift - fa.degree⟩
    let fA : X ⟶ Y := ⟨DottedCob.ofCobordism fa, by
      rw [show X.shift - Y.shift = fa.degree from sub_sub_cancel _ _]
      exact DottedCob.ofCobordism_mem_homogeneous fa⟩
    let fB : Y ⟶ X := ⟨DottedCob.ofCobordism fb, by
      rw [show Y.shift - X.shift = fb.degree by show X.shift - fa.degree - X.shift = _; omega]
      exact DottedCob.ofCobordism_mem_homogeneous fb⟩
    have he : (⟨B x, h ▸ curveBasis_mem_homogeneous _ _ x⟩ : X ⟶ X) = fA ≫ fB := by
      refine Subtype.ext ?_
      show B x = localComp (localClass _ fa) (localClass _ fb)
      rw [localComp_localClass, hcomp]
      exact curveBasis_apply _ _ x
    rw [he, ← Linear.smul_comp, TraceGroup.trace_comp_comm]
    obtain ⟨c, hc⟩ := exists_smul_id_of_bare S.matching _ (fB ≫ (B.repr f.1 x • fA))
    rw [hc]
    refine ⟨Finsupp.single S.matching.reflect (C c * T (X.shift - fa.degree)),
      (skeinClass_single _ _ _).trans ?_⟩
    rw [show matchingObject k S.matching.reflect (X.shift - fa.degree) = Y by
      simp only [matchingObject, PlanarMatching.reflect_reflect]; rfl]
  | add v w hv hw => exact add_mem hv hw

/-- The pairings separate the classes of the trace group. -/
theorem eq_of_pairing_eq {z w : TraceGroup (GradedDottedCob k b)}
    (h : ∀ R, pairing k R z = pairing k R w) : z = w := by
  obtain ⟨u, hu⟩ := skeinClass_surjective (z - w)
  rw [eq_zero_of_pairing_skeinClass (u := u) (fun R => by rw [hu, map_sub, h, sub_self]),
    map_zero] at hu
  exact sub_eq_zero.1 hu.symm

/-- The comparison of the skein module with the trace group is bijective. -/
theorem skeinClass_bijective : Function.Bijective (skeinClass k b) :=
  ⟨skeinClass_injective, skeinClass_surjective⟩

end Canon.BarNatan
