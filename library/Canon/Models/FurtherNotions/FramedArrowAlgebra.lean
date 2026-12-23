import Canon.WFoam.ArrowAlgebra
import Mathlib.Algebra.DualNumber

/-!
# Arrow diagrams on vertical strands before the relation RI

The algebra `𝒜ʷ(↑ₙ)` of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*,
Section 3.1: arrow diagrams on `n` strands modulo TC and 4T alone. Its quotient by RI is the algebra
`𝒜ˢʷ(↑ₙ)` of `WFoamB.ArrowAlgebra`. The maps `u` and `ι` of Section 3.2 have their values here, and
`WFoamB.ArrowAlgebra.upper` and `WFoamB.ArrowAlgebra.wheelsOfTr` are these maps followed by the
quotient.

## Main definitions

* `FurtherNotions.FramedArrowAlgebra K n`: the algebra `𝒜ʷ(↑ₙ)`.
* `FurtherNotions.FramedArrowAlgebra.modRI`: the quotient map onto `𝒜ˢʷ(↑ₙ)`.
* `FurtherNotions.FramedArrowAlgebra.upper`: the map `u` into the completed algebra `𝒜ʷ(↑ₙ)`.
* `FurtherNotions.FramedArrowAlgebra.wheels`: the map `ι` into the completed algebra `𝒜ʷ(↑ₙ)`.

## Main results

* `FurtherNotions.FramedArrowAlgebra.modRI_eq_zero_iff`: the kernel is the ideal of the relations RI.
* `FurtherNotions.FramedArrowAlgebra.map_upper`: `u` modulo RI is `WFoamB.ArrowAlgebra.upper`.
* `FurtherNotions.FramedArrowAlgebra.map_wheels`: `ι` modulo RI is `WFoamB.ArrowAlgebra.wheelsOfTr`.
* `FurtherNotions.FramedArrowAlgebra.mk_riTerms_ne_zero`: without RI a short arrow differs from its
  reverse.
-/

open WFoamB

namespace FurtherNotions

variable (K : Type*) [Field K] {n : ℕ}

/-- The relations of `𝒜ʷ(↑ₙ)`: renumbering of the arrows, TC and 4T. -/
def framedRelations (n : ℕ) : Set (MonoidAlgebra K (StrandDiagram n)) :=
  {r | ∃ (D D' : StrandDiagram n) (σ : ℕ → ℕ), D'.1 = ArrowWord.rename σ D.1 ∧
      r = MonoidAlgebra.single D 1 - MonoidAlgebra.single D' 1} ∪
    {r | ∃ (D : StrandDiagram n) (a b : ℕ), a ∈ Finset.range D.degree ∧
      b ∈ Finset.range D.degree ∧ a ≠ b ∧
      (r = formalSum K (D.tcTerms a b) ∨ r = formalSum K (D.fourTTerms a b))}

/-- The relations RI. -/
def reversalRelations (n : ℕ) : Set (MonoidAlgebra K (StrandDiagram n)) :=
  {r | ∃ (D : StrandDiagram n) (a : ℕ), a ∈ Finset.range D.degree ∧
    r = formalSum K (D.riTerms a)}

/-- The relations of `𝒜ˢʷ(↑ₙ)` are those of `𝒜ʷ(↑ₙ)` and RI. -/
theorem arrowRelations_eq (n : ℕ) :
    arrowRelations K n = framedRelations K n ∪ reversalRelations K n :=
  rfl

noncomputable section

/-- The algebra `𝒜ʷ(↑ₙ)` of arrow diagrams on `n` strands modulo TC and 4T. -/
def FramedArrowAlgebra (n : ℕ) : Type _ :=
  MonoidAlgebra K (StrandDiagram n) ⧸ (TwoSidedIdeal.span (framedRelations K n)).asIdeal
deriving Ring, Algebra K

end

namespace FramedArrowAlgebra

/-- The quotient map from formal combinations of diagrams onto `𝒜ʷ(↑ₙ)`. -/
noncomputable def mk (n : ℕ) : MonoidAlgebra K (StrandDiagram n) →ₐ[K] FramedArrowAlgebra K n :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (framedRelations K n)).asIdeal

theorem mk_surjective (n : ℕ) : Function.Surjective (mk K n) :=
  Ideal.Quotient.mk_surjective

theorem mk_eq_zero {x : MonoidAlgebra K (StrandDiagram n)} :
    mk K n x = 0 ↔ x ∈ TwoSidedIdeal.span (framedRelations K n) :=
  Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal

/-- The class of an arrow diagram in `𝒜ʷ(↑ₙ)`. -/
noncomputable def of (D : StrandDiagram n) : FramedArrowAlgebra K n :=
  mk K n (MonoidAlgebra.single D 1)

/-- The part of degree `d` of `𝒜ʷ(↑ₙ)`. -/
noncomputable def degreePart (n d : ℕ) : Submodule K (FramedArrowAlgebra K n) :=
  Submodule.span K {x | ∃ D : StrandDiagram n, D.degree = d ∧ x = of K D}

instance (n : ℕ) : SetLike.GradedMonoid (degreePart K n) where
  one_mem := Submodule.subset_span ⟨1, StrandDiagram.degree_empty n, rfl⟩
  mul_mem := by
    intro i j x y hx hy
    have h : degreePart K n i * degreePart K n j ≤ degreePart K n (i + j) := by
      unfold degreePart
      rw [Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨D, hD, rfl⟩, _, ⟨E, hE, rfl⟩, rfl⟩
      refine ⟨D * E, by rw [← hD, ← hE]; exact StrandDiagram.degree_stack D E, ?_⟩
      unfold of
      simp only [← map_mul, MonoidAlgebra.single_mul_single, mul_one]
    exact h (Submodule.mul_mem_mul hx hy)

/-- The class of a diagram in the part of degree `d`, zero if it does not have `d` arrows. -/
noncomputable def homogeneous (d : ℕ) (D : StrandDiagram n) : degreePart K n d :=
  if h : D.degree = d then ⟨of K D, Submodule.subset_span ⟨D, h, rfl⟩⟩ else 0

/-- The quotient map from `𝒜ʷ(↑ₙ)` onto `𝒜ˢʷ(↑ₙ)`. -/
noncomputable def modRI (n : ℕ) : FramedArrowAlgebra K n →ₐ[K] ArrowAlgebra K n :=
  Ideal.Quotient.liftₐ _ (ArrowAlgebra.mk K n) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.mem_asIdeal.2
      (TwoSidedIdeal.span_mono Set.subset_union_left (TwoSidedIdeal.mem_asIdeal.1 hx)))

@[simp]
theorem modRI_mk (x : MonoidAlgebra K (StrandDiagram n)) :
    modRI K n (mk K n x) = ArrowAlgebra.mk K n x :=
  rfl

@[simp]
theorem modRI_of (D : StrandDiagram n) : modRI K n (of K D) = ArrowAlgebra.of K D :=
  rfl

theorem modRI_surjective (n : ℕ) : Function.Surjective (modRI K n) := fun y => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨mk K n x, rfl⟩

/-- **`𝒜ˢʷ(↑ₙ)` is `𝒜ʷ(↑ₙ)` modulo RI**: the kernel of the quotient map is the two-sided ideal
generated by the relations RI. -/
theorem modRI_eq_zero_iff {x : FramedArrowAlgebra K n} :
    modRI K n x = 0 ↔ x ∈ TwoSidedIdeal.span (mk K n '' reversalRelations K n) := by
  constructor
  · obtain ⟨y, rfl⟩ := mk_surjective K n x
    intro h
    have hy : y ∈ TwoSidedIdeal.span (arrowRelations K n) :=
      TwoSidedIdeal.mem_asIdeal.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have hle : TwoSidedIdeal.span (arrowRelations K n) ≤
        (TwoSidedIdeal.span (mk K n '' reversalRelations K n)).comap (mk K n) := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro r (hr | hr)
      · have h0 : mk K n r = 0 := (mk_eq_zero K).2 (TwoSidedIdeal.subset_span hr)
        refine (TwoSidedIdeal.mem_comap _).2 ?_
        rw [h0]
        exact TwoSidedIdeal.zero_mem _
      · exact (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span ⟨r, hr, rfl⟩)
    exact (TwoSidedIdeal.mem_comap _).1 (hle hy)
  · intro h
    have hle : TwoSidedIdeal.span (mk K n '' reversalRelations K n) ≤
        TwoSidedIdeal.ker (modRI K n) := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨r, hr, rfl⟩
      exact (TwoSidedIdeal.mem_ker _).2 (Ideal.Quotient.eq_zero_iff_mem.2
        (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span (Or.inr hr))))
    exact (TwoSidedIdeal.mem_ker _).1 (hle h)

theorem modRI_mem_degreePart {d : ℕ} {x : FramedArrowAlgebra K n} (hx : x ∈ degreePart K n d) :
    modRI K n x ∈ ArrowAlgebra.degreePart K n d := by
  have h : degreePart K n d ≤
      (ArrowAlgebra.degreePart K n d).comap (modRI K n).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  exact h hx

@[simp]
theorem modRI_homogeneous (d : ℕ) (D : StrandDiagram n) :
    modRI K n (homogeneous K d D) = ArrowAlgebra.homogeneous K d D := by
  unfold homogeneous ArrowAlgebra.homogeneous
  split_ifs
  · rfl
  · exact map_zero _

variable {K}

/-- The map `u : tder_n ⊕ a_n → 𝒫ʷ(↑ₙ) ⊂ 𝒜ʷ(↑ₙ)` of Section 3.2 of the source, into the completed
algebra: each tree of the derivation with its head above all its tails, and the short arrows with
the scalars as coefficients. -/
noncomputable def upper (D : KV.tder K n) (α : Fin n → K) : GradedCompletion (degreePart K n) :=
  GradedCompletion.mk _ fun d => ∑ j : Fin n, ∑ w : Fin d → Fin n,
    KV.Ass.coeff (List.ofFn w) ((D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j) •
      homogeneous K d (StrandDiagram.tree j (List.ofFn w))

/-- **The map `u` modulo RI**: `WFoamB.ArrowAlgebra.upper` is the map `u` of Section 3.2 of the
source followed by the quotient map from `𝒜ʷ(↑ₙ)` onto `𝒜ˢʷ(↑ₙ)`. -/
theorem map_upper (D : KV.tder K n) (α : Fin n → K) :
    GradedCompletion.map (modRI K n) (fun _ _ => modRI_mem_degreePart K) (upper D α) =
      ArrowAlgebra.upper D α := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map]
  unfold upper ArrowAlgebra.upper
  rw [GradedCompletion.component_mk, GradedCompletion.component_mk]
  simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum, map_smul,
    modRI_homogeneous]

/-! ### Without RI a short arrow differs from its reverse -/

variable (K) in
/-- The diagram without arrows goes to `1`, the diagram with one arrow whose tail and head follow
each other on strand `k`, from the bottom to the top, to `ε`, and every other diagram to `0`. -/
noncomputable def shortHom (k : Fin n) : StrandDiagram n →* DualNumber K where
  toFun D := if D.degree = 0 then 1
    else if D.degree = 1 ∧ D.1 k = [Sum.inl 0, Sum.inr 0] then DualNumber.eps else 0
  map_one' := if_pos (StrandDiagram.degree_empty n)
  map_mul' D E := by
    have h1 : ∀ F : StrandDiagram n, F.degree = 0 → F = 1 := fun F hF =>
      Subtype.ext (funext (StrandDiagram.degree_eq_zero_iff F |>.1 hF))
    have hDE : (D * E).degree = D.degree + E.degree := StrandDiagram.degree_stack D E
    by_cases hD : D.degree = 0
    · rw [if_pos hD, one_mul, h1 D hD, one_mul]
    by_cases hE : E.degree = 0
    · rw [if_pos hE, mul_one, h1 E hE, mul_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg hD, if_neg hE]
    split_ifs <;> simp

theorem lift_shortHom_single (k : Fin n) (D : StrandDiagram n) (c : K) :
    MonoidAlgebra.lift K (DualNumber K) (StrandDiagram n) (shortHom K k)
      (MonoidAlgebra.single D c) = c • shortHom K k D :=
  MonoidAlgebra.lift_single _ _ _

/-- The relations of `𝒜ʷ(↑ₙ)` do not change the value: TC and 4T need two arrows. -/
theorem lift_shortHom_eq_zero (k : Fin n) {r : MonoidAlgebra K (StrandDiagram n)}
    (hr : r ∈ framedRelations K n) :
    MonoidAlgebra.lift K (DualNumber K) (StrandDiagram n) (shortHom K k) r = 0 := by
  have h2 : ∀ D : StrandDiagram n, 2 ≤ D.degree → shortHom K k D = 0 := fun D hD => by
    change (if D.degree = 0 then (1 : DualNumber K) else _) = 0
    rw [if_neg (by omega), if_neg (by omega)]
  rcases hr with ⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, ha, hb, hab, hr⟩
  · rw [map_sub, lift_shortHom_single, lift_shortHom_single, one_smul, one_smul, sub_eq_zero]
    have hd : D'.degree = D.degree := by
      unfold StrandDiagram.degree
      rw [hσ, ArrowWord.degree_rename]
    by_cases h1 : D.degree = 1
    · have hz : ∀ F : StrandDiagram n, F.degree = 1 → ∀ i, ∀ e ∈ F.1 i, Sum.elim id id e = 0 :=
        fun F hF i e he => by
          have := ArrowWord.IsValid.lt F.2 he
          rw [show ArrowWord.degree F.1 = 1 from hF] at this
          omega
      have hDD : D = D' := by
        refine Subtype.ext (funext fun i => ?_)
        rw [hσ]
        conv_lhs => rw [← List.map_id (D.1 i)]
        refine List.map_congr_left fun e he => ?_
        have he' := hz D' (hd.trans h1) i (Sum.map σ σ e) (by
          rw [hσ]
          exact List.mem_map.2 ⟨e, he, rfl⟩)
        have he0 := hz D h1 i e he
        rcases e with a | a <;> simp_all
      rw [hDD]
    · change (if D.degree = 0 then (1 : DualNumber K) else _) =
        if D'.degree = 0 then (1 : DualNumber K) else _
      simp only [hd, h1, false_and, if_false]
  · rw [Finset.mem_range] at ha hb
    have hdeg : ∀ m m' : ℕ ⊕ ℕ, Sum.elim id id m < D.degree → Sum.elim id id m' < D.degree →
        m ≠ m' → ∀ below, shortHom K k (D.reattach m m' below) = 0 :=
      fun m m' hm hm' hne below => h2 _ (by
        rw [StrandDiagram.degree_reattach_eq D ((ArrowWord.IsValid.mem_ends D.2 _).2 hm)
          ((ArrowWord.IsValid.mem_ends D.2 _).2 hm') hne]
        omega)
    have htc := hdeg (Sum.inl a) (Sum.inl b) ha hb fun h => hab (Sum.inl.inj h)
    have hht := hdeg (Sum.inr a) (Sum.inl b) ha hb Sum.inr_ne_inl
    have hhh := hdeg (Sum.inr a) (Sum.inr b) ha hb fun h => hab (Sum.inr.inj h)
    rcases hr with rfl | rfl
    · simp [formalSum, StrandDiagram.tcTerms, htc]
    · simp [formalSum, StrandDiagram.fourTTerms, hht, hhh]

variable (K) in
/-- The map `shortHom` on the algebra `𝒜ʷ(↑ₙ)`: the coefficient of the short arrow on strand `k`. -/
noncomputable def shortMap (k : Fin n) : FramedArrowAlgebra K n →ₐ[K] DualNumber K :=
  Ideal.Quotient.liftₐ _ (MonoidAlgebra.lift K (DualNumber K) (StrandDiagram n) (shortHom K k))
    fun _ hx => (TwoSidedIdeal.mem_ker _).1 (TwoSidedIdeal.span_le.2
      (fun _ hr => (TwoSidedIdeal.mem_ker _).2 (lift_shortHom_eq_zero k hr))
      (TwoSidedIdeal.mem_asIdeal.1 hx))

theorem shortMap_of (k : Fin n) (D : StrandDiagram n) : shortMap K k (of K D) = shortHom K k D :=
  (lift_shortHom_single k D 1).trans (one_smul _ _)

/-- The two ends of an arrow on strand `k` form a diagram with one arrow. -/
theorem isValid_short (k : Fin n) {l : List (ℕ ⊕ ℕ)} (hl : l.Perm [Sum.inl 0, Sum.inr 0]) :
    ArrowWord.degree (fun i : Fin n => if i = k then l else []) = 1 ∧
      ArrowWord.IsValid fun i : Fin n => if i = k then l else [] := by
  have h : ∀ L : List (Fin n), L.Nodup →
      L.flatMap (fun i : Fin n => if i = k then l else []) = if k ∈ L then l else [] := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.nodup_cons] at hL
      rw [List.flatMap_cons, ih hL.2]
      by_cases ha : a = k
      · subst ha
        simp [hL.1]
      · simp [ha, Ne.symm ha]
  refine ArrowWord.isValid_of_perm (d := 1) ?_
  unfold ArrowWord.ends
  rw [h _ (List.nodup_finRange n), if_pos (List.mem_finRange k)]
  exact hl

theorem shortHom_up (j k : Fin n) :
    shortHom K j (StrandDiagram.ofWord fun i : Fin n =>
      if i = k then [Sum.inl 0, Sum.inr 0] else []) = if j = k then DualNumber.eps else 0 := by
  have h := isValid_short k (List.Perm.refl [Sum.inl 0, Sum.inr 0])
  change (if (StrandDiagram.ofWord _).degree = 0 then (1 : DualNumber K) else _) = _
  unfold StrandDiagram.degree
  rw [StrandDiagram.ofWord_val h.2, h.1]
  by_cases hj : j = k <;> simp [hj]

theorem shortHom_down (j k : Fin n) :
    shortHom K j (StrandDiagram.ofWord fun i : Fin n =>
      if i = k then [Sum.inr 0, Sum.inl 0] else []) = 0 := by
  have h := isValid_short k (List.Perm.swap (Sum.inl 0) (Sum.inr 0) [])
  change (if (StrandDiagram.ofWord _).degree = 0 then (1 : DualNumber K) else _) = _
  unfold StrandDiagram.degree
  rw [StrandDiagram.ofWord_val h.2, h.1]
  by_cases hj : j = k <;> simp [hj]

/-- **Without RI a short arrow differs from its reverse**: the relation RI does not hold in
`𝒜ʷ(↑ₙ)`, which is larger than `𝒜ˢʷ(↑ₙ)`. -/
theorem mk_riTerms_ne_zero (k : Fin n) :
    mk K n (formalSum K ((StrandDiagram.arrow k k).riTerms 0)) ≠ 0 := by
  intro h
  have h0 := congrArg (shortMap K k) h
  have hup := isValid_short k (List.Perm.refl [Sum.inl 0, Sum.inr 0])
  have ha : (StrandDiagram.arrow k k).1 =
      fun i : Fin n => if i = k then [Sum.inl 0, Sum.inr 0] else [] := by
    have e : (fun i : Fin n => (if i = k then [(Sum.inl 0 : ℕ ⊕ ℕ)] else []) ++
        if i = k then [Sum.inr 0] else []) =
          fun i : Fin n => if i = k then [Sum.inl 0, Sum.inr 0] else [] :=
      funext fun i => by split_ifs <;> rfl
    unfold StrandDiagram.arrow
    rw [e, StrandDiagram.ofWord_val hup.2]
  have hri : (StrandDiagram.arrow k k).riTerms 0 =
      [(1, StrandDiagram.ofWord fun i : Fin n => if i = k then [Sum.inr 0, Sum.inl 0] else []),
        (-1, StrandDiagram.ofWord fun i : Fin n =>
          if i = k then [Sum.inl 0, Sum.inr 0] else [])] := by
    unfold StrandDiagram.riTerms StrandDiagram.reattach
    rw [ha]
    congr 2
    · congr 1
      funext i
      by_cases hi : i = k <;> simp [hi]
    · congr 2
      funext i
      by_cases hi : i = k <;> simp [hi]
  change MonoidAlgebra.lift K (DualNumber K) (StrandDiagram n) (shortHom K k) _ = _ at h0
  rw [hri] at h0
  simp only [formalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    map_add, lift_shortHom_single, shortHom_up, shortHom_down, if_true, smul_zero, zero_add,
    map_zero] at h0
  have h3 := congrArg TrivSqZeroExt.snd h0
  simp at h3

/-! ### The wheels of the cyclic words -/

/-- The sum of the coefficients of the rotations of a word, on a series of cyclic words. -/
noncomputable def rotateCoeff {d : ℕ} (w : Fin d → Fin n) : KV.tr K (Fin n) →ₗ[K] K :=
  (KV.trKer K (Fin n)).liftQ (∑ r ∈ Finset.range d, KV.Ass.coeff ((List.ofFn w).rotate r))
    fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.sum_apply]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have h := KV.sum_coeff_rotate_eq_zero_of_mem_trKer hx (w := List.ofFn w) fun h => by
          have := congrArg List.length h
          simp only [List.length_ofFn, List.length_nil] at this
          omega
        rwa [List.length_ofFn] at h

theorem rotateCoeff_mk {d : ℕ} (w : Fin d → Fin n) (x : KV.Ass K (Fin n)) :
    rotateCoeff w (KV.tr.mk x) =
      ∑ r ∈ Finset.range d, KV.Ass.coeff ((List.ofFn w).rotate r) x :=
  LinearMap.sum_apply _ _ _

/-- The map `ι : tr_n → 𝒫ʷ(↑ₙ) ⊂ 𝒜ʷ(↑ₙ)` of Section 3.2 of the source, into the completed algebra:
the wheels of a series of cyclic words, each the mean of its expansions at its spokes. -/
noncomputable def wheels : KV.tr K (Fin n) →ₗ[K] GradedCompletion (degreePart K n) :=
  (GradedCompletion.equivPi (degreePart K n)).symm.toLinearMap ∘ₗ LinearMap.pi fun d =>
    ∑ w : Fin d → Fin n, ((d : K)⁻¹ • rotateCoeff w).smulRight
      ((StrandDiagram.wheelTerms (List.ofFn w)).map fun t =>
        (t.1 : K) • homogeneous K d t.2).sum

theorem component_wheels (b : KV.tr K (Fin n)) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (wheels b) =
      ∑ w : Fin d → Fin n, ((d : K)⁻¹ * rotateCoeff w b) •
        (((StrandDiagram.wheelTerms (List.ofFn w)).map fun t =>
          (t.1 : K) • homogeneous K d t.2).sum : FramedArrowAlgebra K n) := by
  change GradedCompletion.component (degreePart K n) d (GradedCompletion.mk _ _) = _
  rw [GradedCompletion.component_mk, LinearMap.pi_apply, LinearMap.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  rfl

/-- **The map `ι` modulo RI**: followed by the quotient map from `𝒜ʷ(↑ₙ)` onto `𝒜ˢʷ(↑ₙ)` it is the
sum of wheels of `WFoamB.ArrowAlgebra`. -/
theorem map_wheels [CharZero K] (b : KV.tr K (Fin n)) :
    GradedCompletion.map (modRI K n) (fun _ _ => modRI_mem_degreePart K) (wheels b) =
      ArrowAlgebra.wheelsOfTr b := by
  obtain ⟨x, rfl⟩ := KV.tr.mk_surjective b
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, component_wheels, map_sum]
  change _ = GradedCompletion.component (ArrowAlgebra.degreePart K n) d (GradedCompletion.mk _ _)
  rw [GradedCompletion.component_mk, LinearMap.pi_apply, LinearMap.sum_apply,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_smul, rotateCoeff_mk, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, Submodule.coe_smul]
  congr 1
  induction StrandDiagram.wheelTerms (List.ofFn w) with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul, modRI_homogeneous, ih]

end FramedArrowAlgebra

end FurtherNotions
