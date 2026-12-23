/-
The excess of group-like series of chord diagrams from their chords in degree one.
-/
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.GroupLikeExcess
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle

/-!
# The term of degree one and the excess

In degree one a diagram either has no leg at a strand `s`, or as many vertices as legs, or it is
a chord with a foot at `s`.  So an element of degree one without such chords has excess zero over
`s`, and with it a group-like series of chord diagrams.  Factors without end points at `s` do not
change these chords, so they are read on the closed value of a product with such factors.

## Main definitions

* `SkeinStructure.NullType.strandSeries k S`: series of chord diagrams as series of diagrams.

## Main results

* `SkeinStructure.NullType.mem_eulerSpan_of_chordCount`: degree one on strands.
* `SkeinStructure.NullType.component_strandSeries_mem_eulerSpan_of_value`: from the closed value.
* `SkeinStructure.NullType.component_strandSeries_sub_mem_eulerSpan_one`: two factors without
  end points at `s` and with one term of degree one.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.SmallDiagram StrandChord
  LoopExpansion
open GradedCompletion (component)

variable {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S] [DecidableEq S] {s : S}

omit [CharZero k] in
/-- With free legs, an element of degree one without chords at `s` has excess zero over it. -/
theorem mem_eulerSpan_of_chordCount_asterisk
    {x : TangleSpace k fun _ : S => SiteKind.asterisk} (hx : x ∈ degreePart k _ 1)
    (h : ∀ b, chordCount k _ s b x = 0) : x ∈ eulerSpan k _ {s} 0 := by
  classical
  let φ : (TangleSpace k fun _ : S => SiteKind.asterisk) →ₗ[k]
      TangleSpace k fun _ : S => SiteKind.asterisk :=
    LinearMap.id - ∑ b, (chordCount k (fun _ : S => SiteKind.asterisk) s b).smulRight
      (of k (fun _ : S => SiteKind.asterisk) (strandChord s b))
  suffices hφ : φ x ∈ eulerSpan k (fun _ : S => SiteKind.asterisk) {s} 0 by
    simpa [φ, LinearMap.sum_apply, h] using hφ
  refine (Submodule.span_le
    (p := (eulerSpan k (fun _ : S => SiteKind.asterisk) {s} 0).comap φ)).2 ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, φ, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.smulRight_apply, chordCount_of]
  rcases D.card_of_degree_eq_one hD with ⟨hV, hL⟩ | ⟨hV, hL⟩
  swap
  · rw [Finset.sum_eq_zero fun b _ => by rw [if_neg fun hb => by omega, zero_smul], sub_zero]
    refine of_mem_eulerSpan ?_
    have hle : D.numLegs s ≤ ∑ t, D.numLegs t :=
      Finset.single_le_sum (fun t _ => Nat.zero_le (D.numLegs t)) (Finset.mem_univ s)
    rw [TangleDiagram.sum_numLegs] at hle
    rw [ExceedsBy, Finset.sum_singleton, hV]
    omega
  obtain ⟨a, b, hi⟩ :=
    D.exists_iso_strandChord (κ := fun _ : S => SiteKind.asterisk) (fun _ => rfl) hV hL
  have hlegs : D.numLegs = chordFeet a b := by
    have hn : D.numLegs = (strandChord a b).numLegs := funext fun t => by
      obtain ⟨f, e, -, hl⟩ := hi
      exact (hl t).perm.length_eq.trans (List.length_map _)
    rw [hn, strandChord_numLegs]
    rfl
  have hone : ∀ c, of k (fun _ : S => SiteKind.asterisk) D = of k _ (strandChord s c) →
      chordFeet a b = chordFeet s c →
      (∀ c', chordFeet a b = chordFeet s c' → c' = c) →
      of k (fun _ : S => SiteKind.asterisk) D -
        ∑ x, (if Fintype.card D.V = 0 ∧ D.numLegs = chordFeet s x then (1 : k) else 0) •
          of k _ (strandChord s x) ∈ eulerSpan k _ {s} 0 := fun c hc hfeet huniq => by
    rw [Fintype.sum_eq_single c fun x hx => by
      rw [if_neg fun h' => hx (huniq x (hlegs.symm.trans h'.2)), zero_smul],
      if_pos ⟨hV, hlegs.trans hfeet⟩, one_smul, hc, sub_self]
    exact Submodule.zero_mem _
  have huniq : ∀ c c', chordFeet s c = chordFeet s c' → c' = c := fun c c' e => by
    have := congrFun e c'
    simp only [chordFeet] at this
    split_ifs at this <;> simp_all
  by_cases ha : a = s
  · subst ha
    exact hone b (TangleSpace.of_iso hi) rfl fun c' e => huniq b c' e
  by_cases hb : b = s
  · subst hb
    refine hone a ((TangleSpace.of_iso hi).trans (TangleSpace.of_iso
      (iso_strandChord_comm (fun _ => rfl) b a))) (funext fun t => add_comm _ _) fun c' e =>
      huniq a c' (Eq.trans (funext fun t => add_comm _ _) e)
  have h0 : D.numLegs s = 0 := by
    rw [congrFun hlegs s]
    simp [chordFeet, Ne.symm ha, Ne.symm hb]
  rw [Finset.sum_eq_zero fun x _ => by
    rw [if_neg fun h' => by
      have := congrFun h'.2 s
      simp only [h0, chordFeet, if_true] at this
      omega, zero_smul], sub_zero]
  exact of_mem_eulerSpan (by rw [ExceedsBy, Finset.sum_singleton, h0]; exact Nat.zero_le _)

/-- **An element of degree one on strands without chords at `s` has excess zero over it.** -/
theorem mem_eulerSpan_of_chordCount {x : TangleSpace k fun _ : S => SiteKind.interval}
    (hx : x ∈ degreePart k _ 1) (h : ∀ b, chordCount k _ s b x = 0) :
    x ∈ eulerSpan k _ {s} 0 := by
  have hx' : (allSymm k S).symm x ∈ degreePart k _ 1 := by
    refine symmetrizationEquiv_symm_mem_span (Finset.nodup_toList _) kinds_univ kinds_notMem_univ
      (fun _ => by simp) (P := fun D => D.degree = 1) ?_ hx
    exact fun D _ p q hpq hD _ _ _ => (degree_fuse D hpq).trans hD
  rw [← (allSymm k S).apply_symm_apply x, allSymm_mem_eulerSpan_iff]
  refine mem_eulerSpan_of_chordCount_asterisk hx' fun b => ?_
  rw [chordCount, ← Jacobi.legCount_symmetrization k (Finset.univ : Finset S).toList
    (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval) (Finset.nodup_toList _) kinds_univ
    kinds_notMem_univ]
  exact (congrArg (chordCount k _ s b) ((allSymm k S).apply_symm_apply x)).trans (h b)

variable (k S) in
/-- Series of chord diagrams on strands as series of diagrams on them. -/
def strandSeries : CompletedChordAlgebra k S →ₐ[k]
    GradedCompletion (degreePart k fun _ : S => SiteKind.interval) :=
  GradedCompletion.map (strandClassHom k S) fun _ _ hx =>
    strandClass_mem_degreePart k _ (fun _ => Or.inl rfl) hx

omit [CharZero k] [Fintype S] in
/-- The terms of the series of diagrams. -/
theorem component_strandSeries (E : CompletedChordAlgebra k S) (d : ℕ) :
    component _ d (strandSeries k S E) =
      strandClassHom k S (component (ChordAlgebra.degreePart k S) d E) :=
  GradedCompletion.component_map _ _ _ _

variable {E E' : CompletedChordAlgebra k S}

omit [CharZero k] [Fintype S] in
/-- The series of diagrams of a group-like series begins with the empty diagram. -/
theorem component_zero_strandSeries (h0 : component (ChordAlgebra.degreePart k S) 0 E = 1) :
    component _ 0 (strandSeries k S E) = of k _ (TangleDiagram.empty S) := by
  rw [component_strandSeries, h0, map_one, stack_one_def]

/-- **A group-like series without chords at `s` in degree one has excess zero over it.** -/
theorem component_strandSeries_mem_eulerSpan
    (h0 : component (ChordAlgebra.degreePart k S) 0 E = 1)
    (hE : CompletedChordAlgebra.IsComulSquare k E)
    (h1 : ∀ b, chordCount k _ s b
      (strandClassHom k S (component (ChordAlgebra.degreePart k S) 1 E)) = 0) (d : ℕ) :
    component _ d (strandSeries k S E) ∈ eulerSpan k _ {s} 0 := by
  refine mem_eulerSpan_of_isSplitSquare (y := fun d => component _ d (strandSeries k S E))
    (fun d => GradedCompletion.component_mem d _) (component_zero_strandSeries h0) ?_ ?_ d
  · simpa only [component_strandSeries] using isSplitSquare_strandClassHom hE
  · exact mem_eulerSpan_of_chordCount (GradedCompletion.component_mem 1 _)
      (by simpa only [component_strandSeries] using h1)

variable {A : Set S}

omit [CharZero k] [Fintype S] in
/-- A series without end points at `s` consists of diagrams without legs there. -/
theorem component_strandSeries_mem_span_of_supportedOn
    (hA : CompletedChordAlgebra.SupportedOn k A E) (hs : s ∉ A) (d : ℕ) :
    component _ d (strandSeries k S E) ∈ Submodule.span k
      {x | ∃ D : TangleDiagram S, D.numLegs s = 0 ∧ x = of k _ D} := by
  rw [component_strandSeries]
  refine map_mem_of_mem_legSpan LinearMap.id _ (fun D hD => ?_)
    (strandClassHom_mem_legsOnly (hA d))
  exact Submodule.subset_span ⟨D, hD s hs, rfl⟩

omit [CharZero k] [Fintype S] in
/-- A series without end points at `s` has excess zero over it. -/
theorem component_strandSeries_mem_eulerSpan_of_supportedOn
    (hA : CompletedChordAlgebra.SupportedOn k A E) (hs : s ∉ A) (d : ℕ) :
    component _ d (strandSeries k S E) ∈ eulerSpan k _ {s} 0 := by
  refine Submodule.span_mono ?_ (component_strandSeries_mem_span_of_supportedOn hA hs d)
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨D, by rw [ExceedsBy, Finset.sum_singleton, hD]; exact Nat.zero_le _, rfl⟩

omit [CharZero k] in
/-- A series without end points at `s` has no chord there. -/
theorem chordCount_eq_zero_of_supportedOn (hA : CompletedChordAlgebra.SupportedOn k A E)
    (hs : s ∉ A) (b : S) (d : ℕ) :
    chordCount k _ s b (component _ d (strandSeries k S E)) = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (chordCount k _ s b)) |>.2 ?_
    (component_strandSeries_mem_span_of_supportedOn hA hs d)
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, chordCount_of, if_neg]
  rintro ⟨-, h⟩
  have := congrFun h s
  simp only [hD, chordFeet, if_true] at this
  omega

/-- **Two series without end points at `s` with one term of degree one** differ by excess one
over it. -/
theorem component_strandSeries_sub_mem_eulerSpan_one
    (h0 : component (ChordAlgebra.degreePart k S) 0 E = 1)
    (h0' : component (ChordAlgebra.degreePart k S) 0 E' = 1)
    (hE : CompletedChordAlgebra.IsComulSquare k E) (hE' : CompletedChordAlgebra.IsComulSquare k E')
    (h1 : component (ChordAlgebra.degreePart k S) 1 E =
      component (ChordAlgebra.degreePart k S) 1 E')
    (hA : CompletedChordAlgebra.SupportedOn k A E) (hA' : CompletedChordAlgebra.SupportedOn k A E')
    (hs : s ∉ A) (d : ℕ) :
    component _ d (strandSeries k S E) - component _ d (strandSeries k S E') ∈
      eulerSpan k _ {s} 1 :=
  sub_mem_eulerSpan_one_of_isSplitSquare (y := fun d => component _ d (strandSeries k S E))
    (z := fun d => component _ d (strandSeries k S E'))
    (fun d => GradedCompletion.component_mem d _) (fun d => GradedCompletion.component_mem d _)
    (component_zero_strandSeries h0) (component_zero_strandSeries h0')
    (by simpa only [component_strandSeries] using isSplitSquare_strandClassHom hE)
    (by simpa only [component_strandSeries] using isSplitSquare_strandClassHom hE')
    (by simp only [component_strandSeries, h1])
    (component_strandSeries_mem_span_of_supportedOn hA hs)
    (component_strandSeries_mem_span_of_supportedOn hA' hs) d

omit [CharZero k] in
/-- Closing every strand to a circle keeps the coefficient of a chord. -/
theorem chordCount_join_singleton
    (hj : IsJoining (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.circle)
      fun i => [i]) (a b : S) (x : TangleSpace k fun _ : S => SiteKind.interval) :
    chordCount k (fun _ : S => SiteKind.circle) a b (TangleSpace.join k _ _ (fun i => [i]) hj x) =
      chordCount k _ a b x := by
  refine LinearMap.congr_fun (TangleSpace.hom_ext (f := (chordCount k
    (fun _ : S => SiteKind.circle) a b).comp (TangleSpace.join k _ _ (fun i => [i]) hj))
    (g := chordCount k _ a b) fun D => ?_) x
  rw [LinearMap.comp_apply, TangleSpace.join_of, chordCount_of, chordCount_of]
  refine if_congr (and_congr Iff.rfl (Eq.congr_left (funext fun t => ?_))) rfl rfl
  exact congrArg List.length (join_legs_singleton (c := fun i => [i]) (s₀ := t) D _ rfl)

/-- **The excess zero from the closed value.**  If the closed product of a group-like series
with factors without end points at `s` has no chord at `s` in degree one, the series has excess
zero over `s`. -/
theorem component_strandSeries_mem_eulerSpan_of_value
    (h0 : component (ChordAlgebra.degreePart k S) 0 E = 1)
    (hE : CompletedChordAlgebra.IsComulSquare k E) {l : List (CompletedChordAlgebra k S)}
    (hl0 : ∀ w ∈ l, component (ChordAlgebra.degreePart k S) 0 w = 1)
    (hlA : ∀ w ∈ l, CompletedChordAlgebra.SupportedOn k {t | t ≠ s} w)
    (hj : IsJoining (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.circle)
      fun i => [i])
    (hv : ∀ b, chordCount k _ s b (TangleSpace.join k _ _ (fun i => [i]) hj
      (strandClassHom k S (component (ChordAlgebra.degreePart k S) 1 (E * l.prod)))) = 0)
    (d : ℕ) : component _ d (strandSeries k S E) ∈ eulerSpan k _ {s} 0 := by
  have key : component (ChordAlgebra.degreePart k S) 0 l.prod = 1 ∧ ∀ b, chordCount k _ s b
      (strandClassHom k S (component (ChordAlgebra.degreePart k S) 1 l.prod)) = 0 := by
    clear hv
    induction l with
    | nil => simp
    | cons w l ih =>
      obtain ⟨ih0, ih1⟩ := ih (fun v hv => hl0 v (List.mem_cons_of_mem _ hv))
        fun v hv => hlA v (List.mem_cons_of_mem _ hv)
      have hw0 := hl0 w List.mem_cons_self
      refine ⟨by rw [List.prod_cons, GradedCompletion.component_zero_mul, hw0, ih0, one_mul],
        fun b => ?_⟩
      rw [List.prod_cons, GradedCompletion.component_mul, Finset.Nat.antidiagonal_succ,
        Finset.sum_cons, Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton]
      simp only [Prod.map_apply, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
        Function.Embedding.refl_apply, zero_add, hw0, ih0, one_mul, mul_one, map_add, ih1,
        zero_add]
      rw [← component_strandSeries]
      exact chordCount_eq_zero_of_supportedOn (hlA w List.mem_cons_self) (fun h => h rfl) b 1
  refine component_strandSeries_mem_eulerSpan h0 hE (fun b => ?_) d
  have h := hv b
  rw [chordCount_join_singleton, GradedCompletion.component_mul, Finset.Nat.antidiagonal_succ,
    Finset.sum_cons, Finset.Nat.antidiagonal_zero, Finset.map_singleton,
    Finset.sum_singleton] at h
  simp only [Prod.map_apply, Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk,
    Function.Embedding.refl_apply, zero_add, h0, key.1, one_mul, mul_one, map_add, key.2] at h
  exact h

end SkeinStructure.NullType

end
