import Canon.Lemmas.WFoam.Eval.Standard
import Canon.Lemmas.WFoam.StrandMap.Switch

/-!
# Switches and signs of the boxes

The orientation switch and the sign by tails act on a product of boxes box by box, and on the
series of a crossing by changing its sign for each switched strand.

## Main results

* `WFoamB.ArrowAlgebra.switchSeries_boxProd`, `tailSignSeries_boxProd`.
* `WFoamB.ArrowAlgebra.switchSeries_crossingSeries`, `tailSignSeries_crossingSeries`.
-/

namespace WFoamB

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n m k : ℕ}

theorem switchSeries_false (X : Series K n) : switchSeries K (fun _ => false) X = X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_switchSeries, switchStrands_false]

theorem switchSeries_switchSeries (S T : Fin n → Bool) (X : Series K n) :
    switchSeries K S (switchSeries K T X) = switchSeries K (fun i => S i != T i) X := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_switchSeries, switchStrands_switchStrands]

theorem switchSeries_tailSignSeries (S T : Fin n → Bool) (X : Series K n) :
    switchSeries K S (tailSignSeries K T X) = tailSignSeries K T (switchSeries K S X) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_switchSeries, component_tailSignSeries, switchStrands_tailSign]

theorem tailSignSeries_tailSignSeries (S : Fin n → Bool) (X : Series K n) :
    tailSignSeries K S (tailSignSeries K S X) = X := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_tailSignSeries, tailSign_tailSign]

theorem switchSeries_rewordSeries {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    {S : Fin m → Bool} {T : Fin n → Bool} (hT : ∀ q, ∀ i ∈ g q, T i = S q) (X : Series K n) :
    switchSeries K S (rewordSeries K g hg X) =
      rewordSeries K (reverseLists S g) (hg.reverseLists S) (switchSeries K T X) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_switchSeries, component_rewordSeries, switchStrands_reword hg hT]

theorem switchSeries_placeSeries (f : Fin k → Fin n) (hf : Function.Injective f)
    (S : Fin n → Bool) (X : Series K k) :
    switchSeries K S (placeSeries K f hf X) = placeSeries K f hf (switchSeries K (S ∘ f) X) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_switchSeries, component_placeSeries, switchStrands_placeHom]

/-- Tail signs of joined strands. -/
theorem tailSign_placeHom (f : Fin k → Fin n) (hf : Function.Injective f) (S : Fin n → Bool)
    (x : ArrowAlgebra K k) :
    tailSign K S (placeHom K f hf x) = placeHom K f hf (tailSign K (S ∘ f) x) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, placeHom_of, tailSign_of]
    congr 3
    unfold StrandDiagram.tailsOn
    rw [StrandDiagram.reword_val (isRewiring_collect f), ← List.flatMap_assoc]
    refine List.Perm.countP_eq _ (List.Perm.flatMap_right D.1 ?_)
    have h1 : ((List.finRange n).filter S).flatMap (collect f) =
        ((List.finRange n).flatMap (collect f)).filter (S ∘ f) := by
      induction List.finRange n with
      | nil => rfl
      | cons q l ih =>
        have hq : ∀ i ∈ collect f q, f i = q := fun i hi => by simpa [collect] using hi
        rw [List.flatMap_cons, List.filter_append, List.filter_cons]
        cases hS : S q
        · rw [List.filter_eq_nil_iff.2 fun i (hi : i ∈ collect f q) => by simp [hq i hi, hS]]
          simpa using ih
        · rw [List.filter_eq_self.2 fun i (hi : i ∈ collect f q) => by simp [hq i hi, hS]]
          simpa using ih
    rw [h1]
    exact List.Perm.filter _ (isRewiring_collect f)

theorem tailSignSeries_placeSeries (f : Fin k → Fin n) (hf : Function.Injective f)
    (S : Fin n → Bool) (X : Series K k) :
    tailSignSeries K S (placeSeries K f hf X) =
      placeSeries K f hf (tailSignSeries K (S ∘ f) X) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [component_tailSignSeries, component_placeSeries, tailSign_placeHom]

variable {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]

/-- The sign by tails acts box by box. -/
theorem tailSignSeries_boxProd (e : BoxSlot ι₂ ι₁ ↪ Fin n) (S : Fin n → Bool)
    (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) :
    tailSignSeries K S (boxProd e X₂ X₁) =
      boxProd e (fun i => tailSignSeries K (fun j => S (e (Sum.inl (i, j)))) (X₂ i))
        (fun i => tailSignSeries K (fun _ => S (e (Sum.inr i))) (X₁ i)) := by
  unfold boxProd
  refine (Finset.map_noncommProd _ _ _ (tailSignSeries K S)).trans
    (Finset.noncommProd_congr rfl (fun a _ => ?_) _)
  rcases a with a | a <;> exact tailSignSeries_placeSeries _ _ _ _

/-- The switch acts box by box. -/
theorem switchSeries_boxProd (e : BoxSlot ι₂ ι₁ ↪ Fin n) (S : Fin n → Bool)
    (X₂ : ι₂ → Series K 2) (X₁ : ι₁ → Series K 1) :
    switchSeries K S (boxProd e X₂ X₁) =
      boxProd e (fun i => switchSeries K (fun j => S (e (Sum.inl (i, j)))) (X₂ i))
        (fun i => switchSeries K (fun _ => S (e (Sum.inr i))) (X₁ i)) := by
  classical
  set Y₂ := fun i => switchSeries K (fun j => S (e (Sum.inl (i, j)))) (X₂ i)
  set Y₁ := fun i => switchSeries K (fun _ => S (e (Sum.inr i))) (X₁ i)
  let slots : ι₂ ⊕ ι₁ → Fin n → Prop
    | Sum.inl i, p => ∃ j, e (Sum.inl (i, j)) = p
    | Sum.inr i, p => e (Sum.inr i) = p
  have hdis : ∀ {a b}, a ≠ b → ∀ p, slots a p → ¬ slots b p := by
    rintro (a | a) (b | b) hab p h1 h2
    · obtain ⟨j, rfl⟩ := h1
      obtain ⟨l, h⟩ := h2
      exact hab (congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj (e.injective h))).1.symm)
    · obtain ⟨j, rfl⟩ := h1
      exact Sum.inr_ne_inl (e.injective h2)
    · obtain ⟨l, h⟩ := h2
      exact Sum.inl_ne_inr (e.injective (h.trans h1.symm))
    · exact hab (congrArg Sum.inr (Sum.inr.inj (e.injective (h1.trans h2.symm))))
  have hterm : ∀ a, switchSeries K S (boxTerm e X₂ X₁ a) = boxTerm e Y₂ Y₁ a := by
    rintro (a | a) <;> exact switchSeries_placeSeries _ _ _ _
  have hsupp : ∀ a d, GradedCompletion.component (degreePart K n) d (boxTerm e X₂ X₁ a) ∈
      supported K (slots a) := by
    rintro (a | a) d
    · exact (component_placeSeries _ _ d (X₂ a)).symm ▸
        placeHom_mem_supported _ (fun j => ⟨j, rfl⟩) _
    · exact (component_placeSeries _ _ d (X₁ a)).symm ▸
        placeHom_mem_supported _ (fun _ => rfl) _
  have hX : ∀ s : Finset (ι₂ ⊕ ι₁),
      (s : Set (ι₂ ⊕ ι₁)).Pairwise (Function.onFun Commute (boxTerm e X₂ X₁)) :=
    fun _ _ _ _ _ hab => commute_boxTerm e X₂ X₁ hab
  have hY : ∀ s : Finset (ι₂ ⊕ ι₁),
      (s : Set (ι₂ ⊕ ι₁)).Pairwise (Function.onFun Commute (boxTerm e Y₂ Y₁)) :=
    fun _ _ _ _ _ hab => commute_boxTerm e Y₂ Y₁ hab
  have key : ∀ s : Finset (ι₂ ⊕ ι₁),
      switchSeries K S (s.noncommProd (boxTerm e X₂ X₁) (hX s)) =
        s.noncommProd (boxTerm e Y₂ Y₁) (hY s) ∧
      ∀ d, GradedCompletion.component (degreePart K n) d
          (s.noncommProd (boxTerm e X₂ X₁) (hX s)) ∈
        supported K (fun p => ∃ a ∈ s, slots a p) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, fun d => ?_⟩
      · simp only [Finset.noncommProd_empty]
        refine GradedCompletion.ext fun d => ?_
        rw [component_switchSeries, GradedCompletion.component_one]
        split_ifs
        · have h1 : (1 : ArrowAlgebra K n) = of K (1 : StrandDiagram n) := by
            rw [of, ← MonoidAlgebra.one_def, map_one]
          have h2 : (1 : StrandDiagram n).reverseOn S = 1 := Subtype.ext (by
            rw [StrandDiagram.reverseOn_val]
            funext i
            cases S i <;> rfl)
          rw [h1, switchStrands_of, h2]
          have h3 : StrandDiagram.endsOn S (1 : StrandDiagram n) = 0 := by
            change (((List.finRange n).filter S).flatMap
              fun _ => ([] : List (ℕ ⊕ ℕ))).length = 0
            simp
          rw [h3, pow_zero, one_smul]
        · exact map_zero _
      · simp only [Finset.noncommProd_empty, GradedCompletion.component_one]
        split_ifs
        · exact one_mem_supported _
        · exact zero_mem _
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
        Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      refine ⟨?_, fun d => ?_⟩
      · rw [← ih.1, ← hterm]
        refine GradedCompletion.ext fun d => ?_
        simp only [component_switchSeries, GradedCompletion.component_mul, map_sum]
        refine Finset.sum_congr rfl fun ij _ => switchStrands_mul_of_supported
          (P := slots a) (Q := fun p => ∃ b ∈ s, slots b p) (fun p hp => ?_) S
          (hsupp a ij.1) (ih.2 ij.2)
        rintro ⟨b, hb, hbp⟩
        exact hdis (fun (h : a = b) => ha (h ▸ hb)) p hp hbp
      · rw [GradedCompletion.component_mul]
        refine sum_mem fun ij _ => mul_mem_supported ?_ ?_
        · refine Submodule.span_mono ?_ (hsupp a ij.1)
          rintro _ ⟨D, hD, rfl⟩
          exact ⟨D, fun p hp => hD p fun h => hp ⟨a, Finset.mem_insert_self a s, h⟩, rfl⟩
        · refine Submodule.span_mono ?_ (ih.2 ij.2)
          rintro _ ⟨D, hD, rfl⟩
          exact ⟨D, fun p hp => hD p fun ⟨b, hb, h⟩ =>
            hp ⟨b, Finset.mem_insert_of_mem hb, h⟩, rfl⟩
  exact (key Finset.univ).1

variable [CharZero K]

/-- The sign `1` or `-1`. -/
theorem component_crossingSeries (s : Bool) (d : ℕ) :
    GradedCompletion.component (degreePart K 2) d (crossingSeries K s) =
      (algebraMap ℚ K ((d.factorial : ℚ)⁻¹) * (if s then 1 else -1) ^ d) •
        of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ d) := by
  have hdeg : (StrandDiagram.arrow 0 1 : StrandDiagram 2).degree = 1 := by decide
  have h : (if s then arrowSeries K else -arrowSeries K) = GradedCompletion.ofHomogeneous
      (degreePart K 2) 1
        ((if s then (1 : K) else -1) • homogeneous K 1 (StrandDiagram.arrow 0 1)) := by
    cases s <;> simp [arrowSeries]
  rw [crossingSeries, h, GradedCompletion.component_exp_ofHomogeneous_one]
  have hp : ∀ j : ℕ, of K ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ j) =
      of K (StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ j := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, of, ← MonoidAlgebra.one_def, map_one]
    | succ j ih => rw [pow_succ, pow_succ, of_mul, ih]
  simp only [Submodule.coe_smul, homogeneous, dif_pos hdeg, smul_pow, hp, smul_smul]

theorem pow_arrow_val (d : ℕ) :
    ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ d).1 =
      ![(List.range d).map Sum.inl, (List.range d).map Sum.inr] := by
  induction d with
  | zero => funext i; fin_cases i <;> rfl
  | succ d ih =>
    have hd : ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ d).degree = d := by
      unfold StrandDiagram.degree
      rw [ih]
      simp [ArrowWord.degree, ArrowWord.ends, List.finRange_succ]
      omega
    rw [pow_succ]
    change (StrandDiagram.stack _ _).1 = _
    rw [StrandDiagram.stack_val, hd, ih]
    have ha : (StrandDiagram.arrow 0 1 : StrandDiagram 2).1 = ![[Sum.inl 0], [Sum.inr 0]] := by
      decide
    rw [ha]
    funext i
    fin_cases i <;> simp [List.range_succ]

theorem tailSignSeries_crossingSeries (S : Fin 2 → Bool) (s : Bool) :
    tailSignSeries K S (crossingSeries K s) = crossingSeries K (s != S 0) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_tailSignSeries, component_crossingSeries, component_crossingSeries, map_smul,
    tailSign_of, smul_smul]
  congr 1
  have ht : StrandDiagram.tailsOn S ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ d) =
      if S 0 then d else 0 := by
    unfold StrandDiagram.tailsOn
    rw [pow_arrow_val]
    cases h0 : S 0 <;> cases h1 : S 1 <;>
      simp [List.finRange_succ, h0, h1, List.countP_map, Function.comp_def]
  rw [ht, mul_assoc]
  congr 1
  cases S 0 <;> cases s <;> simp [← mul_pow]

/-- Switching a strand of a crossing changes its sign. -/
theorem switchSeries_crossingSeries (S : Fin 2 → Bool) (s : Bool) :
    switchSeries K S (crossingSeries K s) = crossingSeries K (s != (S 0 != S 1)) := by
  have hboth : ∀ s, switchSeries K (fun _ => true) (crossingSeries K s) = crossingSeries K s := by
    intro s
    refine GradedCompletion.ext fun d => ?_
    rw [component_switchSeries, component_crossingSeries, map_smul, switchStrands_of]
    have he : StrandDiagram.endsOn (fun _ => true)
        ((StrandDiagram.arrow 0 1 : StrandDiagram 2) ^ d) = 2 * d := by
      unfold StrandDiagram.endsOn
      rw [pow_arrow_val]
      simp [List.finRange_succ, two_mul]
    rw [he, pow_mul, neg_one_sq, one_pow, one_smul]
    congr 1
    refine of_eq_of_rename' (fun i => d - 1 - i) ?_
    rw [StrandDiagram.reverseOn_val, pow_arrow_val]
    have hr : (List.range d).reverse = (List.range d).map fun i => d - 1 - i := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    funext i
    fin_cases i <;> simp [ArrowWord.rename, ← List.map_reverse, hr, Function.comp_def] <;>
      omega
  have h0 : ∀ s, switchSeries K ![true, false] (crossingSeries K s) = crossingSeries K (!s) := by
    intro s
    have : switchSeries K ![true, false] (crossingSeries K s) =
        tailSignSeries K ![true, false] (crossingSeries K s) := by
      refine GradedCompletion.ext fun d => ?_
      rw [component_switchSeries, component_tailSignSeries, component_crossingSeries, map_smul,
        map_smul, switchStrands_of_eq_tailSign _ _ fun i hi z hz => ?_]
      rw [pow_arrow_val] at hz
      fin_cases i
      · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
        rfl
      · simp at hi
    rw [this, tailSignSeries_crossingSeries]
    cases s <;> rfl
  have h01 : ![true, true] = fun _ : Fin 2 => true := by decide
  have hS : S = ![S 0, S 1] := by funext i; fin_cases i <;> rfl
  rw [hS]
  cases S 0 <;> cases S 1
  · have : ![false, false] = fun _ : Fin 2 => false := by decide
    simp [this, switchSeries_false]
  · have : ![false, true] = fun i : Fin 2 => ![true, false] i != true := by decide
    rw [this, ← switchSeries_switchSeries, hboth, h0]
    cases s <;> rfl
  · rw [h0]
    cases s <;> rfl
  · simp [h01, hboth]

end ArrowAlgebra

end WFoamB
