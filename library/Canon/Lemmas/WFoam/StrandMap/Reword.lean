import Canon.Lemmas.WFoam.StrandMap.Lift

/-!
# Joining and placing strands

A *rewiring* of `n` strands into `m` strands is a family `g` of lists of the `n` strands in
which each of them occurs once: strand `q` of the result is the concatenation of the strands
`g q`, read from the bottom. Joining the words in this way respects TC, 4T and RI, so it gives a
linear map `WFoamB.ArrowAlgebra.reword g hg : 𝒜ˢʷ(↑ₙ) → 𝒜ˢʷ(↑ₘ)`.

## Main definitions

* `WFoamB.IsRewiring`, `WFoamB.ArrowAlgebra.reword`.
* `WFoamB.ArrowAlgebra.placeHom f`: the algebra map that draws strand `j` on strand `f j`, for
  an injective `f`.
* `WFoamB.ArrowAlgebra.tensor`: two elements side by side.

## Main results

* `WFoamB.ArrowAlgebra.commute_placeHom`: elements on disjoint sets of strands commute.
* `WFoamB.ArrowAlgebra.mul_eq_reword_tensor`: the product is the side by side union, joined.
* `WFoamB.ArrowAlgebra.reword_tensor`: joining respects side by side unions.
-/

namespace WFoamB

variable {n m k : ℕ}

/-- The list of the strands of a side by side union. -/
theorem finRange_add_eq (p q : ℕ) : List.finRange (p + q) =
    (List.finRange p).map (Fin.castAdd q) ++ (List.finRange q).map (Fin.natAdd p) := by
  simp [← List.ofFn_id, List.ofFn_add, List.map_ofFn]
  rfl

/-- Every one of the `n` strands occurs once in the lists `g`. -/
def IsRewiring (g : Fin m → List (Fin n)) : Prop :=
  ((List.finRange m).flatMap g).Perm (List.finRange n)

namespace IsRewiring

/-- Rewirings compose. -/
theorem comp {g : Fin m → List (Fin n)} (hg : IsRewiring g) {h : Fin k → List (Fin m)}
    (hh : IsRewiring h) : IsRewiring fun r => (h r).flatMap g := by
  unfold IsRewiring at hg hh ⊢
  rw [← List.flatMap_assoc]
  exact (List.Perm.flatMap_right g hh).trans hg

/-- The identity rewiring. -/
theorem refl (n : ℕ) : IsRewiring fun i : Fin n => [i] := by
  unfold IsRewiring
  rw [List.flatMap_singleton']

end IsRewiring

/-- The rewiring that collects on strand `q` the strands sent to `q` by `f`, in their order. -/
def collect (f : Fin k → Fin n) (q : Fin n) : List (Fin k) :=
  (List.finRange k).filter fun j => f j = q

theorem mem_collect {f : Fin k → Fin n} {q : Fin n} {j : Fin k} :
    j ∈ collect f q ↔ f j = q := by
  simp [collect]

theorem isRewiring_collect (f : Fin k → Fin n) : IsRewiring (collect f) := by
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange k)).2 fun j =>
    ⟨fun _ => List.mem_finRange j, fun _ =>
      List.mem_flatMap.2 ⟨f j, List.mem_finRange _, mem_collect.2 rfl⟩⟩
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => (List.nodup_finRange k).filter _, (List.nodup_finRange n).imp ?_⟩
  intro a b hab j ha hb
  exact hab ((mem_collect.1 ha).symm.trans (mem_collect.1 hb))

theorem collect_apply {f : Fin k → Fin n} (hf : Function.Injective f) (j : Fin k) :
    collect f (f j) = [j] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup ((List.nodup_finRange k).filter _)
    (List.nodup_singleton j)).2 fun i => by
      simp [hf.eq_iff])

theorem collect_of_notMem {f : Fin k → Fin n} {q : Fin n} (hq : ∀ j, f j ≠ q) :
    collect f q = [] :=
  List.filter_eq_nil_iff.2 fun j _ => by simp [hq j]

theorem length_collect_le {f : Fin k → Fin n} (hf : Function.Injective f) (q : Fin n) :
    (collect f q).length ≤ 1 := by
  by_cases h : ∃ j, f j = q
  · obtain ⟨j, rfl⟩ := h
    rw [collect_apply hf]
    exact le_rfl
  · rw [collect_of_notMem fun j hj => h ⟨j, hj⟩]
    exact Nat.zero_le _

/-- Two rewirings side by side. -/
def sumRewire {p q p' q' : ℕ} (g : Fin p' → List (Fin p)) (h : Fin q' → List (Fin q)) :
    Fin (p' + q') → List (Fin (p + q)) :=
  Fin.addCases (fun i => (g i).map (Fin.castAdd q)) fun i => (h i).map (Fin.natAdd p)

theorem isRewiring_sumRewire {p q p' q' : ℕ} {g : Fin p' → List (Fin p)}
    {h : Fin q' → List (Fin q)} (hg : IsRewiring g) (hh : IsRewiring h) :
    IsRewiring (sumRewire g h) := by
  unfold IsRewiring at hg hh ⊢
  rw [finRange_add_eq, finRange_add_eq, List.flatMap_append, List.flatMap_map,
    List.flatMap_map]
  refine List.Perm.append ?_ ?_
  · simp only [sumRewire, Fin.addCases_left]
    rw [← List.map_flatMap]
    exact hg.map _
  · simp only [sumRewire, Fin.addCases_right]
    rw [← List.map_flatMap]
    exact hh.map _

/-- The rewiring that joins strand `i` of the first `n` strands to strand `i` of the last `n`. -/
def mergeRewire (n : ℕ) : Fin n → List (Fin (n + n)) :=
  fun i => [Fin.castAdd n i, Fin.natAdd n i]

theorem isRewiring_mergeRewire (n : ℕ) : IsRewiring (mergeRewire n) := by
  unfold IsRewiring mergeRewire
  rw [finRange_add_eq]
  refine (List.flatMap_append_perm (List.finRange n) (fun i => [Fin.castAdd n i])
    fun i => [Fin.natAdd n i]).symm.trans ?_
  rw [List.map_eq_flatMap, List.map_eq_flatMap]

namespace ArrowWord

/-- The letters of rewired words are the letters of the words. -/
theorem ends_reword_perm {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    (w : Fin n → List (ℕ ⊕ ℕ)) : (ends fun q => (g q).flatMap w).Perm (ends w) := by
  unfold ends
  rw [← List.flatMap_assoc]
  exact List.Perm.flatMap_right w hg

/-- Rewired words of a valid family are valid, of the same degree. -/
theorem isValid_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    {w : Fin n → List (ℕ ⊕ ℕ)} (h : IsValid w) :
    (degree fun q => (g q).flatMap w) = degree w ∧ IsValid fun q => (g q).flatMap w :=
  isValid_of_perm ((ends_reword_perm hg w).trans h)

end ArrowWord

namespace StrandDiagram

/-- The diagram whose strand `q` is the concatenation of the strands `g q`. -/
def reword (g : Fin m → List (Fin n)) (D : StrandDiagram n) : StrandDiagram m :=
  ofWord fun q => (g q).flatMap D.1

theorem reword_val {g : Fin m → List (Fin n)} (hg : IsRewiring g) (D : StrandDiagram n) :
    (D.reword g).1 = fun q => (g q).flatMap D.1 :=
  ofWord_val (w := fun q => (g q).flatMap D.1)
    (ArrowWord.isValid_reword hg D.2).2

theorem degree_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) (D : StrandDiagram n) :
    (D.reword g).degree = D.degree := by
  unfold degree
  rw [reword_val hg]
  exact (ArrowWord.isValid_reword hg D.2).1

theorem reword_reattach {g : Fin m → List (Fin n)} (hg : IsRewiring g) (D : StrandDiagram n)
    (x y : ℕ ⊕ ℕ) (below : Bool) (hx : x ∈ ArrowWord.ends D.1) (hy : y ∈ ArrowWord.ends D.1)
    (hne : x ≠ y) :
    (D.reattach x y below).reword g = (D.reword g).reattach x y below := by
  have h : ∀ z ∈ ArrowWord.ends D.1, z ∈ ArrowWord.ends (D.reword g).1 := fun z hz => by
    rw [reword_val hg]
    exact (ArrowWord.ends_reword_perm hg D.1).mem_iff.2 hz
  apply Subtype.ext
  rw [reattach_val _ (h x hx) (h y hy) hne, reword_val hg, reword_val hg,
    reattach_val _ hx hy hne]
  funext q
  exact List.flatMap_assoc.symm

theorem reword_rename {g : Fin m → List (Fin n)} (hg : IsRewiring g) {D D' : StrandDiagram n}
    (σ : ℕ → ℕ) (h : D'.1 = ArrowWord.rename σ D.1) :
    (D'.reword g).1 = ArrowWord.rename σ (D.reword g).1 := by
  rw [reword_val hg, reword_val hg, h]
  funext q
  change (g q).flatMap (fun a => (D.1 a).map (Sum.map σ σ)) =
    ((g q).flatMap D.1).map (Sum.map σ σ)
  rw [List.map_flatMap]

theorem reword_id (D : StrandDiagram n) : (D.reword fun i => [i]) = D := by
  apply Subtype.ext
  rw [reword_val (IsRewiring.refl n)]
  funext q
  simp

theorem reword_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) {h : Fin k → List (Fin m)}
    (hh : IsRewiring h) (D : StrandDiagram n) :
    (D.reword g).reword h = D.reword fun r => (h r).flatMap g := by
  apply Subtype.ext
  rw [reword_val hh, reword_val hg, reword_val (hg.comp hh)]
  funext q
  exact List.flatMap_assoc.symm

/-- A rewiring that joins no two strands respects stacking. -/
theorem reword_stack {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    (h1 : ∀ q, (g q).length ≤ 1) (D E : StrandDiagram n) :
    (stack D E).reword g = stack (D.reword g) (E.reword g) := by
  apply Subtype.ext
  rw [reword_val hg, stack_val, stack_val, reword_val hg, reword_val hg, degree_reword hg]
  funext q
  rcases hq : g q with _ | ⟨i, _ | ⟨j, l⟩⟩
  · simp [hq]
  · simp [hq]
  · exact absurd (h1 q) (by simp [hq])

/-- The disjoint union of two diagrams, the second one to the right. -/
def tensor {p q : ℕ} (D : StrandDiagram p) (E : StrandDiagram q) : StrandDiagram (p + q) :=
  stack (D.reword (collect (Fin.castAdd q))) (E.reword (collect (Fin.natAdd p)))

theorem tensor_val {p q : ℕ} (D : StrandDiagram p) (E : StrandDiagram q) :
    (tensor D E).1 =
      Fin.addCases D.1 fun i => (E.1 i).map (Sum.map (· + D.degree) (· + D.degree)) := by
  unfold tensor
  rw [stack_val, reword_val (isRewiring_collect _), reword_val (isRewiring_collect _),
    degree_reword (isRewiring_collect _)]
  funext r
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r <;> beta_reduce
  · rw [Fin.addCases_left, collect_apply (Fin.castAdd_injective p q),
      collect_of_notMem fun j hj => ?_]
    · simp
    · have := congrArg Fin.val hj
      simp at this
      omega
  · rw [Fin.addCases_right, collect_apply (Fin.natAdd_injective q p),
      collect_of_notMem fun j hj => ?_]
    · simp
    · have := congrArg Fin.val hj
      simp at this
      omega

theorem degree_tensor {p q : ℕ} (D : StrandDiagram p) (E : StrandDiagram q) :
    (tensor D E).degree = D.degree + E.degree := by
  unfold tensor
  rw [degree_stack, degree_reword (isRewiring_collect _), degree_reword (isRewiring_collect _)]

theorem reword_mergeRewire_tensor (D E : StrandDiagram n) :
    (tensor D E).reword (mergeRewire n) = stack D E := by
  apply Subtype.ext
  rw [reword_val (isRewiring_mergeRewire n), stack_val, tensor_val]
  funext i
  change ([Fin.castAdd n i, Fin.natAdd n i]).flatMap _ = _
  rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Fin.addCases_left, Fin.addCases_right]

theorem reword_sumRewire_tensor {p q p' q' : ℕ} {g : Fin p' → List (Fin p)}
    {h : Fin q' → List (Fin q)} (hg : IsRewiring g) (hh : IsRewiring h) (D : StrandDiagram p)
    (E : StrandDiagram q) :
    (tensor D E).reword (sumRewire g h) = tensor (D.reword g) (E.reword h) := by
  apply Subtype.ext
  rw [reword_val (isRewiring_sumRewire hg hh), tensor_val, tensor_val, degree_reword hg,
    reword_val hg, reword_val hh]
  funext r
  refine Fin.addCases (fun i => ?_) (fun i => ?_) r
  · simp [sumRewire, List.flatMap_map]
  · simp [sumRewire, List.flatMap_map, List.map_flatMap]

end StrandDiagram

namespace ArrowAlgebra

variable {K : Type*} [Field K]

theorem respects_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) :
    Respects K fun D : StrandDiagram n => of K (D.reword g) := by
  have key : ∀ (D : StrandDiagram n) {x y : ℕ ⊕ ℕ}, Sum.elim id id x < D.degree →
      Sum.elim id id y < D.degree → x ≠ y → ∀ below, of K ((D.reattach x y below).reword g) =
        of K ((D.reword g).reattach x y below) := fun D x y hx hy hne below => by
    rw [StrandDiagram.reword_reattach hg D x y below
      ((ArrowWord.IsValid.mem_ends D.2 x).2 hx) ((ArrowWord.IsValid.mem_ends D.2 y).2 hy) hne]
  refine ⟨fun D D' σ h => of_eq_of_rename' σ (StrandDiagram.reword_rename hg σ h),
    fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_, fun D a ha => ?_⟩
  all_goals have hd : (D.reword g).degree = D.degree := StrandDiagram.degree_reword hg D
  · have h := (respects_of (K := K)).tc (D.reword g) a b (by rwa [hd]) (by rwa [hd]) hab
    simpa [sumTerms, StrandDiagram.tcTerms,
      key D (x := Sum.inl a) (y := Sum.inl b) ha hb fun e => hab (Sum.inl.inj e)] using h
  · have h := (respects_of (K := K)).fourT (D.reword g) a b (by rwa [hd]) (by rwa [hd]) hab
    simpa [sumTerms, StrandDiagram.fourTTerms,
      key D (x := Sum.inr a) (y := Sum.inl b) ha hb Sum.inr_ne_inl,
      key D (x := Sum.inr a) (y := Sum.inr b) ha hb fun e => hab (Sum.inr.inj e)] using h
  · have h := (respects_of (K := K)).ri (D.reword g) a (by rwa [hd])
    simpa [sumTerms, StrandDiagram.riTerms,
      key D (x := Sum.inr a) (y := Sum.inl a) ha ha Sum.inr_ne_inl] using h

variable (K) in
/-- Joining the strands along a rewiring. -/
noncomputable def reword (g : Fin m → List (Fin n)) (hg : IsRewiring g) :
    ArrowAlgebra K n →ₗ[K] ArrowAlgebra K m :=
  lift (fun D => of K (D.reword g)) (respects_reword hg)

@[simp] theorem reword_of (g : Fin m → List (Fin n)) (hg : IsRewiring g) (D : StrandDiagram n) :
    reword K g hg (of K D) = of K (D.reword g) :=
  lift_of _ _ D

theorem reword_congr {g g' : Fin m → List (Fin n)} (hg : IsRewiring g) (h : g = g')
    (x : ArrowAlgebra K n) : reword K g hg x = reword K g' (h ▸ hg) x := by
  subst h
  rfl

theorem reword_id' (x : ArrowAlgebra K n) :
    reword K (fun i => [i]) (IsRewiring.refl n) x = x := by
  induction x using induction_of with
  | h0 => exact map_zero _
  | hadd a b ha hb => rw [map_add, ha, hb]
  | hof c D => rw [map_smul, reword_of, StrandDiagram.reword_id]

theorem reword_reword' {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    {h : Fin k → List (Fin m)} (hh : IsRewiring h) (x : ArrowAlgebra K n) :
    reword K h hh (reword K g hg x) = reword K (fun r => (h r).flatMap g) (hg.comp hh) x := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D => simp [StrandDiagram.reword_reword hg hh]

theorem reword_mem_degreePart {g : Fin m → List (Fin n)} (hg : IsRewiring g) (d : ℕ)
    {x : ArrowAlgebra K n} (hx : x ∈ degreePart K n d) :
    reword K g hg x ∈ degreePart K m d := by
  unfold degreePart at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl, rfl⟩ := hy
    rw [reword_of]
    exact Submodule.subset_span ⟨_, StrandDiagram.degree_reword hg D, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- A rewiring that joins no two strands is multiplicative. -/
theorem reword_mul {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    (h1 : ∀ q, (g q).length ≤ 1) (x y : ArrowAlgebra K n) :
    reword K g hg (x * y) = reword K g hg x * reword K g hg y := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hof c D =>
    induction y using induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hof e E =>
      simp only [smul_mul_smul_comm, map_smul, reword_of, ← of_mul]
      congr 2
      exact StrandDiagram.reword_stack hg h1 D E

theorem reword_one {g : Fin m → List (Fin n)} (hg : IsRewiring g) :
    reword K g hg (1 : ArrowAlgebra K n) = 1 := by
  have h1 : ∀ l : ℕ, (1 : ArrowAlgebra K l) = of K (1 : StrandDiagram l) := fun l => by
    rw [of, ← MonoidAlgebra.one_def, map_one]
  rw [h1, reword_of, h1]
  congr 1
  apply Subtype.ext
  rw [StrandDiagram.reword_val hg]
  funext q
  exact List.flatMap_eq_nil_iff.2 fun _ _ => rfl

variable (K) in
/-- Drawing strand `j` on strand `f j`, nothing on the others. -/
noncomputable def placeHom (f : Fin k → Fin n) (hf : Function.Injective f) :
    ArrowAlgebra K k →ₐ[K] ArrowAlgebra K n :=
  AlgHom.ofLinearMap (reword K (collect f) (isRewiring_collect f)) (reword_one _)
    (reword_mul _ (length_collect_le hf))

theorem placeHom_apply (f : Fin k → Fin n) (hf : Function.Injective f) (x : ArrowAlgebra K k) :
    placeHom K f hf x = reword K (collect f) (isRewiring_collect f) x :=
  rfl

theorem placeHom_of (f : Fin k → Fin n) (hf : Function.Injective f) (D : StrandDiagram k) :
    placeHom K f hf (of K D) = of K (D.reword (collect f)) :=
  reword_of _ (isRewiring_collect f) D

theorem placeHom_id (hf : Function.Injective fun i : Fin n => i) (x : ArrowAlgebra K n) :
    placeHom K (fun i => i) hf x = x := by
  rw [placeHom_apply, reword_congr _ (g' := fun i => [i]) (funext fun i => collect_apply hf i)]
  exact reword_id' x

theorem placeHom_placeHom {l : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (f' : Fin n → Fin l) (hf' : Function.Injective f') (x : ArrowAlgebra K k) :
    placeHom K f' hf' (placeHom K f hf x) = placeHom K (f' ∘ f) (hf'.comp hf) x := by
  rw [placeHom_apply, placeHom_apply, reword_reword', placeHom_apply]
  refine reword_congr _ (funext fun r => ?_) x
  by_cases h : ∃ i, f' i = r
  · obtain ⟨i, rfl⟩ := h
    rw [collect_apply hf']
    simp [collect, hf'.eq_iff]
  · rw [collect_of_notMem fun i hi => h ⟨i, hi⟩, List.flatMap_nil]
    exact (collect_of_notMem (f := fun j => f' (f j)) fun j hj => h ⟨f j, hj⟩).symm

/-- Elements drawn on disjoint sets of strands commute. -/
theorem commute_placeHom {l : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    (f' : Fin l → Fin n) (hf' : Function.Injective f') (hd : ∀ i j, f i ≠ f' j)
    (x : ArrowAlgebra K k) (y : ArrowAlgebra K l) :
    Commute (placeHom K f hf x) (placeHom K f' hf' y) := by
  induction x using induction_of with
  | h0 => rw [map_zero]; exact Commute.zero_left _
  | hadd a b ha hb => rw [map_add]; exact ha.add_left hb
  | hof c D =>
    induction y using induction_of with
    | h0 => rw [map_zero]; exact Commute.zero_right _
    | hadd a b ha hb => rw [map_add]; exact ha.add_right hb
    | hof e E =>
      rw [map_smul, map_smul, placeHom_of, placeHom_of]
      refine (Commute.smul_right ?_ e).smul_left c
      set D' := D.reword (collect f) with hD'
      set E' := E.reword (collect f') with hE'
      change _ * _ = _ * _
      rw [← of_mul, ← of_mul]
      refine of_eq_of_rename' (fun a => if a < D'.degree then a + E'.degree
        else a - D'.degree) ?_
      change (StrandDiagram.stack E' D').1 = ArrowWord.rename _ (StrandDiagram.stack D' E').1
      rw [StrandDiagram.stack_val, StrandDiagram.stack_val]
      funext q
      unfold ArrowWord.rename
      have hempty : D'.1 q = [] ∨ E'.1 q = [] := by
        rw [hD', hE', StrandDiagram.reword_val (isRewiring_collect f),
          StrandDiagram.reword_val (isRewiring_collect f')]
        by_cases h : ∃ i, f i = q
        · obtain ⟨i, rfl⟩ := h
          exact Or.inr (by simp [collect_of_notMem fun j hj => hd i j hj.symm])
        · exact Or.inl (by simp [collect_of_notMem fun i hi => h ⟨i, hi⟩])
      rcases hempty with h | h <;> simp only [h, List.map_nil, List.nil_append, List.append_nil,
        List.map_map]
      · conv_lhs => rw [← List.map_id (E'.1 q)]
        refine List.map_congr_left fun z hz => ?_
        have := ArrowWord.IsValid.lt E'.2 hz
        cases z <;> simp
      · refine List.map_congr_left fun z hz => ?_
        have hz' := ArrowWord.IsValid.lt D'.2 hz
        unfold StrandDiagram.degree
        cases z <;> simp at hz' <;> simp [hz']

variable (K) in
/-- Two elements side by side. -/
noncomputable def tensor {p q : ℕ} :
    ArrowAlgebra K p →ₗ[K] ArrowAlgebra K q →ₗ[K] ArrowAlgebra K (p + q) :=
  ((LinearMap.mul K (ArrowAlgebra K (p + q))).comp
    (placeHom K (Fin.castAdd q) (Fin.castAdd_injective p q)).toLinearMap).compl₂
      (placeHom K (Fin.natAdd p) (Fin.natAdd_injective q p)).toLinearMap

theorem tensor_apply {p q : ℕ} (x : ArrowAlgebra K p) (y : ArrowAlgebra K q) :
    tensor K x y = placeHom K (Fin.castAdd q) (Fin.castAdd_injective p q) x *
      placeHom K (Fin.natAdd p) (Fin.natAdd_injective q p) y :=
  rfl

theorem tensor_of {p q : ℕ} (D : StrandDiagram p) (E : StrandDiagram q) :
    tensor K (of K D) (of K E) = of K (D.tensor E) := by
  rw [tensor_apply, placeHom_of, placeHom_of, ← of_mul]
  rfl

/-- The product is the side by side union with the strands joined in pairs. -/
theorem mul_eq_reword_tensor (x y : ArrowAlgebra K n) :
    x * y = reword K (mergeRewire n) (isRewiring_mergeRewire n) (tensor K x y) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
  | hof c D =>
    induction y using induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hof e E =>
      simp only [map_smul, LinearMap.smul_apply, tensor_of, reword_of,
        StrandDiagram.reword_mergeRewire_tensor, smul_mul_assoc, mul_smul_comm]
      rw [← of_mul]
      rfl

/-- Joining respects side by side unions. -/
theorem reword_tensor {p q p' q' : ℕ} {g : Fin p' → List (Fin p)} {h : Fin q' → List (Fin q)}
    (hg : IsRewiring g) (hh : IsRewiring h) (x : ArrowAlgebra K p) (y : ArrowAlgebra K q) :
    reword K (sumRewire g h) (isRewiring_sumRewire hg hh) (tensor K x y) =
      tensor K (reword K g hg x) (reword K h hh y) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hof c D =>
    induction y using induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hof e E =>
      simp only [map_smul, LinearMap.smul_apply, tensor_of, reword_of,
        StrandDiagram.reword_sumRewire_tensor hg hh]

end ArrowAlgebra

end WFoamB
