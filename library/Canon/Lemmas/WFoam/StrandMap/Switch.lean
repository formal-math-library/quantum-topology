import Canon.Lemmas.WFoam.StrandMap.Sign
import Canon.Lemmas.WFoam.Structure.WordAlgebra

/-!
# The orientation switch and the other maps on strands

The switch of strands commutes with joining strands once the joined lists are reversed along,
with placing and with the sign by tails; it is multiplicative on diagrams with disjoint supports.
On a strand that carries tails only, the order of these tails is immaterial by TC, so switching
it is the sign by tails.

## Main results

* `WFoamB.ArrowAlgebra.switchStrands_reword`, `switchStrands_placeHom`,
  `switchStrands_switchStrands`, `switchStrands_mul_of_supported`.
* `WFoamB.ArrowAlgebra.of_eq_of_perm_tails`, `switchStrands_of_eq_tailSign`.
-/

namespace WFoamB

variable {n m k : ℕ}

namespace StrandDiagram

/-- The number of ends on `S` after joining strands is that on the strands joined into `S`. -/
theorem endsOn_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) {S : Fin m → Bool}
    {T : Fin n → Bool} (hT : ∀ q, ∀ i ∈ g q, T i = S q) (D : StrandDiagram n) :
    endsOn S (D.reword g) = endsOn T D := by
  unfold endsOn
  rw [reword_val hg, ← List.flatMap_assoc]
  refine (List.Perm.flatMap_right D.1 ?_).length_eq
  have h1 : ((List.finRange m).filter S).flatMap g =
      ((List.finRange m).flatMap g).filter T := by
    induction List.finRange m with
    | nil => rfl
    | cons q l ih =>
      rw [List.flatMap_cons, List.filter_append, List.filter_cons]
      cases hS : S q
      · rw [List.filter_eq_nil_iff.2 fun i (hi : i ∈ g q) => by simp [hT q i hi, hS]]
        simpa using ih
      · rw [List.filter_eq_self.2 fun i (hi : i ∈ g q) => by simp [hT q i hi, hS]]
        simpa using ih
  rw [h1]
  exact List.Perm.filter _ hg

end StrandDiagram

/-- The lists of a rewiring read backwards on the strands of `S`. -/
def reverseLists (S : Fin m → Bool) (g : Fin m → List (Fin n)) : Fin m → List (Fin n) :=
  fun q => if S q then (g q).reverse else g q

theorem IsRewiring.reverseLists {g : Fin m → List (Fin n)} (hg : IsRewiring g)
    (S : Fin m → Bool) : IsRewiring (reverseLists S g) := by
  refine List.Perm.trans (List.Perm.flatMap_left _ fun q _ => ?_) hg
  unfold WFoamB.reverseLists
  split_ifs
  · exact List.reverse_perm _
  · rfl

theorem reverseLists_collect {f : Fin k → Fin n} (hf : Function.Injective f)
    (S : Fin n → Bool) : reverseLists S (collect f) = collect f := by
  funext q
  unfold reverseLists
  have h := length_collect_le hf q
  rcases hq : collect f q with _ | ⟨i, _ | ⟨j, l⟩⟩
  · simp
  · simp
  · simp [hq] at h

namespace ArrowAlgebra

variable {K : Type*} [Field K]

/-- **Switching joined strands**: switch the strands that are joined and join them in reverse. -/
theorem switchStrands_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) {S : Fin m → Bool}
    {T : Fin n → Bool} (hT : ∀ q, ∀ i ∈ g q, T i = S q) (x : ArrowAlgebra K n) :
    switchStrands K S (reword K g hg x) =
      reword K (reverseLists S g) (hg.reverseLists S) (switchStrands K T x) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, reword_of, switchStrands_of, StrandDiagram.endsOn_reword hg hT]
    congr 3
    apply Subtype.ext
    rw [StrandDiagram.reverseOn_val, StrandDiagram.reword_val hg,
      StrandDiagram.reword_val (hg.reverseLists S), StrandDiagram.reverseOn_val]
    funext q
    unfold WFoamB.reverseLists
    cases hS : S q
    · simp only [Bool.false_eq_true, if_false]
      exact List.flatMap_congr fun i hi => by simp [hT q i hi, hS]
    · simp only [if_true, List.reverse_flatMap]
      exact List.flatMap_congr fun i hi => by simp [hT q i (List.mem_reverse.1 hi), hS]

/-- Switching commutes with placing. -/
theorem switchStrands_placeHom (f : Fin k → Fin n) (hf : Function.Injective f)
    (S : Fin n → Bool) (x : ArrowAlgebra K k) :
    switchStrands K S (placeHom K f hf x) = placeHom K f hf (switchStrands K (S ∘ f) x) := by
  rw [placeHom_apply, placeHom_apply, switchStrands_reword (T := S ∘ f) _ fun q i hi => ?_]
  · congr 1
    congr 1
    exact reverseLists_collect hf S
  · have : f i = q := by simpa [collect] using hi
    rw [Function.comp_apply, this]

/-- Switching twice switches the strands switched once. -/
theorem switchStrands_switchStrands (S T : Fin n → Bool) (x : ArrowAlgebra K n) :
    switchStrands K S (switchStrands K T x) =
      switchStrands K (fun i => S i != T i) x := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    have key : ∀ l : List (Fin n), ((l.filter S).flatMap (D.reverseOn T).1).length +
        ((l.filter T).flatMap D.1).length ≡
        ((l.filter fun i => S i != T i).flatMap D.1).length [MOD 2] := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [StrandDiagram.reverseOn_val] at ih ⊢
        simp only [List.filter_cons]
        cases hS : S a <;> cases hT : T a <;> simp [List.flatMap_cons, hT] <;>
          simp only [Nat.ModEq, List.length_flatMap] at ih ⊢ <;> omega
    simp only [map_smul, switchStrands_of, smul_smul]
    congr 1
    · rw [mul_assoc, ← pow_add]
      congr 1
      refine neg_one_pow_congr ?_
      have := key (List.finRange n)
      unfold StrandDiagram.endsOn at *
      rw [Nat.add_comm]
      simp only [Nat.ModEq] at this
      rw [Nat.even_iff, Nat.even_iff, this]
    · congr 1
      apply Subtype.ext
      simp only [StrandDiagram.reverseOn_val]
      funext i
      cases S i <;> cases T i <;> simp

/-- Switching no strand changes nothing. -/
theorem switchStrands_false (x : ArrowAlgebra K n) :
    switchStrands K (fun _ => false) x = x := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    rw [map_smul, switchStrands_of]
    have h1 : StrandDiagram.endsOn (fun _ => false) D = 0 := by simp [StrandDiagram.endsOn]
    have h2 : D.reverseOn (fun _ => false) = D :=
      Subtype.ext (by rw [StrandDiagram.reverseOn_val]; simp)
    rw [h1, h2, pow_zero, one_smul]

/-- Switching commutes with the sign by tails. -/
theorem switchStrands_tailSign (S T : Fin n → Bool) (x : ArrowAlgebra K n) :
    switchStrands K S (tailSign K T x) = tailSign K T (switchStrands K S x) := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, switchStrands_of, tailSign_of]
    rw [smul_comm ((-1 : K) ^ D.endsOn S)]
    congr 2
    unfold StrandDiagram.tailsOn
    congr 1
    rw [StrandDiagram.reverseOn_val]
    refine (List.Perm.countP_eq _ ?_).symm
    refine List.Perm.flatMap_left _ fun i _ => ?_
    split_ifs
    · exact List.reverse_perm _
    · rfl

variable (K) in
/-- The combinations of diagrams without ends off the strands of `P`. -/
noncomputable def supported (P : Fin n → Prop) : Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {x | ∃ D : StrandDiagram n, (∀ i, ¬ P i → D.1 i = []) ∧ of K D = x}

theorem placeHom_mem_supported {f : Fin k → Fin n} (hf : Function.Injective f)
    {P : Fin n → Prop} (hP : ∀ j, P (f j)) (x : ArrowAlgebra K k) :
    placeHom K f hf x ∈ supported K P := by
  induction x using induction_of with
  | h0 => simp
  | hadd a b ha hb => simpa only [map_add] using add_mem ha hb
  | hof c D =>
    rw [map_smul, placeHom_of]
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, fun i hi => ?_, rfl⟩)
    rw [StrandDiagram.reword_val (isRewiring_collect f)]
    refine List.flatMap_eq_nil_iff.2 fun j hj => absurd ?_ hi
    have : f j = i := by simpa [collect] using hj
    exact this ▸ hP j

theorem mul_mem_supported {P : Fin n → Prop} {x y : ArrowAlgebra K n} (hx : x ∈ supported K P)
    (hy : y ∈ supported K P) : x * y ∈ supported K P := by
  unfold supported at *
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨D, hD, rfl⟩ := ha
      obtain ⟨E, hE, rfl⟩ := hb
      refine Submodule.subset_span ⟨D * E, fun i hi => ?_, of_mul K D E⟩
      change (StrandDiagram.stack D E).1 i = []
      rw [StrandDiagram.stack_val]
      simp [hD i hi, hE i hi]
    | zero => simp
    | add b b' _ _ h h' => simpa only [mul_add] using add_mem h h'
    | smul c b _ h => simpa only [mul_smul_comm] using Submodule.smul_mem _ c h
  | zero => simp
  | add a a' _ _ h h' => simpa only [add_mul] using add_mem h h'
  | smul c a _ h => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c h

theorem one_mem_supported (P : Fin n → Prop) : (1 : ArrowAlgebra K n) ∈ supported K P := by
  refine Submodule.subset_span ⟨1, fun i _ => rfl, ?_⟩
  rw [of, ← MonoidAlgebra.one_def, map_one]

/-- Switching is multiplicative on combinations with disjoint supports. -/
theorem switchStrands_mul_of_supported {P Q : Fin n → Prop} (hPQ : ∀ i, P i → ¬ Q i)
    (S : Fin n → Bool) {x y : ArrowAlgebra K n} (hx : x ∈ supported K P)
    (hy : y ∈ supported K Q) :
    switchStrands K S (x * y) = switchStrands K S x * switchStrands K S y := by
  classical
  unfold supported at *
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨D, hD, rfl⟩ := ha
      obtain ⟨E, hE, rfl⟩ := hb
      simp only [← of_mul, switchStrands_of, smul_mul_smul_comm, ← pow_add]
      have hd : (D.reverseOn S).degree = D.degree := StrandDiagram.degree_reverseOn S D
      congr 2
      · unfold StrandDiagram.endsOn
        change (((List.finRange n).filter S).flatMap (StrandDiagram.stack D E).1).length = _
        rw [StrandDiagram.stack_val]
        induction (List.finRange n).filter S with
        | nil => rfl
        | cons i l ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
          omega
      · apply Subtype.ext
        change ((StrandDiagram.stack D E).reverseOn S).1 =
          (StrandDiagram.stack (D.reverseOn S) (E.reverseOn S)).1
        rw [StrandDiagram.reverseOn_val, StrandDiagram.stack_val, StrandDiagram.stack_val, hd,
          StrandDiagram.reverseOn_val, StrandDiagram.reverseOn_val]
        funext i
        by_cases hi : P i
        · simp [hE i (hPQ i hi)]
        · cases hS : S i <;> simp [hD i hi, hS]
    | zero => simp
    | add b b' _ _ h h' => simp only [mul_add, map_add, h, h']
    | smul c b _ h => simp only [mul_smul_comm, map_smul, h]
  | zero => simp
  | add a a' _ _ h h' => simp only [add_mul, map_add, h, h']
  | smul c a _ h => simp only [smul_mul_assoc, map_smul, h]

open StrandWords in
/-- **TC**: the order of the tails on a strand that carries tails only is immaterial. -/
theorem of_eq_of_perm_tails {D D' : StrandDiagram n}
    (h : ∀ j, D'.1 j = D.1 j ∨ ((D'.1 j).Perm (D.1 j) ∧ ∀ z ∈ D.1 j, z.isLeft = true)) :
    of K D' = of K D := by
  classical
  -- one strand at a time
  have step : ∀ (i : Fin n) {l l' : List Letter}, l.Perm l' →
      (∀ z ∈ l, z.isLeft = true) → ∀ p q : Words n,
      wordClass K (p * Pi.mulSingle i (FreeMonoid.ofList l) * q) =
        wordClass K (p * Pi.mulSingle i (FreeMonoid.ofList l') * q) := by
    intro i l l' hp
    induction hp with
    | nil => intros; rfl
    | @cons x l l' _ ih =>
      intro hl p q
      have e : ∀ t : List Letter, Pi.mulSingle i (FreeMonoid.ofList (x :: t)) =
          (point i x : Words n) * Pi.mulSingle i (FreeMonoid.ofList t) := fun t => by
        rw [point, ← Pi.mulSingle_mul]
        rfl
      rw [e, e, ← mul_assoc p, ← mul_assoc p]
      exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ q
    | swap x y l =>
      intro hl p q
      have e : ∀ u v : Letter, Pi.mulSingle i (FreeMonoid.ofList (u :: v :: l)) =
          (point i u : Words n) * point i v * Pi.mulSingle i (FreeMonoid.ofList l) := fun u v => by
        rw [point, point, ← Pi.mulSingle_mul, ← Pi.mulSingle_mul]
        rfl
      obtain ⟨a, rfl⟩ := Sum.isLeft_iff.1 (hl y (by simp))
      obtain ⟨b, rfl⟩ := Sum.isLeft_iff.1 (hl x (by simp))
      rw [e, e]
      simp only [← mul_assoc]
      have := wordClass_comm_tails K p (Pi.mulSingle i (FreeMonoid.ofList l) * q) i a b
      simpa only [← mul_assoc] using this
    | trans h1 _ ih1 ih2 =>
      intro hl p q
      exact (ih1 hl p q).trans (ih2 (fun z hz => hl z (h1.mem_iff.2 hz)) p q)
  -- change the strands of a finite set
  have main : ∀ s : Finset (Fin n),
      wordClass K (fun j => FreeMonoid.ofList (if j ∈ s then D'.1 j else D.1 j)) =
        wordClass K fun j => FreeMonoid.ofList (D.1 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [← ih]
      rcases h i with he | ⟨hp, hl⟩
      · congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi, he]
        · simp [hj]
      · set u : Words n := Function.update
          (fun j => FreeMonoid.ofList (if j ∈ s then D'.1 j else D.1 j)) i 1
        have hu : ∀ t : List Letter, u * Pi.mulSingle i (FreeMonoid.ofList t) * 1 =
            fun j => if j = i then FreeMonoid.ofList t
              else FreeMonoid.ofList (if j ∈ s then D'.1 j else D.1 j) := fun t => by
          funext j
          by_cases hj : j = i
          · subst hj; simp [u]
          · simp [u, hj]
        have := step i hp (fun z hz => hl z (hp.mem_iff.1 hz)) u 1
        rw [hu, hu] at this
        refine (congrArg (wordClass K) ?_).trans (this.trans (congrArg (wordClass K) ?_))
        · funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        · funext j
          by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [hj]
  have := main Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  rwa [wordClass_diagram, wordClass_diagram] at this

/-- Switching a strand that carries tails only is the sign by tails. -/
theorem switchStrands_of_eq_tailSign (S : Fin n → Bool) (D : StrandDiagram n)
    (h : ∀ i, S i = true → ∀ z ∈ D.1 i, z.isLeft = true) :
    switchStrands K S (of K D) = tailSign K S (of K D) := by
  rw [switchStrands_of, tailSign_of]
  congr 1
  · congr 1
    unfold StrandDiagram.endsOn StrandDiagram.tailsOn
    refine (List.countP_eq_length.2 fun z hz => ?_).symm
    obtain ⟨i, hi, hz⟩ := List.mem_flatMap.1 hz
    exact h i (List.mem_filter.1 hi).2 z hz
  · refine of_eq_of_perm_tails fun j => ?_
    rw [StrandDiagram.reverseOn_val]
    cases hS : S j
    · exact Or.inl (by simp [hS])
    · exact Or.inr ⟨by simp [hS], h j hS⟩

end ArrowAlgebra

end WFoamB
