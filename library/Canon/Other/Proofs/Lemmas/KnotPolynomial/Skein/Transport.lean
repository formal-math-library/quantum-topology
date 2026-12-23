import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Function
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Smoothing

/-!
# Independence of the base points

At the next level of the induction, the solution of the skein equations that is right on the
patterns ascending along one traversal is right on those ascending along the traversal with one
base point moved. Only the skein relation between a knot and a trivial link of two components is
used.
-/

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X] {R : Type*} [CommRing R]

section Lists

variable {S : Finset X} {o : X → Bool}

/-- Erasing a crossing and choosing its upper visit to be the later one gives an ascending
pattern. -/
lemma IsAscending.of_erase {x : X} {l₁ l₂ : List (X × Bool)}
    (hnd : (l₁ ++ (x, o x) :: l₂).Nodup) (h : IsAscending (S.erase x) o (l₁ ++ (x, o x) :: l₂))
    (hl₂ : (x, !o x) ∉ l₂) : IsAscending S o (l₁ ++ (x, o x) :: l₂) := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  refine List.pairwise_append.2 ?_
  simp only [IsAscending, List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := h
  have hl₁ : ∀ a ∈ l₁, a.1 = x → a.2 = !o x := by
    rintro ⟨y, c⟩ ha rfl
    rcases Bool.eq_or_eq_not c (o y) with rfl | rfl
    · exact absurd rfl (hnd.2.2 _ ha _ (Or.inl rfl))
    · rfl
  have hl₂' : ∀ a ∈ l₂, a.1 ≠ x := fst_ne_of_notMem hnd.2.1.1 hl₂
  refine ⟨?_, List.pairwise_cons.2 ⟨?_, ?_⟩, ?_⟩
  · have hn : l₁.Pairwise (fun a b => a ≠ b) := hnd.1
    refine (h₁.and hn).imp_of_mem fun {a b} ha hb hab he hS => ?_
    rcases eq_or_ne a.1 x with hax | hax
    · exact absurd (Prod.ext he ((hl₁ a ha hax).trans (hl₁ b hb (he ▸ hax)).symm)) hab.2
    · exact hab.1 he (Finset.mem_erase.2 ⟨hax, hS⟩)
  · exact fun a ha he _ => absurd he.symm (hl₂' a ha)
  · exact h₃.imp_of_mem fun {a b} ha _ hab he hS =>
      hab he (Finset.mem_erase.2 ⟨hl₂' a ha, hS⟩)
  · intro a ha b hb he hS
    rcases eq_or_ne a.1 x with hax | hax
    · rcases List.mem_cons.1 hb with rfl | hb'
      · rw [hax]
      · exact absurd (he ▸ hax) (hl₂' b hb')
    · exact h₄ a ha b hb he (Finset.mem_erase.2 ⟨hax, hS⟩)

end Lists

variable {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
  {σ : Equiv.Perm (X × Bool)} {S : Finset X}

/-- Solutions of the skein equations pass the value `g` on from the patterns ascending along `ts`
to those ascending along `ts'`. -/
def Transports (v : Rˣ) (z : R) (g : ℕ → R)
    (F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R) (σ : Equiv.Perm (X × Bool))
    (S : Finset X) (ts ts' : List (List (X × Bool))) : Prop :=
  ∀ f, SolvesSkein v⁻¹ (-v) S (smoothTerm z F σ S) f → DependsOn f (S : Set X) → ∀ o o',
    IsAscending S o ts.flatten → IsAscending S o' ts'.flatten → f o = g (numCycles σ) →
      f o' = g (numCycles σ)

/-- Transports compose. -/
lemma Transports.trans {ts₁ ts₂ ts₃ : List (List (X × Bool))} (h₁ : Transports v z g F σ S ts₁ ts₂)
    (h₂ : Transports v z g F σ S ts₂ ts₃) (hnd : ts₂.flatten.Nodup) :
    Transports v z g F σ S ts₁ ts₃ := fun f hf hdep _ _ ho ho' hfo =>
  h₂ f hf hdep _ _ (isAscending_ascendingPattern S hnd) ho'
    (h₁ f hf hdep _ _ ho (isAscending_ascendingPattern S hnd) hfo)

/-- A traversal transports values to itself. -/
lemma transports_refl {ts : List (List (X × Bool))} (hts : IsTraversal σ ts) :
    Transports v z g F σ S ts ts := fun f _ hdep o o' ho ho' hfo => by
  rw [hdep (ho'.eqOn ho hts.complete)]; exact hfo

/-- The smoothed values of a skein function give compatible skein equations one level up. -/
lemma IsSkeinFunction.isCompatible (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S)
    (hn : S.card ≤ n + 1) : IsCompatible v⁻¹ (-v) S (smoothTerm z F σ S) := by
  intro x hx y hy hxy o hox hoy
  have hcard : ∀ w ∈ S, (S.erase w).card ≤ n := fun w hw => by
    rw [Finset.card_erase_of_mem hw]; omega
  have e₁ := hF.skein _ _ (hS.smooth hx) (hcard x hx) y (Finset.mem_erase.2 ⟨hxy.symm, hy⟩) o hoy
  have e₂ := hF.skein _ _ (hS.smooth hy) (hcard y hy) x (Finset.mem_erase.2 ⟨hxy, hx⟩) o hox
  simp only [smoothTerm, smoothPerm_comm σ hxy, Finset.erase_right_comm (a := x) (b := y)] at e₁
  simp only [smoothTerm] at e₂ ⊢
  linear_combination z * e₁ - z * e₂

/-- The smoothed values depend only on the pattern at the live crossings. -/
lemma IsSkeinFunction.dependsOn_smoothTerm (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S)
    (hn : S.card ≤ n + 1) : ∀ x ∈ S, DependsOn (smoothTerm z F σ S x) (S : Set X) := by
  intro x hx o o' h
  have hcard : (S.erase x).card ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
  simp only [smoothTerm]
  rw [hF.dependsOn _ _ (hS.smooth hx) hcard fun i hi => h i (Finset.mem_of_mem_erase hi)]

variable [Finite X]

/-- Moving the base point of one component past one visit. -/
lemma transports_rotate (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)
    (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S) (hn : S.card ≤ n + 1)
    {pre post : List (List (X × Bool))} {w : X × Bool} {rest : List (X × Bool)}
    (hts : IsTraversal σ (pre ++ (w :: rest) :: post)) :
    Transports v z g F σ S (pre ++ (w :: rest) :: post) (pre ++ (rest ++ [w]) :: post) := by
  intro f hf hdep o o' ho ho' hfo
  have hblock : IsBlock σ (w :: rest) := hts.isBlock _ (by simp)
  have hts' := hts.replace_block hblock.rotate (List.perm_append_singleton w rest)
  have hflat : (pre ++ (w :: rest) :: post).flatten =
      pre.flatten ++ ([w] ++ rest) ++ post.flatten := by simp
  have hflat' : (pre ++ (rest ++ [w]) :: post).flatten =
      pre.flatten ++ (rest ++ [w]) ++ post.flatten := by simp
  rw [hflat] at ho
  by_cases hc : w.1 ∈ S ∧ (w.1, !w.2) ∈ rest
  swap
  · have ho₂ : IsAscending S o (pre ++ (rest ++ [w]) :: post).flatten := by
      rw [hflat']
      refine ho.swap_middle fun a ha b hb he hS' => ?_
      obtain rfl : a = w := by simpa using ha
      rcases Bool.eq_or_eq_not b.2 a.2 with hb' | hb'
      · have hnd := hts.nodup
        rw [hflat] at hnd
        simp only [List.nodup_append, List.singleton_append, List.nodup_cons] at hnd
        exact hnd.1.2.1.1 (by rwa [← Prod.ext he.symm hb'])
      · exact hc ⟨hS', by rwa [← hb', show (a.1, b.2) = b from Prod.ext he rfl]⟩
    rw [hdep (ho'.eqOn ho₂ hts'.complete), hfo]
  obtain ⟨x, b⟩ := w
  obtain ⟨hx, hmem⟩ := hc
  simp only at hx hmem
  obtain ⟨I, J, rfl⟩ := List.append_of_mem hmem
  set P := pre.flatten with hP
  set Q := post.flatten with hQ
  have hnd : (P ++ (((x, b) :: (I ++ (x, !b) :: J))) ++ Q).Nodup := by
    simpa [hP, hQ] using hts.nodup
  have hndb : ((x, b) :: (I ++ (x, !b) :: J)).Nodup := hnd.of_append_left.of_append_right
  have hox : o x = !b := by
    have h := (isAscending_append.1 (isAscending_append.1 ho).1).2.1
    exact (isAscending_append.1 h).2.2 (x, b) (by simp) (x, !b) (by simp) rfl hx
  obtain ⟨hI, hJ⟩ := hblock.smoothPerm_self hndb
  set τ := smoothPerm σ x
  have hτ : IsTraversal τ (pre ++ (I ++ [(x, !b)]) :: (J ++ [(x, b)]) :: post) := by
    have := IsTraversal.smoothPerm (x := x) (pre := pre) (post := post)
      (mid := [(x, b) :: (I ++ (x, !b) :: J)]) (mid' := [I ++ [(x, !b)], J ++ [(x, b)]])
      (by simpa using hts)
      (fun c => by rcases Bool.eq_or_eq_not c b with rfl | rfl <;> simp) (by simp [hI, hJ, τ]) ?_
    · simpa using this
    · simp only [List.flatten_cons, List.flatten_nil, ← Multiset.coe_eq_coe,
        ← Multiset.coe_add, ← Multiset.cons_coe]
      simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
      abel
  have ho₁ : IsAscending (S.erase x) o (pre ++ (I ++ [(x, !b)]) :: (J ++ [(x, b)]) ::
      post).flatten := by
    have := (ho.mono (Finset.erase_subset x S)).swap_middle fun a ha c _ _ => by
      obtain rfl : a = (x, b) := by simpa using ha
      simp
    simpa [List.append_assoc] using this
  have hcard : (S.erase x).card ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
  have hval := hF.value τ (S.erase x) _ o (hS.smooth hx) hcard hτ ho₁
  have hlen : numCycles τ = numCycles σ + 1 := by
    rw [← hτ.length_eq, ← hts.length_eq]; simp; omega
  have hpos : 1 ≤ numCycles σ := by rw [← hts.length_eq]; simp; omega
  set o₁ := switchAt o x with ho₁def
  have ho₂ : IsAscending S o₁ (pre ++ ((I ++ (x, !b) :: J) ++ [(x, b)]) :: post).flatten := by
    have hb : o₁ x = b := by simp [ho₁def, hox]
    have e : (pre ++ ((I ++ (x, !b) :: J) ++ [(x, b)]) :: post).flatten =
        (P ++ (I ++ (x, !b) :: J)) ++ (x, o₁ x) :: Q := by simp [hb, hP, hQ]
    rw [e]
    refine IsAscending.of_erase (e ▸ hts'.nodup) ?_ (fun h => ?_)
    · rw [← e]
      refine IsAscending.congr ?_ fun y hy =>
        switchAt_apply_of_ne (Finset.mem_erase.1 hy).1
      simpa [List.append_assoc] using ho₁
    · rw [hb] at h
      exact (List.nodup_append.1 hnd).2.2 (x, !b) (by simp) (x, !b) h rfl
  rw [hdep (ho'.eqOn ho₂ hts'.complete)]
  have hdepτ := hF.dependsOn τ _ (hS.smooth hx) hcard
  have hgc := hg _ hpos
  cases b
  · have e := hf x hx o₁ (by simp [ho₁def, hox])
    rw [ho₁def, switchAt_switchAt, hfo, ← ho₁def] at e
    have hd : F τ (S.erase x) o₁ = F τ (S.erase x) o := hdepτ fun y hy =>
      switchAt_apply_of_ne (Finset.mem_erase.1 hy).1
    simp only [smoothTerm] at e
    rw [hd, hval, hlen, hgc, Units.val_neg] at e
    exact v⁻¹.isUnit.mul_left_cancel (show (↑v⁻¹ : R) * f o₁ = (↑v⁻¹ : R) * g (numCycles σ) by
      linear_combination e)
  · have e := hf x hx o hox
    rw [hfo, ← ho₁def] at e
    simp only [smoothTerm] at e
    rw [hval, hlen, hgc, Units.val_neg] at e
    exact v.isUnit.mul_left_cancel (show (v : R) * f o₁ = (v : R) * g (numCycles σ) by
      linear_combination -e)

/-- Moving the base point of one component anywhere. -/
lemma transports_rotate_append (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)
    (hF : IsSkeinFunction v z g n F) (hS : IsFlat σ S) (hn : S.card ≤ n + 1)
    {pre post : List (List (X × Bool))} {l m : List (X × Bool)}
    (hts : IsTraversal σ (pre ++ (l ++ m) :: post)) :
    Transports v z g F σ S (pre ++ (l ++ m) :: post) (pre ++ (m ++ l) :: post) := by
  induction l generalizing m with
  | nil => simpa using transports_refl hts
  | cons a l ih =>
    have hts₁ := hts.replace_block (hts.isBlock _ (by simp) : IsBlock σ (a :: (l ++ m))).rotate
      (List.perm_append_singleton a (l ++ m))
    simp only [List.append_assoc] at hts₁
    have h₁ : Transports v z g F σ S (pre ++ ((a :: l) ++ m) :: post)
        (pre ++ (l ++ (m ++ [a])) :: post) := by
      rw [← List.append_assoc l m]; exact transports_rotate hg hF hS hn hts
    have h₂ := ih hts₁
    simp only [List.append_assoc, List.singleton_append] at h₂
    exact h₁.trans h₂ hts₁.nodup

end SkeinState

end Canon
