import Canon.Lemmas.MainEquivalence.Koszul.CochainOrder
import Canon.Lemmas.MainEquivalence.Koszul.FirstOperator
import Canon.Lemmas.MainEquivalence.Koszul.Levels

/-!
# Low levels of powers of filtered operators

If in low levels the cocycles of commuting filtered operators are coboundaries of cochains of the
same level, the same holds for powers of the operators together with further ones.

## Main results

* `Koszul.IsLowAcyclic.append_pow`: powers and further operators.
-/

namespace Koszul

variable {n n' : ℕ} {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {F : ℤ → Submodule A M}

/-! ### The order of the operators -/

theorem reorder_mem_level (σ : Fin n ≃ Fin n') {e : Fin n' → ℤ} {m : ℤ}
    {a : Finset (Fin n') → M} :
    reorder (R := A) σ a ∈ level F (e ∘ σ) m ↔ a ∈ level F e m := by
  rw [mem_level, mem_level]
  refine σ.finsetCongr.forall_congr fun {t} => ?_
  have h1 : (t.map σ.toEmbedding)ᶜ = tᶜ.map σ.toEmbedding := by
    ext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    simp
  rw [Equiv.finsetCongr_apply, h1, Finset.sum_map, reorder_apply]
  refine ⟨fun h => ?_, fun h => zsmul_mem h _⟩
  rw [← orderSign_smul_smul σ t (a (t.map σ.toEmbedding))]
  exact zsmul_mem h _

theorem IsLowAcyclic.comp_equiv {e : Fin n' → ℤ} {f : Fin n' → Module.End A M}
    (h : IsLowAcyclic F e f) (σ : Fin n ≃ Fin n') : IsLowAcyclic F (e ∘ σ) (f ∘ σ) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun m hm b hb hfb => ?_⟩
  obtain ⟨a, rfl⟩ := (reorderEquiv (R := A) σ).surjective b
  have h1 : reorder (R := A) σ (deriv f a) = reorder (R := A) σ 0 :=
    (deriv_reorder σ f a).symm.trans (hfb.trans (map_zero _).symm)
  obtain ⟨c, hc, rfl⟩ := hq m hm a ((reorder_mem_level σ).1 hb)
    ((reorderEquiv (R := A) σ).injective h1)
  exact ⟨_, (reorder_mem_level σ).2 hc, deriv_reorder σ f c⟩

/-! ### The first operator -/

theorem mem_level_iff_parts {e : Fin (n + 1) → ℤ} {m : ℤ} {a : Finset (Fin (n + 1)) → M} :
    a ∈ level F e m ↔ fstPart A a ∈ level F (fun i => e i.succ) (m + e 0) ∧
      sndPart A a ∈ level F (fun i => e i.succ) m := by
  have h1 (t : Finset (Fin n)) : (insert 0 (t.map (Fin.succEmb n)))ᶜ = tᶜ.map (Fin.succEmb n) := by
    ext i
    induction i using Fin.cases <;> simp [Fin.succ_ne_zero]
  have h2 (t : Finset (Fin n)) : (t.map (Fin.succEmb n))ᶜ = insert 0 (tᶜ.map (Fin.succEmb n)) := by
    ext i
    induction i using Fin.cases <;> simp [Fin.succ_ne_zero]
  simp only [mem_level]
  refine ⟨fun h => ⟨fun t => ?_, fun t => ?_⟩, fun h t => ?_⟩
  · have := h (t.map (Fin.succEmb n))
    rwa [h2, Finset.sum_insert (Finset.zero_notMem_map_succ _), Finset.sum_map, ← add_assoc] at this
  · have := h (insert 0 (t.map (Fin.succEmb n)))
    rwa [h1, Finset.sum_map] at this
  · by_cases ht : 0 ∈ t
    · rw [← Finset.insert_map_tailFin ht, h1, Finset.sum_map]
      exact h.2 t.tailFin
    · rw [← Finset.map_tailFin ht, h2, Finset.sum_insert (Finset.zero_notMem_map_succ _),
        Finset.sum_map, ← add_assoc]
      exact h.1 t.tailFin

/-- Low levels are acyclic in terms of pairs of cochains for all operators but the first. -/
theorem isLowAcyclic_iff {e : Fin (n + 1) → ℤ} {f : Fin (n + 1) → Module.End A M} :
    IsLowAcyclic F e f ↔ ∃ q, ∀ m ≤ q, ∀ x ∈ level F (fun i => e i.succ) (m + e 0),
      ∀ y ∈ level F (fun i => e i.succ) m, deriv (fun i => f i.succ) x = 0 →
        (f 0).compLeft _ x = deriv (fun i => f i.succ) y →
          ∃ u ∈ level F (fun i => e i.succ) (m + e 0), ∃ v ∈ level F (fun i => e i.succ) m,
            deriv (fun i => f i.succ) u = x ∧
              (f 0).compLeft _ u - deriv (fun i => f i.succ) v = y := by
  refine exists_congr fun q => forall₂_congr fun m hm => ⟨fun h x hx y hy hfx hfy => ?_,
    fun h a ha hfa => ?_⟩
  · obtain ⟨a, rfl, rfl⟩ := exists_parts_eq A x y
    obtain ⟨c, hc, rfl⟩ := h a (mem_level_iff_parts.2 ⟨hx, hy⟩) (ext_parts (R := A)
      ((fstPart_deriv f a).trans (hfx.trans (map_zero _).symm))
      ((sndPart_deriv f a).trans ((sub_eq_zero.2 hfy).trans (map_zero _).symm)))
    obtain ⟨hc, hc'⟩ := mem_level_iff_parts.1 hc
    exact ⟨_, hc, _, hc', (fstPart_deriv f c).symm, (sndPart_deriv f c).symm⟩
  · obtain ⟨hx, hy⟩ := mem_level_iff_parts.1 ha
    have h1 := (fstPart_deriv f a).symm.trans ((congrArg (fstPart A) hfa).trans (map_zero _))
    have h2 := (sndPart_deriv f a).symm.trans ((congrArg (sndPart A) hfa).trans (map_zero _))
    obtain ⟨u, hu, v, hv, hux, huv⟩ := h _ hx _ hy h1 (sub_eq_zero.1 h2)
    obtain ⟨c, rfl, rfl⟩ := exists_parts_eq A u v
    exact ⟨c, mem_level_iff_parts.2 ⟨hu, hv⟩, ext_parts (R := A)
      ((fstPart_deriv f c).trans hux) ((sndPart_deriv f c).trans huv)⟩

variable {e : Fin n → ℤ} {f : Fin n → Module.End A M}

theorem isLowAcyclic_cons_iff {g : Module.End A M} {l : ℤ} :
    IsLowAcyclic F (Fin.cons l e : Fin (n + 1) → ℤ) (Fin.cons g f : Fin (n + 1) → _) ↔
      ∃ q, ∀ m ≤ q, ∀ x ∈ level F e (m + l), ∀ y ∈ level F e m, deriv f x = 0 →
        g.compLeft _ x = deriv f y → ∃ u ∈ level F e (m + l), ∃ v ∈ level F e m,
          deriv f u = x ∧ g.compLeft _ u - deriv f v = y :=
  isLowAcyclic_iff

theorem compLeft_mem_level {g : Module.End A M} {l : ℤ}
    (hg : ∀ m, ∀ x ∈ F (m + l), g x ∈ F m) {m : ℤ} {a : Finset (Fin n) → M}
    (ha : a ∈ level F e (m + l)) : g.compLeft _ a ∈ level F e m := by
  rw [mem_level] at ha ⊢
  exact fun t => hg _ _ (by simpa only [add_right_comm] using ha t)

/-- **One more operator.** -/
theorem IsLowAcyclic.cons (h : IsLowAcyclic F e f) {g : Module.End A M} {l : ℤ}
    (hg : ∀ m, ∀ x ∈ F (m + l), g x ∈ F m) (hgf : ∀ i, Commute g (f i)) :
    IsLowAcyclic F (Fin.cons l e : Fin (n + 1) → ℤ) (Fin.cons g f : Fin (n + 1) → _) := by
  obtain ⟨q, hq⟩ := h
  refine isLowAcyclic_cons_iff.2 ⟨min q (q - l), fun m hm x hx y hy hfx hfy => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hq (m + l) (by omega) x hx hfx
  have h1 := compLeft_deriv (f := f) (f' := f) (φ := g) fun i x => congr($(hgf i) x)
  obtain ⟨b, hb, hfb⟩ := hq m (by omega) (g.compLeft _ c - y)
    (sub_mem (compLeft_mem_level hg hc) hy) (by rw [map_sub, ← h1, hfy, sub_self])
  exact ⟨c, hc, b, hb, rfl, by rw [hfb, sub_sub_cancel]⟩

/-- **The product of two operators** in the first place. -/
theorem IsLowAcyclic.mul {a b : Module.End A M} {k l : ℤ} (ha : ∀ m, ∀ x ∈ F (m + k), a x ∈ F m)
    (hb : ∀ m, ∀ x ∈ F (m + l), b x ∈ F m) (haf : ∀ i, Commute a (f i))
    (hbf : ∀ i, Commute b (f i))
    (h : IsLowAcyclic F (Fin.cons k e : Fin (n + 1) → ℤ) (Fin.cons a f : Fin (n + 1) → _))
    (h' : IsLowAcyclic F (Fin.cons l e : Fin (n + 1) → ℤ) (Fin.cons b f : Fin (n + 1) → _)) :
    IsLowAcyclic F (Fin.cons (k + l) e : Fin (n + 1) → ℤ)
      (Fin.cons (a * b) f : Fin (n + 1) → _) := by
  obtain ⟨q, hq⟩ := isLowAcyclic_cons_iff.1 h
  obtain ⟨q', hq'⟩ := isLowAcyclic_cons_iff.1 h'
  refine isLowAcyclic_cons_iff.2 ⟨min q (q' - k), fun m hm x hx y hy hfx hfy => ?_⟩
  have h1 := compLeft_deriv (f := f) (f' := f) (φ := a) fun i x => congr($(haf i) x)
  have h2 := compLeft_deriv (f := f) (f' := f) (φ := b) fun i x => congr($(hbf i) x)
  rw [← add_assoc] at hx ⊢
  obtain ⟨c, hc, c', hc', hcx, hcy⟩ := hq m (by omega) (b.compLeft _ x) (compLeft_mem_level hb hx)
    y hy (by rw [← h2, hfx, map_zero]) hfy
  obtain ⟨u, hu, u', hu', rfl, hux⟩ := hq' (m + k) (by omega) x hx c hc hfx hcx.symm
  refine ⟨u, hu, a.compLeft _ u' + c', add_mem (compLeft_mem_level ha hu') hc', rfl, ?_⟩
  rw [← hcy, ← hux, map_add, map_sub, h1, sub_sub]
  rfl

theorem pow_apply_mem {a : Module.End A M} {l : ℤ} (ha : ∀ m, ∀ x ∈ F (m + l), a x ∈ F m) (k : ℕ)
    (m : ℤ) (x : M) (hx : x ∈ F (m + k * l)) : (a ^ k) x ∈ F m := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ]
    exact ih _ (ha _ _ (by rwa [add_assoc, ← add_one_mul, ← Nat.cast_succ]))

/-- **A power of the first operator.** -/
theorem IsLowAcyclic.pow {a : Module.End A M} {l : ℤ} (ha : ∀ m, ∀ x ∈ F (m + l), a x ∈ F m)
    (haf : ∀ i, Commute a (f i))
    (h : IsLowAcyclic F (Fin.cons l e : Fin (n + 1) → ℤ) (Fin.cons a f : Fin (n + 1) → _)) (k : ℕ) :
    IsLowAcyclic F (Fin.cons (k * l) e : Fin (n + 1) → ℤ)
      (Fin.cons (a ^ k) f : Fin (n + 1) → _) := by
  induction k with
  | zero =>
    refine isLowAcyclic_cons_iff.2 ⟨0, fun m _ x _ y hy _ hfy => ⟨y, ?_, 0, zero_mem _, ?_, ?_⟩⟩
    · rwa [Nat.cast_zero, zero_mul, add_zero]
    · exact hfy.symm
    · rw [map_zero, sub_zero]
      rfl
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul (pow_apply_mem ha k) ha (fun i => (haf i).pow_left k) haf h

/-! ### All operators -/

theorem cons_tail_comp_swap {B : Type*} (b : Fin (n + 1) → B) (i : Fin (n + 1)) (x : B) :
    (Fin.cons x (Fin.tail (b ∘ Equiv.swap 0 i)) : Fin (n + 1) → B) ∘ Equiv.swap 0 i =
      Function.update b i x := by
  rw [← Fin.update_cons_zero ((b ∘ Equiv.swap 0 i) 0), Fin.cons_self_tail,
    Function.update_comp_equiv, Function.comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self,
    Equiv.symm_swap, Equiv.swap_apply_left]
  rfl

/-- **A power of any operator.** -/
theorem IsLowAcyclic.update_pow (h : IsLowAcyclic F e f) (i : Fin n)
    (hf : ∀ m, ∀ x ∈ F (m + e i), f i x ∈ F m) (hff : ∀ j, Commute (f i) (f j)) (k : ℕ) :
    IsLowAcyclic F (Function.update e i (k * e i)) (Function.update f i (f i ^ k)) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h1 : Equiv.swap 0 i 0 = i := Equiv.swap_apply_left 0 i
    have h2 := h.comp_equiv (Equiv.swap 0 i)
    rw [← Fin.cons_self_tail (e ∘ _), ← Fin.cons_self_tail (f ∘ _)] at h2
    have h3 := (h2.pow (by simpa using hf) (fun j => by simpa [Fin.tail] using hff _) k).comp_equiv
      (Equiv.swap 0 i)
    rwa [cons_tail_comp_swap, cons_tail_comp_swap, Function.comp_apply, Function.comp_apply,
      h1] at h3

/-- **Powers** of filtered operators. -/
theorem IsLowAcyclic.pi_pow (hf : ∀ m i, ∀ x ∈ F (m + e i), f i x ∈ F m)
    (hff : ∀ i j, Commute (f i) (f j)) (h : IsLowAcyclic F e f) (k : Fin n → ℕ) :
    IsLowAcyclic F (fun i => k i * e i) fun i => f i ^ k i := by
  have h1 (s : Finset (Fin n)) : IsLowAcyclic F (s.piecewise (fun i => k i * e i) e)
      (s.piecewise (fun i => f i ^ k i) f) := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert i s hi ih =>
      have h2 := ih.update_pow i (by simpa [hi] using fun m => hf m i) (fun j => ?_) (k i)
      · rwa [Finset.piecewise_insert, Finset.piecewise_insert,
          ← Finset.piecewise_eq_of_notMem s _ e hi, ← Finset.piecewise_eq_of_notMem s _ f hi]
      · rw [Finset.piecewise_eq_of_notMem s _ f hi]
        by_cases hj : j ∈ s
        · rw [Finset.piecewise_eq_of_mem s _ _ hj]
          exact (hff i j).pow_right _
        · rw [Finset.piecewise_eq_of_notMem s _ _ hj]
          exact hff i j
  simpa using h1 Finset.univ

/-- **Further operators.** -/
theorem IsLowAcyclic.append {d : ℕ} {g : Fin d → Module.End A M} {e' : Fin d → ℤ}
    (hgg : ∀ i j, Commute (g i) (g j)) (hgf : ∀ i j, Commute (g i) (f j))
    (hg : ∀ m i, ∀ x ∈ F (m + e' i), g i x ∈ F m) (h : IsLowAcyclic F e f) :
    IsLowAcyclic F (Fin.append e' e) (Fin.append g f) := by
  induction d with
  | zero =>
    have h1 := h.comp_equiv (finCongr (Nat.zero_add n))
    rwa [Fin.append_left_nil e' e rfl, Fin.append_left_nil g f rfl]
  | succ d ih =>
    rw [← Fin.cons_self_tail e', ← Fin.cons_self_tail g, Fin.append_cons, Fin.append_cons]
    refine ((ih (fun _ _ => hgg _ _) (fun _ => hgf _) fun m _ => hg m _).cons (fun m => hg m 0)
      (Fin.addCases (fun i => ?_) fun i => ?_)).comp_equiv (finCongr (Nat.add_right_comm d 1 n))
    · rw [Fin.append_left]
      exact hgg 0 _
    · rw [Fin.append_right]
      exact hgf 0 i

/-- **Powers and further operators** keep low levels acyclic. -/
theorem IsLowAcyclic.append_pow {d : ℕ} {g : Fin d → Module.End A M} {e' : Fin d → ℤ}
    (hfg : ∀ i j, Commute (Fin.append g f i) (Fin.append g f j))
    (hf : ∀ m i, ∀ x ∈ F (m + e i), f i x ∈ F m) (hg : ∀ m i, ∀ x ∈ F (m + e' i), g i x ∈ F m)
    (h : IsLowAcyclic F e f) (k : Fin (d + n) → ℕ) :
    IsLowAcyclic F (fun i => k i * Fin.append e' e i) fun i => Fin.append g f i ^ k i :=
  (h.append (fun i j => by simpa using hfg (.castAdd n i) (.castAdd n j))
    (fun i j => by simpa using hfg (.castAdd n i) (.natAdd d j)) hg).pi_pow
    (fun m => Fin.addCases (by simpa using hg m) (by simpa using hf m)) hfg k

end Koszul
