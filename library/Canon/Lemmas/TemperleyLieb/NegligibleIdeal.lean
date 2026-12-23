import Canon.Lemmas.TemperleyLieb.ThroughIdempotents
import Canon.Lemmas.TemperleyLieb.Turnback
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.TemperleyLieb.TensorIdeal
import Canon.Lemmas.TemperleyLieb.TensorHom
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# Negligible morphisms lie in every ideal that contains the first negligible Jones–Wenzl element

This file reads the formal arguments of `Canon.Lemmas.TemperleyLieb.ThroughIdempotents` in the
Temperley–Lieb category.

* `strandRight`: adding a vertical strand on the right of a morphism, with its compatibility
  with identities and composition.
* `id_mem_span_of_wenzl`: for a family given by Wenzl's recursion and a family `J` of subspaces
  closed under composition and adding a strand that contains `f s`, the identity of every object
  is, modulo `J`, a sum of morphisms that factor through some `f j` with `j < s`.
* `mem_of_isNegligible_of_wenzl`, `mem_of_isNegligible_of_jonesWenzl_mem`: if moreover the
  `f j` with `j < s` are annihilated by the generators and have nonzero Markov trace, then every
  negligible morphism lies in `J`.
* `TensorIdeal.mem_of_isNegligible`: a tensor ideal that contains the Jones–Wenzl element on `s`
  strands contains every negligible morphism, when the Chebyshev values `Δ 0, …, Δ (s - 1)` and
  the traces of the Jones–Wenzl elements on fewer than `s` strands are not zero.
-/

namespace TemperleyLiebB

open CategoryTheory

universe u

section Ring

variable {k : Type u} [CommRing k] {δ : k}

/-- Adding a vertical strand to the right of a morphism of the Temperley–Lieb category, as a
linear map between morphism spaces. -/
noncomputable def strandRight (δ : k) (a b : ℕ) :
    (TLCat.obj k δ a ⟶ TLCat.obj k δ b) →ₗ[k]
      (TLCat.obj k δ (a + 1) ⟶ TLCat.obj k δ (b + 1)) :=
  (tensorLin (k := k)).flip (Finsupp.single (Diagram.id 1) 1)

/-- Adding a strand to an identity gives an identity. -/
theorem strandRight_id (a : ℕ) :
    strandRight δ a a (𝟙 (TLCat.obj k δ a)) = 𝟙 (TLCat.obj k δ (a + 1)) :=
  tensorLin_id_id a 1

/-- Adding a strand is compatible with composition. -/
theorem strandRight_comp {a b c : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
    (y : TLCat.obj k δ b ⟶ TLCat.obj k δ c) :
    strandRight δ a c (x ≫ y) = strandRight δ a b x ≫ strandRight δ b c y := by
  have h := compose_tensorLin δ x y (Finsupp.single (Diagram.id 1) (1 : k))
    (Finsupp.single (Diagram.id 1) (1 : k))
  rw [compose_id_left] at h
  exact h.symm

/-- The last generator of the Temperley–Lieb algebra on `n + 2` strands factors through the
object `n`. -/
theorem exists_comp_eq_gen (δ : k) (n : ℕ) :
    ∃ (x : TLCat.obj k δ (n + 2) ⟶ TLCat.obj k δ n) (y : TLCat.obj k δ n ⟶ TLCat.obj k δ (n + 2)),
      x ≫ y = TL.gen k δ n (Nat.lt_succ_self (n + 1)) := by
  obtain ⟨x, y, hxy⟩ := exists_compose_eq_single_cupCap δ n
  refine ⟨x, y, ?_⟩
  rw [TL.gen_eq, TL.basis_apply]
  exact hxy

/-- One step of Wenzl's recursion, read in the category: if `g = J - c • (J * e * J)`, where `J`
is `F` with a strand added and `e` is the last generator on `n + 2` strands, then `F` with a
strand added is `g` plus a morphism that factors through the object `n`. -/
theorem exists_strandRight_eq_add_comp (n : ℕ)
    (F : TLCat.obj k δ (n + 1) ⟶ TLCat.obj k δ (n + 1))
    (g : TLCat.obj k δ (n + 2) ⟶ TLCat.obj k δ (n + 2)) (c : k)
    (h : g = TL.addStrand k δ (n + 1) F -
      c • (TL.addStrand k δ (n + 1) F * TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
        TL.addStrand k δ (n + 1) F)) :
    ∃ (x : TLCat.obj k δ (n + 2) ⟶ TLCat.obj k δ n)
      (y : TLCat.obj k δ n ⟶ TLCat.obj k δ (n + 2)),
      strandRight δ (n + 1) (n + 1) F = g + x ≫ y := by
  obtain ⟨x, y, hxy⟩ := exists_comp_eq_gen δ n
  refine ⟨c • (strandRight δ (n + 1) (n + 1) F ≫ x), y ≫ strandRight δ (n + 1) (n + 1) F, ?_⟩
  have h1 : (c • (strandRight δ (n + 1) (n + 1) F ≫ x)) ≫ y ≫ strandRight δ (n + 1) (n + 1) F =
      c • (TL.addStrand k δ (n + 1) F * TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
        TL.addStrand k δ (n + 1) F) := by
    rw [Linear.smul_comp, Category.assoc, ← Category.assoc x, hxy]
    rfl
  rw [h1, h]
  exact (sub_add_cancel _ _).symm

/-- **Resolution of the identity in the Temperley–Lieb category, modulo an ideal.** Let `J` be
a family of subspaces of the morphism spaces that is closed under composition on both sides and
under adding a strand on the right, and let `f j` be elements of the Temperley–Lieb algebras
with `f 0 = 1`, `f 1 = 1` that satisfy Wenzl's recursion
`f (j + 2) = F - c j • (F * e * F)`, where `F` is `f (j + 1)` with a strand added and `e` is the
last generator. If `f s` lies in `J` (needed only when `s ≤ n`), then the identity of `n` is,
modulo `J`, a sum of morphisms `u ≫ f j ≫ v` with `j ≤ n` and `j < s`. -/
theorem id_mem_span_of_wenzl
    (J : ∀ a b : ℕ, Submodule k (TLCat.obj k δ a ⟶ TLCat.obj k δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
      (y : TLCat.obj k δ b ⟶ TLCat.obj k δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b)
      (y : TLCat.obj k δ b ⟶ TLCat.obj k δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (hJs : ∀ {a b : ℕ} (x : TLCat.obj k δ a ⟶ TLCat.obj k δ b),
      x ∈ J a b → strandRight δ a b x ∈ J (a + 1) (b + 1))
    (f : ∀ j : ℕ, TLCat.obj k δ j ⟶ TLCat.obj k δ j) (c : ℕ → k)
    (hf0 : f 0 = 𝟙 (TLCat.obj k δ 0)) (hf1 : f 1 = 𝟙 (TLCat.obj k δ 1))
    (hrec : ∀ j, f (j + 2) = TL.addStrand k δ (j + 1) (f (j + 1)) -
      c j • (TL.addStrand k δ (j + 1) (f (j + 1)) * TL.gen k δ j (Nat.lt_succ_self (j + 1)) *
        TL.addStrand k δ (j + 1) (f (j + 1))))
    (s n : ℕ) (hs : s ≤ n → f s ∈ J s s) :
    𝟙 (TLCat.obj k δ n) ∈
      ThroughIdempotents.span (TLCat.obj k δ) (fun a b => (J a b).toAddSubgroup) f s n := by
  refine ThroughIdempotents.id_mem_span (o := TLCat.obj k δ)
    (J := fun a b => (J a b).toAddSubgroup) (fun x y hx => hJl x y hx) (fun x y hy => hJr x y hy)
    (fun a b => (strandRight δ a b).toAddMonoidHom) (fun a => strandRight_id a)
    (fun x y => strandRight_comp x y) (fun x hx => hJs x hx) hf0 (fun _ => ?_) (fun j _ => ?_)
    n hs
  · rw [hf0, hf1]
    exact strandRight_id 0
  · exact exists_strandRight_eq_add_comp j (f (j + 1)) (f (j + 2)) (c j) (hrec j)

end Ring

section Field

variable {K : Type u} [Field K] {δ : K}

/-- **Negligible morphisms lie in every ideal that contains the first negligible idempotent.**
Let `J` be a family of subspaces of the morphism spaces of the Temperley–Lieb category over a
field that is closed under composition on both sides, and let `f j` (`j < s`) be endomorphisms
of the objects `j` that every generator annihilates on both sides and whose Markov trace is not
zero. If the identities of `m` and `n` are, modulo `J`, sums of morphisms that factor through
some `f j` with `j < s`, then every negligible morphism from `m` to `n` lies in `J`. -/
theorem mem_of_isNegligible_of_id_mem_span
    (J : ∀ a b : ℕ, Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (f : ∀ j : ℕ, TLCat.obj K δ j ⟶ TLCat.obj K δ j) (s : ℕ) (hδ : 3 ≤ s → δ ≠ 0)
    (hkill : ∀ j, j < s → ∀ (i : ℕ) (hi : i + 1 < j),
      f j ≫ TL.gen K δ i hi = 0 ∧ TL.gen K δ i hi ≫ f j = 0)
    (htr : ∀ j, j < s → markovTrace K δ j (f j) ≠ 0)
    {m n : ℕ}
    (hm : 𝟙 (TLCat.obj K δ m) ∈
      ThroughIdempotents.span (TLCat.obj K δ) (fun a b => (J a b).toAddSubgroup) f s m)
    (hn : 𝟙 (TLCat.obj K δ n) ∈
      ThroughIdempotents.span (TLCat.obj K δ) (fun a b => (J a b).toAddSubgroup) f s n)
    (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) (hx : IsNegligible K δ x) : x ∈ J m n := by
  have hunit : ∀ j, j < s → 2 ≤ j → IsUnit δ := fun j hj h2 =>
    (hδ (by omega)).isUnit
  have hkl : ∀ j, j < s → ∀ (a : ℕ) (h : a + 1 < j),
      compose δ (Finsupp.single (Diagram.cupCap a h) (1 : K)) (f j) = 0 := by
    intro j hj a h
    have := (hkill j hj a h).2
    rw [TL.gen_eq, TL.basis_apply] at this
    exact this
  have hkr : ∀ j, j < s → ∀ (a : ℕ) (h : a + 1 < j),
      compose δ (f j) (Finsupp.single (Diagram.cupCap a h) (1 : K)) = 0 := by
    intro j hj a h
    have := (hkill j hj a h).1
    rw [TL.gen_eq, TL.basis_apply] at this
    exact this
  refine ThroughIdempotents.mem_of_negligible (o := TLCat.obj K δ)
    (J := fun a b => (J a b).toAddSubgroup) (fun x y hx => hJl x y hx) (fun x y hy => hJr x y hy)
    (fun j => markovTrace K δ j) (fun x y => markovTrace_comp_comm x y) ?_ ?_ htr hm hn x
    ((isNegligible_iff_comp x).mp hx)
  · intro i j hi hj hij y
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have h0 : y ≫ f j = 0 := compose_eq_zero_of_lt (hunit j hj) h (f j) (hkl j hj) y
      rw [h0, Limits.comp_zero]
    · have h0 : f i ≫ y = 0 := compose_eq_zero_of_lt' (hunit i hi) h (f i) (hkr i hi) y
      rw [← Category.assoc, h0, Limits.zero_comp]
  · intro i hi y
    have key : ∀ z : Diagram i i →₀ K, ∃ c : K, compose δ z (f i) = c • f i := fun z =>
      ⟨z (Diagram.id i), compose_eq_smul_of_forall_gen' (hunit i hi) (f i) (hkl i hi) z⟩
    obtain ⟨c₁, h1⟩ := key y
    obtain ⟨c₂, h2⟩ := key (f i)
    have h1' : y ≫ f i = c₁ • f i := h1
    have h2' : f i ≫ f i = c₂ • f i := h2
    exact ⟨c₁ * c₂, by rw [h1', Linear.comp_smul, h2', smul_smul]⟩

/-- **Negligible morphisms and Wenzl's recursion.** Let `J` be a family of subspaces of the
morphism spaces of the Temperley–Lieb category over a field, closed under composition on both
sides and under adding a strand on the right. Let `f j` be given by Wenzl's recursion, and
suppose that for `j < s` every generator annihilates `f j` on both sides and the Markov trace of
`f j` is not zero. If `f s` lies in `J`, then every negligible morphism lies in `J`. -/
theorem mem_of_isNegligible_of_wenzl
    (J : ∀ a b : ℕ, Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (hJs : ∀ {a b : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b),
      x ∈ J a b → strandRight δ a b x ∈ J (a + 1) (b + 1))
    (f : ∀ j : ℕ, TLCat.obj K δ j ⟶ TLCat.obj K δ j) (c : ℕ → K)
    (hf0 : f 0 = 𝟙 (TLCat.obj K δ 0)) (hf1 : f 1 = 𝟙 (TLCat.obj K δ 1))
    (hrec : ∀ j, f (j + 2) = TL.addStrand K δ (j + 1) (f (j + 1)) -
      c j • (TL.addStrand K δ (j + 1) (f (j + 1)) * TL.gen K δ j (Nat.lt_succ_self (j + 1)) *
        TL.addStrand K δ (j + 1) (f (j + 1))))
    (s : ℕ) (hδ : 3 ≤ s → δ ≠ 0)
    (hkill : ∀ j, j < s → ∀ (i : ℕ) (hi : i + 1 < j),
      f j ≫ TL.gen K δ i hi = 0 ∧ TL.gen K δ i hi ≫ f j = 0)
    (htr : ∀ j, j < s → markovTrace K δ j (f j) ≠ 0) (hs : f s ∈ J s s)
    {m n : ℕ} (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) (hx : IsNegligible K δ x) : x ∈ J m n :=
  mem_of_isNegligible_of_id_mem_span J hJl hJr f s hδ hkill htr
    (id_mem_span_of_wenzl J hJl hJr hJs f c hf0 hf1 hrec s m fun _ => hs)
    (id_mem_span_of_wenzl J hJl hJr hJs f c hf0 hf1 hrec s n fun _ => hs) x hx

/-- **Negligible morphisms and the Jones–Wenzl elements.** Let `J` be a family of subspaces of
the morphism spaces of the Temperley–Lieb category over a field, closed under composition on
both sides and under adding a strand on the right. Suppose that the Chebyshev values
`Δ 0, …, Δ (s - 1)` at the loop value are not zero and that the Jones–Wenzl elements on fewer
than `s` strands have nonzero Markov trace. If the Jones–Wenzl element on `s` strands lies in
`J`, then every negligible morphism lies in `J`. -/
theorem mem_of_isNegligible_of_jonesWenzl_mem
    (J : ∀ a b : ℕ, Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b))
    (hJl : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), x ∈ J a b → x ≫ y ∈ J a c)
    (hJr : ∀ {a b c : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
      (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c), y ∈ J b c → x ≫ y ∈ J a c)
    (hJs : ∀ {a b : ℕ} (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b),
      x ∈ J a b → strandRight δ a b x ∈ J (a + 1) (b + 1))
    (s : ℕ) (hΔ : ∀ j : ℕ, j < s → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (htr : ∀ j, j < s → markovTrace K δ j (jonesWenzl K δ j) ≠ 0)
    (hs : jonesWenzl K δ s ∈ J s s)
    {m n : ℕ} (x : TLCat.obj K δ m ⟶ TLCat.obj K δ n) (hx : IsNegligible K δ x) : x ∈ J m n := by
  have hunit : ∀ j, j < s → ∀ i : ℕ, i < j → IsUnit ((Polynomial.Chebyshev.S K i).eval δ) :=
    fun j hj i hi => (hΔ i (hi.trans hj)).isUnit
  refine mem_of_isNegligible_of_wenzl J hJl hJr hJs (fun j => jonesWenzl K δ j)
    (fun j : ℕ => (Polynomial.Chebyshev.S K j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S K (j + 1)).eval δ)) rfl rfl (fun _ => rfl) s
    (fun h3 => ?_) (fun j hj i hi => ?_) htr hs x hx
  · have h := hΔ 1 (by omega)
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
  · exact ⟨gen_mul_jonesWenzl (hunit j hj) i hi, jonesWenzl_mul_gen (hunit j hj) i hi⟩

/-- **A tensor ideal that contains the first negligible Jones–Wenzl element contains every
negligible morphism.** Suppose that the Chebyshev values `Δ 0, …, Δ (s - 1)` at the loop value
are not zero and that the Jones–Wenzl elements on fewer than `s` strands have nonzero Markov
trace. Then every tensor ideal of the Temperley–Lieb category that contains the Jones–Wenzl
element on `s` strands contains all negligible morphisms. -/
theorem TensorIdeal.mem_of_isNegligible (I : TensorIdeal K δ) (s : ℕ)
    (hΔ : ∀ j : ℕ, j < s → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (htr : ∀ j, j < s → markovTrace K δ j (jonesWenzl K δ j) ≠ 0)
    (hs : jonesWenzl K δ s ∈ I.hom (TLCat.obj K δ s) (TLCat.obj K δ s))
    {a b : TLCat K δ} (x : a ⟶ b) (hx : IsNegligible K δ x) : x ∈ I.hom a b :=
  mem_of_isNegligible_of_jonesWenzl_mem (fun a b => I.hom (TLCat.obj K δ a) (TLCat.obj K δ b))
    (fun _ y hx => I.comp_mem_right y hx) (fun x _ hy => I.comp_mem_left x hy)
    (fun _ hx => I.tensor_mem_right (𝟙 (TLCat.obj K δ 1)) hx) s hΔ htr hs x hx

end Field

end TemperleyLiebB
