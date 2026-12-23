import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Corner
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Relabel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CornerMap

/-!
# `T^lam` and the cyclotomic quotient for finitely many colours

With finitely many black colours the extended datum only matters on the colours `I ⊕ Fin ℓ`. In
the algebra of a number of strands over these colours, the corner of the lists with the red colours
in order maps onto `T^lam`, killing the cyclotomic ideal of `1` on black and `X` on red colours and
the dots on red strands, and carrying an added black strand to the added black strand.

## Main definitions

* `Canon.Stendhal.sizeCornerMap`: the map onto `T^lam(ν)`.

## Main statements

* `Canon.Stendhal.mk_mem_span_of_sizeCornerMap_eq_zero`: its kernel.
* `Canon.Stendhal.sizeCornerMap_addStrand_mul_colour`: adding a black strand.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open KLR (SizeAlgebra SizeWeight)
open KLR.SizeAlgebra
open scoped Classical
open Polynomial (aeval)

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u}

/-- The colours of finitely many red strands and the black colours, as extended colours. -/
def finColour (I : Type u) (ℓ : ℕ) : I ⊕ Fin ℓ ↪ I ⊕ ℕ where
  toFun := Sum.map id Fin.val
  inj' := Function.Injective.sumMap Function.injective_id Fin.val_injective

/-- The lists of colours with the red ones in order, each once. -/
def orderedLists (I : Type u) (ℓ : ℕ) : Set (List (I ⊕ Fin ℓ)) :=
  {L | L.filterMap Sum.getRight? = List.finRange ℓ}

/-- The black colours do not count in `orderedLists`. -/
lemma isBlindTo_orderedLists (I : Type u) (ℓ : ℕ) :
    KLR.IsBlindTo (Set.range Sum.inl) (orderedLists I ℓ) := by
  rintro _ ⟨i, rfl⟩ l₁ l₂
  simp [orderedLists, List.filterMap_cons]

variable {ℓ : ℕ}

/-- The content of `ν` and each red colour once. -/
def finContent (ν : I →₀ ℕ) {n : ℕ} (h : KLR.size ν + ℓ = n) : SizeWeight (I ⊕ Fin ℓ) n :=
  ⟨ν.mapDomain Sum.inl + ∑ m : Fin ℓ, Finsupp.single (Sum.inr m) 1, by
    subst h
    simp [KLR.size, ← Finsupp.toMultiset_map]⟩

lemma toMultiset_finContent (ν : I →₀ ℕ) {n : ℕ} (h : KLR.size ν + ℓ = n) :
    Finsupp.toMultiset (finContent ν h).1 =
      (Finsupp.toMultiset ν).map Sum.inl + (Finset.univ.val : Multiset (Fin ℓ)).map Sum.inr := by
  rw [finContent, map_add, map_sum, ← Finsupp.toMultiset_map]
  simp only [Finsupp.toMultiset_single, one_nsmul]
  congr 1
  rw [← Finset.sum_multiset_singleton Finset.univ,
    ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp

/-- Its image is the content of the colour sequences of triples. -/
lemma mapDomain_finContent (ν : I →₀ ℕ) {n : ℕ} (h : KLR.size ν + ℓ = n) :
    (finContent ν h).1.mapDomain (finColour I ℓ) = redContent ν ℓ := by
  rw [finContent, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_finsetSum,
    redContent, Finset.sum_range fun m => Finsupp.single (Sum.inr m : I ⊕ ℕ) 1]
  simp [finColour, Function.comp_def]

variable {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin ℓ → I → ℕ)

/-- The parameters on finitely many colours. -/
abbrev finP : KLRParameters ((redDatum D (redValue lam)).comap (finColour I ℓ)) k :=
  (extParams P lam).comap (finColour I ℓ)

/-- `1` on black colours and `X` on red ones. -/
def finPoly (k : Type v) [Field k] : I ⊕ Fin ℓ → Polynomial k :=
  Sum.elim (fun _ => 1) fun _ => Polynomial.X

/-- The identification of the algebra of `finContent ν` with that of the triples. -/
def finRelabel (ν : I →₀ ℕ) {n : ℕ} (h : KLR.size ν + ℓ = n) :
    KLR.KLRAlgebra (finP P lam) (finContent (ℓ := ℓ) ν h).1 ≃ₐ[k] RedAlgebra P lam ν :=
  KLR.relabel (extParams P lam) (finColour I ℓ) (mapDomain_finContent ν h)

variable (ν : I →₀ ℕ) (n : ℕ)

/-- The map of the diagrams on `n` strands onto `T^lam(ν)`, zero unless these are the strands of
the triples. -/
def sizeCornerMap : SizeAlgebra (finP P lam) n →ₗ[k] TensorProductAlgebra P lam ν :=
  if h : KLR.size ν + ℓ = n then
    cornerMap P lam ν ∘ₗ (finRelabel P lam ν h).toLinearMap ∘ₗ LinearMap.proj (finContent ν h)
  else 0

variable {P lam ν n}

lemma sizeCornerMap_apply (h : KLR.size ν + ℓ = n) (r : SizeAlgebra (finP P lam) n) :
    sizeCornerMap P lam ν n r = cornerMap P lam ν (finRelabel P lam ν h (r (finContent ν h))) := by
  rw [sizeCornerMap, dif_pos h]
  rfl

lemma sizeCornerMap_of_ne (h : KLR.size ν + ℓ ≠ n) : sizeCornerMap P lam ν n = 0 := dif_neg h

/-- A list over the finitely many colours with the red ones in order is read off from a triple. -/
lemma exists_toSeq_eq_iff (h : KLR.size ν + ℓ = n) (s : KLR.Seq (finContent ν h).1) :
    (∃ w : Triple ν ℓ, w.toSeq = KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h) s) ↔
      s.1 ∈ orderedLists I ℓ := by
  have hs : (KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h) s).1 =
      s.1.map (finColour I ℓ) := KLR.seqEquiv_val _ _ _
  constructor
  · rintro ⟨w, hw⟩
    have e := congrArg (fun t : KLR.Seq (redContent ν ℓ) => t.1.filterMap Sum.getRight?) hw
    simp only [hs, List.filterMap_map] at e
    have e1 : ∀ (m : ℕ) (l : List (Option I)),
        (colours m l).filterMap Sum.getRight? = List.range' m (redCount l) := by
      intro m l
      induction l generalizing m with
      | nil => rfl
      | cons p l ih => cases p <;>
        simp [colours, redCount, ih, List.range'_succ, List.filterMap_cons]
    have e2 : s.1.filterMap (Sum.getRight? ∘ finColour I ℓ) =
        (s.1.filterMap Sum.getRight?).map Fin.val := by
      rw [List.map_filterMap]
      exact List.filterMap_congr fun c _ => by cases c <;> rfl
    show s.1.filterMap Sum.getRight? = List.finRange ℓ
    refine List.map_injective_iff.2 Fin.val_injective ?_
    rw [← e2, ← e]
    show (colours 0 w.1).filterMap Sum.getRight? = _
    rw [e1, w.redCount_eq, List.map_coe_finRange_eq_range, List.range_eq_range']
  · intro hO
    obtain ⟨w, hw⟩ : ∃ w : List (Option I), w = s.1.map (Sum.elim some fun _ => none) := ⟨_, rfl⟩
    have e : ∀ (L : List (I ⊕ Fin ℓ)) (m : ℕ),
        (L.filterMap Sum.getRight?).map Fin.val =
            List.range' m (L.filterMap Sum.getRight?).length →
        colours m (L.map (Sum.elim some fun _ => none)) = L.map (finColour I ℓ) := by
      intro L
      induction L with
      | nil => intro m _; rfl
      | cons c L ih =>
        intro m hm
        rcases c with i | c
        · simp only [List.filterMap_cons, Sum.getRight?_inl] at hm
          simp [colours, finColour, ih m hm]
        · simp only [List.filterMap_cons, Sum.getRight?_inr, List.map_cons, List.length_cons,
            List.range'_succ, List.cons.injEq] at hm
          simp [colours, finColour, hm.1, ih (m + 1) hm.2]
    refine ⟨⟨w, ?_⟩, KLR.Seq.ext ?_⟩
    · rw [hw, ← Multiset.map_coe, s.2, toMultiset_finContent, Multiset.map_add, Multiset.map_map,
        Multiset.map_map]
      simp [Function.comp_def, Multiset.map_const']
    · show colours 0 w = _
      rw [hs, hw, e _ 0]
      rw [hO, List.map_coe_finRange_eq_range, List.length_finRange, List.range_eq_range']

/-- The idempotent of the ordered lists is that of the triples. -/
lemma finRelabel_cornerIdem (h : KLR.size ν + ℓ = n) :
    finRelabel P lam ν h (cornerIdem (finP P lam) n (orderedLists I ℓ) (finContent ν h)) =
      redUnit P lam ν := by
  rw [cornerIdem, map_sum, redUnit]
  refine (Finset.sum_bij_ne_zero (fun w _ _ =>
    (KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h)).symm w.toSeq)
    (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ e => Triple.toSeq_injective ((Equiv.symm _).injective e))
    (fun s _ hs => ?_) fun w _ _ => ?_).symm
  · split_ifs at hs with hO
    · obtain ⟨w, hw⟩ := (exists_toSeq_eq_iff h s).2 hO
      exact ⟨w, Finset.mem_univ _, by simpa [finRelabel, hw] using hs, by simp [hw]⟩
    · simp at hs
  · rw [if_pos ((exists_toSeq_eq_iff h _).1 ⟨w, (Equiv.apply_symm_apply _ _).symm⟩), finRelabel,
      KLR.relabel_e, Equiv.apply_symm_apply]

/-- The map is multiplicative through the idempotent of the ordered lists. -/
theorem sizeCornerMap_mul (u v : SizeAlgebra (finP P lam) n) :
    sizeCornerMap P lam ν n (u * cornerIdem (finP P lam) n (orderedLists I ℓ) * v) =
      sizeCornerMap P lam ν n u * sizeCornerMap P lam ν n v := by
  by_cases h : KLR.size ν + ℓ = n
  · simp only [sizeCornerMap_apply h, Pi.mul_apply, map_mul, finRelabel_cornerIdem h, cornerMap_mul]
  · simp [sizeCornerMap_of_ne h]

/-- The map forgets the idempotent on either side. -/
lemma sizeCornerMap_cornerIdem_mul_mul (u : SizeAlgebra (finP P lam) n) :
    sizeCornerMap P lam ν n (cornerIdem (finP P lam) n (orderedLists I ℓ) * u *
      cornerIdem (finP P lam) n (orderedLists I ℓ)) = sizeCornerMap P lam ν n u := by
  by_cases h : KLR.size ν + ℓ = n
  · simp only [sizeCornerMap_apply h, Pi.mul_apply, map_mul, finRelabel_cornerIdem h,
      cornerMap_redUnit_mul_mul]
  · simp [sizeCornerMap_of_ne h]

/-- The map is multiplicative on a factor commuting with the idempotent. -/
lemma sizeCornerMap_mul_of_commute {u v : SizeAlgebra (finP P lam) n}
    (hv : Commute v (cornerIdem (finP P lam) n (orderedLists I ℓ))) :
    sizeCornerMap P lam ν n (u * v) =
      sizeCornerMap P lam ν n u * sizeCornerMap P lam ν n v := by
  set ε := cornerIdem (finP P lam) n (orderedLists I ℓ)
  rw [← sizeCornerMap_mul, ← sizeCornerMap_cornerIdem_mul_mul (u * v),
    ← sizeCornerMap_cornerIdem_mul_mul (u * ε * v)]
  congr 1
  simp only [mul_assoc]
  congr 2
  rw [hv.eq, ← mul_assoc ε ε, cornerIdem_mul_self]

/-- The map is onto, and takes `1` to `1` on the strands of triples. -/
lemma sizeCornerMap_one (h : KLR.size ν + ℓ = n) :
    sizeCornerMap P lam ν n 1 = 1 := by
  rw [sizeCornerMap_apply h, Pi.one_apply, map_one, ← cornerMap_redUnit_mul_mul, mul_one,
    (isIdempotentElem_redUnit P lam ν).eq, redUnit, map_sum]
  simp only [cornerMap_e, TensorProductAlgebra.e]
  rw [← map_sum, StendhalAlgebra.sum_e, map_one]

/-- The map is onto. -/
theorem sizeCornerMap_surjective (h : KLR.size ν + ℓ = n) :
    Function.Surjective (sizeCornerMap P lam ν n) := fun y => by
  obtain ⟨r, rfl⟩ := cornerMap_surjective (P := P) (lam := lam) (ν := ν) y
  exact ⟨Pi.single (finContent ν h) ((finRelabel P lam ν h).symm r), by
    rw [sizeCornerMap_apply h, Pi.single_eq_same, AlgEquiv.apply_symm_apply]⟩

variable [Fintype I]

/-- The cyclotomic ideal is killed. -/
theorem sizeCornerMap_eq_zero_of_mem {r : SizeAlgebra (finP P lam) n}
    (hr : r ∈ cyclotomicIdeal (finP P lam) n (finPoly k)) :
    sizeCornerMap P lam ν n r = 0 := by
  by_cases h : KLR.size ν + ℓ = n
  swap
  · simp [sizeCornerMap_of_ne h]
  have hb : ∀ u v, cornerMap P lam ν (u * finRelabel P lam ν h
      (bottom (finP P lam) (finPoly k) (finContent ν h)) * v) = 0 := fun u v => by
    simp only [bottom, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [colour, map_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [apply_ite (finRelabel P lam ν h), map_zero, finRelabel, KLR.relabel_e]
    split_ifs with hs
    swap
    · simp
    obtain ⟨l, hl⟩ : ∃ l, s.1 = c :: l := by
      rcases hsl : s.1 with _ | ⟨d, l⟩ <;> simp [hsl] at hs
      exact ⟨l, by rw [hs]⟩
    have hf : (KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h) s).1 =
        finColour I ℓ c :: l.map (finColour I ℓ) := by
      rw [KLR.seqEquiv_val, hl, List.map_cons]
    rcases c with i | m
    · refine cornerMap_eq_zero_of_mem_blackFirst (mul_mul_mem_blackFirst ?_ u v)
      exact Submodule.subset_span ⟨_, 1, _, i, _, hf, (mul_one _).symm⟩
    · refine cornerMap_eq_zero_of_mem_redIdeal (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ u ?_))
      have : aeval (X (finP P lam) 0) (finPoly (I := I) (ℓ := ℓ) k (Sum.inr m)) (finContent ν h) =
          KLR.x (finP P lam) (finContent (ℓ := ℓ) ν h).1 0 := by
        simp [finPoly]
        rfl
      rw [this, KLR.relabel_x]
      exact x_zero_mul_e_mem_redIdeal hf
  refine cyclotomicIdeal_induction (motive := fun r => sizeCornerMap P lam ν n r = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) (fun u v => ?_) hr
  rw [sizeCornerMap_apply h, Pi.mul_apply, Pi.mul_apply, map_mul (finRelabel P lam ν h),
    map_mul (finRelabel P lam ν h), hb]

variable (P lam n) in
/-- The dots on the strands of one red colour. -/
def redDots (m : Fin ℓ) : SizeAlgebra (finP P lam) n :=
  ∑ b ∈ Finset.range n, X (finP P lam) b * colour (finP P lam) b (Sum.inr m)

omit [Fintype I] in
/-- They are the dots on the red strand of the triples. -/
lemma finRelabel_redDots (h : KLR.size ν + ℓ = n) (m : Fin ℓ) :
    finRelabel P lam ν h (redDots P lam n m (finContent ν h)) = redDot P lam ν m := by
  simp only [redDots, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul, colour, X, finRelabel,
    KLR.relabel_x, apply_ite, map_zero, KLR.relabel_e, Finset.mul_sum, mul_zero]
  rw [Finset.sum_comm, redDot,
    ← (KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h)).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  set f := KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h) s with hf
  have hmem : (Sum.inr (m : ℕ) : I ⊕ ℕ) ∈ f.1 := by
    rw [← Multiset.mem_coe, f.2, toMultiset_redContent]
    simp
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hval : f.1 = s.1.map (finColour I ℓ) := KLR.seqEquiv_val _ _ _
  have hn : f.1.length = n := by rw [f.length_eq, size_redContent, h]
  have hget (b : ℕ) : s.1[b]? = some (Sum.inr m) ↔ f.1[b]? = some (Sum.inr (m : ℕ)) := by
    rw [hval, List.getElem?_map]
    rcases s.1[b]? with _ | c
    · simp
    · simp only [Option.some.injEq, Option.map_some]
      exact ⟨fun e => by rw [e]; rfl, fun e => (finColour I ℓ).injective e⟩
  rw [Finset.sum_eq_single (f.1.idxOf (Sum.inr (m : ℕ)))]
  · rw [if_pos ((hget _).2 (by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]))]
  · intro b _ hb
    rw [if_neg fun e => hb ?_]
    have e' := (hget b).1 e
    obtain ⟨hbl, hbe⟩ := List.getElem?_eq_some_iff.1 e'
    have hnd : ∀ a c, a < c → c < f.1.length → f.1[a]? = some (Sum.inr (m : ℕ)) →
        f.1[c]? ≠ some (Sum.inr (m : ℕ)) := fun a c hac hc ha hc' => by
      have h2 := count_inr_redContent f (m : ℕ)
      obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.1 ha
      obtain ⟨_, hc''⟩ := List.getElem?_eq_some_iff.1 hc'
      have : 2 ≤ f.1.count (Sum.inr (m : ℕ)) :=
        List.duplicate_iff_two_le_count.1 (List.duplicate_iff_exists_distinct_get.2
          ⟨⟨a, by omega⟩, ⟨c, hc⟩, hac, ha'.symm, hc''.symm⟩)
      omega
    rcases lt_trichotomy b (f.1.idxOf (Sum.inr (m : ℕ))) with hlt' | hlt' | hlt'
    · exact absurd (by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt])
        (hnd _ _ hlt' hlt e')
    · exact hlt'
    · exact absurd e' (hnd _ _ hlt' hbl
        (by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]))
  · intro hn'
    exact absurd (Finset.mem_range.2 (hn ▸ hlt)) hn'

omit [Fintype I] in
/-- The dots on red strands are killed. -/
theorem sizeCornerMap_mul_redDots (u : SizeAlgebra (finP P lam) n) (m : Fin ℓ) :
    sizeCornerMap P lam ν n (u * redDots P lam n m) = 0 := by
  by_cases h : KLR.size ν + ℓ = n
  swap
  · simp [sizeCornerMap_of_ne h]
  rw [sizeCornerMap_apply h, Pi.mul_apply, map_mul (finRelabel P lam ν h), finRelabel_redDots h]
  exact cornerMap_eq_zero_of_mem_redIdeal
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩))

variable (P lam n) in
/-- The right multiples of the dots on red strands in the cyclotomic quotient. -/
def redDotMultiples : Submodule k (CyclotomicAlgebra (finP P lam) n (finPoly k)) :=
  Submodule.span k
    {y | ∃ W m, y = W * cyclotomicMk (finP P lam) n (finPoly k) (redDots P lam n m)}

/-- What vanishes in `T^lam(ν)` is, on its weight in the corner, a multiple of red dots. -/
theorem mk_mem_span_of_sizeCornerMap_eq_zero (h : KLR.size ν + ℓ = n)
    {r : SizeAlgebra (finP P lam) n} (hr : sizeCornerMap P lam ν n r = 0) :
    cyclotomicMk (finP P lam) n (finPoly k)
      (cornerIdem (finP P lam) n (orderedLists I ℓ) * r *
        cornerIdem (finP P lam) n (orderedLists I ℓ) *
          weightIdem (finP P lam) n (finContent ν h)) ∈ redDotMultiples P lam n := by
  set μ := finContent ν h
  set ψ := finRelabel P lam ν h
  let L : RedAlgebra P lam ν →ₗ[k] CyclotomicAlgebra (finP P lam) n (finPoly k) :=
    (cyclotomicMk (finP P lam) n (finPoly k)).toLinearMap ∘ₗ
      LinearMap.single k (fun μ : SizeWeight (I ⊕ Fin ℓ) n => KLR.KLRAlgebra (finP P lam) μ.1) μ ∘ₗ
        ψ.symm.toLinearMap
  have hL : ∀ a, L a = cyclotomicMk (finP P lam) n (finPoly k) (Pi.single μ (ψ.symm a)) :=
    fun _ => rfl
  have hmul : ∀ a b, L (a * b) = L a * L b := fun a b => by
    rw [hL, hL, hL, map_mul, Pi.single_mul, map_mul]
  have hx : L (redUnit P lam ν * ψ (r μ) * redUnit P lam ν) =
      cyclotomicMk (finP P lam) n (finPoly k) (cornerIdem (finP P lam) n (orderedLists I ℓ) * r *
        cornerIdem (finP P lam) n (orderedLists I ℓ) * weightIdem (finP P lam) n μ) := by
    rw [hL, ← finRelabel_cornerIdem h, ← map_mul, ← map_mul, AlgEquiv.symm_apply_apply]
    congr 1
    funext μ'
    rcases eq_or_ne μ' μ with rfl | hne <;> simp [weightIdem, μ, *]
  rw [sizeCornerMap_apply h, cornerMap_eq_zero_iff] at hr
  rw [← hx]
  have hsmul : ∀ (a : RedAlgebra P lam ν) (y : CyclotomicAlgebra (finP P lam) n (finPoly k)),
      y ∈ redDotMultiples P lam n → L a * y ∈ redDotMultiples P lam n := fun a y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨W, m, rfl⟩ := hy
      exact Submodule.subset_span ⟨L a * W, m, (mul_assoc _ _ _).symm⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  suffices hle : blackFirst P lam ν ⊔ (redIdeal P lam ν).restrictScalars k ≤
      (redDotMultiples P lam n).comap L from hle hr
  refine sup_le (Submodule.span_le.2 ?_) fun y (hy : y ∈ redIdeal P lam ν) => ?_
  · rintro y ⟨a, b, f, i, l, hf, rfl⟩
    obtain ⟨t, rfl⟩ := (KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h)).surjective f
    have hI : L (KLR.e (extParams P lam) (KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h)
        t)) =
        0 := by
      rw [hL, show ψ.symm _ = KLR.e (finP P lam) t from
        (AlgEquiv.symm_apply_eq _).2 (KLR.relabel_e _ _ _ t).symm, cyclotomicMk_eq_zero]
      obtain ⟨c, l', hl', hc, -⟩ := List.map_eq_cons_iff.1 ((KLR.seqEquiv_val _ _ t).symm.trans hf)
      obtain rfl : c = Sum.inl i :=
        (finColour I ℓ).injective (hc.trans (show Sum.inl i = finColour I ℓ (Sum.inl i) from rfl))
      have : (Pi.single μ (KLR.e (finP P lam) t) : SizeAlgebra (finP P lam) n) =
          bottom (finP P lam) (finPoly k) * Pi.single μ (KLR.e (finP P lam) t) := by
        funext μ'
        rcases eq_or_ne μ' μ with rfl | hne
        · simp only [Pi.mul_apply, Pi.single_eq_same, bottom, Finset.sum_apply, Finset.sum_mul]
          rw [Finset.sum_eq_single (Sum.inl i)]
          · rw [mul_assoc, colour_mul_e, if_pos (by rw [hl']; rfl)]
            simp [finPoly]
          · intro c _ hc
            rw [mul_assoc, colour_mul_e, if_neg, mul_zero]
            rw [hl']
            simpa using Ne.symm hc
          · simp
        · simp [hne]
      rw [this]
      exact Ideal.mul_mem_right _ _ bottom_mem_cyclotomicIdeal
    show L _ ∈ redDotMultiples P lam n
    rw [hmul, hmul, hI, mul_zero, zero_mul]
    exact zero_mem _
  · show L y ∈ redDotMultiples P lam n
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      refine Submodule.subset_span
        ⟨cyclotomicMk (finP P lam) n (finPoly k) (weightIdem (finP P lam) n μ), m, ?_⟩
      show L (redDot P lam ν m) = _
      rw [← finRelabel_redDots h, hL, AlgEquiv.symm_apply_apply, ← map_mul]
      congr 1
      funext μ'
      rcases eq_or_ne μ' μ with rfl | hne <;> simp [weightIdem, μ, *]
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_eq_mul, hmul]; exact hsmul c _ hy

omit [Fintype I] in
/-- The colour of a black last strand commutes with the idempotent. -/
lemma commute_colour_cornerIdem (i : I) :
    Commute (colour (finP P lam) n (Sum.inl i))
      (cornerIdem (finP P lam) (n + 1) (orderedLists I ℓ)) :=
  (commute_cornerIdem_colour n _).symm

/-- The dots on red strands below a black last strand. -/
lemma addStrand_redDots_mul_colour (i : I) (m : Fin ℓ) :
    addStrand (finP P lam) n (redDots P lam n m) * colour (finP P lam) n (Sum.inl i) =
      redDots P lam (n + 1) m * colour (finP P lam) n (Sum.inl i) := by
  rw [redDots, redDots, map_sum, Finset.sum_range_succ, add_mul, Finset.sum_mul, Finset.sum_mul,
    mul_assoc (X (finP P lam) n), colour_mul_colour, if_neg (by simp), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_mul, addStrand_X (Finset.mem_range.1 hb), addStrand_colour (Finset.mem_range.1 hb)]

/-- The black strand of the last colour is inside the idempotents on both levels. -/
lemma addStrand_cornerIdem_mul_mul_colour (i : I) (r : SizeAlgebra (finP P lam) n) :
    addStrand (finP P lam) n (cornerIdem (finP P lam) n (orderedLists I ℓ) * r *
        cornerIdem (finP P lam) n (orderedLists I ℓ)) * colour (finP P lam) n (Sum.inl i) =
      cornerIdem (finP P lam) (n + 1) (orderedLists I ℓ) *
        (addStrand (finP P lam) n r * colour (finP P lam) n (Sum.inl i)) *
          cornerIdem (finP P lam) (n + 1) (orderedLists I ℓ) := by
  have hε := addStrand_cornerIdem_mul_colour (P := finP P lam) (n := n)
    (isBlindTo_orderedLists I ℓ) (c := Sum.inl i) ⟨i, rfl⟩
  set ε := cornerIdem (finP P lam) n (orderedLists I ℓ)
  set ε' := cornerIdem (finP P lam) (n + 1) (orderedLists I ℓ)
  set c := colour (finP P lam) n (Sum.inl i) with hc
  have hcc : Commute c ε' := commute_colour_cornerIdem i
  have hbc : addStrand (finP P lam) n r * c = c * addStrand (finP P lam) n r :=
    commute_addStrand_colour r _
  rw [map_mul, map_mul]
  calc addStrand (finP P lam) n ε * addStrand (finP P lam) n r * addStrand (finP P lam) n ε * c
      = addStrand (finP P lam) n ε * (addStrand (finP P lam) n r * c) * ε' := by
        rw [mul_assoc (_ * _), hε, ← hcc.eq]; simp only [mul_assoc]
    _ = addStrand (finP P lam) n ε * c * (addStrand (finP P lam) n r * ε') := by
        rw [hbc]; simp only [mul_assoc]
    _ = ε' * (addStrand (finP P lam) n r * c) * ε' := by
        rw [hε, hbc]; simp only [mul_assoc]

/-- Adding a black strand. -/
theorem sizeCornerMap_addStrand_mul_colour (i : I) (r : SizeAlgebra (finP P lam) n) :
    sizeCornerMap P lam (ν + Finsupp.single i 1) (n + 1)
        (addStrand (finP P lam) n r * colour (finP P lam) n (Sum.inl i)) =
      TensorProductAlgebra.addStrand ν P lam i (sizeCornerMap P lam ν n r) := by
  by_cases h : KLR.size ν + ℓ = n
  swap
  · rw [sizeCornerMap_of_ne h, sizeCornerMap_of_ne (by simp; omega), LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
  have h' : KLR.size (ν + Finsupp.single i 1) + ℓ = n + 1 := by simp; omega
  set ε := cornerIdem (finP P lam) n (orderedLists I ℓ)
  set ε' := cornerIdem (finP P lam) (n + 1) (orderedLists I ℓ)
  set c := colour (finP P lam) n (Sum.inl i) with hc
  set q := sizeCornerMap P lam ν n
  set q' := sizeCornerMap P lam (ν + Finsupp.single i 1) (n + 1)
  let f : SizeAlgebra (finP P lam) n →ₗ[k] TensorProductAlgebra P lam (ν + Finsupp.single i 1) :=
    q' ∘ₗ LinearMap.mulRight k c ∘ₗ (addStrand (finP P lam) n).toLinearMap
  have hf : ∀ x, f x = q' (addStrand (finP P lam) n x * c) := fun _ => rfl
  rw [← hf]
  have hfmul : ∀ u v, f (u * ε * v) = f u * f v := fun u v => by
    rw [hf, hf, hf, ← sizeCornerMap_mul]
    congr 1
    have hcv : addStrand (finP P lam) n v * c = c * addStrand (finP P lam) n v :=
      commute_addStrand_colour v _
    rw [map_mul, map_mul]
    calc addStrand (finP P lam) n u * addStrand (finP P lam) n ε * addStrand (finP P lam) n v * c
        = addStrand (finP P lam) n u * (addStrand (finP P lam) n ε * c) *
            addStrand (finP P lam) n v := by rw [mul_assoc (_ * _), hcv]; simp only [mul_assoc]
      _ = addStrand (finP P lam) n u * (ε' * c * c) * addStrand (finP P lam) n v := by
          rw [addStrand_cornerIdem_mul_colour (isBlindTo_orderedLists I ℓ) ⟨i, rfl⟩,
            mul_assoc ε' c c, colour_mul_self]
      _ = addStrand (finP P lam) n u * c * ε' * (addStrand (finP P lam) n v * c) := by
          rw [hcv, ← (commute_colour_cornerIdem i).eq]; simp only [mul_assoc]; rfl
  have hμ : addWeight (finContent ν h) (Sum.inl i) = finContent (ν + Finsupp.single i 1) h' :=
    Subtype.ext (by simp [addWeight, finContent, Finsupp.mapDomain_add, add_right_comm])
  have hkill : ∀ x, q x = 0 → f x = 0 := fun x hx => by
    have hsp := mk_mem_span_of_sizeCornerMap_eq_zero h hx
    have hfx : f x = f (ε * x * ε * weightIdem (finP P lam) n (finContent ν h)) := by
      rw [hf, hf, ← sizeCornerMap_cornerIdem_mul_mul (addStrand _ n x * c),
        ← addStrand_cornerIdem_mul_mul_colour i x, map_mul (addStrand _ n) _ (weightIdem _ _ _),
        mul_assoc _ (addStrand _ n (weightIdem _ _ _)), hc, ← weightIdem_addWeight_mul_colour, hμ,
        sizeCornerMap_apply h', sizeCornerMap_apply h']
      simp [weightIdem, ε]
    rw [hfx]
    suffices key : ∀ y ∈ redDotMultiples P lam n, ∀ r', cyclotomicMk (finP P lam) n (finPoly k) r' =
        y → f r' = 0 from key _ hsp _ rfl
    have hI : ∀ r', cyclotomicMk (finP P lam) n (finPoly k) r' = 0 → f r' = 0 := fun r' hr' =>
      sizeCornerMap_eq_zero_of_mem (Ideal.mul_mem_right _ _
        (addStrand_mem_cyclotomicIdeal (cyclotomicMk_eq_zero.1 hr')))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨W, m, rfl⟩ := hy
      intro r' hr'
      obtain ⟨W, rfl⟩ := cyclotomicMk_surjective W
      have h0 : f (W * redDots P lam n m) = 0 := by
        rw [hf, map_mul (addStrand _ n), mul_assoc, addStrand_redDots_mul_colour,
          (show Commute (redDots P lam (n + 1) m) c from Commute.sum_left _ _ _ fun b _ =>
            (commute_X_colour b n _).mul_left (commute_colour b n _ _)).eq, ← mul_assoc,
          sizeCornerMap_mul_redDots]
      have := hI (r' - W * redDots P lam n m) (by rw [map_sub, hr', map_mul, sub_self])
      rwa [map_sub, h0, sub_zero] at this
    | zero => exact hI
    | add y z _ _ hy hz =>
      intro r' hr'
      obtain ⟨u, hu⟩ := cyclotomicMk_surjective y
      obtain ⟨v, hv⟩ := cyclotomicMk_surjective z
      have := hI (r' - (u + v)) (by rw [map_sub, hr', map_add, hu, hv, sub_self])
      rwa [map_sub, map_add, hy u hu, hz v hv, add_zero, sub_zero] at this
    | smul a y _ hy =>
      intro r' hr'
      obtain ⟨u, hu⟩ := cyclotomicMk_surjective y
      have := hI (r' - a • u) (by rw [map_sub, hr', map_smul, hu, sub_self])
      rwa [map_sub, map_smul, hy u hu, smul_zero, sub_zero] at this
  suffices key : ∀ t : StendhalAlgebra P lam ν, ∃ x,
      q x = TensorProductAlgebra.ofStendhal P lam ν t ∧
      f x = TensorProductAlgebra.addStrand ν P lam i (TensorProductAlgebra.ofStendhal P lam ν t) by
    obtain ⟨t, ht⟩ := TensorProductAlgebra.ofStendhal_surjective P lam (q r)
    obtain ⟨x, hx, hx'⟩ := key t
    rw [← ht, ← hx', ← sub_eq_zero, ← map_sub]
    exact hkill _ (by rw [map_sub, hx, ht, sub_self])
  let π := Placement.lastBlack ν lam i
  have hπ : ∀ t,
      TensorProductAlgebra.addStrand ν P lam i (TensorProductAlgebra.ofStendhal P lam ν t) =
      TensorProductAlgebra.ofStendhal P lam _ (π.hom P t) := fun t =>
    TensorProductAlgebra.addStrand_ofStendhal ν P lam i t
  have he : ∀ w : Triple ν ℓ, ∃ x, q x = TensorProductAlgebra.e P lam w ∧
      f x = TensorProductAlgebra.e P lam (w.appendBlack i) := fun w => by
    set σ := KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent ν h)
    set σ' := KLR.seqEquiv (finColour I ℓ) (mapDomain_finContent _ h')
    refine ⟨SizeAlgebra.E (finP P lam) (σ.symm w.toSeq).1, ?_, ?_⟩
    · rw [sizeCornerMap_apply h, E_apply, finRelabel, KLR.relabel_e,
        Equiv.apply_symm_apply, cornerMap_e]
    · set L := (σ.symm w.toSeq).1
      have hL : L.map (finColour I ℓ) = colours 0 w.1 := by
        show (σ.symm w.toSeq).1.map _ = w.toSeq.1
        rw [← KLR.seqEquiv_val (finColour I ℓ) (mapDomain_finContent ν h), Equiv.apply_symm_apply]
      have hs' : (σ'.symm (w.appendBlack i).toSeq).1 = L ++ [Sum.inl i] := by
        refine List.map_injective_iff.2 (finColour I ℓ).injective ?_
        rw [← KLR.seqEquiv_val (finColour I ℓ) (mapDomain_finContent _ h'), Equiv.apply_symm_apply,
          List.map_append, hL]
        show colours 0 (w.1 ++ [some i]) = _
        rw [colours_append]
        rfl
      have hln : L.length = n := by
        rw [← List.length_map (finColour I ℓ), hL, length_colours, w.length_eq, h]
      rw [hf, addStrand_E, if_pos hln, Finset.sum_mul, map_sum, Finset.sum_eq_single (Sum.inl i)]
      · rw [sizeCornerMap_apply h', Pi.mul_apply, ← hs', E_apply, e_mul_colour, if_pos, finRelabel,
          KLR.relabel_e, Equiv.apply_symm_apply, cornerMap_e]
        rw [hs', List.getElem?_append_right hln.le, hln, Nat.sub_self]
        rfl
      · intro b _ hb
        rw [sizeCornerMap_apply h', Pi.mul_apply, E_apply_of_ne, zero_mul, map_zero, map_zero]
        intro e
        have e' := e.trans (σ'.symm (w.appendBlack i).toSeq).2.symm
        rw [hs', ← Multiset.coe_add, ← Multiset.coe_add, add_right_inj] at e'
        simp at e'
        exact hb e'
      · simp
  have hctx : ∀ {M : Type (max u v)} [AddCommMonoid M] (g : π.Context → M),
      ∑ x, g x = g PUnit.unit := fun g =>
    Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun _ _ hx => absurd rfl hx
  have h1 : ∃ x, q x = 1 ∧ f x = TensorProductAlgebra.addStrand ν P lam i 1 := by
    choose x hx hx' using he
    refine ⟨∑ w, x w, ?_, ?_⟩
    · rw [map_sum, Finset.sum_congr rfl fun w _ => hx w]
      show ∑ w : Triple ν ℓ, TensorProductAlgebra.ofStendhal P lam ν (StendhalAlgebra.e P lam w) = 1
      rw [← map_sum, StendhalAlgebra.sum_e, map_one]
    · rw [map_sum, Finset.sum_congr rfl fun w _ => hx' w,
        ← map_one (TensorProductAlgebra.ofStendhal P lam ν), hπ, Placement.hom_one, Placement.unit,
        insertUnit, hctx, map_sum]
      rfl
  have hgen : ∀ (a : ℕ) (G : SizeAlgebra (finP P lam) n) (G' : SizeAlgebra (finP P lam) (n + 1))
      (t : StendhalAlgebra P lam ν) (t' : StendhalAlgebra P lam (ν + Finsupp.single i 1)),
      q G = TensorProductAlgebra.ofStendhal P lam ν t →
      addStrand (finP P lam) n G = G' → q' G' = TensorProductAlgebra.ofStendhal P lam _ t' →
      π.hom P t = t' * π.unit P →
      ∃ x, q x = TensorProductAlgebra.ofStendhal P lam ν t ∧ f x =
        TensorProductAlgebra.addStrand ν P lam i (TensorProductAlgebra.ofStendhal P lam ν t) :=
    fun _ G G' t t' hG hG' hq hπt => ⟨G, hG, by
      obtain ⟨x, hx, hx'⟩ := h1
      have hone : q' c = TensorProductAlgebra.addStrand ν P lam i 1 := by
        rw [← hx', ← sub_eq_zero, show q' c = f 1 by rw [hf, map_one, one_mul], ← map_sub]
        exact hkill _ (by rw [map_sub, hx, sizeCornerMap_one h, sub_self])
      rw [hf, hG', sizeCornerMap_mul_of_commute (commute_colour_cornerIdem i), hq, hone, hπ,
        hπt, ← map_one (TensorProductAlgebra.ofStendhal P lam ν), hπ, Placement.hom_one, map_mul]⟩
  intro t
  induction t using StendhalAlgebra.induction with
  | algebraMap a =>
    obtain ⟨x, hx, hx'⟩ := h1
    refine ⟨a • x, ?_, ?_⟩
    · rw [map_smul, hx, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    · rw [map_smul, hx', AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
  | e w =>
    obtain ⟨x, hx, hx'⟩ := he w
    refine ⟨x, hx, hx'.trans ?_⟩
    rw [hπ, Placement.hom_e, Placement.idem, hctx]
    rfl
  | x a =>
    rcases lt_or_ge a n with ha | ha
    · refine hgen a (X _ a) (X _ a) _ (StendhalAlgebra.x P lam _ a) ?_ (addStrand_X ha) ?_ ?_
      · rw [sizeCornerMap_apply h, show X (finP P lam) a (finContent ν h) =
          KLR.x (finP P lam) (finContent ν h).1 a from rfl, finRelabel, KLR.relabel_x, cornerMap_x]
      · rw [sizeCornerMap_apply h', show X (finP P lam) a (finContent _ h') =
          KLR.x (finP P lam) (finContent _ h').1 a from rfl, finRelabel, KLR.relabel_x, cornerMap_x]
      · rw [π.hom_x P (h.symm ▸ ha)]
        simp [π, Placement.lastBlack]
    · rw [StendhalAlgebra.x_out P lam (h.symm ▸ ha), map_zero]
      exact ⟨0, map_zero _, (map_zero f).trans (map_zero _).symm⟩
  | tau a =>
    rcases lt_or_ge (a + 1) n with ha | ha
    · refine hgen a (T _ a) (T _ a) _ (StendhalAlgebra.tau P lam _ a) ?_ (addStrand_T ha) ?_ ?_
      · rw [sizeCornerMap_apply h, show T (finP P lam) a (finContent ν h) =
          KLR.tau (finP P lam) (finContent ν h).1 a from rfl, finRelabel, KLR.relabel_tau,
          cornerMap_tau]
      · rw [sizeCornerMap_apply h', show T (finP P lam) a (finContent _ h') =
          KLR.tau (finP P lam) (finContent _ h').1 a from rfl, finRelabel, KLR.relabel_tau,
          cornerMap_tau]
      · rw [π.hom_tau P (h.symm ▸ ha)]
        simp [π, Placement.lastBlack]
    · rw [StendhalAlgebra.tau_out P lam (h.symm ▸ ha), map_zero]
      exact ⟨0, map_zero _, (map_zero f).trans (map_zero _).symm⟩
  | add t t' ht ht' =>
    obtain ⟨x, hx, hx'⟩ := ht
    obtain ⟨y, hy, hy'⟩ := ht'
    exact ⟨x + y, by rw [map_add, hx, hy, map_add],
      by rw [map_add, hx', hy', map_add, map_add]⟩
  | mul t t' ht ht' =>
    obtain ⟨x, hx, hx'⟩ := ht
    obtain ⟨y, hy, hy'⟩ := ht'
    exact ⟨x * ε * y, by rw [sizeCornerMap_mul, hx, hy, map_mul],
      by rw [hfmul, hx', hy', map_mul, map_mul]⟩

omit [Fintype I] in
/-- A strand of a colour absent from `μ` is killed. -/
theorem sizeCornerMap_mul_colour_eq_zero {μ : I →₀ ℕ} {b : ℕ} {i : I} (hi : μ i = 0)
    (r : SizeAlgebra (finP P lam) n) :
    sizeCornerMap P lam μ n (r * colour (finP P lam) b (Sum.inl i)) = 0 := by
  by_cases h : KLR.size μ + ℓ = n
  swap
  · simp [sizeCornerMap_of_ne h]
  have hz : colour (finP P lam) b (Sum.inl i) (finContent μ h) = 0 := by
    refine Finset.sum_eq_zero fun s _ => if_neg fun hs => ?_
    have hm : Sum.inl i ∈ (s.1 : Multiset (I ⊕ Fin ℓ)) := List.mem_of_getElem? hs
    rw [s.2, toMultiset_finContent] at hm
    simp [Finsupp.mem_toMultiset, hi] at hm
  rw [sizeCornerMap_apply h, Pi.mul_apply, hz, mul_zero, map_zero, map_zero]

end Canon.Stendhal

end
