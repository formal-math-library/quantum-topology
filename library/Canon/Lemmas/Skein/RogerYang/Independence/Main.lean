/-
Independence of the values of reduced links from the leading exponents of their doubled values.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.Integral
import Canon.Lemmas.Skein.RogerYang.Independence.Leading

/-!
# Independence of the values of reduced links

Moving the horocycles separates the exponents of the puncture variables and the sets of ends.
For links with the same ends, the product of two values and of the horocycle lengths at the ends
is then a combination of values of loop systems, as the reduced links span.  So the values are
independent when the doubled values of distinct links have distinct leading exponents.

## Main statements

* `Skein.RogerYang.linearIndependent_values_of_leading`: independence of the values of reduced
  links, times monomials in the horocycle lengths.
-/

open scoped Manifold ContDiff
open Teichmuller Set Submodule

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] {U : Type*} [TopologicalSpace U] {ι : U → Sbar}

open Classical in
/-- The horocycle length at a puncture, `1` at the points of the surface. -/
def endLength (x : DecoratedSpace ι) (y : Sbar) : ℂ :=
  if hy : y ∉ range ι then ((x.horocycleLength ⟨y, hy⟩).1 : ℂ) else 1

/-- The horocycles moved by powers of `4`. -/
def moveHorocycles (k : ↥(range ι)ᶜ → ℤ) (x : DecoratedSpace ι) : DecoratedSpace ι :=
  ⟨x.forget, fun q => ⟨(4 : ℝ) ^ k ⟨q.1, q.2⟩ * (x.horocycleLength q).1,
    mul_pos (zpow_pos (by norm_num) _) (x.horocycleLength q).2⟩⟩

omit [TopologicalSpace Sbar] in
/-- The length at a puncture. -/
theorem endLength_coe (x : DecoratedSpace ι) (v : ↥(range ι)ᶜ) :
    endLength x v.1 = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) :=
  dif_pos v.2

omit [TopologicalSpace Sbar] in
/-- A monomial in the horocycle lengths has twice its exponents as weight. -/
theorem prod_zpow_moveHorocycles [Fintype ↥(range ι)ᶜ] (e k : ↥(range ι)ᶜ → ℤ)
    (x : DecoratedSpace ι) :
    ∏ v, endLength (moveHorocycles k x) v.1 ^ e v =
      (∏ v, (2 : ℂ) ^ (2 * e v * k v)) * ∏ v, endLength x v.1 ^ e v := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [endLength_coe, endLength_coe]
  simp only [moveHorocycles, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_ofNat,
    mul_zpow, ← zpow_mul]
  rw [show (4 : ℂ) = (2 : ℂ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
  ring_nf

omit [TopologicalSpace Sbar] in
/-- A monomial in the horocycle lengths is positive. -/
theorem exists_prod_zpow_eq_ofReal [Fintype ↥(range ι)ᶜ] (e : ↥(range ι)ᶜ → ℤ)
    (x : DecoratedSpace ι) : ∃ r : ℝ, 0 < r ∧ ∏ v, endLength x v.1 ^ e v = (r : ℂ) := by
  refine ⟨∏ v, (x.horocycleLength ⟨v.1, v.2⟩).1 ^ e v,
    Finset.prod_pos fun v _ => zpow_pos (x.horocycleLength ⟨v.1, v.2⟩).2 _, ?_⟩
  push_cast
  exact Finset.prod_congr rfl fun v _ => by rw [endLength_coe]

omit [TopologicalSpace Sbar] in
/-- A power product of puncture variables is a product over all punctures. -/
theorem finsuppProd_horocycle [Fintype ↥(range ι)ᶜ] (α : ↥(range ι)ᶜ →₀ ℤ)
    (x : DecoratedSpace ι) :
    (α.prod fun v e => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ e) =
      ∏ v, endLength x v.1 ^ α v := by
  rw [Finsupp.prod_fintype _ _ fun v => zpow_zero _]
  exact Finset.prod_congr rfl fun v _ => by rw [endLength_coe]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {o : Manifold.Orientation (𝓡 2) Sbar}

/-- The value of an essential crossingless link is a nonnegative real. -/
theorem exists_classicalValue_eq_ofReal {L : Link (range ι)ᶜ} {p q : ℕ} {c : Fin p → ℝ × ℝ → Sbar × ℝ}
    {a : Fin q → ℝ × ℝ → Sbar × ℝ} (he : IsEssentialParam L c a) (x : DecoratedSpace ι) :
    ∃ r : ℝ, 0 ≤ r ∧ classicalValue x c a = (r : ℂ) := by
  have hl : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ loopValue x (fun s => (c i (s, 0)).1) = (r : ℂ) := by
    intro i
    unfold loopValue
    split_ifs with h1 h2
    · obtain ⟨d, hd, hb, hi⟩ := h1
      refine absurd ⟨d, hd, hb, ?_⟩ (he.2.2 i)
      rw [← sdiff_eq, sdiff_eq_empty.2 hi]
      exact subsingleton_empty
    · exact ⟨_, mul_nonneg zero_le_two (Real.cosh_pos _).le, rfl⟩
    · exact ⟨0, le_rfl, Complex.ofReal_zero.symm⟩
  have ha : ∀ j, ∃ r : ℝ, 0 ≤ r ∧ arcValue x (fun t => (a j (t, 0)).1) = (r : ℂ) := by
    intro j
    unfold arcValue
    split_ifs
    · exact ⟨_, (Real.exp_pos _).le, rfl⟩
    · exact ⟨0, le_rfl, Complex.ofReal_zero.symm⟩
  choose r hr hr' using hl
  choose r' hr₂ hr₂' using ha
  refine ⟨(∏ i, r i) * ∏ j, r' j, mul_nonneg (Finset.prod_nonneg fun i _ => hr i)
    (Finset.prod_nonneg fun j _ => hr₂ j), ?_⟩
  simp [classicalValue, hr', hr₂']

omit [TopologicalSpace U] in
/-- The ends of a link lie at the punctures. -/
theorem endPoint_notMem_range {L : Link (range ι)ᶜ} {p q : ℕ} {c : Fin p → ℝ × ℝ → Sbar × ℝ}
    {a : Fin q → ℝ × ℝ → Sbar × ℝ} (h : L.IsCrossingless c a) (j : Fin q) (b : Bool) :
    Straighten.endPoint (a j) b ∉ range ι := by
  have hp := h.1.2.2.2.2.2.1 j (Straighten.endFlip b (0, 0))
  cases b
  · exact (hp (by simp [Straighten.endFlip, bandRect])).2 (Or.inl rfl)
  · exact (hp (by simp [Straighten.endFlip, bandRect])).2 (Or.inr (by simp [Straighten.endFlip]))

open Classical in
/-- The number of ends of the arcs at each puncture. -/
def endCount (ι : U → Sbar) {q : ℕ} (a : Fin q → ℝ × ℝ → Sbar × ℝ) : ↥(range ι)ᶜ → ℤ := fun v =>
  ((Finset.univ.filter fun j : Fin q × Bool => Straighten.endPoint (a j.1) j.2 = v.1).card : ℤ)

/-- The horocycle lengths at the ends, multiplied. -/
theorem prod_endLength_eq [Fintype ↥(range ι)ᶜ] {L : Link (range ι)ᶜ} {p q : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ} (h : L.IsCrossingless c a)
    (x : DecoratedSpace ι) :
    ∏ j : Fin q × Bool, endLength x (Straighten.endPoint (a j.1) j.2) =
      ∏ v, endLength x v.1 ^ endCount ι a v := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun j : Fin q × Bool =>
    (⟨_, endPoint_notMem_range h j.1 j.2⟩ : ↥(range ι)ᶜ)) fun j _ => Finset.mem_univ _]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [endCount, zpow_natCast]
  rw [Finset.prod_eq_pow_card (b := endLength x v.1) fun j hj => by
    rw [← (Finset.mem_filter.1 hj).2]]
  exact congrArg _ (congrArg Finset.card (Finset.filter_congr fun j _ => Subtype.ext_iff))

omit [TopologicalSpace U] [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- With simple ends a puncture has at most one end. -/
theorem endCount_eq_zero_or_one {q : ℕ} {a : Fin q → ℝ × ℝ → Sbar × ℝ} (ha : Span.HasSimpleEnds a)
    (v : ↥(range ι)ᶜ) : endCount ι a v = 0 ∨ endCount ι a v = 1 := by
  classical
  have h : (Finset.univ.filter fun j : Fin q × Bool =>
      Straighten.endPoint (a j.1) j.2 = v.1).card ≤ 1 :=
    Finset.card_le_one.2 fun j hj j' hj' =>
      ha ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hj').2.symm)
  simp only [endCount]
  omega

omit [TopologicalSpace U] in
/-- Links with as many ends at every puncture have one set of ends. -/
theorem range_endPoint_eq_of_endCount_eq {L L' : Link (range ι)ᶜ} {p q p' q' : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}
    {c' : Fin p' → ℝ × ℝ → Sbar × ℝ} {a' : Fin q' → ℝ × ℝ → Sbar × ℝ}
    (h : L.IsCrossingless c a) (h' : L'.IsCrossingless c' a')
    (he : endCount ι a = endCount ι a') :
    (range fun j : Fin q × Bool => Straighten.endPoint (a j.1) j.2) =
      range fun j : Fin q' × Bool => Straighten.endPoint (a' j.1) j.2 := by
  have key : ∀ {m : ℕ} (b : Fin m → ℝ × ℝ → Sbar × ℝ) (y : Sbar) (hy : y ∈ (range ι)ᶜ),
      y ∈ (range fun j : Fin m × Bool => Straighten.endPoint (b j.1) j.2) ↔
        endCount ι b ⟨y, hy⟩ ≠ 0 := fun b y hy => by
    classical
    rw [endCount, Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]
    simp
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    exact (key a' _ (endPoint_notMem_range h j.1 j.2)).2
      (he ▸ (key a _ _).1 (mem_range_self j))
  · rintro ⟨j, rfl⟩
    exact (key a _ (endPoint_notMem_range h' j.1 j.2)).2
      (he.symm ▸ (key a' _ _).1 (mem_range_self j))

variable (ι) in
/-- The values of reduced links times monomials in the horocycle lengths. -/
def reducedValues [Fintype ↥(range ι)ᶜ] : Set (DecoratedSpace ι → ℂ) :=
  {φ | ∃ (m : ↥(range ι)ᶜ → ℤ) (L : Link (range ι)ᶜ) (p q : ℕ)
    (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
    L.IsCrossingless c a ∧ IsEssentialParam L c a ∧ Span.HasSimpleEnds a ∧
      φ = fun x => (∏ v, endLength x v.1 ^ m v) * classicalValue x c a}

/-- Monomials keep the span of the values. -/
theorem monomial_mul_mem_span [Fintype ↥(range ι)ᶜ] (e : ↥(range ι)ᶜ → ℤ)
    {φ : DecoratedSpace ι → ℂ} (hφ : φ ∈ span ℂ (reducedValues ι)) :
    (fun x => ∏ v, endLength x v.1 ^ e v) * φ ∈ span ℂ (reducedValues ι) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨m, L, p, q, c, a, h, he, ha, rfl⟩ := hφ
    refine subset_span ⟨e + m, L, p, q, c, a, h, he, ha, funext fun x => ?_⟩
    rw [Pi.mul_apply, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Pi.add_apply, zpow_add₀]
    rw [endLength_coe]
    exact Complex.ofReal_ne_zero.2 (x.horocycleLength ⟨v.1, v.2⟩).2.ne'
  | zero => rw [mul_zero]; exact zero_mem _
  | add φ ψ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul z φ _ h => rw [mul_smul_comm]; exact smul_mem _ z h

/-- **Products of values.**  As reduced links span, the product of the values of two crossingless
links is a combination of values of reduced links times monomials. -/
theorem mul_classicalValue_mem_span [Fintype ↥(range ι)ᶜ]
    {u : ↥(range ι)ᶜ → (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hW : ∀ x : DecoratedSpace ι, ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o _ 1 u) = ⊤)
    {L L' : Link (range ι)ᶜ} {p q p' q' : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}
    {c' : Fin p' → ℝ × ℝ → Sbar × ℝ} {a' : Fin q' → ℝ × ℝ → Sbar × ℝ}
    (h : L.IsCrossingless c a) (h' : L'.IsCrossingless c' a') :
    (fun x : DecoratedSpace ι => classicalValue x c a * classicalValue x c' a') ∈
      span ℂ (reducedValues ι) := by
  obtain ⟨χ, hχ, hχv⟩ := exists_ringHom_horocycle ι (Int.castRingHom ℂ)
  choose W hiso hcross hpunct htriv hloop hstack hempty hval using hW
  obtain ⟨Φ, hΦ, hΦW⟩ := exists_addMonoidHom_of_linkValue o χ (u := u) (s := 1) (map_one χ)
    (fun L x => W x L) (fun L L' h => funext fun x => hiso x L L' h)
    (fun Lp LA LB h => funext fun x => hcross x Lp LA LB h)
    (fun v Lp Ll Lr h => funext fun x => by
      simp only [Pi.mul_apply, Pi.add_apply, hu, hχv]
      exact hpunct x v Lp Ll Lr h)
    (fun L L' h => funext fun x => htriv x L L' h)
    (fun v L L' h => funext fun x => hloop x v L L' h)
  have hall : ∀ b, Φ b ∈ span ℂ (reducedValues ι) := by
    intro b
    have hb : b ∈ span (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))
        (Span.reducedSet ι o _ 1 u) := hspan ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨K, p, q, k, w, hk, he, hw, rfl⟩ := hb
      refine subset_span ⟨0, K, p, q, k, w, hk, he, hw, funext fun x => ?_⟩
      rw [hΦW]
      simp [hval x K p q k w hk]
    | zero => rw [map_zero]; exact zero_mem _
    | add b b' _ _ hb hb' => rw [map_add]; exact add_mem hb hb'
    | smul r b _ hb =>
      rw [hΦ]
      induction r using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, zero_mul]; exact zero_mem _
      | add r r' hr hr' => rw [map_add, add_mul]; exact add_mem hr hr'
      | single m z =>
        have e : χ (AddMonoidAlgebra.single m z) =
            (z : ℂ) • fun x => ∏ v, endLength x v.1 ^ (m v) := funext fun x => by
          rw [horocycleCharacter_single hχ hχv, Pi.smul_apply, smul_eq_mul, finsuppProd_horocycle]
          rfl
        rw [e, smul_mul_assoc]
        exact smul_mem _ _ (monomial_mul_mem_span _ hb)
  have e : (fun x : DecoratedSpace ι => classicalValue x c a * classicalValue x c' a') =
      Φ (SkeinModule.mk o _ 1 u (L.stack L')) := by
    rw [hΦW]
    funext x
    rw [hstack, hval x L p q c a h, hval x L' p' q' c' a' h']
  rw [e]
  exact hall _

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A monomial in the horocycle lengths is not zero. -/
theorem prod_zpow_endLength_ne_zero [Fintype ↥(range ι)ᶜ] (e : ↥(range ι)ᶜ → ℤ)
    (x : DecoratedSpace ι) : ∏ v, endLength x v.1 ^ e v ≠ 0 := by
  obtain ⟨r, hr, e'⟩ := exists_prod_zpow_eq_ofReal e x
  rw [e']
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- **The weight of a value.**  If the square of the value times the lengths at the ends does not
depend on the horocycles, the value has minus the numbers of ends as weight. -/
theorem classicalValue_moveHorocycles [Fintype ↥(range ι)ᶜ] {L : Link (range ι)ᶜ} {p q : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ} (h : L.IsCrossingless c a)
    (he : IsEssentialParam L c a)
    (hinv : ∀ x y : DecoratedSpace ι, x.forget = y.forget →
      classicalValue x c a * classicalValue x c a *
          ∏ j : Fin q × Bool, endLength x (Straighten.endPoint (a j.1) j.2) =
        classicalValue y c a * classicalValue y c a *
          ∏ j : Fin q × Bool, endLength y (Straighten.endPoint (a j.1) j.2))
    (k : ↥(range ι)ᶜ → ℤ) (x : DecoratedSpace ι) :
    classicalValue (moveHorocycles k x) c a =
      (∏ v, (2 : ℂ) ^ (-endCount ι a v * k v)) * classicalValue x c a := by
  obtain ⟨r, hr, er⟩ := exists_classicalValue_eq_ofReal he x
  obtain ⟨r', hr', er'⟩ := exists_classicalValue_eq_ofReal he (moveHorocycles k x)
  have h2 := hinv (moveHorocycles k x) x rfl
  rw [prod_endLength_eq h, prod_endLength_eq h, prod_zpow_moveHorocycles, er, er'] at h2
  have hsq : (∏ v, (2 : ℂ) ^ (2 * endCount ι a v * k v)) =
      (∏ v, (2 : ℂ) ^ (endCount ι a v * k v)) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun v _ => by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
  let Q : ℝ := ∏ v, (2 : ℝ) ^ (endCount ι a v * k v)
  have hQ : 0 < Q := Finset.prod_pos fun v _ => zpow_pos two_pos _
  have hQc : (∏ v, (2 : ℂ) ^ (endCount ι a v * k v)) = (Q : ℂ) := by simp [Q]
  have hne := prod_zpow_endLength_ne_zero (endCount ι a) x
  rw [hsq, hQc] at h2
  have h3 : (r' : ℂ) * r' * (Q : ℂ) ^ 2 = (r : ℂ) * r := mul_right_cancel₀ hne (by
    linear_combination h2)
  have h4 : (r' * Q) ^ 2 = r ^ 2 := by
    exact_mod_cast (show ((r' : ℂ) * Q) ^ 2 = (r : ℂ) ^ 2 by linear_combination h3)
  have h5 : r' * Q = r := (pow_left_inj₀ (mul_nonneg hr' hQ.le) hr two_ne_zero).1 h4
  have hneg : (∏ v, (2 : ℂ) ^ (-endCount ι a v * k v)) = ((Q : ℂ))⁻¹ := by
    rw [← hQc, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [neg_mul, zpow_neg]
  rw [er, er', hneg, ← h5, Complex.ofReal_mul, mul_comm (r' : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hQ.ne'), one_mul]

/-- **Independence of the values of reduced links.**  Let `F` be independent functions of the
point of Teichmüller space with exponents, products of exponents at most the sum and squares of
exactly the double, spanning the values of loop systems.  If the doubled values of distinct
reduced links with the same ends have distinct leading exponents, then the values of reduced links
times monomials in the horocycle lengths are independent. -/
theorem linearIndependent_values_of_leading {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    {u : ↥(range ι)ᶜ → (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))ˣ}
    (hu : ∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hW : ∀ x : DecoratedSpace ι, ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
      (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧ W (Link.empty _) = 1 ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range ι)ᶜ →₀ ℤ))
      (Span.reducedSet ι o _ 1 u) = ⊤)
    {Exp : Type*} [AddCommMonoid Exp] [LinearOrder Exp] [IsOrderedCancelAddMonoid Exp]
    {S : Set Exp} (F : S → DecoratedSpace ι → ℂ) (hF : LinearIndependent ℂ F)
    (hmul : ∀ e e' : S, F e * F e' ∈
      span ℂ (F '' {d | (d : Exp) ≤ (e : Exp) + (e' : Exp)}))
    (hsq : ∀ e : S, ∃ d : S, (d : Exp) = (e : Exp) + (e : Exp) ∧ ∃ b : ℂ, b ≠ 0 ∧
      F e * F e - b • F d ∈ span ℂ (F '' {t | (t : Exp) < (d : Exp)}))
    (hforget : ∀ e (x y : DecoratedSpace ι), x.forget = y.forget → F e x = F e y)
    (hloop : ∀ (L : Link (range ι)ᶜ) (p : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c Fin.elim0 → IsEssentialParam L c Fin.elim0 →
      (fun x : DecoratedSpace ι => classicalValue x c Fin.elim0) ∈ span ℂ (range F))
    (hlead : ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ),
      (∀ i, (L i).IsCrossingless (c i) (a i)) → (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      (∀ i j, (range fun e : Fin (q i) × Bool => Straighten.endPoint (a i e.1) e.2) =
        range fun e : Fin (q j) × Bool => Straighten.endPoint (a j e.1) e.2) →
      Function.Injective (fun i => LinkClass.mk (L i)) →
      ∃ K : Fin N → S, Function.Injective K ∧ ∀ i, ∃ b : ℂ, b ≠ 0 ∧
        (fun x : DecoratedSpace ι => classicalValue x (c i) (a i) * classicalValue x (c i) (a i) *
            ∏ e : Fin (q i) × Bool, endLength x (Straighten.endPoint (a i e.1) e.2)) -
          b • F (K i) ∈ span ℂ (F '' {t | (t : Exp) < (K i : Exp)})) :
    ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ)
      (α : Fin N → (↥(range ι)ᶜ →₀ ℤ)),
      (∀ i, (L i).IsCrossingless (c i) (a i)) → (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      Function.Injective (fun i => (LinkClass.mk (L i), α i)) → ∀ z : Fin N → ℂ,
      (∀ x : DecoratedSpace ι,
        ∑ i, z i * ((α i).prod fun v e => ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) ^ e) *
          classicalValue x (c i) (a i) = 0) → z = 0 := by
  classical
  let : Fintype ↥(range ι)ᶜ := hS.2.2.1.fintype
  have hinvF : ∀ φ ∈ span ℂ (range F), ∀ x y : DecoratedSpace ι, x.forget = y.forget →
      φ x = φ y := by
    intro φ hφ x y hxy
    induction hφ using Submodule.span_induction with
    | mem φ hφ => obtain ⟨e, rfl⟩ := hφ; exact hforget e x y hxy
    | zero => rfl
    | add φ ψ _ _ h h' => simp [h, h']
    | smul b φ _ h => simp [h]
  have hwt : ∀ {L : Link (range ι)ᶜ} {p q : ℕ} {c : Fin p → ℝ × ℝ → Sbar × ℝ}
      {a : Fin q → ℝ × ℝ → Sbar × ℝ}, L.IsCrossingless c a → IsEssentialParam L c a →
      Span.HasSimpleEnds a → ∀ k x, classicalValue (moveHorocycles k x) c a =
        (∏ v, (2 : ℂ) ^ (-endCount ι a v * k v)) * classicalValue x c a := by
    intro L p q c a h he ha
    refine classicalValue_moveHorocycles h he fun x y hxy => ?_
    obtain ⟨K, -, hK⟩ := hlead 1 (fun _ => L) (fun _ => p) (fun _ => q) (fun _ => c) (fun _ => a)
      (fun _ => h) (fun _ => he) (fun _ => ha) (fun _ _ => rfl) fun i j _ => Subsingleton.elim i j
    obtain ⟨b, -, hb⟩ := hK 0
    have hmem : (fun x : DecoratedSpace ι => classicalValue x c a * classicalValue x c a *
        ∏ e : Fin q × Bool, endLength x (Straighten.endPoint (a e.1) e.2)) ∈ span ℂ (range F) := by
      rw [← sub_add_cancel (fun x : DecoratedSpace ι => classicalValue x c a *
        classicalValue x c a * ∏ e : Fin q × Bool,
          endLength x (Straighten.endPoint (a e.1) e.2)) (b • F (K 0))]
      exact add_mem (span_mono (image_subset_range _ _) hb)
        (smul_mem _ _ (subset_span (mem_range_self _)))
    exact hinvF _ hmem x y hxy
  intro N L p q c a α hL he ha hinj z h0
  funext i₀
  by_contra hz
  let w : Fin N → ↥(range ι)ᶜ → ℤ := fun i v => 2 * α i v - endCount ι (a i) v
  let J := {i : Fin N // w i = w i₀}
  have hsame : ∀ i : J, endCount ι (a i.1) = endCount ι (a i₀) ∧ α i.1 = α i₀ := by
    rintro ⟨i, hi⟩
    have key : ∀ v, endCount ι (a i) v = endCount ι (a i₀) v ∧ α i v = α i₀ v := fun v => by
      have h1 := congr_fun hi v
      simp only [w] at h1
      rcases endCount_eq_zero_or_one (ha i) v with h2 | h2 <;>
        rcases endCount_eq_zero_or_one (ha i₀) v with h3 | h3 <;> omega
    exact ⟨funext fun v => (key v).1, Finsupp.ext fun v => (key v).2⟩
  have hsum : ∀ x : DecoratedSpace ι,
      ∑ i : J, z i.1 * classicalValue x (c i.1) (a i.1) = 0 := by
    intro x
    have hgr := sum_filter_eq_zero_of_weights (moveHorocycles (ι := ι)) Finset.univ w
      (fun i x => z i * (∏ v, endLength x v.1 ^ α i v) * classicalValue x (c i) (a i))
      (fun i _ k x => by
        simp only [prod_zpow_moveHorocycles, hwt (hL i) (he i) (ha i)]
        have e : (∏ v, (2 : ℂ) ^ (w i v * k v)) = (∏ v, (2 : ℂ) ^ (2 * α i v * k v)) *
            ∏ v, (2 : ℂ) ^ (-endCount ι (a i) v * k v) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [← zpow_add₀ two_ne_zero]
          simp only [w]
          ring_nf
        rw [e]
        ring)
      (fun x => by simpa only [← finsuppProd_horocycle] using h0 x) (w i₀) x
    rw [Finset.sum_subtype _ (p := fun i => w i = w i₀) (fun i => by simp)] at hgr
    refine (mul_eq_zero.1 ?_).resolve_left (prod_zpow_endLength_ne_zero (α i₀) x)
    rw [Finset.mul_sum, ← hgr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hsame i).2]
    ring
  let f : J → DecoratedSpace ι → ℂ := fun i x => classicalValue x (c i.1) (a i.1)
  let P : DecoratedSpace ι → ℂ := fun x => ∏ v, endLength x v.1 ^ endCount ι (a i₀) v
  have hP : ∀ (i : J) (x : DecoratedSpace ι),
      ∏ e : Fin (q i.1) × Bool, endLength x (Straighten.endPoint (a i.1 e.1) e.2) = P x :=
    fun i x => by rw [prod_endLength_eq (hL i.1), (hsame i).1]
  have hprod : ∀ i j : J, f i * f j * P ∈ span ℂ (range F) := by
    intro i j
    have h1 := monomial_mul_mem_span (endCount ι (a i₀))
      (mul_classicalValue_mem_span hu hW hspan (hL i.1) (hL j.1))
    rw [mem_span_set'] at h1
    obtain ⟨m, b, φ, hφ⟩ := h1
    choose e L' p' q' c' a' h' he' ha' heq using fun t => (φ t).2
    have hgr : ∀ x : DecoratedSpace ι, (f i * f j * P) x =
        ∑ t ∈ Finset.univ.filter (fun t => (fun v => 2 * e t v - endCount ι (a' t) v) = 0),
          b t * (φ t).1 x := by
      intro x
      have hφ' : ∀ y : DecoratedSpace ι, (f i * f j * P) y = ∑ t, b t * (φ t).1 y := fun y => by
        have := congr_fun hφ y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        simp only [f, P, Pi.mul_apply]
        ring
      let ψ : Option (Fin m) → DecoratedSpace ι → ℂ :=
        fun t y => t.elim ((f i * f j * P) y) fun t => -(b t * (φ t).1 y)
      let wt : Option (Fin m) → ↥(range ι)ᶜ → ℤ :=
        fun t => t.elim 0 fun t v => 2 * e t v - endCount ι (a' t) v
      have h := sum_filter_eq_zero_of_weights (moveHorocycles (ι := ι)) Finset.univ wt ψ ?_ ?_ 0 x
      · rw [Finset.sum_filter, Fintype.sum_option] at h
        simp only [wt, Option.elim, if_pos, ψ] at h
        rw [Finset.sum_filter]
        refine eq_of_sub_eq_zero (Eq.trans ?_ h)
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by
          by_cases ht : (fun v => 2 * e t v - endCount ι (a' t) v) = 0
          · rw [if_pos ht]
            exact (if_pos ht).symm
          · rw [if_neg ht, neg_zero]
            exact (if_neg ht).symm
      · rintro (_ | t) - k y
        · simp only [ψ, wt, Option.elim, f, P, Pi.mul_apply, Pi.zero_apply, zero_mul, zpow_zero,
            Finset.prod_const_one, one_mul, prod_zpow_moveHorocycles,
            hwt (hL i.1) (he i.1) (ha i.1), hwt (hL j.1) (he j.1) (ha j.1), (hsame i).1,
            (hsame j).1]
          have e0 : (∏ v, (2 : ℂ) ^ (-endCount ι (a i₀) v * k v)) *
              (∏ v, (2 : ℂ) ^ (-endCount ι (a i₀) v * k v)) *
              (∏ v, (2 : ℂ) ^ (2 * endCount ι (a i₀) v * k v)) = 1 := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun v _ => ?_
            rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
            ring_nf
            simp
          linear_combination (classicalValue y (c i.1) (a i.1) * classicalValue y (c j.1) (a j.1) *
            ∏ v, endLength y v.1 ^ endCount ι (a i₀) v) * e0
        · simp only [ψ, wt, Option.elim, heq t, prod_zpow_moveHorocycles,
            hwt (h' t) (he' t) (ha' t)]
          have e0 : (∏ v, (2 : ℂ) ^ ((2 * e t v - endCount ι (a' t) v) * k v)) =
              (∏ v, (2 : ℂ) ^ (2 * e t v * k v)) *
                ∏ v, (2 : ℂ) ^ (-endCount ι (a' t) v * k v) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun v _ => ?_
            rw [← zpow_add₀ two_ne_zero]
            ring_nf
          rw [e0]
          ring
      · intro y
        rw [Fintype.sum_option]
        simp only [ψ, Option.elim, Finset.sum_neg_distrib]
        rw [hφ', add_neg_cancel]
    rw [show f i * f j * P = ∑ t ∈ Finset.univ.filter (fun t =>
        (fun v => 2 * e t v - endCount ι (a' t) v) = 0), b t • (φ t).1 from
      funext fun x => by
        rw [hgr, Finset.sum_apply]
        rfl]
    refine Submodule.sum_mem _ fun t ht => smul_mem _ _ ?_
    have hw0 : ∀ v, e t v = 0 ∧ endCount ι (a' t) v = 0 := fun v => by
      have h2 := congr_fun (Finset.mem_filter.1 ht).2 v
      simp only [Pi.zero_apply] at h2
      rcases endCount_eq_zero_or_one (ha' t) v with h3 | h3 <;> omega
    have hq : q' t = 0 := by
      by_contra hq
      let j₀ : Fin (q' t) := ⟨0, Nat.pos_of_ne_zero hq⟩
      have h3 := (hw0 ⟨_, endPoint_notMem_range (h' t) j₀ false⟩).2
      rw [endCount, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3
      exact h3 (Finset.mem_univ (j₀, false)) rfl
    rw [heq t, show (fun x : DecoratedSpace ι => (∏ v, endLength x v.1 ^ e t v) *
      classicalValue x (c' t) (a' t)) = fun x => classicalValue x (c' t) (a' t) from
        funext fun x => by simp [fun v => (hw0 v).1]]
    have helim : ∀ (q₀ : ℕ) (a₀ : Fin q₀ → ℝ × ℝ → Sbar × ℝ), q₀ = 0 →
        (L' t).IsCrossingless (c' t) a₀ → IsEssentialParam (L' t) (c' t) a₀ →
        (fun x : DecoratedSpace ι => classicalValue x (c' t) a₀) ∈ span ℂ (range F) := by
      rintro q₀ a₀ rfl h1 h2
      have h3 : a₀ = Fin.elim0 := funext fun v => v.elim0
      subst h3
      exact hloop _ _ _ h1 h2
    exact helim _ _ hq (h' t) (he' t)
  let ε : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  obtain ⟨K, hK, hKlead⟩ := hlead (Fintype.card J) (fun t => L (ε t).1) (fun t => p (ε t).1)
    (fun t => q (ε t).1) (fun t => c (ε t).1) (fun t => a (ε t).1) (fun t => hL _) (fun t => he _)
    (fun t => ha _)
    (fun t t' => range_endPoint_eq_of_endCount_eq (hL _) (hL _)
      ((hsame (ε t)).1.trans (hsame (ε t')).1.symm))
    (fun t t' htt => ε.injective (Subtype.ext (hinj (Prod.ext htt
      ((hsame (ε t)).2.trans (hsame (ε t')).2.symm)))))
  have hzero := eq_zero_of_sum_eq_zero_of_leading hF hmul hsq f P hprod
    (fun i => K (ε.symm i)) (hK.comp ε.symm.injective)
    (fun i => by
      obtain ⟨b, hb, h1⟩ := hKlead (ε.symm i)
      refine ⟨b, hb, ?_⟩
      rw [show (fun x : DecoratedSpace ι => classicalValue x (c (ε (ε.symm i)).1)
          (a (ε (ε.symm i)).1) * classicalValue x (c (ε (ε.symm i)).1) (a (ε (ε.symm i)).1) *
          ∏ e : Fin (q (ε (ε.symm i)).1) × Bool,
            endLength x (Straighten.endPoint (a (ε (ε.symm i)).1 e.1) e.2)) = f i * f i * P from
        funext fun x => by rw [hP, ε.apply_symm_apply]; rfl] at h1
      exact h1)
    (fun i => z i.1) (funext fun x => by simpa [f] using hsum x)
  exact hz (congr_fun hzero ⟨i₀, rfl⟩)

end Skein.RogerYang
