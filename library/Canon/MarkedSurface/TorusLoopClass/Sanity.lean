/-
Tests of the loop classes `C_{a,b}` on the torus and of their brackets.
-/
import Canon.MarkedSurface.TorusLoopClass
import Canon.MarkedSurface.BraceletsBasis
import Canon.MarkedSurface.Skein.Sanity
import Canon.Lemmas.MarkedSurface.TorusLoop.Count
import Canon.Lemmas.MarkedSurface.TorusLoop.Double
import Canon.Lemmas.FurtherNotions.TorusBracket.Basis

/-!
# Tests of the loop classes on the torus

* `isTorusLoopClass_range_zpow`: for coprime `p`, `q` the straight loop `ζ ↦ (ζ ^ p, ζ ^ q)` is a
  `C_{p,q}`; in particular the two coordinate circles are a `C_{1,0}` and a `C_{0,1}`.
* `IsTorusLoopClass.forall_not_isCrossing_iff`: a `C_{a,b}` has no crossing exactly when `a` and
  `b` are coprime.
* `IsTorusLoopClass.ncard_isCrossing_add_one`: a `C_{a,b}` has exactly `gcd a b - 1` crossings.
* `isTorusLoopClass_figureEight`: a figure eight around the first factor is a `C_{2,0}`, with one
  crossing.
* `not_isTorusLoopClass_wavy`: a loop of class `(2, 0)` with more crossings is not a `C_{2,0}`.
* `exists_isTorusLoopClass`, `not_isTorusLoopClass_zero_zero`: every index other than `(0, 0)` has
  a diagram, and `(0, 0)` has none.
* `isTorusLoopClass_neg_iff`, `IsTorusLoopClass.eq_or_eq_neg_of_gcd_eq_one`: the diagrams
  `C_{a,b}` and `C_{-a,-b}` are the same, and a diagram without crossings has no other index.
* `IsTorusLoopClass.image`: an automorphism of the torus carries the `C_{a,b}` to the loop classes
  of the images of the indices, so the choice of the generators is immaterial.
* `isTorusLoopBracket_zero_zero_iff`, `isTorusLoopBracket_iff_of_ne`: the bracket of the index
  `(0, 0)` is `2`, and the brackets of another index are the classes of its diagrams.
* `IsTorusLoopBracket.unique`: the bracket of an index is unique, whatever taut loop is taken.
* `IsTorusLoopBracket.mul_eq_add`: the product rule
  `⟨C_{a,b}⟩ ⟨C_{c,d}⟩ = ⟨C_{a+c,b+d}⟩ + ⟨C_{a-c,b-d}⟩`.
* `isTorusLoopBracket_mul_self`: for the first coordinate circle and the loop that runs twice
  around the first factor, the product rule `⟨C_{1,0}⟩ ⟨C_{1,0}⟩ = ⟨C_{2,0}⟩ + z` holds exactly
  when `z` is the bracket `2` of the index `(0, 0)`.
* `IsTorusLoopBracket.eq_aeval_chebyshev`: the bracket `⟨C_{np,nq}⟩` is `T_n(⟨C_{p,q}⟩)`.
* `braceletsBasis_torus`, `IsTorusLoopBracket.eq_or_eq_neg`: the bracelets basis of the torus
  consists of `1` and the brackets of the indices other than `(0, 0)`, among which only
  `⟨C_{a,b}⟩` and `⟨C_{-a,-b}⟩` coincide, and it is a basis of the skein algebra.
* `not_isTorusLoopBracket_one`: the unit of the skein algebra is not a bracket.
-/

namespace MarkedSurface

open Set Topology FurtherNotions.TorusBracket Skein.TorusProductToSum

/-! ### Loops and their classes -/

/-- The loop `ζ ↦ (ζ ^ a, ζ ^ b)` at a point. -/
theorem torusLoop_apply (a b : ℤ) (ζ : Circle) : torusLoop a b ζ = (ζ ^ a, ζ ^ b) := rfl

/-- The loop `ζ ↦ (ζ ^ a, ζ ^ b)` of the definition is the loop `Torus.powerLoop a b` of the
lemmas on loops on the torus. -/
theorem torusLoop_eq_powerLoop (a b : ℤ) : torusLoop a b = Torus.powerLoop a b := rfl

/-- A loop on the torus is freely homotopic to `ζ ↦ (ζ ^ a, ζ ^ b)` exactly when its two
coordinates have the degrees `a` and `b`. -/
theorem homotopic_torusLoop_iff {c : C(Circle, Circle × Circle)} {a b : ℤ} :
    c.Homotopic (torusLoop a b) ↔ Torus.loopClass c = ![a, b] :=
  Torus.homotopic_powerLoop_iff

/-- A loop diagram and its loop run backwards. -/
theorem IsLoopDiagram.reverse {S : Type*} [TopologicalSpace S] {C : Set S} {c : C(Circle, S)}
    (h : IsLoopDiagram C c) :
    IsLoopDiagram C (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩) := by
  obtain ⟨hC, hr, hinj, hst⟩ := h
  obtain ⟨hr', hinj', hst'⟩ := loop_comp_zpow_neg_one hr hinj hst
  exact ⟨hC, hr', hinj', hst'⟩

/-- The image of a loop diagram under a homeomorphism is a loop diagram. -/
theorem IsLoopDiagram.image {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {C : Set S}
    {c : C(Circle, S)} (h : IsLoopDiagram C c) (g : S ≃ₜ T) :
    IsLoopDiagram (g '' C) ((g : C(S, T)).comp c) := by
  obtain ⟨hC, hr, hinj, hst⟩ := h
  exact loop_image g hC hr hinj hst

/-- A loop run backwards has the opposite class. -/
theorem homotopic_torusLoop_neg {c : C(Circle, Circle × Circle)} {a b : ℤ}
    (h : c.Homotopic (torusLoop a b)) :
    (c.comp ⟨fun ζ : Circle => ζ ^ (-1 : ℤ), continuous_zpow (-1)⟩).Homotopic
      (torusLoop (-a) (-b)) := by
  rw [homotopic_torusLoop_iff] at h ⊢
  ext i
  rw [Torus.loopClass_comp_zpow, h]
  fin_cases i <;> simp

/-- A loop diagram without crossings is the image of an injective loop. -/
theorem IsLoopDiagram.injective {S : Type*} [TopologicalSpace S] {C : Set S} {c : C(Circle, S)}
    (h : IsLoopDiagram C c) (hX : ∀ x, ¬ IsCrossing ∅ C x) : Function.Injective c :=
  fun ζ ζ' hζ => (h.2.2.1 ζ ζ' hζ).resolve_right (hX _)

/-! ### First properties -/

/-- A loop class is a curve diagram on the torus without marked points. -/
theorem IsTorusLoopClass.isCurveDiagram {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : IsCurveDiagram ∅ C := by
  obtain ⟨-, c, hL, -⟩ := h
  exact hL.1

/-- A loop class has finitely many crossings, so that their number is meaningful. -/
theorem IsTorusLoopClass.finite_isCrossing {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : {p | IsCrossing ∅ C p}.Finite :=
  h.isCurveDiagram.finite_crossings

/-- A loop class is connected: it has a single component. -/
theorem IsTorusLoopClass.isConnected {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : IsConnected C := by
  obtain ⟨-, c, ⟨-, hr, -⟩, -⟩ := h
  rw [← hr]
  exact isConnected_range c.continuous

/-- The index `(0, 0)` has no diagram. -/
theorem not_isTorusLoopClass_zero_zero (C : Set (Circle × Circle)) : ¬ IsTorusLoopClass 0 0 C :=
  fun h => h.1.elim (fun h0 => h0 rfl) fun h0 => h0 rfl

/-- The diagrams `C_{a,b}` and `C_{-a,-b}` are the same: a loop class does not remember the
direction of its loop. -/
theorem isTorusLoopClass_neg_iff {a b : ℤ} {C : Set (Circle × Circle)} :
    IsTorusLoopClass (-a) (-b) C ↔ IsTorusLoopClass a b C := by
  have key : ∀ a b : ℤ, IsTorusLoopClass a b C → IsTorusLoopClass (-a) (-b) C := by
    rintro a b ⟨hab, c, hL, hc, hmin⟩
    refine ⟨by simpa using hab, _, hL.reverse, homotopic_torusLoop_neg hc, fun C' c' hL' hc' => ?_⟩
    have h1 := homotopic_torusLoop_neg hc'
    rw [neg_neg, neg_neg] at h1
    exact hmin C' _ hL'.reverse h1
  refine ⟨fun h => ?_, key a b⟩
  have h1 := key _ _ h
  rwa [neg_neg, neg_neg] at h1

/-- Two diagrams `C_{a,b}` with the same index have the same number of crossings. -/
theorem IsTorusLoopClass.ncard_isCrossing_eq {a b : ℤ} {C C' : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) (h' : IsTorusLoopClass a b C') :
    {p | IsCrossing ∅ C p}.ncard = {p | IsCrossing ∅ C' p}.ncard := by
  obtain ⟨-, c, hL, hc, hmin⟩ := h
  obtain ⟨-, c', hL', hc', hmin'⟩ := h'
  exact le_antisymm (hmin C' c' hL' hc') (hmin' C c hL hc)

/-- Every index other than `(0, 0)` has a diagram `C_{a,b}`. -/
theorem exists_isTorusLoopClass {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ C : Set (Circle × Circle), IsTorusLoopClass a b C := by
  classical
  have hex : ∃ n : ℕ, ∃ (C : Set (Circle × Circle)) (c : C(Circle, Circle × Circle)),
      IsLoopDiagram C c ∧ c.Homotopic (torusLoop a b) ∧ {p | IsCrossing ∅ C p}.ncard = n := by
    obtain ⟨C, c, hclass, hC, hr, hinj, hst⟩ := exists_loop_of_class hab
    exact ⟨_, C, c, ⟨hC, hr, hinj, hst⟩, homotopic_torusLoop_iff.2 hclass, rfl⟩
  obtain ⟨C, c, hL, hc, hn⟩ := Nat.find_spec hex
  refine ⟨C, hab, c, hL, hc, fun C' c' hL' hc' => ?_⟩
  change {p | IsCrossing ∅ C p}.ncard ≤ {p | IsCrossing ∅ C' p}.ncard
  rw [hn]
  exact Nat.find_min' hex ⟨C', c', hL', hc', rfl⟩

/-! ### Simple loops -/

/-- For coprime integers `p`, `q` the straight loop `ζ ↦ (ζ ^ p, ζ ^ q)` is a `C_{p,q}`. -/
theorem isTorusLoopClass_range_zpow {p q : ℤ} (h : Int.gcd p q = 1) :
    IsTorusLoopClass p q (range fun ζ : Circle => (ζ ^ p, ζ ^ q)) := by
  obtain ⟨hC, hinj, hX⟩ := isCurveDiagram_range_powerLoop h
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at h
    simp at h
  refine ⟨hpq, torusLoop p q, ⟨hC, rfl, fun ζ ζ' hζ => Or.inl (hinj hζ),
    fun ζ hζ => absurd hζ (hX _)⟩, ContinuousMap.Homotopic.refl _, fun C' c' _ _ => ?_⟩
  have e : {x | IsCrossing ∅ (range fun ζ : Circle => (ζ ^ p, ζ ^ q)) x} = ∅ :=
    eq_empty_iff_forall_notMem.2 hX
  change {x | IsCrossing ∅ (range fun ζ : Circle => (ζ ^ p, ζ ^ q)) x}.ncard ≤
    {x | IsCrossing ∅ C' x}.ncard
  rw [e, ncard_empty]
  exact Nat.zero_le _

/-- The first coordinate circle, the generator `α`, is a `C_{1,0}`. -/
theorem isTorusLoopClass_meridian :
    IsTorusLoopClass 1 0 ((univ : Set Circle) ×ˢ ({1} : Set Circle)) := by
  have e : (univ : Set Circle) ×ˢ ({1} : Set Circle) =
      range fun ζ : Circle => (ζ ^ (1 : ℤ), ζ ^ (0 : ℤ)) := by
    ext x
    constructor
    · rintro ⟨-, h2⟩
      exact ⟨x.1, Prod.ext (zpow_one _) ((zpow_zero _).trans (mem_singleton_iff.1 h2).symm)⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨mem_univ _, by simp⟩
  rw [e]
  exact isTorusLoopClass_range_zpow (by simp)

/-- The second coordinate circle, the generator `β`, is a `C_{0,1}`. -/
theorem isTorusLoopClass_longitude :
    IsTorusLoopClass 0 1 (({1} : Set Circle) ×ˢ (univ : Set Circle)) := by
  have e : ({1} : Set Circle) ×ˢ (univ : Set Circle) =
      range fun ζ : Circle => (ζ ^ (0 : ℤ), ζ ^ (1 : ℤ)) := by
    ext x
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨x.2, Prod.ext ((zpow_zero _).trans (mem_singleton_iff.1 h1).symm) (zpow_one _)⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨by simp, mem_univ _⟩
  rw [e]
  exact isTorusLoopClass_range_zpow (by simp)

/-- A diagram `C_{a,b}` has no crossing exactly when `a` and `b` are coprime: the simple closed
curves on the torus are those of the primitive classes. -/
theorem IsTorusLoopClass.forall_not_isCrossing_iff {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : (∀ x, ¬ IsCrossing ∅ C x) ↔ Int.gcd a b = 1 := by
  have hfin := h.finite_isCrossing
  obtain ⟨hab, c, hL, hc, hmin⟩ := h
  constructor
  · intro hX
    by_contra hg
    obtain ⟨x, hx⟩ := exists_isCrossing_of_gcd_ne_one hL.2.2.1 (homotopic_torusLoop_iff.1 hc)
      hab hg
    exact hX x hx
  · intro hg x hx
    obtain ⟨-, c₀, hL₀, hc₀, -⟩ := isTorusLoopClass_range_zpow hg
    obtain ⟨-, -, hX₀⟩ := isCurveDiagram_range_powerLoop hg
    have h1 : {x | IsCrossing ∅ C x}.ncard ≤
        {x | IsCrossing ∅ (range fun ζ : Circle => (ζ ^ a, ζ ^ b)) x}.ncard :=
      hmin _ c₀ hL₀ hc₀
    have e : {x | IsCrossing ∅ (range fun ζ : Circle => (ζ ^ a, ζ ^ b)) x} = ∅ :=
      eq_empty_iff_forall_notMem.2 hX₀
    rw [e, ncard_empty, Nat.le_zero, ncard_eq_zero hfin] at h1
    exact (eq_empty_iff_forall_notMem.1 h1) x hx

/-- A diagram without crossings determines its index up to sign: if a `C_{a,b}` with `a` and `b`
coprime is also a `C_{a',b'}`, then `(a', b')` is `(a, b)` or `(-a, -b)`.  So the only
coincidences among these diagrams are those of `C_{a,b}` with `C_{-a,-b}`. -/
theorem IsTorusLoopClass.eq_or_eq_neg_of_gcd_eq_one {a b a' b' : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) (h' : IsTorusLoopClass a' b' C) (hg : Int.gcd a b = 1) :
    (a' = a ∧ b' = b) ∨ (a' = -a ∧ b' = -b) := by
  have hX := h.forall_not_isCrossing_iff.2 hg
  obtain ⟨-, c, hL, hc, -⟩ := h
  obtain ⟨-, c', hL', hc', -⟩ := h'
  have hr : range c = range c' := hL.2.1.trans hL'.2.1.symm
  have h1 := Torus.loopClass_eq_or_eq_neg_of_range_eq (hL.injective hX) (hL'.injective hX) hr
  rw [homotopic_torusLoop_iff.1 hc, homotopic_torusLoop_iff.1 hc'] at h1
  rcases h1 with h1 | h1
  · exact Or.inl ⟨by simpa using congrFun h1 0, by simpa using congrFun h1 1⟩
  · exact Or.inr ⟨by simpa using congrFun h1 0, by simpa using congrFun h1 1⟩

/-- The first coordinate circle is not a `C_{0,1}`: its loop does not represent `β`. -/
theorem not_isTorusLoopClass_zero_one_meridian :
    ¬ IsTorusLoopClass 0 1 ((univ : Set Circle) ×ˢ ({1} : Set Circle)) := by
  rintro ⟨-, c, ⟨-, hr, -⟩, hc, -⟩
  have h1 : ∀ ζ, (c ζ).2 = 1 := fun ζ => by
    have : c ζ ∈ (univ : Set Circle) ×ˢ ({1} : Set Circle) := hr ▸ mem_range_self ζ
    exact this.2
  have h2 := loopClass_one_eq_zero_of_snd_eq_one h1
  rw [homotopic_torusLoop_iff.1 hc] at h2
  simp at h2

/-- The first coordinate circle is not a `C_{2,0}`: a loop that represents `α²` has a crossing. -/
theorem not_isTorusLoopClass_two_zero_meridian :
    ¬ IsTorusLoopClass 2 0 ((univ : Set Circle) ×ˢ ({1} : Set Circle)) := by
  intro h
  have h1 := (isTorusLoopClass_meridian.forall_not_isCrossing_iff).2 (by simp)
  have h2 := h.forall_not_isCrossing_iff.1 h1
  simp at h2

/-! ### Loops with crossings -/

/-- A figure eight around the first factor of the torus is a `C_{2,0}`, and it has exactly one
crossing. -/
theorem isTorusLoopClass_figureEight :
    IsTorusLoopClass 2 0
        (range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin θ))) ∧
      {p | IsCrossing ∅ (range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin θ)))
        p}.ncard = 1 := by
  obtain ⟨c, hr, hclass, hX, hC, hinj, hst⟩ := exists_loop_figureEight
  rw [hr] at hX hC hinj hst
  have e : {x | IsCrossing ∅ (range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin θ)))
      x} = {((1 : Circle), (1 : Circle))} := by
    ext x
    exact hX x
  refine ⟨⟨Or.inl two_ne_zero, c, ⟨hC, hr, hinj, hst⟩, homotopic_torusLoop_iff.2 hclass,
    fun C' c' hL' hc' => ?_⟩, by rw [e, ncard_singleton]⟩
  change {x | IsCrossing ∅ (range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin θ)))
    x}.ncard ≤ {x | IsCrossing ∅ C' x}.ncard
  rw [e, ncard_singleton]
  obtain ⟨x, hx⟩ := exists_isCrossing_of_gcd_ne_one hL'.2.2.1 (homotopic_torusLoop_iff.1 hc')
    (Or.inl two_ne_zero) (by simp)
  exact ncard_isCrossing_pos hL'.1 hx

/-- **The number of crossings.**  A diagram `C_{a,b}` has exactly `gcd a b - 1` crossings. -/
theorem IsTorusLoopClass.ncard_isCrossing_add_one {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : {x | IsCrossing ∅ C x}.ncard + 1 = Int.gcd a b :=
  (mk_eq_of_isTorusLoopClass h).1

/-- A wavy loop around the first factor of the torus is a curve diagram that consists of a
single loop of the class of `ζ ↦ (ζ ^ 2, 1)`, but it is not a `C_{2,0}`: it is not taut, since
it has more crossings than the figure eight. -/
theorem not_isTorusLoopClass_wavy :
    (∃ c : C(Circle, Circle × Circle),
        IsLoopDiagram (range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin (3 * θ)))) c ∧
          c.Homotopic (torusLoop 2 0)) ∧
      ¬ IsTorusLoopClass 2 0
        (range fun θ : ℝ => (Circle.exp (2 * θ), Circle.exp (Real.sin (3 * θ)))) := by
  obtain ⟨c, hr, hclass, hn, hC, hinj, hst⟩ := two_le_ncard_isCrossing_wavy
  rw [hr] at hn hC hinj hst
  refine ⟨⟨c, ⟨hC, hr, hinj, hst⟩, homotopic_torusLoop_iff.2 hclass⟩, fun h => ?_⟩
  have h1 := h.ncard_isCrossing_eq isTorusLoopClass_figureEight.1
  rw [isTorusLoopClass_figureEight.2] at h1
  omega

/-! ### Automorphisms of the torus -/

/-- An automorphism `(z, w) ↦ (z ^ p * w ^ u, z ^ q * w ^ v)` of the torus, with
`p v - u q = 1`, carries a diagram `C_{a,b}` to a diagram `C_{p a + u b, q a + v b}`.  So another
choice of the two generators of the fundamental group gives the same diagrams. -/
theorem IsTorusLoopClass.image {a b p u q v : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) (hdet : p * v - u * q = 1)
    (g : Circle × Circle ≃ₜ Circle × Circle)
    (hg : ∀ x, g x = (x.1 ^ p * x.2 ^ u, x.1 ^ q * x.2 ^ v)) :
    IsTorusLoopClass (p * a + u * b) (q * a + v * b) (g '' C) := by
  obtain ⟨hab, c, hL, hc, hmin⟩ := h
  have hclass := homotopic_torusLoop_iff.1 hc
  have hg' : ∀ c₀ : C(Circle, Circle × Circle),
      Torus.loopClass ((g : C(Circle × Circle, Circle × Circle)).comp c₀) =
        ![p * Torus.loopClass c₀ 0 + u * Torus.loopClass c₀ 1,
          q * Torus.loopClass c₀ 0 + v * Torus.loopClass c₀ 1] :=
    loopClass_comp_of_forall_eq (h := (g : C(Circle × Circle, Circle × Circle))) hg
  refine ⟨?_, _, hL.image g, ?_, fun C' c' hL' hc' => ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have ha : a = 0 := by linear_combination v * h1 - u * h2 - a * hdet
    have hb : b = 0 := by linear_combination p * h2 - q * h1 - b * hdet
    rcases hab with h | h
    · exact h ha
    · exact h hb
  · rw [homotopic_torusLoop_iff, hg', hclass]
    rfl
  · change {x | IsCrossing ∅ (g '' C) x}.ncard ≤ {x | IsCrossing ∅ C' x}.ncard
    rw [ncard_isCrossing_image]
    have h1 := hL'.image g.symm
    have h2 : ((g.symm : C(Circle × Circle, Circle × Circle)).comp c').Homotopic
        (torusLoop a b) := by
      rw [homotopic_torusLoop_iff]
      have h3 := hg' ((g.symm : C(Circle × Circle, Circle × Circle)).comp c')
      have h4 : (g : C(Circle × Circle, Circle × Circle)).comp
          ((g.symm : C(Circle × Circle, Circle × Circle)).comp c') = c' := by
        ext1 ζ
        exact g.apply_symm_apply (c' ζ)
      rw [h4, homotopic_torusLoop_iff.1 hc'] at h3
      have h5 := congrFun h3 0
      have h6 := congrFun h3 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h5 h6
      ext i
      fin_cases i
      · show Torus.loopClass _ 0 = a
        linear_combination (-v) * h5 + u * h6 + (a - Torus.loopClass _ 0) * hdet
      · show Torus.loopClass _ 1 = b
        linear_combination q * h5 - p * h6 + (b - Torus.loopClass _ 1) * hdet
    have h7 : {x | IsCrossing ∅ C x}.ncard ≤ {x | IsCrossing ∅ (g.symm '' C') x}.ncard :=
      hmin _ _ h1 h2
    rwa [ncard_isCrossing_image] at h7

/-! ### Brackets -/

/-- At the index `(0, 0)`, which has no diagram, the bracket is `2` and nothing else. -/
theorem isTorusLoopBracket_zero_zero_iff {x : SkeinAlgebra (∅ : Set (Circle × Circle))} :
    IsTorusLoopBracket 0 0 x ↔ x = 2 := by
  constructor
  · rintro (⟨-, -, h⟩ | ⟨C, hC, -⟩)
    · exact h
    · exact absurd hC (not_isTorusLoopClass_zero_zero C)
  · exact fun h => Or.inl ⟨rfl, rfl, h⟩

/-- The class of a diagram `C_{a,b}` in the skein algebra is a bracket of the index `(a, b)`. -/
theorem IsTorusLoopClass.isTorusLoopBracket {a b : ℤ} {C : Set (Circle × Circle)}
    (h : IsTorusLoopClass a b C) : IsTorusLoopBracket a b (SkeinAlgebra.mk ∅ C) :=
  Or.inr ⟨C, h, rfl⟩

/-- At an index other than `(0, 0)` the brackets are the classes of the diagrams `C_{a,b}`: the
value `2` is a bracket of such an index only if it is the class of a diagram. -/
theorem isTorusLoopBracket_iff_of_ne {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    {x : SkeinAlgebra (∅ : Set (Circle × Circle))} :
    IsTorusLoopBracket a b x ↔
      ∃ C : Set (Circle × Circle), IsTorusLoopClass a b C ∧ x = SkeinAlgebra.mk ∅ C := by
  constructor
  · rintro (⟨ha, hb, -⟩ | h)
    · exact absurd hab (by simp [ha, hb])
    · exact h
  · exact fun h => Or.inr h

/-- Every index has a bracket, the index `(0, 0)` included. -/
theorem exists_isTorusLoopBracket (a b : ℤ) :
    ∃ x : SkeinAlgebra (∅ : Set (Circle × Circle)), IsTorusLoopBracket a b x := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · obtain ⟨C, hC⟩ := exists_isTorusLoopClass hab
    exact ⟨_, hC.isTorusLoopBracket⟩
  · push Not at hab
    exact ⟨2, Or.inl ⟨hab.1, hab.2, rfl⟩⟩

/-- **The bracket `⟨C_{a,b}⟩` is unique**: the class of a taut loop in the skein algebra depends
only on the index. -/
theorem IsTorusLoopBracket.unique {a b : ℤ} {x y : SkeinAlgebra (∅ : Set (Circle × Circle))}
    (hx : IsTorusLoopBracket a b x) (hy : IsTorusLoopBracket a b y) : x = y :=
  (eq_of_isTorusLoopBracket hx).trans (eq_of_isTorusLoopBracket hy).symm

/-- The brackets `⟨C_{a,b}⟩` and `⟨C_{-a,-b}⟩` are the same. -/
theorem isTorusLoopBracket_neg_iff {a b : ℤ} {x : SkeinAlgebra (∅ : Set (Circle × Circle))} :
    IsTorusLoopBracket (-a) (-b) x ↔ IsTorusLoopBracket a b x := by
  unfold IsTorusLoopBracket
  simp only [neg_eq_zero, isTorusLoopClass_neg_iff]

/-- The brackets of the two generators are the classes of the two coordinate circles. -/
theorem isTorusLoopBracket_generators :
    IsTorusLoopBracket 1 0 (SkeinAlgebra.mk ∅ ((univ : Set Circle) ×ˢ ({1} : Set Circle))) ∧
      IsTorusLoopBracket 0 1 (SkeinAlgebra.mk ∅ (({1} : Set Circle) ×ˢ (univ : Set Circle))) :=
  ⟨isTorusLoopClass_meridian.isTorusLoopBracket, isTorusLoopClass_longitude.isTorusLoopBracket⟩

/-- The unit of the skein algebra, the class of the empty diagram, is not a bracket of any
index: it is neither the value `2` of the index `(0, 0)` nor the class of a loop. -/
theorem not_isTorusLoopBracket_one (a b : ℤ) :
    ¬ IsTorusLoopBracket a b (1 : SkeinAlgebra (∅ : Set (Circle × Circle))) := by
  obtain ⟨F, -, hF⟩ := SkeinAlgebra.exists_ringHom_zmod_two (∅ : Set (Circle × Circle))
  rintro (⟨-, -, h⟩ | ⟨C, hC, h⟩)
  · have h1 := congrArg F h
    rw [map_one, map_ofNat] at h1
    exact absurd h1 (by decide)
  · have h1 := congrArg F h
    rw [map_one, hF C hC.isConnected.nonempty] at h1
    exact absurd h1 (by decide)

/-- The loop that runs twice around the first factor of the torus, the set `|y| = min |x| 2` in
the angles `x`, `y` of the two factors, is a `C_{2,0}`. -/
theorem isTorusLoopClass_double :
    IsTorusLoopClass 2 0
      {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2} := by
  obtain ⟨c, hr, hclass, hinj, hst⟩ := exists_loop_torusDouble
  obtain ⟨hC, hX⟩ := isCurveDiagram_torusDouble
  have e : {x | IsCrossing ∅ torusDouble x} = {((1 : Circle), (1 : Circle))} := by
    ext x
    exact hX x
  refine ⟨Or.inl two_ne_zero, c, ⟨hC, hr, fun ζ ζ' h => (hinj ζ ζ' h).imp id (hX _).2,
    fun ζ hζ => hst ζ ((hX _).1 hζ)⟩, homotopic_torusLoop_iff.2 hclass, fun C' c' hL' hc' => ?_⟩
  change {x | IsCrossing ∅ torusDouble x}.ncard ≤ _
  rw [e, ncard_singleton]
  obtain ⟨x, hx⟩ := exists_isCrossing_of_gcd_ne_one hL'.2.2.1 (homotopic_torusLoop_iff.1 hc')
    (Or.inl two_ne_zero) (by simp)
  exact ncard_isCrossing_pos hL'.1 hx

/-- **The product rule at the index `(1, 0)`.**  The class of the first coordinate circle is a
bracket `⟨C_{1,0}⟩`, the class of the loop that runs twice around the first factor is a bracket
`⟨C_{2,0}⟩`, and the multiplication rule `⟨C_{1,0}⟩ ⟨C_{1,0}⟩ = ⟨C_{2,0}⟩ + z` of the skein algebra
of the torus holds for an element `z` exactly when `z` is the bracket of the index `(0, 0)`: the
value `2` of the convention is the one that extends the rule to this index. -/
theorem isTorusLoopBracket_mul_self :
    IsTorusLoopBracket 1 0 (SkeinAlgebra.mk ∅ ((univ : Set Circle) ×ˢ ({1} : Set Circle))) ∧
      IsTorusLoopBracket 2 0
        (SkeinAlgebra.mk ∅ {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2}) ∧
      ∀ z : SkeinAlgebra (∅ : Set (Circle × Circle)),
        SkeinAlgebra.mk ∅ ((univ : Set Circle) ×ˢ ({1} : Set Circle)) *
            SkeinAlgebra.mk ∅ ((univ : Set Circle) ×ˢ ({1} : Set Circle)) =
          SkeinAlgebra.mk ∅ {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2} +
            z ↔ IsTorusLoopBracket 0 0 z := by
  refine ⟨isTorusLoopClass_meridian.isTorusLoopBracket,
    isTorusLoopClass_double.isTorusLoopBracket, fun z => ?_⟩
  have e : (univ : Set Circle) ×ˢ ({1} : Set Circle) = {q : Circle × Circle | q.2 = 1} := by
    ext q
    simp
  rw [isTorusLoopBracket_zero_zero_iff, e]
  change _ = SkeinAlgebra.mk ∅ torusDouble + z ↔ _
  rw [mk_torusDouble]
  constructor
  · intro h
    linear_combination -h
  · intro h
    rw [h]
    ring

/-- **The product rule.**  The brackets multiply by
`⟨C_{a,b}⟩ ⟨C_{c,d}⟩ = ⟨C_{a+c,b+d}⟩ + ⟨C_{a-c,b-d}⟩`. -/
theorem IsTorusLoopBracket.mul_eq_add {a b c d : ℤ}
    {x y z w : SkeinAlgebra (∅ : Set (Circle × Circle))} (hx : IsTorusLoopBracket a b x)
    (hy : IsTorusLoopBracket c d y) (hz : IsTorusLoopBracket (a + c) (b + d) z)
    (hw : IsTorusLoopBracket (a - c) (b - d) w) : x * y = z + w := by
  rw [eq_of_isTorusLoopBracket hx, eq_of_isTorusLoopBracket hy, eq_of_isTorusLoopBracket hz,
    eq_of_isTorusLoopBracket hw]
  exact thr_mul_thr (a, b) (c, d)

/-- For coprime `p` and `q` the bracket `⟨C_{np,nq}⟩` is the value at `⟨C_{p,q}⟩` of the Chebyshev
polynomial `T_n`, the class of the `n`-th bracelet of the simple loop `C_{p,q}`. -/
theorem IsTorusLoopBracket.eq_aeval_chebyshev {p q : ℤ} (hpq : Int.gcd p q = 1) {n : ℤ}
    {x y : SkeinAlgebra (∅ : Set (Circle × Circle))} (hx : IsTorusLoopBracket p q x)
    (hy : IsTorusLoopBracket (n * p) (n * q) y) :
    y = Polynomial.aeval x (Polynomial.Chebyshev.C ℤ n) := by
  have hco : IsCoprime (p, q).1 (p, q).2 := Int.isCoprime_iff_gcd_eq_one.2 hpq
  rw [eq_of_isTorusLoopBracket hy, eq_of_isTorusLoopBracket hx,
    thr_primitive (fun v _ => straight_neg v) hco]
  exact thr_zsmul (fun v _ => straight_neg v) hco n

/-- **The bracelets basis of the torus** consists of `1` and of the brackets `⟨C_{a,b}⟩` of the
indices other than `(0, 0)`, and it is a basis of the skein algebra over the integers. -/
theorem braceletsBasis_torus :
    braceletsBasis (∅ : Set (Circle × Circle)) =
        {1} ∪ {x | ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsTorusLoopBracket a b x} ∧
      LinearIndepOn ℤ id (braceletsBasis (∅ : Set (Circle × Circle))) ∧
      Submodule.span ℤ (braceletsBasis (∅ : Set (Circle × Circle))) = ⊤ := by
  have h : braceletsBasis (∅ : Set (Circle × Circle)) = insert 1 (thr ℤ straight '' {0}ᶜ) :=
    (image_eq_range _ _).symm.trans image_bracelet
  refine ⟨?_, h ▸ basis.1, h ▸ basis.2.1⟩
  rw [h, insert_eq]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx⟩ := exists_isTorusLoopBracket v.1 v.2
    exact ⟨v.1, v.2, (Prod.ext_iff.not.trans not_and_or).1 hv, eq_of_isTorusLoopBracket hx ▸ hx⟩
  · rintro ⟨a, b, hab, hx⟩
    exact ⟨(a, b), (Prod.ext_iff.not.trans not_and_or).2 hab, (eq_of_isTorusLoopBracket hx).symm⟩

/-- The only coincidences among the brackets of the indices other than `(0, 0)` are those of
`⟨C_{a,b}⟩` with `⟨C_{-a,-b}⟩`. -/
theorem IsTorusLoopBracket.eq_or_eq_neg {a b a' b' : ℤ}
    {x : SkeinAlgebra (∅ : Set (Circle × Circle))} (h : IsTorusLoopBracket a b x)
    (h' : IsTorusLoopBracket a' b' x) (hab : a ≠ 0 ∨ b ≠ 0) (hab' : a' ≠ 0 ∨ b' ≠ 0) :
    (a' = a ∧ b' = b) ∨ (a' = -a ∧ b' = -b) := by
  have h1 := basis.2.2 (a', b') (a, b) ((Prod.ext_iff.not.trans not_and_or).2 hab')
    ((Prod.ext_iff.not.trans not_and_or).2 hab)
    ((eq_of_isTorusLoopBracket h').symm.trans (eq_of_isTorusLoopBracket h))
  simpa using h1

end MarkedSurface
