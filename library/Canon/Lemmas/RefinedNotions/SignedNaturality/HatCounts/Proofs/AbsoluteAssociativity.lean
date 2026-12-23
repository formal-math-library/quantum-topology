/-
Lemmas only: the products of triangles with their absolute signs are associative.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.Proofs.BoundedPlumbing
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.Proofs.BoundedSums
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.Proofs.FramedSums
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Exponents
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Laws
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct

/-!
# Associativity of the absolute signs

For four families of circles of a multi-diagram with one basepoint the two ways of composing
triangles with their absolute signs agree up to a null homotopy, which counts the rigid rectangles
of a plumbed family with a bound at the marked points (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 8.16, with signs).  So the absolute
signs, twisted by any character of classes, are lawful.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasClassSumsOver`: the signs over a class.
* `RefinedNotions.SignedNaturality.assoc_absoluteRule`: associativity.
* `RefinedNotions.SignedNaturality.isLawful_twist_absoluteRule`: all the laws.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FarFloer.Signs
open FloerAnalysis.Degeneration (Gen Disc Cls)
open FloerTheory.SignedRectangles FloerTheory.InfinityPrime FloerTheory.RectangleSigns
open FurtherTheory.FloerNaturality.Associativity (HasRectangleAntichain WindsUpTo)
open FurtherProofs.FloerNaturality (injective_vec)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Weights

variable {N : ℕ} {D : MultiDiagram N} (χ : ClassCharacter D.Surface D.d) {i j l o : Fin N}
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn} {Jr : RectangleFields D.Surface D.d}
  {a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
  {b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
  {c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
  {d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
  {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
  {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
  {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
  {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
  {r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
    Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ}
  {κ : D.Generator i j → ℤ} {κ' : D.Generator i j → D.Generator j l → ℤ}
  {μ : D.Generator i j → ℤ} {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
  {v : D.Generator i o} {S : D.RectClass x y z v → Prop}

/-- **A character keeps the class sums.** -/
theorem hasClassSumsOver_twist
    (h : HasClassSumsOver J K₁ K₂ K₃ K₄ Jr a b c d s₁ s₂ s₃ s₄ r κ κ' μ S) :
    HasClassSumsOver J K₁ K₂ K₃ K₄ Jr
      (fun x x' t => χ.disc (x := x) (x' := x') t.1.1 * a x x' t)
      (fun x x' t => χ.disc (x := x) (x' := x') t.1.1 * b x x' t)
      (fun x x' t => χ.disc (x := x) (x' := x') t.1.1 * c x x' t)
      (fun x x' t => χ.disc (x := x) (x' := x') t.1.1 * d x x' t)
      (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 * s₁ x y v t)
      (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 * s₂ x y v t)
      (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 * s₃ x y v t)
      (fun x y v t => χ.triangle (x := x) (y := y) (v := v) t.1.1 * s₄ x y v t)
      (fun x y z v t => χ.rectangle (x := x) (y := y) (z := z) (v := v) t.1.1 * r x y z v t)
      κ κ' μ S := fun k hk hS hfin =>
  have u {a b c : ℤˣ} (h : a = b * c) : (b : ℤ) * c = a := by rw [h, Units.val_mul]
  finsum_fibre_weighted_eq_zero (W := fun k => ((χ.rectangle (x := x) (y := y) (z := z) (v := v) k :
    ℤˣ) : ℤ)) (configurationSign_weighted a b c d s₁ s₂ s₃ s₄ r κ κ' μ
      (fun t => u (χ.rectangle_upper (x := x) (y := y) (z := z) (v := v) (p := t.1) t.2.1.1.1
        t.2.2.1.1))
      (fun t => u (χ.rectangle_lower (x := x) (y := y) (z := z) (v := v) (q := t.1) t.2.1.1.1
        t.2.2.1.1))
      (fun t => u (χ.rectangle_first (x := x) (y := y) (z := z) (v := v) (x' := t.1) t.2.1.1.1
        t.2.2.1.1))
      (fun t => u (χ.rectangle_second (x := x) (y := y) (z := z) (v := v) (y' := t.1) t.2.1.1.1
        t.2.2.1.1))
      (fun t => u (χ.rectangle_third (x := x) (y := y) (z := z) (v := v) (z' := t.1) t.2.1.1.1
        t.2.2.1.1))
      (fun t => u (χ.rectangle_last (x := x) (y := y) (z := z) (v := v) (v' := t.1) t.2.1.1.1
        t.2.2.1.1))) k (h k hk hS hfin)

end Weights

section Four

variable {M : MultiDiagram 4} (χ : ClassCharacter M.Surface M.d) {Δ : MultiAnalyticData M}
  [Fact (1 ≤ (4 : ℝ≥0∞))] {J : Fin 4 → Fin 4 → M.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hpath : ∀ a b (h : a < b), Δ.IsRegularPath 4 a b h.ne (J a b)) {K₁ K₂ K₃ K₄ : M.FamilyOn}
  (hK₁ : Δ.IsRegularFamily 4 J 0 1 2 K₁) (hK₂ : Δ.IsRegularFamily 4 J 0 2 3 K₂)
  (hK₃ : Δ.IsRegularFamily 4 J 1 2 3 K₃) (hK₄ : Δ.IsRegularFamily 4 J 0 1 3 K₄) (m : Fin M.k)
include hJ hpath hK₁ hK₂ hK₃ hK₄ m

/-- **The class sums of a plumbed family** for the absolute signs. -/
theorem exists_hasClassSumsOver [Subsingleton (Fin M.k)] : ∃ μ : ℤˣ, ∀ β : ℕ,
    ∃ (ς : ℝ → ℝ) (T a b : ℝ) (Jr : RectangleFields M.Surface M.d)
      (r : ∀ (x : M.Generator 0 1) (y : M.Generator 1 2) (z : M.Generator 2 3)
        (v : M.Generator 0 3),
        Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y z v → ℤ),
      IsPlumbing Δ 4 0 1 2 3 J K₁ K₂ K₃ K₄ (fun R => WindsUpTo Δ β R) ς T a b Jr ∧
      ∀ x y z v, HasClassSumsOver J K₁ K₂ K₃ K₄ Jr
        (fun _ _ t => (absoluteRule M.Surface M.d).disc t)
        (fun _ _ t => (absoluteRule M.Surface M.d).disc t)
        (fun _ _ t => (absoluteRule M.Surface M.d).disc t)
        (fun _ _ t => (absoluteRule M.Surface M.d).disc t)
        (fun _ _ _ t => (absoluteRule M.Surface M.d).triangle t)
        (fun _ _ _ t => (absoluteRule M.Surface M.d).triangle t)
        (fun _ _ _ t => (absoluteRule M.Surface M.d).triangle t)
        (fun _ _ _ t => (absoluteRule M.Surface M.d).triangle t) r
        (fun x => (-1) ^ ((absoluteRule M.Surface M.d).parity _ _ x).val)
        (fun x y => (-1) ^ ((absoluteRule M.Surface M.d).parity _ _ x +
          (absoluteRule M.Surface M.d).parity _ _ y + M.d).val)
        (fun _ => μ * (-1) ^ (M.d * (absoluteRule M.Surface M.d).parity _ _ z).val)
        fun k : M.RectClass x y z v => WindsUpTo Δ β k := by
  have hC := areCrossing_curve M
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have hF := hC.extendsLocally_quadruple h01 h12 h23
  obtain ⟨sgn, h⟩ := exists_isNormalisedSystem (isSignSystem_stripSigns M.d)
    (isTriangleSignSystem_triangleSigns M.d)
  obtain ⟨μ, hμ⟩ := h.exists_isLowerNeckSign
  obtain ⟨ε, rfl⟩ := Int.isUnit_iff.2 hμ.1
  obtain ⟨o012, o023, o123, o013, h012, h023, h123, h013⟩ := exists_quadrupleSystems Δ hF h.strip
    (isNormalised_stripSigns M.d) h.triangle (J := J) fun a b hab => (hpath a b hab).path
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  refine ⟨ε, fun β => ?_⟩
  obtain ⟨ς, T, a, b, Jr, hPl⟩ := exists_isPlumbing_windsUpTo hJ h01 h12 h23 (by norm_num)
    (by norm_num) m hpath hK₁ hK₂ hK₃ hK₄ β
  refine ⟨ς, T, a, b, Jr, rectangleValue (hC.quadruple h01 h12 h23) sgn Jr, hPl, fun x y z v => ?_⟩
  have hends {k : M.RectClass x y z v} := hasEndsOver_windsUpTo (k := k) hJ h01 h12 h23
    (by norm_num) (by norm_num) m hpath hPl hK₁ hK₂ hK₃ hK₄ he
  have hkept := isKeptByPieces_windsUpTo (Δ := Δ) hJ h01 h12 h23 β
  have hemb := (he 0 1 h01.ne).isClosedEmbedding.isEmbedding
  have key := hasClassSumsOver_of_endSigns (x := x) (y := y) (z := z) (v := v) hemb hJ hpath h01 h12
    h23 hK₁ hK₂ hK₃ hK₄ hkept hPl he (fun k hk hkβ => hends hk hkβ) fun k hk hkβ =>
    h.hasEndSigns Δ (isNormalised_stripSigns M.d) hF hJ hpath hemb hK₁ hK₂ hK₃ hK₄ o012 o023 o123
      o013 h012 h023 h123 h013 hμ hkept hPl he hk hkβ (hends hk hkβ)
  have e {a b : Fin 4} (hab : a < b) :
      (fun (x x' : M.Generator a b) (t : Disc (M.curve a) (M.curve b) (J a b) x x') =>
        (absoluteRule M.Surface M.d).disc t) = fun x x' t =>
          (pathSystem Δ (isSignSystem_stripSigns M.d) (isNormalised_stripSigns M.d) hab.ne
            (hC.extendsLocally_tori hab)).diskSign (x := x) (y := x') (J a b) t.1.1 t.2.1 :=
    funext fun _ => funext fun _ => funext fun t => absoluteRule_disc hC hab
      (𝒥 := {J : M.PathOn | (Δ.pairData a b hab.ne).IsPath J}) (fun _ h => isTamedPath_of_isPath h)
      (hpath a b hab).path t
  have ht {a b : Fin 4} (hab : a < b) :=
    isTamedPath_of_isPath (A := Δ.pairData a b hab.ne) (hpath a b hab).path
  have m₁ := mem_tamedFamilies Δ hK₁
  have m₂ := mem_tamedFamilies Δ hK₂
  have m₃ := mem_tamedFamilies Δ hK₃
  have m₄ := mem_tamedFamilies Δ hK₄
  rw [e h01, e h12, e h23, e (h01.trans (h12.trans h23)),
    show (fun x y v (t : Weighted.Triangle (M.curve 0) (M.curve 1) (M.curve 2) K₁ x y v) =>
      (absoluteRule M.Surface M.d).triangle t) = _ from funext fun _ => funext fun _ =>
        funext fun _ => funext fun t => absoluteRule_triangle hC h01 h12 o012 (ht h01) m₁ m₁ t
          (h012 _ _ _ _ _),
    show (fun x y v (t : Weighted.Triangle (M.curve 0) (M.curve 2) (M.curve 3) K₂ x y v) =>
      (absoluteRule M.Surface M.d).triangle t) = _ from funext fun _ => funext fun _ =>
        funext fun _ => funext fun t => absoluteRule_triangle hC (h01.trans h12) h23 o023
          (ht (h01.trans h12)) m₂ m₂ t (h023 _ _ _ _ _),
    show (fun x y v (t : Weighted.Triangle (M.curve 1) (M.curve 2) (M.curve 3) K₃ x y v) =>
      (absoluteRule M.Surface M.d).triangle t) = _ from funext fun _ => funext fun _ =>
        funext fun _ => funext fun t => absoluteRule_triangle hC h12 h23 o123 (ht h12) m₃ m₃ t
          (h123 _ _ _ _ _),
    show (fun x y v (t : Weighted.Triangle (M.curve 0) (M.curve 1) (M.curve 3) K₄ x y v) =>
      (absoluteRule M.Surface M.d).triangle t) = _ from funext fun _ => funext fun _ =>
        funext fun _ => funext fun t => absoluteRule_triangle hC h01 (h12.trans h23) o013 (ht h01)
          m₄ m₄ t (h013 _ _ _ _ _)]
  exact key

/-- **Associativity up to a null homotopy** for four families in order. -/
theorem assoc_absoluteRule_four (hk : M.k = 1) :
    ∃ (μ : ℤˣ) (r : M.Generator 0 1 → M.Generator 1 2 → M.Generator 2 3 → M.Generator 0 3 → ℤ),
      ∀ x y z v, HasRectangleAntichain x y z v →
        ∑ᶠ p, ((absoluteRule _ _).twist χ).triangles m K₁ x y p *
            ((absoluteRule _ _).twist χ).triangles m K₂ p z v +
          μ * (-1) ^ (M.d * (absoluteRule M.Surface M.d).parity _ _ z).val *
            ∑ᶠ q, ((absoluteRule _ _).twist χ).triangles m K₃ y z q *
              ((absoluteRule _ _).twist χ).triangles m K₄ x q v +
          ∑ᶠ x', ((absoluteRule _ _).twist χ).discs m (J 0 1) x x' * r x' y z v +
          (-1) ^ ((absoluteRule M.Surface M.d).parity _ _ x).val *
            ∑ᶠ y', ((absoluteRule _ _).twist χ).discs m (J 1 2) y y' * r x y' z v +
          (-1) ^ ((absoluteRule M.Surface M.d).parity _ _ x +
              (absoluteRule M.Surface M.d).parity _ _ y + M.d).val *
            ∑ᶠ z', ((absoluteRule _ _).twist χ).discs m (J 2 3) z z' * r x y z' v +
          ∑ᶠ v', r x y z v' * ((absoluteRule _ _).twist χ).discs m (J 0 3) v' v = 0 := by
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  have := (M.pair 0 1 h01.ne).finite_generator
  have := (M.pair 1 2 h12.ne).finite_generator
  have := (M.pair 2 3 h23.ne).finite_generator
  have := (M.pair 0 3 (by decide)).finite_generator
  obtain ⟨μ, hμ⟩ := exists_hasClassSumsOver hJ hpath hK₁ hK₂ hK₃ hK₄ m
  choose B hB using fun q : {q : M.Generator 0 1 × M.Generator 1 2 × M.Generator 2 3 ×
      M.Generator 0 3 // HasRectangleAntichain q.1 q.2.1 q.2.2.1 q.2.2.2} =>
    exists_forall_convolve_eq_zero (R := ℤ) hJ h01 h12 h23 (by norm_num) (by norm_num) hk m hpath
      hK₁ hK₂ hK₃ hK₄ q.2 0
  obtain ⟨β, hβ⟩ := (Set.finite_range B).bddAbove
  obtain ⟨ς, T, a, b, Jr, r, hPl, hr⟩ := hμ β
  refine ⟨μ, fun x y z v => boundedRectangleSum Δ β
    (fun x y z v t => χ.rectangle (x := x) (y := y) (z := z) (v := v) t.1.1 * r x y z v t) (M.w m)
    x y z v 0, fun x y z v hanti => ?_⟩
  have key := hB ⟨(x, y, z, v), hanti⟩ β (hβ ⟨_, rfl⟩) hPl (hasClassSumsOver_twist χ (hr x y z v))
  simp only [FlavourLevels.convolve, Finset.Icc_self, Finset.sum_singleton, sub_self] at key
  exact key

end Four

/-- **Antichains of faces.**  Comparable rectangle domains are equal off the circles of a face when
they are equal off all circles. -/
theorem hasRectangleAntichain_face {N n : ℕ} {D : MultiDiagram N} {e : Fin n → Fin N}
    (he : Injective e) (hn : 2 ≤ n) {i j l o : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) {x : D.Generator (e i) (e j)} {y : D.Generator (e j) (e l)}
    {z : D.Generator (e l) (e o)} {v : D.Generator (e i) (e o)}
    (h : HasRectangleAntichain x y z v) :
    HasRectangleAntichain (D := D.face e he hn) (i := i) (j := j) (l := l) (o := o) x y z v := by
  intro R R' μ hμ hμ' hw hle
  obtain ⟨f, hfc, -, hf⟩ := (D.face e he hn).exists_rectangleDomain_of_class hij hjl hlo hio R
  obtain ⟨f', hfc', -, hf'⟩ := (D.face e he hn).exists_rectangleDomain_of_class hij hjl hlo hio R'
  have hsub : ⋃ a, familySet (D.face e he hn).curve a ⊆ ⋃ a, familySet D.curve a :=
    iUnion_subset fun a => subset_iUnion (familySet D.curve) (e a)
  have key := h R R' μ hμ hμ' hw fun q hq => hle q fun h => hq (hsub h)
  intro q hq k hk
  have hU : (⋃ a, familySet (D.face e he hn).curve a)ᶜ ∈ 𝓝 q :=
    ((isClosed_iUnion_of_finite fun a => isClosed_familySet
      (D.face e he hn).isCurveFamily_curve a).isOpen_compl).mem_nhds hq
  have hev {g : D.Surface → ℤ} (hg : ContinuousOn g (⋃ a, familySet (D.face e he hn).curve a)ᶜ) :
      ∀ᶠ p in 𝓝 q, g p = g q := (hg.continuousAt hU).eventually
        ((isOpen_discrete {g q}).mem_nhds rfl)
  obtain ⟨p, hp, h₁, h₂⟩ := ((mem_closure_iff_frequently.1 (D.dense_compl_curves q)).and_eventually
    ((hev hfc).and (hev hfc'))).exists
  have hp' : p ∉ ⋃ a, familySet (D.face e he hn).curve a := fun h => hp (hsub h)
  refine (hf' q hq k).2 ?_
  rw [(hf q hq k).1 hk, ← h₁, ← h₂]
  exact (hf' p hp' _).1 (key p hp _ ((hf p hp' _).2 rfl))

variable {N : ℕ} {D : MultiDiagram N} (χ : ClassCharacter D.Surface D.d) {m : Fin D.k}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {i j l o : Fin N}

/-- **Associativity up to a null homotopy.** -/
theorem assoc_absoluteRule (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hil : i ≠ l)
    (hjo : j ≠ o) (hio : i ≠ o) {J : Fin N → Fin N → D.PathOn}
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
    (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 l o hlo (J l o))
    (h₄ : Δ.IsRegularPath 3 i l hil (J i l)) (h₅ : Δ.IsRegularPath 3 j o hjo (J j o))
    (h₆ : Δ.IsRegularPath 3 i o hio (J i o)) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily 3 J i j l K₁) (hK₂ : Δ.IsRegularFamily 3 J i l o K₂)
    (hK₃ : Δ.IsRegularFamily 3 J j l o K₃) (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) :
    ∃ (μ : ℤˣ) (r : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ),
      ∀ x y z v, HasRectangleAntichain x y z v →
        ∑ᶠ p, ((absoluteRule _ _).twist χ).triangles m K₁ x y p *
            ((absoluteRule _ _).twist χ).triangles m K₂ p z v +
          μ * (-1) ^ (D.d * (absoluteRule D.Surface D.d).parity _ _ z).val *
            ∑ᶠ q, ((absoluteRule _ _).twist χ).triangles m K₃ y z q *
              ((absoluteRule _ _).twist χ).triangles m K₄ x q v +
          ∑ᶠ x', ((absoluteRule _ _).twist χ).discs m (J i j) x x' * r x' y z v +
          (-1) ^ ((absoluteRule D.Surface D.d).parity _ _ x).val *
            ∑ᶠ y', ((absoluteRule _ _).twist χ).discs m (J j l) y y' * r x y' z v +
          (-1) ^ ((absoluteRule D.Surface D.d).parity _ _ x +
              (absoluteRule D.Surface D.d).parity _ _ y + D.d).val *
            ∑ᶠ z', ((absoluteRule _ _).twist χ).discs m (J l o) z z' * r x y z' v +
          ∑ᶠ v', r x y z v' * ((absoluteRule _ _).twist χ).discs m (J i o) v' v = 0 := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have he := injective_vec hij hjl hlo hil hjo hio
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hq : (2 : ℝ≥0∞) < 4 := by norm_num
  have hq' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let J' : Fin 4 → Fin 4 → D.PathOn := ![![J i j, J i j, J i l, J i o],
    ![J i j, J i j, J j l, J j o], ![J i j, J i j, J i j, J l o], fun _ => J i j]
  have hJ' (a b : Fin 4) : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J' a b) := by
    fin_cases a <;> fin_cases b <;> first
      | exact h₁.path | exact h₂.path | exact h₃.path
      | exact h₄.path | exact h₅.path | exact h₆.path
  have hpath (a b : Fin 4) (h : a < b) :
      (Δ.face _ he (by norm_num)).IsRegularPath 4 a b h.ne (J' a b) := by
    refine isRegularPath_of_exponent hp hp' hq hq' ?_
    fin_cases a <;> fin_cases b <;> first
      | exact absurd h (by decide)
      | exact ⟨h₁.path, h₁.regular, h₁.regular_reverse⟩
      | exact ⟨h₂.path, h₂.regular, h₂.regular_reverse⟩
      | exact ⟨h₃.path, h₃.regular, h₃.regular_reverse⟩
      | exact ⟨h₄.path, h₄.regular, h₄.regular_reverse⟩
      | exact ⟨h₅.path, h₅.regular, h₅.regular_reverse⟩
      | exact ⟨h₆.path, h₆.regular, h₆.regular_reverse⟩
  obtain ⟨μ, r, hr⟩ := assoc_absoluteRule_four (M := D.face _ he (by norm_num)) χ
    (Δ := Δ.face _ he (by norm_num)) (J := J') hJ' hpath
    (isRegularFamily_of_exponent hp hp' hq hq' hij hjl hil h₁.path h₂.path h₄.path hK₁)
    (isRegularFamily_of_exponent hp hp' hq hq' hil hlo hio h₄.path h₃.path h₆.path hK₂)
    (isRegularFamily_of_exponent hp hp' hq hq' hjl hlo hjo h₂.path h₃.path h₅.path hK₃)
    (isRegularFamily_of_exponent hp hp' hq hq' hij hjo hio h₁.path h₅.path h₆.path hK₄) m hk
  exact ⟨μ, r, fun x y z v h => hr x y z v (hasRectangleAntichain_face he (by norm_num) (i := 0)
    (j := 1) (l := 2) (o := 3) (by decide) (by decide) (by decide) (by decide) h)⟩

variable (m) in
/-- **The absolute signs are lawful**, twisted by any character of classes. -/
theorem isLawful_twist_absoluteRule : ((absoluteRule _ _).twist χ).IsLawful m where
  parity_disc hP _ _ h := parity_discs χ hP h
  parity_triangle hK _ _ _ h := parity_triangles χ hK h
  square hk _ _ _ _ _ hP _ _ hS _ _ hx hz := finsum_discs_mul_discs_eq_zero χ hk hP hS hx hz
  leibniz H h₁ h₂ h₃ _ hK _ _ _ hx hy hv := leibniz_absoluteRule χ H h₁ h₂ h₃ hK hx hy hv
  assoc hk _ _ _ _ _ hij hjl hlo hil hjo hio _ h₁ h₂ h₃ h₄ h₅ h₆ _ _ _ _ hK₁ hK₂ hK₃ hK₄ :=
    assoc_absoluteRule χ hk hij hjl hlo hil hjo hio h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃ hK₄

end RefinedNotions.SignedNaturality
