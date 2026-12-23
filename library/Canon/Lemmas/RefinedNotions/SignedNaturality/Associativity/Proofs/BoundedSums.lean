/-
The equation of associativity for values of triangles, discs and bounded rectangles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Antichain
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.BoundedPieces
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.Proofs.BoundedPlumbing

/-!
# Associativity of values up to a bound

Let a family over rectangles be plumbed from four and regular in the classes that wind at most `β`
times about each marked point, and let values of the discs, triangles and rectangles, for example
signs, add up to zero over each such class of index zero.  Between four corners with an antichain of
rectangle domains the sums of the values in each multiplicity at the basepoint then satisfy the
equation of associativity, once `β` is large for the multiplicity.  No admissibility of the diagram
is needed (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.16, with signs).

## Main definitions

* `RefinedNotions.boundedRectangleSum`: the sum of the values of the bounded rectangles.

## Main results

* `RefinedNotions.exists_forall_convolve_eq_zero`: the equation.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality.Associativity
open FloerTheory.SignedRectangles
open FloerAnalysis.Degeneration (Disc)
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {R : Type*} [CommRing R]

/-- The sum of the values of the rigid rectangles that wind `n` times about `q` and at most `β`
times about each marked point. -/
def boundedRectangleSum (β : ℤ) {Jr : RectangleFields D.Surface D.d}
    (r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → R)
    (q : D.Surface) (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (n : ℤ) : R :=
  levelCount (fun t : {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      x y z v // WindsUpTo Δ β t.1.1} => r x y z v t.1) (fun t => HasRectangleWinding q t.1.1.1) n

variable {Δ} {J : Fin N → Fin N → D.PathOn}
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hk : D.k = 1) (m : Fin D.k) (hpath : ∀ a b (h : a < b), Δ.IsRegularPath p a b h.ne (J a b))
  {K₁ K₂ K₃ K₄ : D.FamilyOn}
  (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
  (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)
include hJ hij hjl hlo hp hp' hk hpath hK₁ hK₂ hK₃ hK₄

/-- **The equation of associativity up to a bound.**  Between four corners with an antichain of
rectangle domains values of the triangles, discs and bounded rectangles that add up to zero over the
bounded classes satisfy the equation of associativity in the multiplicity `n`, for all large
bounds. -/
theorem exists_forall_convolve_eq_zero {x : D.Generator i j} {y : D.Generator j l}
    {z : D.Generator l o} {v : D.Generator i o} (hanti : HasRectangleAntichain x y z v) (n : ℤ) :
    ∃ M : ℕ, ∀ β : ℕ, M ≤ β → ∀ {σ : ℝ → ℝ} {T a₀ b₀ : ℝ} {Jr : RectangleFields D.Surface D.d},
      IsPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ (fun R => WindsUpTo Δ β R) σ T a₀ b₀ Jr →
      ∀ {a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → R}
        {b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → R}
        {c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → R}
        {d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → R}
        {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → R}
        {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → R}
        {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → R}
        {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → R}
        {r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
          (v : D.Generator i o),
          Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → R}
        {κ : D.Generator i j → R} {κ' : D.Generator i j → D.Generator j l → R}
        {μ : D.Generator i j → R},
      HasClassSumsOver J K₁ K₂ K₃ K₄ Jr a b c d s₁ s₂ s₃ s₄ r κ κ' μ
        (fun k : D.RectClass x y z v => WindsUpTo Δ β k) →
      convolve (fun x p => levelCount (s₁ x y p) fun t => IsTriangleMultiplicity (D.w m) t.1.1)
          (fun p v => levelCount (s₂ p z v) fun t => IsTriangleMultiplicity (D.w m) t.1.1) x v n +
        μ x * convolve
          (fun y q => levelCount (s₃ y z q) fun t => IsTriangleMultiplicity (D.w m) t.1.1)
          (fun q v => levelCount (s₄ x q v) fun t => IsTriangleMultiplicity (D.w m) t.1.1) y v n +
        convolve (fun x x' => levelCount (a x x') fun t =>
            IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1)
          (fun x' v => boundedRectangleSum Δ β r (D.w m) x' y z v) x v n +
        κ x * convolve (fun y y' => levelCount (b y y') fun t =>
            IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) t.1.1)
          (fun y' v => boundedRectangleSum Δ β r (D.w m) x y' z v) y v n +
        κ' x y * convolve (fun z z' => levelCount (c z z') fun t =>
            IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) t.1.1)
          (fun z' v => boundedRectangleSum Δ β r (D.w m) x y z' v) z v n +
        convolve (fun x v' => boundedRectangleSum Δ β r (D.w m) x y z v')
          (fun v' v => levelCount (d v' v) fun t =>
            IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (D.w m) t.1.1) x v n =
        0 := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hfm := fun e => D.isCurveFamily_curve e
  have hcr := fun e f (h : e < f) => D.transverse e f h.ne
  have := (D.pair i j hij.ne).finite_generator
  have := (D.pair j l hjl.ne).finite_generator
  have := (D.pair l o hlo.ne).finite_generator
  have := (D.pair i o hio.ne).finite_generator
  have := (D.pair i l hil.ne).finite_generator
  have := (D.pair j o hjo.ne).finite_generator
  have hwA := Δ.w_mem m
  have hw : ∀ {q}, q ∈ Δ.marked → ∀ e f, q ∉ range (D.curve e f) := fun hq e =>
    D.notMem_circle (Δ.marked_finite_and_off.2 _ hq) e
  have huR : ∀ k : D.RectClass x y z v, ∀ q ∈ Δ.marked, ∃! r, HasRectangleWinding q k r :=
    fun k q hq => existsUnique_winding Δ hq k
  -- the classes of index zero of each multiplicity are bounded
  have hbound : ∀ n, ∃ M : ℕ, ∀ k : D.RectClass x y z v,
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 →
      (∀ q ∈ Δ.marked, ∀ r, HasRectangleWinding q k r → 0 ≤ r) →
      HasRectangleWinding (D.w m) k n → WindsUpTo Δ M k := fun n => by
    obtain ⟨M, hM⟩ := exists_winding_bound_of_antichain Δ hij.ne hjl.ne hlo.ne hio.ne hanti 0
      fun _ => n
    exact ⟨M, fun k hk h0 hn => hM k hk (fun m' => Subsingleton.elim m m' ▸ hn) h0⟩
  obtain ⟨M, hM⟩ := hbound n
  refine ⟨M, fun β hβ σ T a₀ b₀ Jr hPl a b c d s₁ s₂ s₃ s₄ r κ κ' μ hsum => ?_⟩
  let Rc := fun (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) =>
    {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v //
      WindsUpTo Δ β t.1.1}
  have kR := fun (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) => (⟨fun t q hq => existsUnique_winding Δ hq _, fun t q hq _ =>
    Δ.winding_nonneg_of_rectangle_member hPl.family hij.ne hjl.ne hlo.ne hio.ne t.2.2
      (Δ.marked_finite_and_off.2 q hq)⟩ : HasWindings Δ.marked
      fun (t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v) q =>
        HasRectangleWinding q t.1.1)
  have kB : ∀ x y z v, IsFiniteUpTo Δ.marked fun (t : Rc x y z v) q =>
      HasRectangleWinding q t.1.1.1 := fun x y z v =>
    have : Finite (Rc x y z v) :=
      (finite_rectangles_windsUpTo hJ hij hjl hlo hp hp' m hpath hPl x y z v).to_subtype
    ⟨⟨fun t => (kR x y z v).unique t.1, fun t => (kR x y z v).nonneg t.1⟩, fun _ => toFinite _⟩
  have kD := fun e f (h : e < f) (x x' : D.Generator e f) =>
    isFiniteUpTo_discs Δ hp hp' h.ne hk (hpath e f h) x x'
  have kT := fun e f g (hef : e < f) (hfg : f < g) {K : D.FamilyOn}
      (hK : Δ.IsRegularFamily p J e f g K) (x : D.Generator e f) (y : D.Generator f g)
      (v : D.Generator e g) => isFiniteUpTo_triangles Δ hp hp' hef.ne hfg.ne (hef.trans hfg).ne hk
    (hpath e f hef) (hpath f g hfg) (hpath e g (hef.trans hfg)) hK x y v
  -- the windings of splices
  have a₁ := fun p (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p ×
      Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v) q (hq : q ∈ Δ.marked) r s =>
    hasRectangleWinding_spliceFirstPair (hw hq i) (hw hq j) (hw hq l) (hw hq o) (ψ := t.1.1.1)
      (ψ' := t.2.1.1) (n := r) (k := s)
  have a₂ := fun p (t : Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z p ×
      Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x p v) q (hq : q ∈ Δ.marked) r s =>
    hasRectangleWinding_spliceSecondPair (hw hq i) (hw hq j) (hw hq l) (hw hq o) (ψ := t.1.1.1)
      (ψ' := t.2.1.1) (n := r) (k := s)
  have a₃ := fun x' (t : Disc (D.curve i) (D.curve j) (J i j) x x' ×
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x' y z v) q
      (hq : q ∈ Δ.marked) r s => hasRectangleWinding_spliceRectangleFirst (hw hq i) (hw hq j)
    (hw hq l) (hw hq o) (φ := t.1.1.1) (R := t.2.1.1) (n := r) (k := s)
  have a₄ := fun y' (t : Disc (D.curve j) (D.curve l) (J j l) y y' ×
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y' z v) q
      (hq : q ∈ Δ.marked) r s => hasRectangleWinding_spliceRectangleSecond (hw hq i) (hw hq j)
    (hw hq l) (hw hq o) (φ := t.1.1.1) (R := t.2.1.1) (n := r) (k := s)
  have a₅ := fun z' (t : Disc (D.curve l) (D.curve o) (J l o) z z' ×
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z' v) q
      (hq : q ∈ Δ.marked) r s => hasRectangleWinding_spliceRectangleThird (hw hq i) (hw hq j)
    (hw hq l) (hw hq o) (φ := t.1.1.1) (R := t.2.1.1) (n := r) (k := s)
  have a₆ := fun v' (t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr
      x y z v' × Disc (D.curve i) (D.curve o) (J i o) v' v) q (hq : q ∈ Δ.marked) r s =>
    hasRectangleWinding_spliceRectangleLast (hw hq i) (hw hq j) (hw hq l) (hw hq o)
      (φ := t.2.1.1) (R := t.1.1.1) (k := r) (n := s)
  have b₁ := fun p => (kT i j l hij hjl hK₁ x y p).toHasWindings.le_splice
    (kT i l o hil hlo hK₂ p z v).toHasWindings huR (a₁ p)
  have b₂ := fun q => (kT j l o hjl hlo hK₃ y z q).toHasWindings.le_splice
    (kT i j o hij hjo hK₄ x q v).toHasWindings huR (a₂ q)
  have b₃ := fun x' => (kD i j hij x x').toHasWindings.le_splice (kR x' y z v) huR (a₃ x')
  have b₄ := fun y' => (kD j l hjl y y').toHasWindings.le_splice (kR x y' z v) huR (a₄ y')
  have b₅ := fun z' => (kD l o hlo z z').toHasWindings.le_splice (kR x y z' v) huR (a₅ z')
  have b₆ := fun v' => (kR x y z v').le_splice (kD i o hio v' v).toHasWindings huR (a₆ v')
  have h₁ := fun p => (kT i j l hij hjl hK₁ x y p).isLevelledPair (kT i l o hil hlo hK₂ p z v) huR
    (a₁ p) hwA fun n => (hbound n).imp fun M h t => h _
      (Polygon.isRectangleClassIndex_spliceFirstPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr i l hil) (hcr l o hlo) (hcr i o hio) t.1.1.2 t.2.1.2)
  have h₂ := fun q => (kT j l o hjl hlo hK₃ y z q).isLevelledPair (kT i j o hij hjo hK₄ x q v) huR
    (a₂ q) hwA fun n => (hbound n).imp fun M h t => h _
      (Polygon.isRectangleClassIndex_spliceSecondPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr j o hjo) (hcr l o hlo) (hcr i o hio) t.1.1.2 t.2.1.2)
  have h₃ := fun x' => (kD i j hij x x').isLevelledPair (kB x' y z v) huR
    (fun t => a₃ x' (t.1, t.2.1)) hwA fun n => (hbound n).imp fun M h t => h _
      ((add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleFirst (hfm i)
        (hfm j) (hcr i j hij) t.1.1.2 t.2.1.1.2)
  have h₄ := fun y' => (kD j l hjl y y').isLevelledPair (kB x y' z v) huR
    (fun t => a₄ y' (t.1, t.2.1)) hwA fun n => (hbound n).imp fun M h t => h _
      ((add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleSecond (hfm j)
        (hfm l) (hcr j l hjl) t.1.1.2 t.2.1.1.2)
  have h₅ := fun z' => (kD l o hlo z z').isLevelledPair (kB x y z' v) huR
    (fun t => a₅ z' (t.1, t.2.1)) hwA fun n => (hbound n).imp fun M h t => h _
      ((add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleThird (hfm l)
        (hfm o) (hcr l o hlo) t.1.1.2 t.2.1.1.2)
  have h₆ := fun v' => (kB x y z v').isLevelledPair (kD i o hio v' v) huR
    (fun t => a₆ v' (t.1.1, t.2)) hwA fun n => (hbound n).imp fun M h t => h _
      ((neg_add_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleLast (hfm i)
        (hfm o) (hcr i o hio) t.1.1.1.2 t.2.1.2)
  -- the configurations with bounded rectangles
  let φ : Configurations (Disc (D.curve i) (D.curve j) (J i j))
        (Disc (D.curve j) (D.curve l) (J j l)) (Disc (D.curve l) (D.curve o) (J l o))
        (Disc (D.curve i) (D.curve o) (J i o))
        (Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁)
        (Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂)
        (Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃)
        (Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄) Rc x y z v →
      Weighted.RectangleConfigurations (D.curve i) (D.curve j) (D.curve l) (D.curve o)
        (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x y z v := fun t => match t with
    | .inl (.inl (.inl (.inl t))) => .inl (.inl (.inl (.inl t)))
    | .inl (.inl (.inl (.inr t))) => .inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)))
    | .inl (.inl (.inr t)) => .inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩))
    | .inl (.inr t) => .inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)
    | .inr t => .inr ⟨t.1, t.2.1.1, t.2.2⟩
  have hφ : Function.Injective φ := by
    rintro (((((t | t) | t) | t) | t) | t) (((((t' | t') | t') | t') | t') | t') h <;>
      simp only [φ, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
      (obtain ⟨e, g₁, g₂⟩ := t; obtain ⟨e', g₁', g₂'⟩ := t'
       simp only [Sigma.mk.injEq] at h
       obtain ⟨rfl, h⟩ := h
       simp only [heq_eq_eq, Prod.mk.injEq, Subtype.val_inj] at h
       obtain ⟨rfl, rfl⟩ := h
       rfl)
  let full := fun t => Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t
  refine levelEntries_of_configurations (K := D.RectClass x y z v)
    (glue := fun t => full (φ t)) (M := fun k => HasRectangleWinding (D.w m) k)
    (MA := fun _ _ e => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) e.1.1)
    (MB := fun _ _ e => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) e.1.1)
    (MC := fun _ _ e => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) e.1.1)
    (MV := fun _ _ e => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (D.w m) e.1.1)
    (M₁ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₂ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₃ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₄ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (MR := fun x y z v (t : Rc x y z v) => HasRectangleWinding (D.w m) t.1.1.1)
    a b c d s₁ s₂ s₃ s₄ (fun x y z v (t : Rc x y z v) => r x y z v t.1) κ κ' μ n h₁ h₂ h₃ h₄ h₅ h₆
    fun k hkn hex hfin => ?_
  -- one class
  have hk0 : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k
      0 ∧ ∀ q ∈ Δ.marked, ∀ r, HasRectangleWinding q k r → 0 ≤ r := by
    obtain ⟨t, rfl⟩ := hex
    rcases t with ((((t | t) | t) | t) | t) | t
    · exact ⟨Polygon.isRectangleClassIndex_spliceFirstPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr i l hil) (hcr l o hlo) (hcr i o hio) t.2.1.1.2 t.2.2.1.2,
        fun q hq r hr => (b₁ t.1 t.2 hq hr).1⟩
    · exact ⟨Polygon.isRectangleClassIndex_spliceSecondPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr j o hjo) (hcr l o hlo) (hcr i o hio) t.2.1.1.2 t.2.2.1.2,
        fun q hq r hr => (b₂ t.1 t.2 hq hr).1⟩
    · exact ⟨(add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleFirst (hfm i)
        (hfm j) (hcr i j hij) t.2.1.1.2 t.2.2.1.1.2,
        fun q hq r hr => (b₃ t.1 (t.2.1, t.2.2.1) hq hr).1⟩
    · exact ⟨(add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleSecond
        (hfm j) (hfm l) (hcr j l hjl) t.2.1.1.2 t.2.2.1.1.2,
        fun q hq r hr => (b₄ t.1 (t.2.1, t.2.2.1) hq hr).1⟩
    · exact ⟨(add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleThird (hfm l)
        (hfm o) (hcr l o hlo) t.2.1.1.2 t.2.2.1.1.2,
        fun q hq r hr => (b₅ t.1 (t.2.1, t.2.2.1) hq hr).1⟩
    · exact ⟨(neg_add_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleLast (hfm i)
        (hfm o) (hcr i o hio) t.2.1.1.1.2 t.2.2.1.2,
        fun q hq r hr => (b₆ t.1 (t.2.1.1, t.2.2) hq hr).1⟩
  have hkβ : WindsUpTo Δ β k := fun q hq r hr =>
    (hM k hk0.1 hk0.2 hkn q hq r hr).trans (Int.ofNat_le.2 hβ)
  have hlift : ∀ t, full t = k → ∃ t', φ t' = t := by
    intro t ht
    have hq : ∀ q ∈ Δ.marked, ∃ r ≤ (β : ℤ), HasRectangleWinding q (full t) r := fun q hq => by
      obtain ⟨r, hr, -⟩ := huR k q hq
      exact ⟨r, hkβ q hq r hr, ht.symm ▸ hr⟩
    clear ht
    rcases t with ((((t | t) | t) | t) | t) | t
    · exact ⟨.inl (.inl (.inl (.inl (.inl t)))), rfl⟩
    · exact ⟨.inl (.inl (.inl (.inl (.inr t)))), rfl⟩
    · refine ⟨.inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, fun q hq' r hr => ?_⟩))), rfl⟩
      obtain ⟨n, hn, hn'⟩ := hq q hq'
      exact ((b₃ t.1 t.2 hq' hn').2.2 r hr).trans hn
    · refine ⟨.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, fun q hq' r hr => ?_⟩)), rfl⟩
      obtain ⟨n, hn, hn'⟩ := hq q hq'
      exact ((b₄ t.1 t.2 hq' hn').2.2 r hr).trans hn
    · refine ⟨.inl (.inr ⟨t.1, t.2.1, t.2.2, fun q hq' r hr => ?_⟩), rfl⟩
      obtain ⟨n, hn, hn'⟩ := hq q hq'
      exact ((b₅ t.1 t.2 hq' hn').2.2 r hr).trans hn
    · refine ⟨.inr ⟨t.1, ⟨t.2.1, fun q hq' r hr => ?_⟩, t.2.2⟩, rfl⟩
      obtain ⟨n, hn, hn'⟩ := hq q hq'
      exact ((b₆ t.1 t.2 hq' hn').2.1 r hr).trans hn
  let f : {t // full (φ t) = k} → {t // full t = k} := fun t => ⟨φ t.1, t.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun t t' h => Subtype.ext (hφ (congrArg Subtype.val h)), fun t => ?_⟩
    obtain ⟨t', e⟩ := hlift t.1 t.2
    exact ⟨⟨t', (congrArg _ e).trans t.2⟩, Subtype.ext e⟩
  have h := hsum k hk0.1 hkβ (Finite.of_equiv _ (Equiv.ofBijective f hf))
  rw [← finsum_comp_equiv (Equiv.ofBijective f hf)] at h
  refine Eq.trans (finsum_congr fun t => ?_) h
  obtain ⟨(((((t | t) | t) | t) | t) | t), ht⟩ := t <;> rfl

end RefinedNotions
