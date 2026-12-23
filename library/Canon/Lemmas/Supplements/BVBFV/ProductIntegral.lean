/-
The fibre BV integral of a product of half-densities.
-/
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.FrameChange
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreSubst
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ProductBasis
import Canon.Lemmas.FurtherNotions.BVBFV.OddSymplecticSpaces

/-!
# The fibre integral of a product

On a product `V × V'` of odd symplectic spaces the fibre integral over a Lagrangian subspace of `V'`
is the identity on the half-densities of `V` times the integral on those of `V'`.

A frame of the Lagrangian subspace in `V'` is one in the product.  In it the function of the first
factor does not depend on the lines, so it passes the Gaussian weight and the contractions.

## Main results

* `isFrameValue_product`: the integral of a product in one frame.
* `isBVPushforward_product`: the fibre integral of a product of half-densities.
-/

open Module BVBFV Set
open FurtherNotions.OddSymplectic (prodForm isOddSymplectic_prodForm)

noncomputable section

namespace Supplements.FibreIntegral

/-! ### Functions -/

section Functions

variable {W W' : GradedSpace.{0}} {K : Type*} [CommRing K]

/-- A substitution with one image for each vector. -/
theorem comap_eq_map {M : GradedMap W' W 0} {φ : W'.Point → W.Point} (h : ∀ x, M.apply x = [φ x])
    (f : List W.Point → K) (l : List W'.Point) : comap M f l = f (l.map φ) := by
  induction l generalizing f with
  | nil => exact comap_nil M f
  | cons x l ih => rw [comap_cons, h, List.map_singleton, List.sum_singleton, ih]; rfl

/-- A sum of functions times a function. -/
theorem hasSum_mul [TopologicalSpace K] [IsTopologicalRing K] (f : List W.Point → K)
    {t : ℕ → List W.Point → K} {T : List W.Point → K} (h : ∀ l, HasSum (fun k => t k l) (T l))
    (l : List W.Point) : HasSum (fun k => mul f (t k) l) (mul f T l) := by
  simp only [mul]
  induction splits K l with
  | nil => exact hasSum_zero
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (((h a.2.1).mul_left _).mul_left _).add ih

end Functions

variable {K : Type*} [Field K] [Algebra ℂ K] {m : ℕ}

/-- A real factor of a function with values in `K`. -/
theorem real_smul_eq {W : GradedSpace.{0}} (c : ℝ) (F : List W.Point → K) :
    c • F = algebraMap ℝ K c • F :=
  funext fun l => Algebra.smul_def c (F l)

section Contraction

variable {W : GradedSpace.{0}} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- **A function that does not depend on the lines passes the contractions.** -/
theorem iterate_wickContraction_mul (hq : ∀ r s, q⁻¹ r s ≠ 0 → Even (deg r + deg s))
    {P : List (W.prod (lineSpace deg)).Point → K}
    (hP : ∀ r l, P ((⟨Sum.inr r, (1 : ℝ)⟩ : (W.prod (lineSpace deg)).Point) :: l) = 0)
    (g : List (W.prod (lineSpace deg)).Point → K) (k : ℕ) :
    (wickContraction deg q W)^[k] (mul P g) = mul P ((wickContraction deg q W)^[k] g) := by
  set x : Fin m → (W.prod (lineSpace deg)).Point := fun r => ⟨Sum.inr r, (1 : ℝ)⟩
  have hx (a : Fin m) {P : List (W.prod (lineSpace deg)).Point → K} (hP : insertion (x a) P = 0)
      (g : List (W.prod (lineSpace deg)).Point → K) :
      insertion (x a) (mul P g) = mul (twist (deg a) P) (insertion (x a) g) :=
    funext fun l => by rw [insertion, mul_cons, hP, zero_mul', Pi.zero_apply, zero_add]; rfl
  have hxx (r s : Fin m) (h : Even (deg r + deg s)) (g : List (W.prod (lineSpace deg)).Point → K) :
      insertion (x s) (insertion (x r) (mul P g)) =
        mul P (insertion (x s) (insertion (x r) g)) := by
    have hP' (a : Fin m) : insertion (x a) P = 0 := funext (hP a)
    have ht : twist (deg r + deg s) P = P := funext fun l => by
      rw [twist, koszulSign_comm, koszulSign_of_even _ h, one_mul]
    rw [hx r (hP' r), hx s (by rw [insertion_twist, hP' s]; funext l; simp [twist]), twist_twist,
      add_comm, ht]
  have hone (g : List (W.prod (lineSpace deg)).Point → K) :
      wickContraction deg q W (mul P g) = mul P (wickContraction deg q W g) := by
    have h (g : List (W.prod (lineSpace deg)).Point → K) : wickContraction deg q W g =
        ∑ r, ∑ s, algebraMap ℝ K (q⁻¹ r s) • insertion (x s) (insertion (x r) g) :=
      funext fun l => by simp [wickContraction, insertion, x, Algebra.smul_def]
    rw [h, h, mul_finset_sum']
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_finset_sum']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [BVBFV.mul_smul']
    by_cases h0 : q⁻¹ r s = 0
    · simp [h0]
    · rw [hxx r s (hq r s h0)]
  induction k generalizing g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, hone, ih, Function.iterate_succ_apply]

/-- A term of the stationary phase series is a multiple of iterated contractions. -/
theorem exists_phaseTerm_eq (deg : Fin m → ℤ) (q : GL (Fin m) ℝ) (s : K) (k : ℕ) :
    ∃ c : K, ∀ (W : GradedSpace.{0}) (g : List (W.prod (lineSpace deg)).Point → K)
      (l : List W.Point), phaseTerm deg q s g l k =
        c * (wickContraction deg (q : Matrix (Fin m) (Fin m) ℝ) W)^[k] g
          (l.map (parameterPoint deg W)) := by
  refine ⟨algebraMap ℂ K (gaussianIntegral deg q 1) *
    (s ^ (2 * k + ∑ r, ((deg r).negOnePow : ℤ)) *
      algebraMap ℂ K ((Complex.I / 2) ^ k / (k.factorial : ℂ))), fun W g l => ?_⟩
  rw [phaseTerm, expectationValue, PowerSeries.coeff_mk, Algebra.smul_def, Algebra.smul_def,
    mul_assoc, mul_assoc]

end Contraction

/-! ### Frames of the second factor -/

variable {V V' Z : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] [∀ g, AddCommGroup (Z g)]
  [∀ g, Module ℝ (Z g)] {B : GradedSpace.{0}}

/-- A vector of the second factor of `V × V'`. -/
abbrev second (V : ℤ → Type) [∀ g, AddCommGroup (V g)] (x : Σ g, V' g) : Σ g, V g × V' g :=
  ⟨x.1, (0, x.2)⟩

omit [∀ g, Module ℝ (V g)] [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)] in
/-- Vectors of the second factor in one degree. -/
theorem second_eq_iff {x : Σ g, V' g} {k : ℤ} {y : V k × V' k} :
    second V x = ⟨k, y⟩ ↔ ∃ t : V' k, x = ⟨k, t⟩ ∧ (0, t) = y := by
  constructor
  · obtain ⟨g, x⟩ := x
    rintro h
    obtain rfl : g = k := congrArg Sigma.fst h
    exact ⟨x, rfl, eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩
  · rintro ⟨t, rfl, rfl⟩
    rfl

variable {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
  {L : ∀ g, Submodule ℝ (V' g)}

/-- **A frame in the second factor is one in the product.** -/
theorem isFibreFrame_product [∀ g, Subsingleton (Z g)] {u : GradedBasis V} {z : GradedBasis Z}
    {w : GradedBasis V'} {v : GradedBasis fun g => V g × V' g} {e f : Fin m → Σ g, V' g}
    (h : IsFibreFrame b' (fun g => (0 : Z g →ₗ[ℝ] V' g)) L z e f w)
    (hv : ∀ g, range (v g) = range (fun i => ((u g i, 0) : V g × V' g)) ∪
      range (fun i => ((0, w g i) : V g × V' g))) :
    IsFibreFrame (prodForm b b') (fun g => LinearMap.inl ℝ (V g) (V' g))
      (fun g => (L g).map (LinearMap.inr ℝ (V g) (V' g))) u
      (fun r => second V (e r)) (fun r => second V (f r)) v := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h
  refine ⟨fun r => ⟨_, h1 r, rfl⟩, fun k => ?_, fun r => ?_, fun r s => ?_, fun k x => ?_⟩
  · dsimp only
    rw [← h2, Submodule.map_span]
    refine congrArg _ (Set.ext fun x => ?_)
    simp only [second_eq_iff, mem_ofPred_eq, mem_image, LinearMap.inr_apply]
    exact ⟨fun ⟨r, t, ht, hx⟩ => ⟨t, ⟨r, ht⟩, hx⟩, fun ⟨t, ⟨r, ht⟩, hx⟩ => ⟨r, t, ht, hx⟩⟩
  · rw [mem_orthogonal_iff]
    rintro g _ ⟨x, rfl⟩
    simp
  · simpa using h4 r s
  · rw [hv, mem_union]
    refine or_congr (exists_congr fun i => eq_comm) ?_
    simp only [second_eq_iff]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, -⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ := (h5 k (w k i)).1 ⟨i, rfl⟩
      · exact (Fin.cast finrank_zero_of_subsingleton j).elim0
      · exact Or.inl ⟨r, _, hr, rfl⟩
      · exact Or.inr ⟨r, _, hr, rfl⟩
    · rintro (⟨r, t, hr, rfl⟩ | ⟨r, t, hr, rfl⟩)
      · obtain ⟨i, hi⟩ := (h5 k t).2 (Or.inr (Or.inl ⟨r, hr⟩))
        exact ⟨i, congrArg _ hi⟩
      · obtain ⟨i, hi⟩ := (h5 k t).2 (Or.inr (Or.inr ⟨r, hr⟩))
        exact ⟨i, congrArg _ hi⟩

/-- A Lagrangian subspace of the second factor is one of the orthogonal of the first. -/
theorem isLagrangianIn_product (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b' L (orthogonal b' fun g => LinearMap.range (0 : Z g →ₗ[ℝ] V' g))) :
    IsLagrangianIn (prodForm b b') (fun g => (L g).map (LinearMap.inr ℝ (V g) (V' g)))
      (orthogonal (prodForm b b') fun g => LinearMap.range (LinearMap.inl ℝ (V g) (V' g))) := by
  have h1 (g : ℤ) (x : V g × V' g) : x ∈ orthogonal (prodForm b b')
      (fun g => LinearMap.range (LinearMap.inl ℝ (V g) (V' g))) g ↔ x.1 = 0 := by
    rw [mem_orthogonal_iff]
    refine ⟨fun h => hb.2.2.2.2 g _ fun k y => by simpa using h k (y, 0) ⟨y, rfl⟩, ?_⟩
    rintro hx k _ ⟨y, rfl⟩
    simp [hx]
  have h2 (g : ℤ) (x : V g × V' g) : x ∈ orthogonal (prodForm b b')
      (fun g => (L g).map (LinearMap.inr ℝ (V g) (V' g))) g ↔ x.2 ∈ L g := by
    have h3 : x.2 ∈ L g ↔ x.2 ∈ orthogonal b' L g := by
      rw [← (hL g).2, Submodule.mem_inf, and_iff_left]
      rw [mem_orthogonal_iff]
      rintro k _ ⟨y, rfl⟩
      simp
    rw [h3, mem_orthogonal_iff, mem_orthogonal_iff]
    refine ⟨fun h k y hy => by simpa using h k (0, y) ⟨y, hy, rfl⟩, ?_⟩
    rintro h k _ ⟨y, hy, rfl⟩
    simpa using h k y hy
  refine fun g => ⟨?_, Submodule.ext fun x => ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact (h1 g _).2 rfl
  · rw [Submodule.mem_inf, h1, h2]
    exact ⟨fun h => ⟨x.2, h.1, Prod.ext h.2.symm rfl⟩, fun ⟨y, hy, h⟩ => h ▸ ⟨hy, rfl⟩⟩

/-! ### Functions on a fibre -/

/-- The image of a vector of `V₀ × B` or of one of the lines of the `e r`. -/
def framePoint {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g) :
    (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point →
      ((GradedSpace.ofDegrees V).prod B).Point
  | ⟨Sum.inl x, v⟩ => fibrePoint Φ ⟨x, v⟩
  | ⟨Sum.inr r, t⟩ => leftPoint B ((show ℝ from t) • (e r).2)

/-- The inclusion of a fibre has one image for each vector. -/
theorem apply_fibreInclusion {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (e : Fin m → Σ g, V g)
    (x : (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1)).Point) :
    (fibreInclusion Φ e).apply x = [framePoint Φ e x] := by
  obtain ⟨(g | i) | r, x⟩ := x <;> rfl

/-- The map of `V × B × lines` to `Z × B × lines` that is zero on `V`. -/
def toLines (V Z : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    [∀ g, AddCommGroup (Z g)] [∀ g, Module ℝ (Z g)] (B : GradedSpace.{0}) (deg : Fin m → ℤ) :
    GradedMap (((GradedSpace.ofDegrees V).prod B).prod (lineSpace deg))
      (((GradedSpace.ofDegrees Z).prod B).prod (lineSpace deg)) 0 where
  components
    | Sum.inl (Sum.inl g) => [⟨Sum.inl (Sum.inl g), (0 : V g.down →ₗ[ℝ] Z g.down)⟩]
    | Sum.inl (Sum.inr i) => [⟨Sum.inl (Sum.inr i), LinearMap.id (R := ℝ) (M := B.space i)⟩]
    | Sum.inr r => [⟨Sum.inr r, LinearMap.id (R := ℝ) (M := ℝ)⟩]
  degree_eq
    | Sum.inl (Sum.inl _), _, h => by obtain rfl := List.mem_singleton.1 h; exact (add_zero _).symm
    | Sum.inl (Sum.inr _), _, h => by obtain rfl := List.mem_singleton.1 h; exact (add_zero _).symm
    | Sum.inr _, _, h => by obtain rfl := List.mem_singleton.1 h; exact (add_zero _).symm

/-- The image of a vector under `toLines`. -/
def linesPoint {deg : Fin m → ℤ} : (((GradedSpace.ofDegrees V).prod B).prod (lineSpace deg)).Point →
    (((GradedSpace.ofDegrees Z).prod B).prod (lineSpace deg)).Point
  | ⟨Sum.inl (Sum.inl g), _⟩ => ⟨Sum.inl (Sum.inl g), (0 : Z g.down)⟩
  | ⟨Sum.inl (Sum.inr i), x⟩ => ⟨Sum.inl (Sum.inr i), x⟩
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inr r, t⟩

/-- This map has one image for each vector. -/
theorem apply_toLines {deg : Fin m → ℤ}
    (x : (((GradedSpace.ofDegrees V).prod B).prod (lineSpace deg)).Point) :
    (toLines V Z B deg).apply x = [linesPoint x] := by
  obtain ⟨(g | i) | r, x⟩ := x <;> rfl

/-- The quadratic functions of the lines. -/
theorem comap_toLines_lineQuadratic {deg : Fin m → ℤ} (q : Matrix (Fin m) (Fin m) ℝ) (a : K) :
    comap (toLines V Z B deg) (fun l => lineQuadratic deg q Complex.I _ l • a) =
      fun l => lineQuadratic deg q Complex.I _ l • a := by
  funext l
  rw [comap_eq_map apply_toLines]
  congr 1
  by_cases hl : l.length = 2
  · obtain ⟨⟨(g | i) | r, x⟩, ⟨(h | j) | t, y⟩, rfl⟩ := List.length_eq_two.1 hl <;> rfl
  · rw [lineQuadratic_of_length_ne _ _ hl,
      lineQuadratic_of_length_ne _ _ (by rwa [List.length_map])]

/-- The Gaussian weight of the lines. -/
theorem comap_toLines_exponential {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    (hpar : ∀ r t, q r t ≠ 0 → Even (deg r + deg t)) (a : K) :
    comap (toLines V Z B deg)
        (exponential (fun l => lineQuadratic deg q Complex.I _ l • a) (zero_smul ℂ _)) =
      exponential (fun l => lineQuadratic deg q Complex.I _ l • a) (zero_smul ℂ _) :=
  (congrArg (comap _) (exponential_eq_exp _)).trans
    (((comap_exp _ (twist_lineQuadratic_smul hpar _)).trans
      (congrArg exp (comap_toLines_lineQuadratic _ _))).trans (exponential_eq_exp _).symm)

/-- The contractions of the lines. -/
theorem iterate_wickContraction_toLines {deg : Fin m → ℤ} (q : Matrix (Fin m) (Fin m) ℝ)
    (g : List (((GradedSpace.ofDegrees Z).prod B).prod (lineSpace deg)).Point → K) (k : ℕ) :
    (wickContraction deg q _)^[k] (comap (toLines V Z B deg) g) =
      comap (toLines V Z B deg) ((wickContraction deg q _)^[k] g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    refine congrArg _ (funext fun l => ?_)
    rw [comap_eq_map apply_toLines]
    simp only [wickContraction, comap_eq_map apply_toLines]
    rfl

omit [Algebra ℂ K] in
/-- The values on parameters. -/
theorem comap_toLines_map {deg : Fin m → ℤ}
    (g : List (((GradedSpace.ofDegrees Z).prod B).prod (lineSpace deg)).Point → K)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    comap (toLines V Z B deg) g (l.map (parameterPoint deg _)) =
      comap (residualSubst B fun g => (0 : V g →ₗ[ℝ] Z g))
        (fun l => g (l.map (parameterPoint deg _))) l := by
  rw [comap_eq_map apply_toLines, comap_eq_map (apply_residualSubst _), List.map_map, List.map_map]
  refine congrArg (fun φ => g (l.map φ)) (funext fun x => ?_)
  obtain ⟨g | i, x⟩ := x <;> rfl

omit [Algebra ℂ K] in
/-- The second factor on a fibre of the product. -/
theorem comap_fibreInclusion_snd (e : Fin m → Σ g, V' g)
    (G : List ((GradedSpace.ofDegrees V').prod B).Point → K) :
    comap (fibreInclusion (fun g => LinearMap.inl ℝ (V g) (V' g)) fun r => second V (e r))
        (comap (residualSubst B fun g => LinearMap.snd ℝ (V g) (V' g)) G) =
      comap (toLines V Z B fun r => (e r).1)
        (comap (fibreInclusion (fun g => (0 : Z g →ₗ[ℝ] V' g)) e) G) := by
  funext l
  rw [comap_eq_map (apply_fibreInclusion _ _), comap_eq_map (apply_residualSubst _),
    comap_eq_map apply_toLines, comap_eq_map (apply_fibreInclusion _ _), List.map_map,
    List.map_map]
  refine congrArg (fun φ => G (l.map φ)) (funext fun x => ?_)
  obtain ⟨(g | i) | r, x⟩ := x <;> rfl

omit [Algebra ℂ K] in
/-- The first factor on the parameters of a fibre of the product. -/
theorem comap_fibreInclusion_fst_map (e : Fin m → Σ g, V' g)
    (F : List ((GradedSpace.ofDegrees V).prod B).Point → K)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    comap (fibreInclusion (fun g => LinearMap.inl ℝ (V g) (V' g)) fun r => second V (e r))
        (comap (residualSubst B fun g => LinearMap.fst ℝ (V g) (V' g)) F)
        (l.map (parameterPoint (fun r => (e r).1) _)) = F l := by
  rw [comap_eq_map (apply_fibreInclusion _ _), comap_eq_map (apply_residualSubst _), List.map_map,
    List.map_map]
  refine congrArg F (List.map_id'' (fun x => ?_) l)
  obtain ⟨g | i, x⟩ := x <;> rfl

/-- The first factor does not depend on the lines. -/
theorem comap_fibreInclusion_fst_line (e : Fin m → Σ g, V' g)
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : F ∈ formalFunctions _ K)
    (r : Fin m)
    (l : List (((GradedSpace.ofDegrees V).prod B).prod (lineSpace fun r => (e r).1)).Point) :
    comap (fibreInclusion (fun g => LinearMap.inl ℝ (V g) (V' g)) fun r => second V (e r))
        (comap (residualSubst B fun g => LinearMap.fst ℝ (V g) (V' g)) F)
        (⟨Sum.inr r, (1 : ℝ)⟩ :: l) = 0 := by
  rw [comap_eq_map (apply_fibreInclusion _ _), comap_eq_map (apply_residualSubst _)]
  exact (congrArg (fun x : V (e r).1 => F (leftPoint B x :: _)) (smul_zero (1 : ℝ))).trans
    (congrFun (insertion_leftPoint_zero hF (e r).1) _)

/-! ### The integral -/

/-- The product `F · G` on `V × V'` of a function on `V` and one on `V'`. -/
def productFunction (F : List ((GradedSpace.ofDegrees V).prod B).Point → K)
    (G : List ((GradedSpace.ofDegrees V').prod B).Point → K) :
    List ((GradedSpace.ofDegrees fun g => V g × V' g).prod B).Point → K :=
  mul (comap (residualSubst B fun g => LinearMap.fst ℝ (V g) (V' g)) F)
    (comap (residualSubst B fun g => LinearMap.snd ℝ (V g) (V' g)) G)

/-- The product of formal functions is one. -/
theorem productFunction_mem {F : List ((GradedSpace.ofDegrees V).prod B).Point → K}
    (hF : F ∈ formalFunctions _ K) {G : List ((GradedSpace.ofDegrees V').prod B).Point → K}
    (hG : G ∈ formalFunctions _ K) : productFunction F G ∈ formalFunctions _ K :=
  BVBFV.mul_mem (comap_mem _ hF) (comap_mem _ hG)

/-- The product of real multiples. -/
theorem productFunction_smul (c c' : ℝ) (F : List ((GradedSpace.ofDegrees V).prod B).Point → K)
    (G : List ((GradedSpace.ofDegrees V').prod B).Point → K) :
    productFunction (c • F) (c' • G) = (c * c') • productFunction F G := by
  rw [productFunction, real_smul_eq, real_smul_eq, comap_smul, comap_smul, BVBFV.smul_mul',
    BVBFV.mul_smul', smul_smul, ← map_mul, ← real_smul_eq]
  rfl

variable [TopologicalSpace K] {Q : ∀ g h, V' g → V' h → ℝ} {s : K}

/-- **The integral of a product in one frame.** -/
theorem isFrameValue_product [IsTopologicalRing K] (hQ : IsEvenForm Q) {e : Fin m → Σ g, V' g}
    {F : List ((GradedSpace.ofDegrees V).prod B).Point → K} (hF : F ∈ formalFunctions _ K)
    {G : List ((GradedSpace.ofDegrees V').prod B).Point → K} (hG : G ∈ formalFunctions _ K)
    {G₀ : List ((GradedSpace.ofDegrees Z).prod B).Point → K}
    (h : IsFrameValue Q s e ((fibreMap (fun g => (0 : Z g →ₗ[ℝ] V' g)) e).comap G) G₀) :
    IsFrameValue (fun g h x y => Q g h x.2 y.2) s (fun r => second V (e r))
      ((fibreMap (fun g => LinearMap.inl ℝ (V g) (V' g)) fun r => second V (e r)).comap
        (productFunction F G))
      (mul F (comap (residualSubst B fun g => (0 : V g →ₗ[ℝ] Z g)) G₀)) := by
  obtain ⟨q, hq, g, hg, hgeq, hsum⟩ := h
  obtain ⟨Q, hQ', hQ⟩ := hQ
  obtain rfl := funext fun g => funext fun k => funext fun x => funext fun y => hQ' g k x y
  have hpar (r t : Fin m) (h : (q : Matrix (Fin m) (Fin m) ℝ) r t ≠ 0) :
      Even ((e r).1 + (e t).1) := (hQ _ _ _ _).2 (hq r t ▸ h)
  refine ⟨q, hq, mul (comap (fibreInclusion (fun g => LinearMap.inl ℝ (V g) (V' g))
      fun r => second V (e r)) (comap (residualSubst B fun g => LinearMap.fst ℝ (V g) (V' g)) F))
      (comap (toLines V Z B fun r => (e r).1) g),
    BVBFV.mul_mem (comap_mem _ (comap_mem _ hF)) (comap_mem _ hg), ?_, fun l => ?_⟩
  · have h1 := (comap_fibreMap (Φ := fun g => LinearMap.inl ℝ (V g) (V' g))
      (fun r => second V (e r)) (productFunction_mem hF hG)).trans
        ((comap_mul _ _ _).trans (congrArg (mul _) (comap_fibreInclusion_snd (Z := Z) e G)))
    have h2 := (congrArg (comap (toLines V Z B fun r => (e r).1))
      ((comap_fibreMap _ hG).symm.trans hgeq)).trans
        ((comap_mul _ _ _).trans (congrArg (mul · _) (comap_toLines_exponential hpar _)))
    refine h1.trans ((congrArg (mul _) h2).trans ((mul_assoc' _ _ _).symm.trans
      ((congrArg (mul · _) (mul_comm_of_even (fun c => ?_) _).symm).trans (mul_assoc' _ _ _))))
    exact (congrArg (twist c) (exponential_eq_exp _)).trans ((twist_exp
      (twist_lineQuadratic_smul hpar _) c).trans (exponential_eq_exp _).symm)
  · refine (hasSum_mul F (t := fun k => comap (residualSubst B fun g => (0 : V g →ₗ[ℝ] Z g))
      fun l => phaseTerm (fun r => (e r).1) q s g l k) (fun l => ?_) l).congr_fun fun k => ?_
    · simp only [comap_eq_map (apply_residualSubst _)]
      exact hsum _
    · obtain ⟨c, hc⟩ := exists_phaseTerm_eq (fun r => (e r).1) q s k
      refine (hc _ _ l).trans ?_
      rw [iterate_wickContraction_mul (fun r t => even_of_inv_apply_ne_zero q.det_ne_zero hpar)
        (comap_fibreInclusion_fst_line e hF), iterate_wickContraction_toLines]
      refine (congrArg (c * ·) (mul_comp_map (parameterPoint (fun r => (e r).1) _) (fun _ => rfl)
        _ _ l)).trans ?_
      simp only [comap_fibreInclusion_fst_map, comap_toLines_map]
      rw [show (fun l => phaseTerm (fun r => (e r).1) q s g l k) = c • fun l => _ from
        funext (hc _ g), comap_smul, BVBFV.mul_smul']
      rfl

/-- **The fibre integral of a product of half-densities** over a Lagrangian subspace of the second
factor is the first half-density times the integral of the second. -/
theorem isBVPushforward_product [IsTopologicalDivisionRing K] [T2Space K] [∀ g, Subsingleton (Z g)]
    (hb : IsOddSymplectic b) {F : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K}
    (hF : ∀ u, F u ∈ formalFunctions _ K)
    {G : GradedBasis V' → List ((GradedSpace.ofDegrees V').prod B).Point → K}
    {G₀ : GradedBasis Z → List ((GradedSpace.ofDegrees Z).prod B).Point → K}
    (hG : IsBVPushforward b' (fun g => (0 : Z g →ₗ[ℝ] V' g)) L Q s G G₀)
    {Ψ : GradedBasis (fun g => V g × V' g) →
      List ((GradedSpace.ofDegrees fun g => V g × V' g).prod B).Point → K} (hΨ : IsHalfDensity Ψ)
    (hFG : ∀ u w v, (∀ g, range (v g) = range (fun i => ((u g i, 0) : V g × V' g)) ∪
      range (fun i => ((0, w g i) : V g × V' g))) → Ψ v = productFunction (F u) (G w))
    (z : GradedBasis Z) :
    IsBVPushforward (prodForm b b') (fun g => LinearMap.inl ℝ (V g) (V' g))
      (fun g => (L g).map (LinearMap.inr ℝ (V g) (V' g))) (fun g h x y => Q g h x.2 y.2) s Ψ
      fun u => mul (F u) (comap (residualSubst B fun g => (0 : V g →ₗ[ℝ] Z g)) (G₀ z)) := by
  obtain ⟨hs, hb', -, hL, hQ, -, hGv, hframe, hval⟩ := hG
  obtain ⟨m, e, f, w, hf⟩ := hframe z
  have h0 : IsOddSymplectic fun g h => (prodForm b b' g h).compl₁₂ (LinearMap.inl ℝ (V g) (V' g))
      (LinearMap.inl ℝ (V h) (V' h)) := by
    convert hb using 4
    ext
    simp
  refine isBVPushforward_of_isFrameValue hs (isOddSymplectic_prodForm hb hb') h0
    (isLagrangianIn_product hb hL) ?_ hΨ (fun v => ?_) fun u => ?_
  · obtain ⟨q, hq, hq'⟩ := hQ
    exact ⟨fun g h => (q g h).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _),
      fun g h x y => hq g h x.2 y.2, fun g h x y => hq' g h x.2 y.2⟩
  · have := hb.1
    obtain ⟨v₀, hv₀⟩ := exists_productBasis (fun g => finBasis ℝ (V g)) w
    rw [hΨ v₀ v, hFG _ w v₀ hv₀, real_smul_eq]
    exact Submodule.smul_mem _ _ (productFunction_mem (hF _) (hGv w))
  · obtain ⟨v, hv⟩ := exists_productBasis u w
    exact ⟨m, _, _, v, isFibreFrame_product hf hv, hFG u w v hv ▸
      isFrameValue_product hQ (hF u) (hGv w) (hval z m e f w hf)⟩

end Supplements.FibreIntegral
