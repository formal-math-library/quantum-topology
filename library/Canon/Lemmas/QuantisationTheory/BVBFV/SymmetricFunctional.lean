/-
Operations that keep the formal functionals symmetric in the letters of composite fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.FieldTheoryResults.BVBFV.BoundarySquareZero
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute

/-!
# Formal functionals symmetric in the letters

The formal functionals symmetric in the letters of their composite fields are closed under the
linear operations, insertions, appended variables, derivations that do not see the order of the
letters, the Laplacian and collapsing fields whose values keep them.  A functional is of this kind
as soon as it respects all linear relations among lists of one length that these functionals
satisfy.

## Main definitions

* `QuantisationTheory.BVBFV.IsSymmetricFunctional`: formal and symmetric in the letters.
* `QuantisationTheory.BVBFV.IsRelation`: a linear relation among lists of one length.

## Main results

* `QuantisationTheory.BVBFV.isSymmetricFunctional_derivation`
* `QuantisationTheory.BVBFV.isSymmetricFunctional_collapseField`
* `QuantisationTheory.BVBFV.isSymmetricFunctional_of_relations`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Divisions

variable {W W' : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- Marked entries after the list are left alone by divisions whose first part has none. -/
theorem splitSum_append_of_marked {p : W.Point → Prop} {Φ : List W.Point → List W.Point → R}
    (hΦ : ∀ S T, (∃ x ∈ S, p x) → Φ S T = 0) (A : List W.Point) {B : List W.Point}
    (hB : ∀ x ∈ B, p x) : splitSum Φ (A ++ B) = splitSum (fun S T => Φ S (T ++ B)) A := by
  induction A generalizing Φ with
  | nil =>
    have h := dvd_splitSum_append_sub (a := (0 : R)) (A := []) hB
      (fun S T hS => (hΦ S T hS).symm ▸ dvd_zero _)
      fun S T hS hne => absurd (List.sublist_nil.1 hS) hne
    simpa [sub_eq_zero] using h
  | cons x A ih =>
    rw [List.cons_append, splitSum_cons, splitSum_cons,
      ih (fun S T ⟨y, hy, hp⟩ => hΦ _ T ⟨y, List.mem_cons_of_mem _ hy, hp⟩),
      ih fun S T hS => by rw [hΦ S _ hS, mul_zero]]
    rfl

variable [Algebra ℝ R]

/-- A sum over divisions is formal when it is formal in each of the two parts. -/
theorem splitSum_mem {Φ : List W.Point → List W.Point → R}
    (h₁ : ∀ T, (fun S => Φ S T) ∈ formalFunctionals W R)
    (h₂ : ∀ S, Φ S ∈ formalFunctionals W R) : splitSum Φ ∈ formalFunctionals W R := by
  have hcons : ∀ {Φ : List W.Point → List W.Point → R},
      (∀ T, (fun S => Φ S T) ∈ formalFunctionals W R) → (∀ S, Φ S ∈ formalFunctionals W R) →
      ∀ x, ((∀ T, (fun S => Φ (x :: S) T) ∈ formalFunctionals W R) ∧
          ∀ S, Φ (x :: S) ∈ formalFunctionals W R) ∧
        (∀ T, (fun S => koszulSign R (W.degree x.1) (W.listDegree S) * Φ S (x :: T)) ∈
          formalFunctionals W R) ∧
        ∀ S, (fun T => koszulSign R (W.degree x.1) (W.listDegree S) * Φ S (x :: T)) ∈
          formalFunctionals W R := fun h₁ h₂ x =>
    ⟨⟨fun T => insertion_mem (h₁ T) x, fun S => h₂ _⟩, fun T => twist_mem (h₁ _) _,
      fun S => Submodule.smul_mem _ (koszulSign R _ _) (insertion_mem (h₂ S) x)⟩
  refine ⟨fun pre => ?_, fun pre => ?_, fun pre => ?_⟩
  · induction pre generalizing Φ with
    | nil =>
      intro post i v v'
      simp only [List.nil_append, splitSum_cons]
      have e : ∀ S T, Φ (⟨i, v + v'⟩ :: S) T = Φ (⟨i, v⟩ :: S) T + Φ (⟨i, v'⟩ :: S) T :=
        fun S T => (h₁ T).1 [] S i v v'
      have e' : ∀ S T, Φ S (⟨i, v + v'⟩ :: T) = Φ S (⟨i, v⟩ :: T) + Φ S (⟨i, v'⟩ :: T) :=
        fun S T => (h₂ S).1 [] T i v v'
      simp only [e, e', mul_add, splitSum_add]
      abel
    | cons x pre ih =>
      intro post i v v'
      obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hcons h₁ h₂ x
      simp only [List.cons_append, splitSum_cons, ih a₁ a₂ post i v v', ih b₁ b₂ post i v v']
      abel
  · induction pre generalizing Φ with
    | nil =>
      intro post i c v
      simp only [List.nil_append, splitSum_cons, Algebra.smul_def, mul_add, ← splitSum_const_mul]
      have e : ∀ S T, Φ (⟨i, c • v⟩ :: S) T = algebraMap ℝ R c * Φ (⟨i, v⟩ :: S) T :=
        fun S T => ((h₁ T).2.1 [] S i c v).trans (Algebra.smul_def _ _)
      have e' : ∀ S T, Φ S (⟨i, c • v⟩ :: T) = algebraMap ℝ R c * Φ S (⟨i, v⟩ :: T) :=
        fun S T => ((h₂ S).2.1 [] T i c v).trans (Algebra.smul_def _ _)
      simp only [e, e', mul_left_comm (algebraMap ℝ R c)]
    | cons x pre ih =>
      intro post i c v
      obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hcons h₁ h₂ x
      simp only [List.cons_append, splitSum_cons, ih a₁ a₂ post i c v, ih b₁ b₂ post i c v,
        smul_add]
  · induction pre generalizing Φ with
    | nil =>
      intro post x y
      simp only [List.nil_append, splitSum_cons, listDegree_cons, mul_add, ← splitSum_const_mul,
        ← splitSum_add]
      refine splitSum_congr fun S T _ => ?_
      have e₁ : Φ (x :: y :: S) T =
          koszulSign R (W.degree x.1) (W.degree y.1) * Φ (y :: x :: S) T := (h₁ T).2.2 [] S x y
      have e₂ : Φ S (x :: y :: T) =
          koszulSign R (W.degree x.1) (W.degree y.1) * Φ S (y :: x :: T) := (h₂ S).2.2 [] T x y
      simp only [e₁, e₂, koszulSign_add_right, koszulSign_comm (W.degree y.1) (W.degree x.1)]
      linear_combination (-(koszulSign R (W.degree y.1) (W.listDegree S) * Φ (x :: S) (y :: T))) *
        koszulSign_mul_self (R := R) (W.degree x.1) (W.degree y.1)
    | cons z pre ih =>
      intro post x y
      obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hcons h₁ h₂ z
      simp only [List.cons_append, splitSum_cons, ih a₁ a₂ post x y, ih b₁ b₂ post x y, mul_add]

end Divisions

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

/-- The functional is formal and symmetric in the letters of its composite fields. -/
def IsSymmetricFunctional (f : List (G.variables ι).Point → StateRing) : Prop :=
  f ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G f

variable {f g : List (G.variables ι).Point → StateRing}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Sums. -/
theorem IsSymmetricFunctional.add (hf : IsSymmetricFunctional f) (hg : IsSymmetricFunctional g) :
    IsSymmetricFunctional (f + g) :=
  ⟨Submodule.add_mem _ hf.1 hg.1, fun pre post inA u v a b q α => by
    simp only [Pi.add_apply, hf.2 pre post inA u v a b q α, hg.2 pre post inA u v a b q α,
      mul_add]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Multiples. -/
theorem IsSymmetricFunctional.smul (hf : IsSymmetricFunctional f) (c : StateRing) :
    IsSymmetricFunctional (c • f) :=
  ⟨Submodule.smul_mem _ c hf.1, fun pre post inA u v a b q α => by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 pre post inA u v a b q α]
    ring⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Finite sums. -/
theorem IsSymmetricFunctional.finset_sum {κ : Type*} (s : Finset κ)
    {F : κ → List (G.variables ι).Point → StateRing} (h : ∀ a ∈ s, IsSymmetricFunctional (F a)) :
    IsSymmetricFunctional (∑ a ∈ s, F a) :=
  ⟨Submodule.sum_mem _ fun a ha => (h a ha).1, fun pre post inA u v a b q α => by
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c hc => (h c hc).2 pre post inA u v a b q α⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A variable put in front. -/
theorem IsSymmetricFunctional.insertion (hf : IsSymmetricFunctional f) (x : (G.variables ι).Point) :
    IsSymmetricFunctional (_root_.BVBFV.insertion x f) :=
  ⟨insertion_mem hf.1 x, fun pre post => hf.2 (x :: pre) post⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Variables put in front. -/
theorem IsSymmetricFunctional.prepend (hf : IsSymmetricFunctional f)
    (m : List (G.variables ι).Point) : IsSymmetricFunctional fun T => f (m ++ T) := by
  induction m generalizing f with
  | nil => exact hf
  | cons x m ih => exact ih (hf.insertion x)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Variables put behind. -/
theorem IsSymmetricFunctional.append (hf : IsSymmetricFunctional f)
    (T : List (G.variables ι).Point) : IsSymmetricFunctional fun m => f (m ++ T) :=
  ⟨⟨fun pre post i v v' => by simpa using hf.1.1 pre (post ++ T) i v v',
      fun pre post i c v => by simpa using hf.1.2.1 pre (post ++ T) i c v,
      fun pre post x y => by simpa using hf.1.2.2 pre (post ++ T) x y⟩,
    fun pre post inA u v a b q α => by simpa using hf.2 pre (post ++ T) inA u v a b q α⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A real linear map of the values. -/
theorem IsSymmetricFunctional.comp (hf : IsSymmetricFunctional f)
    (φ : StateRing →ₗ[ℝ] StateRing) : IsSymmetricFunctional fun l => φ (f l) := by
  have hsign : ∀ (a b : ℤ) (x : StateRing),
      φ (koszulSign StateRing a b * x) = koszulSign StateRing a b * φ x := fun a b x => by
    rw [koszulSign, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  exact ⟨⟨fun pre post i v v' => by simp only [hf.1.1 pre post i v v', map_add],
      fun pre post i c v => by simp only [hf.1.2.1 pre post i c v, map_smul],
      fun pre post x y => by simp only [hf.1.2.2 pre post x y, hsign]⟩,
    fun pre post inA u v a b q α => by simp only [hf.2 pre post inA u v a b q α, hsign]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The value of a combination as a function of appended variables. -/
theorem IsSymmetricFunctional.listKernelValue (hf : IsSymmetricFunctional f)
    (p : List (StateRing × List (G.variables ι).Point)) :
    IsSymmetricFunctional fun T => _root_.BVBFV.listKernelValue p fun m => f (m ++ T) := by
  induction p with
  | nil => exact ⟨Submodule.zero_mem _, fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | cons c p ih => exact ((hf.prepend c.2).smul c.1).add ih

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The Laplacian of the residual fields keeps them. -/
theorem IsSymmetricFunctional.residualLaplacian [Fintype ι] (hf : IsSymmetricFunctional f) :
    IsSymmetricFunctional (_root_.BVBFV.residualLaplacian G f) := by
  have e : _root_.BVBFV.residualLaplacian G f = ∑ i : ι, ∑ r : G.Res,
      koszulSign StateRing 1 (1 + (n : ℤ) * (1 - (G.deg r : ℤ))) •
        _root_.BVBFV.insertion (residualPoint G true i r)
          (_root_.BVBFV.insertion (residualPoint G false i r) f) := by
    funext l
    simp only [_root_.BVBFV.residualLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  exact e ▸ IsSymmetricFunctional.finset_sum _ fun i _ => IsSymmetricFunctional.finset_sum _
    fun r _ => ((hf.insertion _).insertion _).smul _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A derivation that does not see the order of the letters** keeps the symmetric functionals. -/
theorem isSymmetricFunctional_derivation {s : ℤ}
    (L : GradedMap (G.variables ι) (G.variables ι) s)
    (hL : ∀ (inA : Bool) (u v : List ι) (a b : ι) (q : ℕ)
      (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)
      (g : List (G.variables ι).Point → StateRing), IsWordSymmetric G g → ∀ m,
      ((L.apply (wordPoint inA ⟨u ++ a :: b :: v, by simp⟩ q α)).map fun z => g (z :: m)).sum =
        koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
          ((L.apply (wordPoint inA ⟨u ++ b :: a :: v, by simp⟩ q α)).map fun z => g (z :: m)).sum)
    (hf : IsSymmetricFunctional f) : IsSymmetricFunctional (derivation L f) := by
  refine ⟨derivation_mem L hf.1, fun pre => ?_⟩
  induction pre generalizing f with
  | nil =>
    intro post inA u v a b q α
    have hins : _root_.BVBFV.insertion (wordPoint inA ⟨u ++ a :: b :: v, by simp⟩ q α) f =
        koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) •
          _root_.BVBFV.insertion (wordPoint inA ⟨u ++ b :: a :: v, by simp⟩ q α) f :=
      funext fun m => hf.2 [] m inA u v a b q α
    have hdeg : (G.variables ι).degree (wordPoint (G := G) inA ⟨u ++ a :: b :: v, by simp⟩ q α).1 =
        (G.variables ι).degree (wordPoint (G := G) inA ⟨u ++ b :: a :: v, by simp⟩ q α).1 := by
      show compositeDegree n inA _ - (q : ℤ) = compositeDegree n inA _ - (q : ℤ)
      simp
    simp only [List.nil_append]
    rw [derivation_cons, derivation_cons, hL inA u v a b q α f hf.2, hins, derivation_smul, hdeg,
      Pi.smul_apply, smul_eq_mul]
    ring
  | cons z pre ih =>
    intro post inA u v a b q α
    have e : ∀ (y : (G.variables ι).Point),
        f (y :: (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post)) =
          koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
            f (y :: (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post)) :=
      fun y => hf.2 (y :: pre) post inA u v a b q α
    simp only [List.cons_append, derivation_cons, ih (hf.insertion z) post inA u v a b q α, e,
      List.sum_map_mul_left]
    ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The differential of the composite fields does not see the order of the letters. -/
theorem isSymmetricFunctional_derivation_boundaryMap (hA : IsClopen G.aPart)
    (hf : IsSymmetricFunctional f) :
    IsSymmetricFunctional (derivation (boundaryMap G hA) f) := by
  refine isSymmetricFunctional_derivation _ (fun inA u v a b q α g hg m => ?_) hf
  simp only [GradedMap.apply, boundaryMap, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  refine (hg [] m inA u v a b (q + 1) _).trans (congrArg (_ * ·) ?_)
  have hlen : (u ++ a :: b :: v).length = (u ++ b :: a :: v).length := by simp
  show g (wordPoint inA ⟨u ++ b :: a :: v, by simp⟩ (q + 1)
        (signedDerivative _ (compositeDegree n inA (u ++ a :: b :: v).length - q) q α) :: m) =
    g (wordPoint inA ⟨u ++ b :: a :: v, by simp⟩ (q + 1)
        (signedDerivative _ (compositeDegree n inA (u ++ b :: a :: v).length - q) q α) :: m)
  rw [hlen]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A field of the residual coordinates does not see the letters. -/
theorem isSymmetricFunctional_derivation_residual
    {L : GradedMap (G.variables ι) (G.variables ι) (-1)} (hL : IsResidualField L)
    (hf : IsSymmetricFunctional f) : IsSymmetricFunctional (derivation L f) :=
  isSymmetricFunctional_derivation L (fun inA u v a b q α g _ m => by
    rw [hL.apply.2 _ (by simp [CompositeIndex.block?]),
      hL.apply.2 _ (by simp [CompositeIndex.block?])]
    simp) hf

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A sum over divisions is symmetric in the letters when it is so in each part. -/
theorem isWordSymmetric_splitSum
    {Φ : List (G.variables ι).Point → List (G.variables ι).Point → StateRing}
    (h₁ : ∀ T, IsWordSymmetric G fun S => Φ S T) (h₂ : ∀ S, IsWordSymmetric G (Φ S)) :
    IsWordSymmetric G (splitSum Φ) := by
  intro pre
  induction pre generalizing Φ with
  | nil =>
    intro post inA u v a b q α
    have e : ∀ S T, Φ (⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: S) T =
        koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
          Φ (⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: S) T :=
      fun S T => h₁ T [] S inA u v a b q α
    have e' : ∀ S T, Φ S (⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: T) =
        koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
          Φ S (⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: T) :=
      fun S T => h₂ S [] T inA u v a b q α
    have hdeg : compositeDegree n inA (u ++ a :: b :: v).length =
        compositeDegree n inA (u ++ b :: a :: v).length := by simp
    simp only [List.nil_append, splitSum_cons, e, e', mul_add, ← splitSum_const_mul]
    refine congrArg (_ + ·) (splitSum_congr fun S T _ => ?_)
    rw [show (G.variables ι).degree (Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q)) =
        (G.variables ι).degree (Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q)) from
      congrArg (· - (q : ℤ)) hdeg]
    ring
  | cons x pre ih =>
    intro post inA u v a b q α
    simp only [List.cons_append, splitSum_cons]
    rw [ih (Φ := fun S T => Φ (x :: S) T) (fun T pre' post' => h₁ T (x :: pre') post')
        (fun S => h₂ _) post inA u v a b q α,
      ih (Φ := fun S T =>
          koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).listDegree S) *
            Φ S (x :: T)) (fun T pre' post' inA' u' v' a' b' q' α' => ?_)
        (fun S pre' post' inA' u' v' a' b' q' α' => ?_) post inA u v a b q α, mul_add]
    · refine (congrArg (_ * ·) (h₁ (x :: T) pre' post' inA' u' v' a' b' q' α')).trans ?_
      rw [show (G.variables ι).listDegree
          (pre' ++ ⟨Sum.inr (inA', ⟨u' ++ a' :: b' :: v', by simp⟩, q'), α'⟩ :: post') =
        (G.variables ι).listDegree
          (pre' ++ ⟨Sum.inr (inA', ⟨u' ++ b' :: a' :: v', by simp⟩, q'), α'⟩ :: post') by
        simp only [GradedSpace.listDegree, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons]
        exact congrArg (fun d : ℤ => _ + (d + _)) (congrArg (fun k => compositeDegree n inA' k -
          (q' : ℤ)) (by simp : (u' ++ a' :: b' :: v').length = (u' ++ b' :: a' :: v').length))]
      ring
    · refine (congrArg (_ * ·) (h₂ S (x :: pre') post' inA' u' v' a' b' q' α')).trans ?_
      simp only [List.cons_append]
      ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A collapsing field whose values keep the symmetric functionals** keeps them. -/
theorem isSymmetricFunctional_collapseField
    {κ : List (G.variables ι).Point → List (StateRing × List (G.variables ι).Point)}
    (hκ : ∀ g, IsSymmetricFunctional g →
      IsSymmetricFunctional fun S => listKernelValue (κ S) g)
    (hf : IsSymmetricFunctional f) : IsSymmetricFunctional (collapseField κ f) :=
  ⟨splitSum_mem (fun T => (hκ _ (hf.append T)).1) fun S => (hf.listKernelValue (κ S)).1,
    isWordSymmetric_splitSum (fun T => (hκ _ (hf.append T)).2) fun S =>
      (hf.listKernelValue (κ S)).2⟩

variable (G) in
/-- A linear relation among lists of one length that the symmetric functionals satisfy, with
coefficients free of the vertex variable. -/
def IsRelation (m : ℕ) (r : List (StateRing × List (G.variables ι).Point)) : Prop :=
  (∀ e ∈ r, e.2.length = m ∧ ∀ i, i ≠ 0 → PowerSeries.coeff i e.1 = 0) ∧
    ∀ h : List (G.variables ι).Point → StateRing, IsSymmetricFunctional h →
      listKernelValue r h = 0

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A functional respecting all relations is symmetric.** -/
theorem isSymmetricFunctional_of_relations
    (H : ∀ m r, IsRelation G m r → listKernelValue r f = 0) : IsSymmetricFunctional f := by
  have hint : ∀ (z : ℤ) i, i ≠ 0 → PowerSeries.coeff i ((z : ℤ) : StateRing) = 0 :=
    fun z i hi => by rw [← map_intCast (PowerSeries.C : LaurentPolynomial ℂ →+* StateRing),
      PowerSeries.coeff_C, if_neg hi]
  have hsign : ∀ a b i, i ≠ 0 → PowerSeries.coeff i (koszulSign StateRing a b) = 0 :=
    fun a b => hint _
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v a b q α => ?_⟩
  · have h := H (pre ++ ⟨i, v⟩ :: post).length [(1, pre ++ ⟨i, v + v'⟩ :: post), (-1, pre ++ ⟨i, v⟩ :: post),
      (-1, pre ++ ⟨i, v'⟩ :: post)] ⟨fun e he => ?_, fun h hh => ?_⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
      linear_combination h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨by simp, fun k hk => by simpa using hint 1 k hk⟩
      · exact ⟨rfl, fun k hk => by simpa using hint (-1) k hk⟩
      · exact ⟨by simp, fun k hk => by simpa using hint (-1) k hk⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hh.1.1 pre post i v v']
      ring
  · have h := H (pre ++ ⟨i, v⟩ :: post).length [(1, pre ++ ⟨i, c • v⟩ :: post),
      (-algebraMap ℝ StateRing c, pre ++ ⟨i, v⟩ :: post)] ⟨fun e he => ?_, fun h hh => ?_⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
      rw [Algebra.smul_def]
      linear_combination h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp, fun k hk => by simpa using hint 1 k hk⟩
      · exact ⟨rfl, fun k hk => by
          simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hk]⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hh.1.2.1 pre post i c v, Algebra.smul_def]
      ring
  · have h := H (pre ++ y :: x :: post).length [(1, pre ++ x :: y :: post),
      (-koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree y.1),
        pre ++ y :: x :: post)] ⟨fun e he => ?_, fun h hh => ?_⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
      linear_combination h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp, fun k hk => by simpa using hint 1 k hk⟩
      · exact ⟨rfl, fun k hk => by simp [hsign _ _ k hk]⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hh.1.2.2 pre post x y]
      ring
  · have h := H (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post).length
      [(1, pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post),
      (-koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1),
        pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post)]
      ⟨fun e he => ?_, fun h hh => ?_⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
      linear_combination h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨by simp, fun k hk => by simpa using hint 1 k hk⟩
      · exact ⟨rfl, fun k hk => by simp [hsign _ _ k hk]⟩
    · simp only [listKernelValue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hh.2 pre post inA u v a b q α]
      ring

end QuantisationTheory.BVBFV
