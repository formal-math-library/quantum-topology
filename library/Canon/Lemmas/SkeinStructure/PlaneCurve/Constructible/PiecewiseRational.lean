/-
Functions rational on finitely many pieces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedBases
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Piecewise
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleSubspace

/-!
# Piecewise rational functions

A complex function of real coordinates is piecewise rational on a set when it is rational on each
of finitely many constructible pieces covering the set.  These functions are closed under the
operations of the field and under composition, and so are the entries of the projectors on kernels
and ranges, as the rank is constant on constructible pieces.  Piecewise rational maps inverse to
each other preserve the Euler characteristic.

## Main definitions

* `SkeinStructure.Constructible.IsPiecewiseRationalOn`.

## Main results

* `SkeinStructure.Constructible.IsPiecewiseRationalOn.comp_matrixCoord`.
* `SkeinStructure.Constructible.isPiecewiseRationalOn_kernelProjector`.
* `SkeinStructure.Constructible.chi_eq_of_piecewiseRational_invOn`.
-/

open Set Matrix
open SkeinStructure.PlaneCurve (isRationalOn_comp_matrixCoord isRegularOn_matrixCoord)

noncomputable section

namespace SkeinStructure.Constructible

variable {σ τ : Type}

/-- The function `φ` is rational on each of finitely many constructible pieces covering `X`. -/
def IsPiecewiseRationalOn (φ : (σ → ℝ) → ℂ) (X : Set (σ → ℝ)) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)), (∀ k, IsConstructible (S k)) ∧ X ⊆ ⋃ k, S k ∧
    ∀ k, IsRationalOn φ (X ∩ S k)

/-- A rational function is piecewise rational. -/
theorem IsRationalOn.isPiecewiseRationalOn {φ : (σ → ℝ) → ℂ} {X : Set (σ → ℝ)}
    (h : IsRationalOn φ X) : IsPiecewiseRationalOn φ X :=
  ⟨1, fun _ => univ, fun _ => isConstructible_univ, fun x _ => mem_iUnion.2 ⟨0, mem_univ x⟩,
    fun _ => h.mono inter_subset_left⟩

namespace IsPiecewiseRationalOn

variable {φ ψ : (σ → ℝ) → ℂ} {X : Set (σ → ℝ)}

/-- Finitely many piecewise rational functions are rational on common pieces. -/
theorem exists_common {α : Type*} [Finite α] {φ : α → (σ → ℝ) → ℂ}
    (h : ∀ a, IsPiecewiseRationalOn (φ a) X) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)), (∀ k, IsConstructible (S k)) ∧ X ⊆ ⋃ k, S k ∧
      ∀ k a, IsRationalOn (φ a) (X ∩ S k) := by
  classical
  have := Fintype.ofFinite α
  choose N S hS hc hr using h
  let e := (Fintype.equivFin (∀ a, Fin (N a))).symm
  refine ⟨_, fun k => ⋂ a, S a (e k a), fun k => .iInter_fintype fun a => hS a _,
    fun x hx => ?_, fun k a => (hr a (e k a)).mono
      (inter_subset_inter_right _ (iInter_subset _ a))⟩
  choose t ht using fun a => mem_iUnion.1 (hc a hx)
  exact mem_iUnion.2 ⟨e.symm t, mem_iInter.2 fun a => by simpa using ht a⟩

/-- Piecewise rationality passes to subsets. -/
theorem mono (h : IsPiecewiseRationalOn φ X) {Y : Set (σ → ℝ)} (hY : Y ⊆ X) :
    IsPiecewiseRationalOn φ Y :=
  let ⟨N, S, hS, hc, hr⟩ := h
  ⟨N, S, hS, hY.trans hc, fun k => (hr k).mono (inter_subset_inter_left _ hY)⟩

/-- A function equal to a piecewise rational one on the set is piecewise rational. -/
theorem congr (h : IsPiecewiseRationalOn φ X) (he : EqOn ψ φ X) : IsPiecewiseRationalOn ψ X :=
  let ⟨N, S, hS, hc, hr⟩ := h
  ⟨N, S, hS, hc, fun k => (hr k).congr (he.mono inter_subset_left)⟩

/-- Constants are piecewise rational. -/
theorem const (c : ℂ) (X : Set (σ → ℝ)) : IsPiecewiseRationalOn (fun _ => c) X :=
  (IsRationalOn.const c X).isPiecewiseRationalOn

/-- A function piecewise rational on each piece of a finite constructible cover is piecewise
rational. -/
theorem of_cover {M : ℕ} (T : Fin M → Set (σ → ℝ)) (hT : ∀ i, IsConstructible (T i))
    (hc : X ⊆ ⋃ i, T i) (h : ∀ i, IsPiecewiseRationalOn φ (X ∩ T i)) :
    IsPiecewiseRationalOn φ X := by
  choose N S hS hcS hr using h
  let e := (Fintype.equivFin (Σ i, Fin (N i))).symm
  refine ⟨_, fun k => T (e k).1 ∩ S (e k).1 (e k).2, fun k => (hT _).inter (hS _ _),
    fun x hx => ?_, fun k => (hr _ (e k).2).mono fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcS i ⟨hx, hi⟩)
  obtain ⟨j, hj⟩ := e.surjective ⟨i, k⟩
  refine mem_iUnion.2 ⟨j, ?_⟩
  rw [hj]
  exact ⟨hi, hk⟩

/-- Finite sums of piecewise rational functions are piecewise rational. -/
theorem sum {α : Type*} [Fintype α] {φ : α → (σ → ℝ) → ℂ}
    (h : ∀ a, IsPiecewiseRationalOn (φ a) X) :
    IsPiecewiseRationalOn (fun x => ∑ a, φ a x) X :=
  let ⟨N, S, hS, hc, hr⟩ := exists_common h
  ⟨N, S, hS, hc, fun k => IsRationalOn.sum _ fun a _ => hr k a⟩

/-- Products of piecewise rational functions are piecewise rational. -/
theorem mul (hφ : IsPiecewiseRationalOn φ X) (hψ : IsPiecewiseRationalOn ψ X) :
    IsPiecewiseRationalOn (fun x => φ x * ψ x) X :=
  let ⟨N, S, hS, hc, hr⟩ := exists_common (φ := fun b : Bool => if b then φ else ψ)
    fun b => by cases b <;> assumption
  ⟨N, S, hS, hc, fun k => (hr k true).mul (hr k false)⟩

/-- Differences of piecewise rational functions are piecewise rational. -/
theorem sub (hφ : IsPiecewiseRationalOn φ X) (hψ : IsPiecewiseRationalOn ψ X) :
    IsPiecewiseRationalOn (fun x => φ x - ψ x) X :=
  let ⟨N, S, hS, hc, hr⟩ := exists_common (φ := fun b : Bool => if b then φ else ψ)
    fun b => by cases b <;> assumption
  ⟨N, S, hS, hc, fun k => (hr k true).sub (hr k false)⟩

/-- A piecewise rational function of some of the coordinates is piecewise rational. -/
theorem comp_coordMap (h : IsPiecewiseRationalOn φ X) (s : σ → τ) :
    IsPiecewiseRationalOn (fun z => φ (z ∘ s)) {z : τ → ℝ | z ∘ s ∈ X} :=
  let ⟨N, S, hS, hc, hr⟩ := h
  ⟨N, fun k => {z | z ∘ s ∈ S k}, fun k => (hS k).preimage_coordMap s,
    fun _ hz => mem_iUnion.2 ((mem_iUnion.1 (hc hz)).imp fun _ h => h), fun k =>
      IsRationalOn.comp_coordMap (hr k) s fun _ hz => ⟨hz.1, hz.2⟩⟩

end IsPiecewiseRationalOn

open IsPiecewiseRationalOn

variable {ι κ μ : Type} {X : Set (σ → ℝ)}

/-- The product of two piecewise rational matrices is piecewise rational. -/
theorem isPiecewiseRationalOn_mul_apply [Fintype κ] {A : (σ → ℝ) → Matrix ι κ ℂ}
    {B : (σ → ℝ) → Matrix κ μ ℂ} (hA : ∀ i k, IsPiecewiseRationalOn (fun x => A x i k) X)
    (hB : ∀ k j, IsPiecewiseRationalOn (fun x => B x k j) X) (i : ι) (j : μ) :
    IsPiecewiseRationalOn (fun x => (A x * B x) i j) X := by
  simp only [Matrix.mul_apply]
  exact IsPiecewiseRationalOn.sum fun k => (hA i k).mul (hB k j)

/-- A piecewise rational function of a piecewise rational matrix is piecewise rational. -/
theorem IsPiecewiseRationalOn.comp_matrixCoord [Finite ι] [Finite κ]
    {φ : (ι × κ × Bool → ℝ) → ℂ} {Y : Set (ι × κ × Bool → ℝ)} (hφ : IsPiecewiseRationalOn φ Y)
    (hX : IsConstructible X) {A : (σ → ℝ) → Matrix ι κ ℂ}
    (hA : ∀ i k, IsPiecewiseRationalOn (fun x => A x i k) X)
    (h : ∀ x ∈ X, matrixCoord (A x) ∈ Y) :
    IsPiecewiseRationalOn (fun x => φ (matrixCoord (A x))) X := by
  obtain ⟨N, S, hS, hc, hr⟩ :=
    exists_common (φ := fun (p : ι × κ) x => A x p.1 p.2) fun p => hA p.1 p.2
  obtain ⟨M, T, hT, hcT, hrT⟩ := hφ
  refine of_cover S hS hc fun k => ?_
  have hreg := isRegularOn_matrixCoord fun i j => hr k (i, j)
  refine ⟨M, fun m => (X ∩ S k) ∩ (fun x => matrixCoord (A x)) ⁻¹' T m,
    fun m => hreg.isConstructible_preimage (hX.inter (hS k)) (hT m), fun x hx => ?_, fun m => ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (hcT (h x hx.1))
    exact mem_iUnion.2 ⟨m, hx, hm⟩
  · exact isRationalOn_comp_matrixCoord (hrT m)
      (fun i j => (hr k (i, j)).mono inter_subset_left)
      fun x hx => ⟨h x hx.1.1, hx.2.2⟩

/-- The real and imaginary parts of a piecewise rational function are piecewise rational. -/
theorem IsPiecewiseRationalOn.matrixCoord_apply {A : (σ → ℝ) → Matrix ι κ ℂ}
    (hA : ∀ i k, IsPiecewiseRationalOn (fun x => A x i k) X) (t : ι × κ × Bool) :
    IsPiecewiseRationalOn (fun x => (matrixCoord (A x) t : ℂ)) X := by
  obtain ⟨N, S, hS, hc, hr⟩ := hA t.1 t.2.1
  refine ⟨N, S, hS, hc, fun k => ?_⟩
  obtain ⟨P, P', Q, h⟩ := hr k
  refine ⟨if t.2.2 then P' else P, 0, Q, fun x hx => ⟨(h x hx).1, ?_, by simp⟩⟩
  obtain ⟨-, h1, h2⟩ := h x hx
  obtain ⟨i, j, b⟩ := t
  cases b <;> simpa [Constructible.matrixCoord]

/-- A map with piecewise rational coordinates is regular on pieces. -/
theorem exists_regular_pieces [Finite τ] {f : (σ → ℝ) → τ → ℝ}
    (hf : ∀ t, IsPiecewiseRationalOn (fun x => (f x t : ℂ)) X) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)), (∀ k, IsConstructible (S k)) ∧ X ⊆ ⋃ k, S k ∧
      ∀ k, IsRegularOn f (X ∩ S k) := by
  obtain ⟨N, S, hS, hc, hr⟩ := exists_common hf
  refine ⟨N, S, hS, hc, fun k => ?_⟩
  obtain ⟨P, Q, hQ, hP⟩ := exists_denominator (f := fun x t => (f x t : ℂ)) (hr k)
  exact isRegularOn_of_rational (fun t => P (t, false)) Q hQ fun x hx t => by
    simpa [realCoord] using hP x hx (t, false)

/-- Preimages of constructible sets under piecewise rational maps are constructible. -/
theorem isConstructible_preimage_of_piecewiseRational [Finite τ] (hX : IsConstructible X)
    {f : (σ → ℝ) → τ → ℝ} (hf : ∀ t, IsPiecewiseRationalOn (fun x => (f x t : ℂ)) X)
    {T : Set (τ → ℝ)} (hT : IsConstructible T) : IsConstructible (X ∩ f ⁻¹' T) := by
  obtain ⟨N, S, hS, hc, hr⟩ := exists_regular_pieces hf
  have h : X ∩ f ⁻¹' T = ⋃ k ∈ (Finset.univ : Finset (Fin N)), (X ∩ S k) ∩ f ⁻¹' T := by
    ext x
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    refine ⟨fun hx => ?_, fun ⟨k, hx⟩ => ⟨hx.1.1, hx.2⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hc hx.1)
    exact ⟨k, ⟨hx.1, hk⟩, hx.2⟩
  rw [h]
  exact IsConstructible.iUnion_finset _ fun k _ =>
    (hr k).isConstructible_preimage (hX.inter (hS k)) hT

/-- A piecewise rational matrix has constant rank on constructible pieces. -/
theorem exists_constant_rank_pieces [Fintype ι] [Fintype κ] (hX : IsConstructible X)
    {M : (σ → ℝ) → Matrix ι κ ℂ} (hM : ∀ i k, IsPiecewiseRationalOn (fun x => M x i k) X) :
    ∃ (N : ℕ) (S : Fin N → Set (σ → ℝ)) (d : Fin N → ℕ), (∀ k, IsConstructible (S k)) ∧
      X ⊆ ⋃ k, S k ∧ ∀ k, (∀ i j, IsRationalOn (fun x => M x i j) (X ∩ S k)) ∧
        ∀ x ∈ X ∩ S k, (M x).rank = d k := by
  obtain ⟨N, S, hS, hc, hr⟩ :=
    exists_common (φ := fun (p : ι × κ) x => M x p.1 p.2) fun p => hM p.1 p.2
  let e := (Fintype.equivFin (Fin N × Fin (Fintype.card κ + 1))).symm
  refine ⟨_, fun k => {x ∈ X ∩ S (e k).1 | (M x).rank = ((e k).2 : ℕ)}, fun k => (e k).2,
    fun k => isConstructible_setOf_ranks (M := fun _ : Unit => M) (hX.inter (hS _))
      (fun _ i j => hr _ (i, j)) fun ρ => ρ () = ((e k).2 : ℕ),
    fun x hx => ?_, fun k => ⟨fun i j => (hr _ (i, j)).mono fun x hx => hx.2.1,
      fun x hx => hx.2.2⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hc hx)
  exact mem_iUnion.2 ⟨e.symm (k, ⟨(M x).rank, Nat.lt_succ_of_le (M x).rank_le_card_width⟩),
    by simpa using ⟨hx, hk⟩⟩

/-- The projector on the kernel of a piecewise rational matrix is piecewise rational. -/
theorem isPiecewiseRationalOn_kernelProjector [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hX : IsConstructible X) {M : (σ → ℝ) → Matrix ι κ ℂ}
    (hM : ∀ i k, IsPiecewiseRationalOn (fun x => M x i k) X) (a b : κ) :
    IsPiecewiseRationalOn (fun x => kernelProjector (M x) a b) X := by
  obtain ⟨N, S, d, hS, hc, h⟩ := exists_constant_rank_pieces hX hM
  exact ⟨N, S, hS, hc, fun k => isRationalOn_kernelProjector (h k).1 (h k).2 a b⟩

/-- **Piecewise rational bijections.** Two piecewise rational maps inverse to each other preserve
the Euler characteristic. -/
theorem chi_eq_of_piecewiseRational_invOn [Fintype σ] [Fintype τ] {Y : Set (τ → ℝ)}
    (hX : IsConstructible X) (hY : IsConstructible Y) {f : (σ → ℝ) → τ → ℝ}
    {g : (τ → ℝ) → σ → ℝ} (hf : ∀ t, IsPiecewiseRationalOn (fun x => (f x t : ℂ)) X)
    (hg : ∀ s, IsPiecewiseRationalOn (fun y => (g y s : ℂ)) Y) (hfm : MapsTo f X Y)
    (hgm : MapsTo g Y X) (hgf : InvOn g f X Y) : chi X = chi Y := by
  classical
  obtain ⟨N, S, hS, hc, hr⟩ := exists_regular_pieces hf
  obtain ⟨M, T, hT, hcT, hrT⟩ := exists_regular_pieces hg
  let A : Fin N → Set (σ → ℝ) := fun k => (X ∩ S k) \ ⋃ j ∈ Finset.univ.filter (· < k), S j
  let B : Fin N → Set (τ → ℝ) := fun k => Y ∩ g ⁻¹' A k
  have hA : ∀ k, IsConstructible (A k) := fun k =>
    (hX.inter (hS k)).diff (IsConstructible.iUnion_finset _ fun j _ => hS j)
  have hB : ∀ k, IsConstructible (B k) := fun k =>
    isConstructible_preimage_of_piecewiseRational hY hg (hA k)
  have hcov : X = ⋃ k ∈ (Finset.univ : Finset (Fin N)), A k := by
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun k _ x hx => hx.1.1)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => x ∈ S k) id
      ⟨i, by simpa using hi⟩
    refine mem_iUnion₂.2 ⟨k, Finset.mem_univ k, ⟨hx, (Finset.mem_filter.1 hk).2⟩, fun h => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact absurd (hmin j (by simpa using hxj)) (not_le.2 (Finset.mem_filter.1 hj).2)
  have hd : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine disjoint_left.2 fun x hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 (mem_iUnion₂.2 ⟨i, by simpa using h, hi.1.2⟩)
    · exact hi.2 (mem_iUnion₂.2 ⟨j, by simpa using h, hj.1.2⟩)
  have hcovY : Y = ⋃ k ∈ (Finset.univ : Finset (Fin N)), B k := by
    refine subset_antisymm (fun y hy => ?_) (iUnion₂_subset fun k _ y hy => hy.1)
    obtain ⟨k, hk, hgy⟩ := mem_iUnion₂.1 (hcov.subset (hgm hy))
    exact mem_iUnion₂.2 ⟨k, hk, hy, hgy⟩
  have hdY : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint B :=
    fun i hi j hj hij => ((hd hi hj hij).preimage g).mono inter_subset_right inter_subset_right
  conv_lhs => rw [hcov]
  conv_rhs => rw [hcovY]
  rw [chi_iUnion_finset _ (fun k _ => hA k) hd, chi_iUnion_finset _ (fun k _ => hB k) hdY]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hAX : A k ⊆ X := fun x hx => hx.1.1
  refine chi_eq_of_piecewise_bijOn (hA k) ((hr k).mono fun x hx => hx.1)
    ⟨fun x hx => ⟨hfm (hAX hx), by rwa [mem_preimage, hgf.1 (hAX hx)]⟩,
      (hgf.1.mono hAX).injOn, fun y hy => ⟨g y, hy.2, hgf.2 hy.1⟩⟩
    Finset.univ (T := fun m => B k ∩ T m) (fun m _ => (hB k).inter (hT m)) ?_ (fun _ => g)
    (fun m _ => (hrT m).mono fun y hy => ⟨hy.1.1, hy.2⟩) fun m _ x hx _ => hgf.1 (hAX hx)
  refine subset_antisymm (fun y hy => ?_) (iUnion₂_subset fun m _ y hy => hy.1)
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hcT hy.1)
  exact mem_iUnion₂.2 ⟨m, Finset.mem_univ m, hy, hm⟩

end SkeinStructure.Constructible

end
