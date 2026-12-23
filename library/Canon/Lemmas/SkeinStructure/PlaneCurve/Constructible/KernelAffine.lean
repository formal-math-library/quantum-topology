/-
Bundles of solutions of rational systems of linear equations.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelBundle

/-!
# Bundles of affine spaces

Over a constructible base let a linear system depend rationally on the point.  On constructible
pieces a solution and a frame of the kernel are rational, so the set of solutions is a product
with an affine space there, and has the Euler characteristic of the solvable locus.

## Main definitions

* `SkeinStructure.Constructible.affineBundle`: the solutions.

## Main results

* `SkeinStructure.Constructible.isConstructible_solvable`: the solvable locus.
* `SkeinStructure.Constructible.chi_affineBundle`: the Euler characteristic.
-/

open Set Matrix

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} {m n : ℕ}

/-- The points over `X` with a solution of the system `M x u = b x`, in coordinates. -/
def affineBundle (X : Set (σ → ℝ)) (M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ)
    (b : (σ → ℝ) → Fin m → ℂ) : Set (σ ⊕ (Fin n × Bool) → ℝ) :=
  {z | z ∘ Sum.inl ∈ X ∧ M (z ∘ Sum.inl) *ᵥ complexCoord (z ∘ Sum.inr) = b (z ∘ Sum.inl)}

variable {X : Set (σ → ℝ)} {M : (σ → ℝ) → Matrix (Fin m) (Fin n) ℂ} {b : (σ → ℝ) → Fin m → ℂ}

/-- The bundle of solutions is constructible. -/
theorem isConstructible_affineBundle (hX : IsConstructible X)
    (hM : ∀ i k, IsRationalOn (fun x => M x i k) X) (hb : ∀ i, IsRationalOn (fun x => b x i) X) :
    IsConstructible (affineBundle X M b) := by
  set Z := coordProd X (univ : Set (Fin n × Bool → ℝ))
  have hZ : IsConstructible Z := hX.coordProd isConstructible_univ
  have hzero : ∀ i : Fin m, IsConstructible (Z \ (Z ∩
      {z | (M (z ∘ Sum.inl) *ᵥ complexCoord (z ∘ Sum.inr)) i - b (z ∘ Sum.inl) i = 0})) := by
    intro i
    refine hZ.diff (IsRationalOn.isConstructible_zeros (IsRationalOn.sub ?_
      ((hb i).comp_coordMap Sum.inl fun z hz => hz.1)) hZ)
    simp only [Matrix.mulVec, dotProduct]
    exact IsRationalOn.sum _ fun k _ => ((hM i k).comp_coordMap Sum.inl fun z hz => hz.1).mul
      (IsRationalOn.coord Z (Sum.inr (k, false)) (Sum.inr (k, true)))
  convert hZ.diff (IsConstructible.iUnion_finset Finset.univ fun i _ => hzero i) using 1
  ext z
  simp only [affineBundle, Z, coordProd, mem_ofPred_eq, mem_sdiff, mem_iUnion, Finset.mem_univ,
    exists_true_left, mem_inter_iff, mem_univ, and_true, not_exists, not_and, funext_iff,
    sub_eq_zero]
  exact and_congr_right fun hz =>
    ⟨fun h i _ h' => h' hz (h i), fun h i => by_contra fun hn => h i hz fun _ => hn⟩

/-- The points where a rational system has a solution form a constructible set. -/
theorem isConstructible_solvable (hX : IsConstructible X)
    (hM : ∀ i k, IsRationalOn (fun x => M x i k) X) (hb : ∀ i, IsRationalOn (fun x => b x i) X) :
    IsConstructible {x ∈ X | ∃ u, M x *ᵥ u = b x} := by
  classical
  let A : (σ → ℝ) → Matrix (Fin m) (Option (Fin n)) ℂ := fun x =>
    Matrix.of fun i o => o.elim (b x i) (M x i)
  have hA : ∀ i o, IsRationalOn (fun x => A x i o) X := fun i o => by
    cases o with
    | none => exact hb i
    | some k => exact hM i k
  have key : ∀ x, (∃ u, M x *ᵥ u = b x) ↔ (A x).rank ≤ (M x).rank := by
    intro x
    have hcols : range (A x).col = insert (b x) (range (M x).col) := by
      ext v
      simp only [mem_range, mem_insert_iff, Option.exists]
      exact or_congr ⟨fun h => h.symm, fun h => h.symm⟩ Iff.rfl
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, hcols]
    constructor
    · rintro ⟨u, hu⟩
      rw [Submodule.span_insert_eq_span]
      rw [← hu, ← Matrix.range_mulVecLin]
      exact ⟨u, rfl⟩
    · intro h
      have hle := Submodule.span_mono (R := ℂ) (subset_insert (b x) (range (M x).col))
      have hmem : b x ∈ Submodule.span ℂ (range (M x).col) :=
        (Submodule.eq_of_le_of_finrank_le hle h).symm ▸ Submodule.subset_span (mem_insert _ _)
      rwa [← Matrix.range_mulVecLin, LinearMap.mem_range] at hmem
  convert IsConstructible.iUnion_finset (Finset.range (n + 1)) fun r _ =>
    (isConstructible_setOf_rank_le hX hA r).inter
      (isConstructible_setOf_rank_add_eq hX hM (n - r)) using 1
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_range, exists_prop, key]
  constructor
  · rintro ⟨hx, h⟩
    have := (M x).rank_le_width
    exact ⟨(M x).rank, by omega, ⟨hx, h⟩, hx, by omega⟩
  · rintro ⟨r, hr, ⟨hx, h⟩, -, h'⟩
    exact ⟨hx, by omega⟩

variable [Fintype σ]

/-- The bundle over finitely many disjoint constructible pieces. -/
theorem chi_affineBundle_eq_of_pieces {ι : Type*} [Fintype ι] {S : ι → Set (σ → ℝ)}
    (hS : ∀ a, IsConstructible (S a)) (hd : Pairwise fun a c => Disjoint (S a) (S c))
    (hM : ∀ i k, IsRationalOn (fun x => M x i k) (⋃ a, S a))
    (hb : ∀ i, IsRationalOn (fun x => b x i) (⋃ a, S a))
    (h : ∀ a, chi (affineBundle (S a) M b) = chi (S a)) :
    chi (affineBundle (⋃ a, S a) M b) = chi (⋃ a, S a) := by
  have hsub := subset_iUnion S
  have hu : affineBundle (⋃ a, S a) M b = ⋃ a ∈ Finset.univ, affineBundle (S a) M b := by
    ext z
    simp [affineBundle]
  have hu' : (⋃ a, S a) = ⋃ a ∈ (Finset.univ : Finset ι), S a := by simp
  rw [hu, chi_iUnion_finset _ (fun a _ => isConstructible_affineBundle (hS a)
      (fun i k => (hM i k).mono (hsub a)) fun i => (hb i).mono (hsub a))
    fun a _ c _ hac => disjoint_left.2 fun z hz hz' => disjoint_left.1 (hd hac) hz.1 hz'.1,
    hu', chi_iUnion_finset _ (fun a _ => hS a) fun a _ c _ hac => hd hac]
  exact Finset.sum_congr rfl fun a _ => h a

/-- With a rational solution and a rational frame of the kernel the bundle is a product. -/
theorem chi_affineBundle_of_frame {k : ℕ} (hX : IsConstructible X)
    (hM : ∀ i l, IsRationalOn (fun x => M x i l) X) (hb : ∀ i, IsRationalOn (fun x => b x i) X)
    {A : (σ → ℝ) → Matrix (Fin n) (Fin k) ℂ} {B : (σ → ℝ) → Matrix (Fin k) (Fin n) ℂ}
    {g : (σ → ℝ) → Fin n → ℂ} (hA : ∀ i l, IsRationalOn (fun x => A x i l) X)
    (hB : ∀ l i, IsRationalOn (fun x => B x l i) X) (hg : ∀ i, IsRationalOn (fun x => g x i) X)
    (h : ∀ x ∈ X, M x * A x = 0 ∧ B x * A x = 1 ∧ (∀ v, M x *ᵥ v = 0 → (A x * B x) *ᵥ v = v) ∧
      M x *ᵥ g x = b x) :
    chi (affineBundle X M b) = chi X := by
  let f : (σ ⊕ (Fin n × Bool) → ℝ) → σ ⊕ (Fin k × Bool) → ℝ := fun z =>
    Sum.elim (z ∘ Sum.inl)
      (realCoord (B (z ∘ Sum.inl) *ᵥ (complexCoord (z ∘ Sum.inr) - g (z ∘ Sum.inl))))
  let f' : (σ ⊕ (Fin k × Bool) → ℝ) → σ ⊕ (Fin n × Bool) → ℝ := fun z =>
    Sum.elim (z ∘ Sum.inl)
      (realCoord (g (z ∘ Sum.inl) + A (z ∘ Sum.inl) *ᵥ complexCoord (z ∘ Sum.inr)))
  have hreg : ∀ {p q : ℕ} {Z : Set (σ ⊕ (Fin p × Bool) → ℝ)}
      {F : (σ ⊕ (Fin p × Bool) → ℝ) → Fin q → ℂ}, (∀ i, IsRationalOn (fun z => F z i) Z) →
      IsRegularOn (fun z => Sum.elim (z ∘ Sum.inl) (realCoord (F z))) Z := by
    intro p q Z F hF
    obtain ⟨P, Q, hQ, hP⟩ := exists_denominator hF
    exact isRegularOn_sumElim_of_rational (fun i => MvPolynomial.X (Sum.inl i)) 1
      (fun _ _ => by simp) (fun _ _ _ => by simp) P Q hQ hP
  have hf : IsRegularOn f (affineBundle X M b) := hreg fun l => by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact IsRationalOn.sum _ fun i _ => ((hB l i).comp_coordMap Sum.inl fun z hz => hz.1).mul
      ((IsRationalOn.coord _ (Sum.inr (i, false)) (Sum.inr (i, true))).sub
        ((hg i).comp_coordMap Sum.inl fun z hz => hz.1))
  have hf' : IsRegularOn f' (coordProd X univ) := hreg fun i => by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact ((hg i).comp_coordMap Sum.inl fun z hz => hz.1).add (IsRationalOn.sum _ fun l _ =>
      ((hA i l).comp_coordMap Sum.inl fun z hz => hz.1).mul
        (IsRationalOn.coord _ (Sum.inr (l, false)) (Sum.inr (l, true))))
  have hfm' : MapsTo f' (coordProd X univ) (affineBundle X M b) := fun z hz => by
    obtain ⟨h1, -, -, h4⟩ := h _ hz.1
    refine ⟨hz.1, ?_⟩
    show M (z ∘ Sum.inl) *ᵥ complexCoord (realCoord _) = b (z ∘ Sum.inl)
    rw [complexCoord_realCoord, Matrix.mulVec_add, h4, Matrix.mulVec_mulVec, h1,
      Matrix.zero_mulVec, add_zero]
  have hinv : InvOn f' f (affineBundle X M b) (coordProd X univ) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨-, -, h3, h4⟩ := h _ hz.1
      funext t
      rcases t with t | t
      · rfl
      show realCoord (g (z ∘ Sum.inl) + A (z ∘ Sum.inl) *ᵥ complexCoord (realCoord
        (B (z ∘ Sum.inl) *ᵥ (complexCoord (z ∘ Sum.inr) - g (z ∘ Sum.inl))))) t = _
      rw [complexCoord_realCoord, Matrix.mulVec_mulVec,
        h3 _ (by rw [Matrix.mulVec_sub, hz.2, h4, sub_self]), add_sub_cancel,
        realCoord_complexCoord]
      rfl
    · obtain ⟨-, h2, -, -⟩ := h _ hz.1
      funext t
      rcases t with t | t
      · rfl
      show realCoord (B (z ∘ Sum.inl) *ᵥ (complexCoord (realCoord
        (g (z ∘ Sum.inl) + A (z ∘ Sum.inl) *ᵥ complexCoord (z ∘ Sum.inr))) -
          g (z ∘ Sum.inl))) t = _
      rw [complexCoord_realCoord, add_sub_cancel_left, Matrix.mulVec_mulVec, h2,
        Matrix.one_mulVec, realCoord_complexCoord]
      rfl
  rw [chi_eq_of_bijOn (isConstructible_affineBundle hX hM hb)
      (hX.coordProd isConstructible_univ) f f' hf hf' hinv
      (fun z hz => ⟨hz.1, mem_univ _⟩) hfm', chi_coordProd hX isConstructible_univ, chi_univ]
  simp [Fintype.card_prod, pow_mul, mul_comm k 2]

/-- **The bundle of solutions.**  It has the Euler characteristic of the solvable locus. -/
theorem chi_affineBundle (hX : IsConstructible X)
    (hM : ∀ i k, IsRationalOn (fun x => M x i k) X) (hb : ∀ i, IsRationalOn (fun x => b x i) X) :
    chi (affineBundle X M b) = chi {x ∈ X | ∃ u, M x *ᵥ u = b x} := by
  set S := {x ∈ X | ∃ u, M x *ᵥ u = b x} with hSdef
  have hS : IsConstructible S := isConstructible_solvable hX hM hb
  have hSX : S ⊆ X := fun x hx => hx.1
  have he : affineBundle X M b = affineBundle S M b := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, _, hz.2⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  let T : Fin (n + 1) → Set (σ → ℝ) := fun k => {x ∈ S | (M x).rank + k = n}
  have hMS : ∀ i k, IsRationalOn (fun x => M x i k) S := fun i k => (hM i k).mono hSX
  have hbS : ∀ i, IsRationalOn (fun x => b x i) S := fun i => (hb i).mono hSX
  have hT : ∀ k, IsConstructible (T k) := fun k => isConstructible_setOf_rank_add_eq hS hMS k
  have hTS : S = ⋃ k, T k := by
    ext x
    simp only [T, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hx => ⟨⟨n - (M x).rank, by omega⟩, hx, ?_⟩, fun ⟨k, hk, _⟩ => hk⟩
    have := (M x).rank_le_width
    simp only
    omega
  rw [he, hTS]
  refine chi_affineBundle_eq_of_pieces hT
    (fun k l hkl => disjoint_left.2 fun x hx hx' => hkl (Fin.ext (by
      have := hx.2
      have := hx'.2
      omega))) (hTS ▸ hMS) (hTS ▸ hbS) fun k => ?_
  have hTsub : T k ⊆ S := fun x hx => hx.1
  obtain ⟨N, U, A, B, hU, hd, hUT, hA, hB, h⟩ :=
    exists_kernel_frames (hT k) (fun i l => (hMS i l).mono hTsub) (k := k) fun x hx => hx.2
  rw [hUT]
  have hUS : (⋃ a, U a) ⊆ S := hUT ▸ hTsub
  refine chi_affineBundle_eq_of_pieces hU hd (fun i l => (hMS i l).mono hUS)
    (fun i => (hbS i).mono hUS) fun a => ?_
  have haS : U a ⊆ S := (subset_iUnion U a).trans hUS
  obtain ⟨N', V, g, hV, hd', hVU, hg, hgV⟩ := exists_rational_solution (hU a) M b
    (fun i l => (hMS i l).mono haS) (fun i => (hbS i).mono haS) 1 fun x hx => by
      obtain ⟨u, hu⟩ := (haS hx).2
      exact ⟨u, hu, by simp⟩
  have hVsub : ∀ c, V c ⊆ U a := fun c => hVU ▸ subset_iUnion V c
  rw [hVU]
  refine chi_affineBundle_eq_of_pieces hV hd' (hVU ▸ fun i l => (hMS i l).mono haS)
    (hVU ▸ fun i => (hbS i).mono haS) fun c => ?_
  exact chi_affineBundle_of_frame (hV c) (fun i l => (hMS i l).mono ((hVsub c).trans haS))
    (fun i => (hbS i).mono ((hVsub c).trans haS)) (fun i l => (hA a i l).mono (hVsub c))
    (fun l i => (hB a l i).mono (hVsub c)) (hg c) fun x hx =>
      ⟨(h a x (hVsub c hx)).1, (h a x (hVsub c hx)).2.1, (h a x (hVsub c hx)).2.2,
        (hgV c x hx).1⟩

end SkeinStructure.Constructible

end
