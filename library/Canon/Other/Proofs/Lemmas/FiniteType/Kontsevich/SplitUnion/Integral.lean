import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionSplit
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Relabel
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnionSeries

/-!
# The integral of curves at disjoint heights

If every point of one family of curves is above every point of another, then a decreasing tuple of
levels of the two families together is a tuple of the first followed by one of the second, and
the integral of all the curves is the union of the two integrals.

## Main results

* `Canon.Kontsevich.IsHeightUnion.hasIntegral`: the integral of the union.
-/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType LevelSplit

variable {a b c k l m : ℕ}

/-- The curves `η` are those of `γ` and those of `δ`, named along `e`, and `γ` is above `δ`. -/
structure IsHeightUnion (e : Fin a ⊕ Fin b ≃ Fin c) (γ : Fin a → ℝ → EuclideanSpace ℝ (Fin 3))
    (δ : Fin b → ℝ → EuclideanSpace ℝ (Fin 3)) (η : Fin c → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  left : ∀ s, η (e (.inl s)) = γ s
  right : ∀ s, η (e (.inr s)) = δ s
  below : ∀ x y, heightAt δ y < heightAt γ x

namespace IsHeightUnion

variable {e : Fin a ⊕ Fin b ≃ Fin c} {γ : Fin a → ℝ → EuclideanSpace ℝ (Fin 3)}
  {δ : Fin b → ℝ → EuclideanSpace ℝ (Fin 3)} {η : Fin c → ℝ → EuclideanSpace ℝ (Fin 3)}
  (h : IsHeightUnion e γ δ η)

include h

/-- The curves of the first part are those at its names. -/
lemma comp_left : (fun s => η (e (.inl s))) = γ := funext h.left

/-- The curves of the second part are those at its names. -/
lemma comp_right : (fun s => η (e (.inr s))) = δ := funext h.right

/-- The regular levels of the union are those of the parts. -/
lemma levels_eq : levels η = levels γ ∪ levels δ := by
  ext t
  constructor
  · rintro ⟨⟨⟨x, r⟩, hx⟩, hne⟩
    obtain ⟨s | s, rfl⟩ := e.surjective x
    · refine .inl ⟨⟨(s, r), by rw [← hx, heightAt, heightAt, h.left]⟩, fun y hy => ?_⟩
      simpa [heightSpeed, h.left] using
        hne (e (.inl y.1), y.2) (by simpa [heightAt, h.left] using hy)
    · refine .inr ⟨⟨(s, r), by rw [← hx, heightAt, heightAt, h.right]⟩, fun y hy => ?_⟩
      simpa [heightSpeed, h.right] using
        hne (e (.inr y.1), y.2) (by simpa [heightAt, h.right] using hy)
  · rintro (⟨⟨x, hx⟩, hne⟩ | ⟨⟨x, hx⟩, hne⟩)
    · refine ⟨⟨(e (.inl x.1), x.2), by simpa [heightAt, h.left] using hx⟩, ?_⟩
      rintro ⟨y, r⟩ hy
      obtain ⟨s | s, rfl⟩ := e.surjective y
      · simpa [heightSpeed, h.left] using hne (s, r) (by simpa [heightAt, h.left] using hy)
      · have := h.below x (s, r)
        simp only [heightAt, h.right] at hx hy this
        linarith
    · refine ⟨⟨(e (.inr x.1), x.2), by simpa [heightAt, h.right] using hx⟩, ?_⟩
      rintro ⟨y, r⟩ hy
      obtain ⟨s | s, rfl⟩ := e.surjective y
      · have := h.below (s, r) x
        simp only [heightAt, h.left] at hx hy this
        linarith
      · simpa [heightSpeed, h.right] using hne (s, r) (by simpa [heightAt, h.right] using hy)

/-- At a level of the first part the chords are chords of that part. -/
lemma exists_left {t : ℝ} (ht : t ∈ levels γ) {d : (Fin c × ℝ) × (Fin c × ℝ)}
    (hd : d ∈ chordsAt η t) :
    ∃ C ∈ chordsAt γ t, relabelChord (fun s => e (.inl s)) C = d := by
  obtain ⟨x, hx⟩ := ht.1
  have key : ∀ y : Fin c × ℝ, heightAt η y = t → ∃ s, e (.inl s) = y.1 := by
    rintro ⟨y, r⟩ hy
    obtain ⟨s | s, rfl⟩ := e.surjective y
    · exact ⟨s, rfl⟩
    · have := h.below x (s, r)
      simp only [heightAt, h.right] at hx hy this
      linarith
  obtain ⟨s, hs⟩ := key _ hd.2.2.1
  obtain ⟨s', hs'⟩ := key _ hd.2.2.2.1
  simpa only [h.comp_left] using exists_relabelChord_eq (ι := fun s => e (.inl s)) hd hs hs'

/-- At a level of the second part the chords are chords of that part. -/
lemma exists_right {t : ℝ} (ht : t ∈ levels δ) {d : (Fin c × ℝ) × (Fin c × ℝ)}
    (hd : d ∈ chordsAt η t) :
    ∃ C ∈ chordsAt δ t, relabelChord (fun s => e (.inr s)) C = d := by
  obtain ⟨x, hx⟩ := ht.1
  have key : ∀ y : Fin c × ℝ, heightAt η y = t → ∃ s, e (.inr s) = y.1 := by
    rintro ⟨y, r⟩ hy
    obtain ⟨s | s, rfl⟩ := e.surjective y
    · have := h.below (s, r) x
      simp only [heightAt, h.left] at hx hy this
      linarith
    · exact ⟨s, rfl⟩
  obtain ⟨s, hs⟩ := key _ hd.2.2.1
  obtain ⟨s', hs'⟩ := key _ hd.2.2.2.1
  simpa only [h.comp_right] using exists_relabelChord_eq (ι := fun s => e (.inr s)) hd hs hs'

/-- The levels of the first part are above those of the second. -/
lemma lt_of_mem_levels {s r : ℝ} (hs : s ∈ levels γ) (hr : r ∈ levels δ) : r < s := by
  obtain ⟨⟨x, rfl⟩, -⟩ := hs
  obtain ⟨⟨y, rfl⟩, -⟩ := hr
  exact h.below x y

/-- Levels of the first part followed by levels of the second decrease. -/
lemma strictAnti_append {s : Fin k → ℝ} {r : Fin l → ℝ} (hs : s ∈ simplex γ k)
    (hr : r ∈ simplex δ l) : StrictAnti (Fin.append s r) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left]
      exact hs.1 (by rw [Fin.lt_def] at hij ⊢; exact hij)
    | right j => rw [Fin.append_left, Fin.append_right]; exact h.lt_of_mem_levels (hs.2 i) (hr.2 j)
  | right i =>
    induction j using Fin.addCases with
    | left j => simp [Fin.lt_def] at hij; omega
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact hr.1 (by simp only [Fin.lt_def, Fin.val_natAdd] at hij ⊢; omega)

/-- The pairing made of a pairing of each part. -/
lemma append_mem {s : Fin k → ℝ} {r : Fin l → ℝ} {P₁ : Fin k → (Fin a × ℝ) × (Fin a × ℝ)}
    (h₁ : P₁ ∈ pairings γ s) {P₂ : Fin l → (Fin b × ℝ) × (Fin b × ℝ)} (h₂ : P₂ ∈ pairings δ r) :
    Fin.append (relabelChord (fun i => e (.inl i)) ∘ P₁)
      (relabelChord (fun i => e (.inr i)) ∘ P₂) ∈ pairings η (Fin.append s r) := by
  intro j
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left, Fin.append_left]
    exact relabelChord_mem (fun _ _ he => Sum.inl_injective (e.injective he))
      (h.comp_left.symm ▸ h₁ j)
  | right j =>
    rw [Fin.append_right, Fin.append_right]
    exact relabelChord_mem (fun _ _ he => Sum.inr_injective (e.injective he))
      (h.comp_right.symm ▸ h₂ j)

/-- The class of the diagram of such a pairing is the union of the classes. -/
lemma union_pairingDiagram {s : Fin k → ℝ} {r : Fin l → ℝ} (hs : s ∈ simplex γ k)
    (hr : r ∈ simplex δ l) {P₁ : Fin k → (Fin a × ℝ) × (Fin a × ℝ)} (h₁ : P₁ ∈ pairings γ s)
    {P₂ : Fin l → (Fin b × ℝ) × (Fin b × ℝ)} (h₂ : P₂ ∈ pairings δ r) :
    ChordSpace.union e rfl (ChordSpace.ofDiagram ℂ (pairingDiagram P₁))
        (ChordSpace.ofDiagram ℂ (pairingDiagram P₂)) =
      ChordSpace.ofDiagram ℂ (pairingDiagram (Fin.append (relabelChord (fun i => e (.inl i)) ∘ P₁)
        (relabelChord (fun i => e (.inr i)) ∘ P₂))) := by
  classical
  set Q := Fin.append (relabelChord (fun i => e (.inl i)) ∘ P₁)
    (relabelChord (fun i => e (.inr i)) ∘ P₂) with hQdef
  have hQ : Injective (endpoints Q) :=
    endpoints_injective η (h.strictAnti_append hs hr).injective (h.append_mem h₁ h₂)
  have hQl : ∀ j d, endpoints Q (Fin.castAdd l j, d) =
      endpoints (relabelChord (fun i => e (.inl i)) ∘ P₁) (j, d) := fun j d => by
    simp [endpoints, Q]
  have hQr : ∀ j d, endpoints Q (Fin.natAdd k j, d) =
      endpoints (relabelChord (fun i => e (.inr i)) ∘ P₂) (j, d) := fun j d => by
    simp [endpoints, Q]
  have hl : ∀ j d, ∃ x, endpoints Q (Fin.castAdd l j, d) =
      relabelEnd (fun i => e (.inl i)) (endpoints P₁ x) := fun j d =>
    ⟨relabelSide (fun i => e (.inl i)) P₁ (j, d), by
      rw [hQl, ← endpoints_relabelSide, relabelSide_involutive]⟩
  have hr' : ∀ j d, ∃ x, endpoints Q (Fin.natAdd k j, d) =
      relabelEnd (fun i => e (.inr i)) (endpoints P₂ x) := fun j d =>
    ⟨relabelSide (fun i => e (.inr i)) P₂ (j, d), by
      rw [hQr, ← endpoints_relabelSide, relabelSide_involutive]⟩
  rw [← ChordSpace.ofFramed_ofDiagram ℂ (pairingDiagram P₁),
    ← ChordSpace.ofFramed_ofDiagram ℂ (pairingDiagram P₂), ChordSpace.union_ofFramed,
    pairingDiagram, pairingDiagram, FramedChordSpace.union_ofDiagram, ChordDiagram.unionClass_mk,
    pairingDiagram, ← ChordSpace.ofFramed_ofDiagram ℂ (.mk (pairingWord Q)),
    ← ChordWord.classOf_word_fin]
  refine congrArg _ (ChordWord.classOf_congr finSumFinEquiv
    (ChordWord.forall_component e (fun i => .of_eq ?_) fun i => .of_eq ?_))
  · rw [ChordWord.unionWord_left, pairingWord_word, pairingWord_word, sortedEnds_relabel
      (fun _ _ he => Sum.inl_injective (e.injective he)) (endpoints_injective γ hs.1.injective h₁)
      hQ
      (g := fun x => (Fin.castAdd l (relabelSide (fun i => e (.inl i)) P₁ x).1,
        (relabelSide (fun i => e (.inl i)) P₁ x).2))
      (fun x => (hQl _ _).trans (endpoints_relabelSide _ P₁ x)) i fun x hx => ?_]
    · simp [List.map_map, Function.comp_def, relabelSide]
    · obtain ⟨j, d⟩ := x
      induction j using Fin.addCases with
      | left j =>
        exact ⟨relabelSide (fun i => e (.inl i)) P₁ (j, d), by
          simp only [relabelSide_involutive _ P₁ (j, d)]⟩
      | right j =>
        obtain ⟨y, hy⟩ := hr' j d
        rw [hy] at hx
        simp [relabelEnd] at hx
  · rw [ChordWord.unionWord_right, pairingWord_word, pairingWord_word, sortedEnds_relabel
      (fun _ _ he => Sum.inr_injective (e.injective he)) (endpoints_injective δ hr.1.injective h₂)
      hQ
      (g := fun x => (Fin.natAdd k (relabelSide (fun i => e (.inr i)) P₂ x).1,
        (relabelSide (fun i => e (.inr i)) P₂ x).2))
      (fun x => (hQr _ _).trans (endpoints_relabelSide _ P₂ x)) i fun x hx => ?_]
    · simp [List.map_map, Function.comp_def, relabelSide]
    · obtain ⟨j, d⟩ := x
      induction j using Fin.addCases with
      | left j =>
        obtain ⟨y, hy⟩ := hl j d
        rw [hy] at hx
        simp [relabelEnd] at hx
      | right j =>
        exact ⟨relabelSide (fun i => e (.inr i)) P₂ (j, d), by
          simp only [relabelSide_involutive _ P₂ (j, d)]⟩

variable (hγ : IsLinkCurves γ) (hδ : IsLinkCurves δ)

include hγ hδ

/-- At levels of the first part followed by levels of the second the integrand is the union of the
integrands. -/
theorem integrand_append {s : Fin k → ℝ} {r : Fin l → ℝ} (hs : s ∈ simplex γ k)
    (hr : r ∈ simplex δ l) :
    integrand η (k + l) (Fin.append s r) =
      ChordSpace.union e rfl (integrand γ k s) (integrand δ l r) := by
  classical
  have hsm : ∀ x, ContDiff ℝ ∞ (η x) := fun x => by
    obtain ⟨i | i, rfl⟩ := e.surjective x
    · rw [h.left]; exact hγ.smooth i
    · rw [h.right]; exact hδ.smooth i
  have f₁ := finite_pairings hγ.smooth hs.2
  have f₂ := finite_pairings hδ.smooth hr.2
  have hlev : ∀ j, Fin.append s r j ∈ levels η := fun j => by
    rw [h.levels_eq]
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact .inl (hs.2 j)
    | right j => rw [Fin.append_right]; exact .inr (hr.2 j)
  have f := finite_pairings hsm hlev
  rw [integrand, integrand, integrand, finsum_mem_eq_finite_toFinset_sum _ f,
    finsum_mem_eq_finite_toFinset_sum _ f₁, finsum_mem_eq_finite_toFinset_sum _ f₂]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine (Finset.sum_bij (fun P _ => Fin.append (relabelChord (fun i => e (.inl i)) ∘ P.1)
    (relabelChord (fun i => e (.inr i)) ∘ P.2)) (fun P hP => ?_) (fun P hP P' hP' he => ?_)
    (fun Q hQ => ?_) fun P hP => ?_).symm
  · simp only [Finset.mem_product, Finite.mem_toFinset] at hP
    exact (Finite.mem_toFinset f).2 (h.append_mem hP.1 hP.2)
  · simp only [Finset.mem_product, Finite.mem_toFinset] at hP hP'
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact injOn_relabelChord (fun _ _ he => Sum.inl_injective (e.injective he)) (hP.1 j).2.2.2.2
        (hP'.1 j).2.2.2.2 (by simpa using congrFun he (Fin.castAdd l j))
    · exact injOn_relabelChord (fun _ _ he => Sum.inr_injective (e.injective he)) (hP.2 j).2.2.2.2
        (hP'.2 j).2.2.2.2 (by simpa using congrFun he (Fin.natAdd k j))
  · rw [Finite.mem_toFinset] at hQ
    have q₁ : ∀ j, ∃ C ∈ chordsAt γ (s j),
        relabelChord (fun i => e (.inl i)) C = Q (Fin.castAdd l j) := fun j =>
      h.exists_left (hs.2 j) (by simpa using hQ (Fin.castAdd l j))
    have q₂ : ∀ j, ∃ C ∈ chordsAt δ (r j),
        relabelChord (fun i => e (.inr i)) C = Q (Fin.natAdd k j) := fun j =>
      h.exists_right (hr.2 j) (by simpa using hQ (Fin.natAdd k j))
    choose P₁ hP₁ hQ₁ using q₁
    choose P₂ hP₂ hQ₂ using q₂
    refine ⟨(P₁, P₂), Finset.mem_product.2 ⟨(Finite.mem_toFinset f₁).2 hP₁,
      (Finite.mem_toFinset f₂).2 hP₂⟩, funext fun j => ?_⟩
    induction j using Fin.addCases with
    | left j => simp [hQ₁]
    | right j => simp [hQ₂]
  · simp only [Finset.mem_product, Finite.mem_toFinset] at hP
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      h.union_pairingDiagram hs hr hP.1 hP.2]
    congr 1
    conv_rhs => rw [pairingWeight, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [mul_comm]
    refine (congrArg₂ (· * ·) ?_ ?_).symm
    · exact (pairingWeight_relabel (δ := η) (fun i => e (.inl i)) P.1).trans (by rw [h.comp_left])
    · exact (pairingWeight_relabel (δ := η) (fun i => e (.inr i)) P.2).trans (by rw [h.comp_right])

/-- The integral of curves at disjoint heights is the union of the integrals. -/
theorem hasIntegral {X : ∀ k, ChordSpace ℂ (Skeleton.circles a) k}
    {Y : ∀ l, ChordSpace ℂ (Skeleton.circles b) l} (hX : HasIntegral γ X) (hY : HasIntegral δ Y) :
    HasIntegral η (ChordSpace.unionSeries e X Y) := by
  classical
  intro m φ
  have hLo := measurableSet_levels hγ.smooth hγ.periodic
  have hLi := measurableSet_levels hδ.smooth hδ.periodic
  have hsep : ∀ x ∈ levels γ, (∀ y ∈ levels δ, y < x) ∨ ∀ y ∈ levels δ, x < y := fun x hx =>
    .inl fun y hy => h.lt_of_mem_levels hx hy
  have hdisj : Disjoint (levels γ) (levels δ) :=
    disjoint_left.2 fun x hx hy => lt_irrefl x (h.lt_of_mem_levels hx hy)
  -- the functionals that read the first factor in a basis
  let β := fun k => Module.finBasis ℂ (ChordSpace ℂ (Skeleton.circles a) k)
  let α : ℕ → ℕ → Type := fun k _ => Fin (Module.finrank ℂ (ChordSpace ℂ (Skeleton.circles a) k))
  let f : ∀ k l, α k l → (Fin k → ℝ) → ℂ := fun k _ q o => (β k).coord q (integrand γ k o)
  let ψ : ∀ k l, α k l → k + l = m → (ChordSpace ℂ (Skeleton.circles b) l →ₗ[ℂ] ℂ) :=
    fun k _ q hkl => φ ∘ₗ ChordSpace.union e hkl ((β k) q)
  let g : ∀ k l, α k l → (Fin l → ℝ) → ℂ := fun k l q u =>
    if hkl : k + l = m then ψ k l q hkl (integrand δ l u) else 0
  let F : ∀ m', (Fin m' → ℝ) → ℂ := fun m' t =>
    if hm : m' = m then φ (hm ▸ integrand η m' t) else 0
  have hexp : ∀ k (x : ChordSpace ℂ (Skeleton.circles a) k) l (hkl : k + l = m)
      (y : ChordSpace ℂ (Skeleton.circles b) l),
      φ (ChordSpace.union e hkl x y) = ∑ q, (β k).coord q x * ψ k l q hkl y := by
    intro k x l hkl y
    conv_lhs => rw [← (β k).sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  have hF : ∀ k l p, k + l = m → p ≤ k →
      ∀ x ∈ outerPiece (levels γ) (levels δ) k p ×ˢ tuples (levels δ) l,
      F (k + l) (merge (insertBlock p) x) = ∑ q, f k l q x.1 * g k l q x.2 := by
    rintro k l p hkl hp ⟨o, u⟩ ⟨⟨ho, habove⟩, hu⟩
    subst hkl
    obtain rfl : p = k := hp.antisymm (le_of_not_gt fun hpk => lt_irrefl p
      ((habove ⟨p, hpk⟩).1 fun y hy => h.lt_of_mem_levels (ho.2 _) hy))
    have hmerge : merge (insertBlock p) (o, u) = Fin.append o u := funext fun j => by
      obtain ⟨j | j, rfl⟩ := (insertBlock (l := l) p).surjective j
      · rw [merge_inl, show insertBlock p (.inl j) = Fin.castAdd l j by
          simp [insertBlock, insertFun], Fin.append_left]
      · rw [merge_inr, show insertBlock p (.inr j) = Fin.natAdd p j by
          simp [insertBlock, insertFun, Fin.ext_iff], Fin.append_right]
    simp only [F, g, f, dite_true]
    rw [hmerge, h.integrand_append hγ hδ ho hu, hexp p _ l rfl]
  have hf : ∀ k l q, k + l = m → IntegrableOn (f k l q) (tuples (levels γ) k) := fun k l q _ =>
    (hX k ((β k).coord q)).1
  have hg : ∀ k l q, k + l = m → IntegrableOn (g k l q) (tuples (levels δ) l) := fun k l q hkl => by
    simp only [g, dif_pos hkl]
    exact (hY l (ψ k l q hkl)).1
  obtain ⟨hint, hval⟩ := setIntegral_tuples_union (F := F) hsep hLo hLi hdisj m hF hf hg
  have hS : simplex η m = tuples (levels γ ∪ levels δ) m := by
    rw [simplex, h.levels_eq]; rfl
  have hFm : (fun t => φ (integrand η m t)) = F m := by
    funext t; simp [F]
  rw [hFm, hS]
  refine ⟨hint, ?_⟩
  rw [hval, Finset.mul_sum, ChordSpace.unionSeries, map_sum,
    ← Finset.sum_attach (Finset.HasAntidiagonal.antidiagonal m)]
  refine Finset.sum_congr rfl fun kl _ => ?_
  obtain ⟨⟨k, l⟩, hmem⟩ := kl
  have hkl : k + l = m := Finset.mem_antidiagonal.1 hmem
  dsimp only
  rw [hexp k _ l hkl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(hX k ((β k).coord q)).2, (hY l (ψ k l q hkl)).2]
  have hpre : prefactor m = prefactor k * prefactor l := by
    rw [prefactor, prefactor, prefactor, ← hkl, pow_add, mul_inv]
  rw [hpre, show ∫ u in tuples (levels δ) l, g k l q u =
    ∫ u in tuples (levels δ) l, ψ k l q hkl (integrand δ l u) by simp [g, hkl]]
  simp only [f, simplex, tuples]
  ring

end IsHeightUnion

end Canon.Kontsevich
