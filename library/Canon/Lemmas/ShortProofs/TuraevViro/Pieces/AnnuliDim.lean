/-
The dimension of the values of a union of annuli at simple colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.PartPaths
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.AnnulusDim
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.IdentityValue

/-!
# The values of a union of annuli at simple colours

A triangulated surface with two discs for each of `n` connected pieces, the count of cells two
for each, is a union of annuli.  With a simple colour on one disc of each piece and the dual of a
simple colour on the other, its values form a line when the colours agree on every piece and
vanish otherwise.

## Main results

* `ShortProofs.TuraevViroExtended.finrank_range_annuli`: the dimension.
-/

open CategoryTheory MonoidalCategory TensorCat TuraevViro Relation
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **The dimension of the values of a union of annuli**: one when the simple colours of the two
discs agree on each piece, one of them dualised, and zero otherwise. -/
theorem finrank_range_annuli
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∀ (n : ℕ) {N : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin N)}
      {P : Set (Fin 3 → Fin N)} {v : ι → Fin N} (S : DiscClosure K P v) (c : Fin N → Fin n)
      (a b : Fin n → ι), Function.Bijective (Sum.elim a b) →
      (∀ x y, {x, y} ∈ K.faces → c x = c y) →
      (∀ x y, c x = c y → ReflTransGen (fun x y => {x, y} ∈ K.faces) x y) →
      (∀ j, c (v (a j)) = j) → (∀ j, c (v (b j)) = j) →
      (2 * n : ℤ) ≤ N - Nat.card K.OrdEdge + Nat.card (K.OrdTriangle ⊕ ι) →
      ∀ (z w : Fin n → TensorCat.SimpleClass (DrinfeldCenter C)) (W : ι → DrinfeldCenter C),
        (∀ j, W (a j) = (z j).out) →
        (∀ j, W (b j) = (HasRightDual.rightDual (w j).out : DrinfeldCenter C)) →
        Module.finrank k (LinearMap.range (S.projector k (fun j => (W j : Center C)) r)) =
          if z = w then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro N ι K P v S c a b hab _ _ _ _ _ z w W _ _
    obtain rfl : N = 0 := by
      rcases N with _ | N
      exacts [rfl, (c 0).elim0]
    have : IsEmpty ι := ⟨fun j => Sum.elim Fin.elim0 Fin.elim0 (hab.2 j).choose⟩
    obtain ⟨e⟩ := nonempty_range_equiv_of_noVertex S (fun j => (W j : Center C)) r
    rw [← e.finrank_eq, Module.finrank_self, if_pos (funext fun j => j.elim0)]
  | succ n ih =>
    intro N ι K P v S c a b hab hc hconn ha hb hχ z w W hWa hWb
    have : Finite ι := Finite.of_surjective _ hab.2
    have hclosed : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, c x = c y := fun s hs x hx y hy =>
      hc x y (PreAbstractSimplicialComplex.mem_faces_of_subset hs
        (Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hy⟩) ⟨x, by simp⟩)
    let U : Finset (Fin N) := Finset.univ.filter fun x => c x = 0
    let j₁ : Fin 1 ⊕ Fin 1 → ι := Sum.elim (fun _ => a 0) fun _ => b 0
    let j₂ : Fin n ⊕ Fin n → ι := Sum.elim (fun j => a j.succ) fun j => b j.succ
    have hs : Function.Bijective (Sum.elim
        (Sum.map (fun _ : Fin 1 => (0 : Fin (n + 1))) fun _ : Fin 1 => (0 : Fin (n + 1)))
        (Sum.map Fin.succ Fin.succ)) := by
      constructor
      · rintro ((x | x) | (x | x)) ((y | y) | (y | y)) h <;> simp [Fin.succ_ne_zero] at h <;>
          first
            | (obtain rfl := Subsingleton.elim x y; rfl)
            | (obtain rfl := h; rfl)
            | exact absurd h.symm (Fin.succ_ne_zero _)
      · rintro (j | j) <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        exacts [⟨.inl (.inl 0), rfl⟩, ⟨.inr (.inl i), rfl⟩, ⟨.inl (.inr 0), rfl⟩,
          ⟨.inr (.inr i), rfl⟩]
    have hj : Function.Bijective (Sum.elim j₁ j₂) := by
      refine (congrArg Function.Bijective (funext fun q => ?_)).mp (hab.comp hs)
      rcases q with (q | q) | (q | q) <;> rfl
    obtain ⟨n₁, n₂, i₁, i₂, v₁, v₂, K₁, K₂, P₁, P₂, S₁, S₂, h, hr₁, hr₂, hv₁, hv₂⟩ :=
      ShortProofs.TuraevViro.exists_isDisjointUnion S U
        (fun s hs x hx y hy => by simp [U, hclosed s hs x hx y hy]) hj
        (fun q => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rcases q with q | q <;> simp [j₁, ha, hb]⟩)
        (fun q => by
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases q with q | q <;> simp [j₂, ha, hb, Fin.succ_ne_zero])
    have hc₁ : ∀ x, c (i₁ x) = 0 := fun x => by
      have : i₁ x ∈ (U : Set (Fin N)) := hr₁ ▸ Set.mem_range_self x
      simpa [U] using this
    have hc₂ : ∀ x, c (i₂ x) ≠ 0 := fun x => by
      have : i₂ x ∈ (↑U : Set (Fin N))ᶜ := hr₂ ▸ Set.mem_range_self x
      simpa [U] using this
    let c₂ : Fin n₂ → Fin n := fun x => (c (i₂ x)).pred (hc₂ x)
    have hc₂' : ∀ x y, {x, y} ∈ K₂.faces → c₂ x = c₂ y := fun x y hxy => by
      have := hc _ _ (by simpa using h.right.image_mem _ hxy)
      simp [c₂, this]
    have hconn₁ : ∀ x y, ReflTransGen (fun x y => {x, y} ∈ K₁.faces) x y := fun x y =>
      h.reflTransGen_left (hconn _ _ ((hc₁ x).trans (hc₁ y).symm))
    have hconn₂ : ∀ x y, c₂ x = c₂ y → ReflTransGen (fun x y => {x, y} ∈ K₂.faces) x y :=
      fun x y e => h.reflTransGen_right (hconn _ _ (Fin.pred_inj.1 e))
    have hne : Nonempty K₁.Dart := ⟨S₁.discBase (Sum.inl 0)⟩
    have h₁le := ShortProofs.TuraevViro.euler_le_two_mul S₁ (fun _ => (0 : Fin 1))
      (fun _ _ _ => rfl) fun x y _ => hconn₁ x y
    have h₂le := ShortProofs.TuraevViro.euler_le_two_mul S₂ c₂ hc₂' hconn₂
    have hsum := h.euler_add
    push_cast at hχ h₁le
    have hg := ShortProofs.TuraevViro.hasGenus_of_euler S₁ hne hconn₁ (by omega)
    have e₁ := finrank_range_annulus k hdim r S₁ (a := Sum.inr 0) (b := Sum.inl 0) (by simp)
      (by rintro (q | q) <;> simp [Subsingleton.elim q 0]) hg (fun q => W (j₁ q)) (z 0) (w 0)
      (hWb 0) (hWa 0)
    have e₂ := ih S₂ c₂ (Sum.inl : Fin n → Fin n ⊕ Fin n) Sum.inr
      (by rw [Sum.elim_inl_inr]; exact Function.bijective_id) hc₂' hconn₂
      (fun q => Fin.succ_injective _ (by rw [Fin.succ_pred, hv₂]; exact ha q.succ))
      (fun q => Fin.succ_injective _ (by rw [Fin.succ_pred, hv₂]; exact hb q.succ))
      (by omega) (fun q => z q.succ) (fun q => w q.succ) (fun q => W (j₂ q))
      (fun q => hWa q.succ) (fun q => hWb q.succ)
    rw [← (h.rangeUnion k (fun q => (W q : Center C)) r).finrank_eq, Module.finrank_tensorProduct]
    refine (congrArg₂ (· * ·) e₁ e₂).trans ?_
    by_cases h0 : z 0 = w 0
    · by_cases hs : (fun q : Fin n => z q.succ) = fun q => w q.succ
      · rw [if_pos h0, if_pos hs, one_mul, if_pos (funext (Fin.cases h0 (congrFun hs)))]
      · rw [if_neg hs, mul_zero, if_neg fun e => hs (funext fun q => congrFun e q.succ)]
    · rw [if_neg h0, zero_mul, if_neg fun e => h0 (congrFun e 0)]

end ShortProofs.TuraevViroExtended

end
